use y_octo_core::client_blocks::{
    BlockKindCore, BlockRefCore, ClientBlocksCore, MAX_BLOCKS, StoreError, clock_of, deleted_word,
};

use super::{
    item_space::{ItemIdx, Moved},
    *,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum BlockKind {
    Item(ItemIdx),
    DeletedItem(ItemIdx),
    Gc,
    Skip,
}

impl BlockKind {
    pub fn deleted(self) -> bool {
        // Matches the integrated-store semantics of Node::flags for GC and
        // Skip. A wire Skip is never integrated by apply_update.
        !matches!(self, Self::Item(_))
    }

    #[inline]
    fn core(self) -> BlockKindCore {
        match self {
            Self::Item(idx) => BlockKindCore::Item(idx.core_slot()),
            Self::DeletedItem(idx) => BlockKindCore::DeletedItem(idx.core_slot()),
            Self::Gc => BlockKindCore::Gc,
            Self::Skip => BlockKindCore::Skip,
        }
    }

    /// The kind of the block of a word of the core: the tag in the low half
    /// of its upper 64 bits, the slot of the item above it. One match where
    /// `of_core(unpack(word).kind)` takes two; the tests hold the two
    /// together.
    #[inline]
    fn of_word(word: u128) -> Self {
        let code = (word >> 64) as u64;
        let idx = ItemIdx::of_core_slot((code >> 32) as u32);
        match code as u32 {
            0 => Self::Item(idx),
            1 => Self::DeletedItem(idx),
            2 => Self::Gc,
            _ => Self::Skip,
        }
    }

    /// The kind of a block the core unpacked: what `of_word` has to agree
    /// with.
    #[cfg(test)]
    fn of_core(kind: BlockKindCore) -> Self {
        match kind {
            BlockKindCore::Item(slot) => Self::Item(ItemIdx::of_core_slot(slot)),
            BlockKindCore::DeletedItem(slot) => Self::DeletedItem(ItemIdx::of_core_slot(slot)),
            BlockKindCore::Gc => Self::Gc,
            BlockKindCore::Skip => Self::Skip,
        }
    }
}

/// A block handed to [ClientBlocks::append]; the timeline stores it as a
/// `BlockRefCore` of the same size.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct BlockRef {
    pub clock: Clock,
    pub kind: BlockKind,
}

const _: () = assert!(size_of::<BlockRef>() == 16);
const _: () = assert!(size_of::<BlockRefCore>() == 16);
// a timeline is ClientBlocksCore (32 bytes) plus an optional boxed multi-chunk
// index (8 bytes) so single-chunk timelines allocate nothing.
#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<ClientBlocks>() == 40);

#[inline]
#[allow(unknown_lints, clippy::manual_isolate_lowest_one)]
fn lowbit(i: usize) -> usize {
    i & i.wrapping_neg()
}

/// Side index for multi-chunk timelines (`core.chunk_count() > 1`), boxed
/// behind `Option<Box<ChunkIndex>>` so small timelines stay 40 bytes and zero
/// heap allocations.
///
/// Invariant: every chunk `0..n` in `core` is non-empty, `starts.len() == n`,
/// `starts[c] == clock_of(chunk_words(c)[0])`, `bit.len() == n + 1` is a
/// 1-indexed Fenwick tree of chunk lengths (`bit[1] == chunk_words(0).len()`),
/// `total_len == sum_c chunk_words(c).len()`, and `max_bit` is the highest
/// power of two `<= n`.
#[derive(Debug)]
struct ChunkIndex {
    total_len: u32,
    max_bit: usize,
    starts: Vec<Clock>,
    bit: Vec<u32>,
}

impl ChunkIndex {
    fn from_core(core: &ClientBlocksCore) -> Self {
        let mut idx = Self {
            total_len: 0,
            max_bit: 1,
            starts: Vec::new(),
            bit: Vec::new(),
        };
        idx.rebuild(core);
        idx
    }

    fn rebuild(&mut self, core: &ClientBlocksCore) {
        let n = core.chunk_count();
        debug_assert!(n > 1);
        self.starts.clear();
        self.starts.reserve(n);
        self.bit.clear();
        self.bit.resize(n + 1, 0);
        let mut total = 0u32;
        for c in 0..n {
            let words = core.chunk_words(c);
            debug_assert!(!words.is_empty());
            self.starts.push(clock_of(words[0]));
            let clen = words.len() as u32;
            total += clen;
            let i = c + 1;
            self.bit[i] += clen;
            let parent = i + lowbit(i);
            if parent <= n {
                self.bit[parent] += self.bit[i];
            }
        }
        self.total_len = total;
        self.max_bit = 1usize << (usize::BITS - 1 - n.leading_zeros());
    }

    #[inline]
    fn add(&mut self, c: usize, delta: u32) {
        self.total_len += delta;
        let mut i = c + 1;
        let n = self.starts.len();
        while i <= n {
            self.bit[i] += delta;
            i += lowbit(i);
        }
    }

    #[inline]
    fn sub(&mut self, c: usize, delta: u32) {
        self.total_len -= delta;
        let mut i = c + 1;
        let n = self.starts.len();
        while i <= n {
            self.bit[i] -= delta;
            i += lowbit(i);
        }
    }

    #[inline]
    fn push_chunk(&mut self, first_clock: Clock, len: u32) {
        let n = self.starts.len() + 1;
        self.starts.push(first_clock);
        self.total_len += len;
        let low = lowbit(n);
        let mut sum = len;
        let mut step = low >> 1;
        let mut p = n - low;
        while step > 0 {
            p += step;
            sum += self.bit[p];
            step >>= 1;
        }
        self.bit.push(sum);
        if (n & (n - 1)) == 0 {
            self.max_bit = n;
        }
    }

    #[inline]
    fn prefix_sum(&self, c: usize) -> usize {
        let mut sum = 0u32;
        let mut i = c;
        while i > 0 {
            sum += self.bit[i];
            i &= i - 1;
        }
        sum as usize
    }

    /// Returns `(chunk_idx, chunk_base)` containing `index`, or `None` if out
    /// of bounds.
    #[inline]
    fn locate_index(&self, index: usize) -> Option<(usize, usize)> {
        if index >= self.total_len as usize {
            return None;
        }
        if index < self.bit[1] as usize {
            return Some((0, 0));
        }
        let target = index as u32;
        let n = self.starts.len();
        let mut pos = 0usize;
        let mut acc = 0u32;
        let mut step = self.max_bit;
        while step > 0 {
            let next = pos + step;
            if next <= n {
                let cand = acc + self.bit[next];
                if cand <= target {
                    pos = next;
                    acc = cand;
                }
            }
            step >>= 1;
        }
        Some((pos, acc as usize))
    }

    #[inline]
    fn find_chunk(&self, clock: Clock) -> Option<usize> {
        let starts = self.starts.as_slice();
        let last = starts.len() - 1;
        if starts[last] <= clock {
            return Some(last);
        }
        if clock < starts[1] {
            return (starts[0] <= clock).then_some(0);
        }
        Some(starts[1..last].partition_point(|&s| s <= clock))
    }

    #[inline]
    fn next_start(&self, c: usize, end: Clock) -> Clock {
        self.starts.get(c + 1).copied().unwrap_or(end)
    }
}

/// Reusable chunk hint for monotonic backward scans over a [`ClientBlocks`]
/// timeline (such as `make_continuous` and `merge_delete_set_parts`), avoiding
/// repeated Fenwick lookups when consecutive indices stay in the same chunk.
#[derive(Debug, Clone, Copy, Default)]
pub(crate) struct ChunkHint {
    chunk: usize,
    base: usize,
    valid: bool,
}

impl ChunkHint {
    #[inline]
    pub fn after_merge(&mut self, first: usize, chunks_unchanged: bool) {
        if !chunks_unchanged || first < self.base {
            self.valid = false;
        }
    }
}

/// The block timeline of one client: `ClientBlocksCore` of `y-octo-core`,
/// whose functions are the ones proved in `proofs/` (block starts strictly
/// increase below the end of the timeline; every edit keeps that). A block
/// ends exactly where its successor starts. The final boundary is kept
/// separately so the complete V1 u64 range needs no per-block length.
///
/// Every edit of a timeline is one of the calls below, each a single call of
/// the core; an item block names its item by the slot of its [ItemIdx].
#[derive(Debug, Default)]
pub(crate) struct ClientBlocks {
    core: ClientBlocksCore,
    /// Multi-chunk clock/length index when `core.chunk_count() > 1`. `None`
    /// when `core.chunk_count() <= 1` so small timelines allocate nothing.
    meta: Option<Box<ChunkIndex>>,
}

/// The kinds of the blocks of a timeline, by index, with a single-chunk
/// cache so sequential scans (such as `merge_with_lefts`) avoid repeated
/// index lookups.
pub(crate) struct Kinds<'a> {
    core: &'a ClientBlocksCore,
    meta: Option<&'a ChunkIndex>,
    cur_base: usize,
    cur_slice: &'a [u128],
}

impl Kinds<'_> {
    /// The kind of the block at `index`, which has to be a block.
    #[inline]
    pub fn at(&mut self, index: usize) -> BlockKind {
        let word = if index >= self.cur_base && index - self.cur_base < self.cur_slice.len() {
            self.cur_slice[index - self.cur_base]
        } else {
            let meta = self.meta.expect("multi-chunk index");
            let (c, base) = meta.locate_index(index).expect("block index");
            let slice = self.core.chunk_words(c);
            self.cur_base = base;
            self.cur_slice = slice;
            slice[index - base]
        };
        BlockKind::of_word(word)
    }
}

/// A forward slice cursor over a chunked [`ClientBlocks`], avoiding repeated
/// chunk lookups, `word_end_at`, and `Node` construction while scanning
/// monotonic ranges (such as sorted delete-set ranges).
pub(crate) struct BlocksCursor<'a> {
    core: &'a ClientBlocksCore,
    meta: Option<&'a ChunkIndex>,
    chunk_idx: usize,
    cur: &'a [u128],
    cur_end: Clock,
    final_end: Clock,
    base_idx: usize,
    idx: usize,
}

impl<'a> BlocksCursor<'a> {
    #[inline]
    pub fn from_pos(blocks: &'a ClientBlocks, pos: usize) -> Self {
        let core = &blocks.core;
        let meta = blocks.meta.as_deref();
        let final_end = core.end_clock();
        let Some(m) = meta else {
            let cur = core.chunk_words(0);
            return Self {
                core,
                meta: None,
                chunk_idx: 0,
                cur,
                cur_end: final_end,
                final_end,
                base_idx: 0,
                idx: pos.min(cur.len()),
            };
        };
        if let Some((c, base)) = m.locate_index(pos) {
            let words = core.chunk_words(c);
            return Self {
                core,
                meta: Some(m),
                chunk_idx: c,
                cur: words,
                cur_end: m.next_start(c, final_end),
                final_end,
                base_idx: base,
                idx: pos - base,
            };
        }
        let lc = m.starts.len() - 1;
        let words = core.chunk_words(lc);
        Self {
            core,
            meta: Some(m),
            chunk_idx: lc,
            cur: words,
            cur_end: final_end,
            final_end,
            base_idx: m.total_len as usize - words.len(),
            idx: words.len(),
        }
    }

    #[inline]
    pub fn pos(&self) -> usize {
        self.base_idx + self.idx
    }

    #[inline]
    fn advance_to_next_chunk(&mut self) -> bool {
        let Some(m) = self.meta else {
            return false;
        };
        let next_c = self.chunk_idx + 1;
        if next_c < m.starts.len() {
            self.base_idx += self.cur.len();
            self.chunk_idx = next_c;
            self.cur = self.core.chunk_words(next_c);
            self.cur_end = m.next_start(next_c, self.final_end);
            self.idx = 0;
            true
        } else {
            false
        }
    }

    #[inline]
    fn advance_chunk_to(&mut self, start: Clock) {
        // Common monotonic case: `start` is in the immediately next chunk.
        if self.advance_to_next_chunk() && start < self.cur_end {
            return;
        }
        let Some(m) = self.meta else {
            return;
        };
        let tail = &m.starts[self.chunk_idx + 1..];
        let rel = tail.partition_point(|&s| s <= start);
        if rel > 0 {
            let best = self.chunk_idx + rel;
            self.base_idx = m.prefix_sum(best);
            self.chunk_idx = best;
            self.cur = self.core.chunk_words(best);
            self.cur_end = m.next_start(best, self.final_end);
            self.idx = 0;
        }
    }

    #[cold]
    fn rewind_chunk_to(&mut self, start: Clock) {
        let Some(m) = self.meta else {
            return;
        };
        let head = &m.starts[..self.chunk_idx];
        let rel = head.partition_point(|&s| s <= start);
        let target = rel.saturating_sub(1);
        self.base_idx = m.prefix_sum(target);
        self.chunk_idx = target;
        self.cur = self.core.chunk_words(target);
        self.cur_end = m.next_start(target, self.final_end);
        self.idx = 0;
    }

    /// Finds the first live (non-deleted) block overlapping `range`, advancing
    /// the cursor monotonically across consecutive already-deleted blocks
    /// directly on the packed `&[u128]` slices.
    #[inline]
    pub fn find_first_live(&mut self, client: Client, range: &Range<Clock>) -> Option<(Node, usize)> {
        if range.is_empty() || self.cur.is_empty() || range.start >= self.final_end {
            return None;
        }
        let start = range.start;
        if start >= self.cur_end {
            self.advance_chunk_to(start);
        } else if start < clock_of(self.cur[0]) && self.base_idx > 0 {
            self.rewind_chunk_to(start);
        }
        let cur = self.cur;
        let cur_len = cur.len();
        let mut i = if start < clock_of(cur[0]) {
            if range.end <= clock_of(cur[0]) {
                return None;
            }
            0
        } else {
            let mut i = self.idx;
            if i < cur_len && clock_of(cur[i]) <= start {
                let limit = (i + 8).min(cur_len);
                while i + 1 < limit && clock_of(cur[i + 1]) <= start {
                    i += 1;
                }
                if i + 1 < cur_len && clock_of(cur[i + 1]) <= start {
                    let rel = cur[i + 1..].partition_point(|w| clock_of(*w) <= start);
                    i += rel;
                }
            } else {
                let after = cur.partition_point(|w| clock_of(*w) <= start);
                i = after - 1;
            }
            i
        };

        loop {
            let cur = self.cur;
            let cur_len = cur.len();
            while i < cur_len {
                let word = cur[i];
                let next_clock = if i + 1 < cur_len {
                    clock_of(cur[i + 1])
                } else {
                    self.cur_end
                };
                if !deleted_word(word) {
                    self.idx = i;
                    let block_start = clock_of(word);
                    return Some((
                        Node {
                            id: Id::new(client, block_start),
                            len: next_clock - block_start,
                            kind: BlockKind::of_word(word),
                        },
                        self.base_idx + i,
                    ));
                }
                if range.end <= next_clock {
                    self.idx = i;
                    return None;
                }
                i += 1;
            }
            if !self.advance_to_next_chunk() {
                self.idx = cur_len.saturating_sub(1);
                return None;
            }
            i = 0;
        }
    }
}

/// The blocks of a run of a timeline in order, each with the clock it ends
/// at: the words of the chunks in order, the next one read ahead for the end
/// of the block before it.
struct Blocks<'a> {
    core: &'a ClientBlocksCore,
    chunk_idx: usize,
    iter: std::slice::Iter<'a, u128>,
    next: Option<u128>,
    end: Clock,
}

impl Blocks<'_> {
    #[inline]
    fn pull_next(&mut self) -> Option<u128> {
        if let Some(&word) = self.iter.next() {
            return Some(word);
        }
        let n = self.core.chunk_count();
        while self.chunk_idx + 1 < n {
            self.chunk_idx += 1;
            self.iter = self.core.chunk_words(self.chunk_idx).iter();
            if let Some(&word) = self.iter.next() {
                return Some(word);
            }
        }
        None
    }
}

impl Iterator for Blocks<'_> {
    type Item = (u128, Clock);

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        let word = self.next?;
        self.next = self.pull_next();
        Some((word, self.next.map_or(self.end, clock_of)))
    }
}

#[cfg(test)]
thread_local! {
    /// The most blocks a timeline holds in the tests of this thread.
    static BLOCK_LIMIT: std::cell::Cell<usize> = const { std::cell::Cell::new(MAX_BLOCKS) };
}

/// Puts the block limit of the tests of this thread back when it goes.
#[cfg(all(test, not(loom)))]
pub(crate) struct BlockLimit(usize);

#[cfg(all(test, not(loom)))]
impl Drop for BlockLimit {
    fn drop(&mut self) {
        BLOCK_LIMIT.with(|limit| limit.set(self.0));
    }
}

impl ClientBlocks {
    /// The most blocks a timeline holds: as many as the core takes.
    #[inline]
    pub fn limit() -> usize {
        #[cfg(test)]
        return BLOCK_LIMIT.with(|limit| limit.get());
        #[cfg(not(test))]
        MAX_BLOCKS
    }

    /// Makes every timeline of this thread refuse a block past `limit` until
    /// the guard is dropped, so that a test reaches a full timeline.
    #[cfg(all(test, not(loom)))]
    pub(crate) fn set_limit(limit: usize) -> BlockLimit {
        BlockLimit(BLOCK_LIMIT.with(|cell| cell.replace(limit.min(MAX_BLOCKS))))
    }

    /// Whether the timeline takes `additional` more blocks, for callers that
    /// add several and have to know before they add the first.
    #[inline]
    pub fn check_capacity(&self, additional: usize) -> JwstCodecResult {
        if self.len().checked_add(additional).is_none_or(|n| n > Self::limit()) {
            return Err(Self::full());
        }
        Ok(())
    }

    #[cold]
    fn full() -> JwstCodecError {
        JwstCodecError::IncompleteDocument(TOO_MANY_STRUCTS.into())
    }

    #[inline]
    fn sync_meta_after_append(&mut self, clock: Clock) {
        let n = self.core.chunk_count();
        if n <= 1 {
            debug_assert!(self.meta.is_none());
            return;
        }
        match &mut self.meta {
            None => self.rebuild_meta(),
            Some(meta) if meta.starts.len() == n => meta.add(n - 1, 1),
            Some(meta) => {
                debug_assert_eq!(meta.starts.len() + 1, n);
                meta.push_chunk(clock, 1);
            }
        }
    }

    #[cold]
    fn rebuild_meta(&mut self) {
        let n = self.core.chunk_count();
        if n <= 1 {
            self.meta = None;
            return;
        }
        match &mut self.meta {
            Some(meta) => meta.rebuild(&self.core),
            None => self.meta = Some(Box::new(ChunkIndex::from_core(&self.core))),
        }
    }

    #[inline]
    fn locate_index_with_base(&self, index: usize) -> Option<(usize, usize)> {
        match &self.meta {
            None => {
                let w = self.core.chunk_words(0);
                if index < w.len() { Some((0, 0)) } else { None }
            }
            Some(meta) => meta.locate_index(index),
        }
    }

    #[inline]
    fn locate_index(&self, index: usize) -> Option<(usize, usize)> {
        let (c, base) = self.locate_index_with_base(index)?;
        Some((c, index - base))
    }

    #[inline]
    fn next_chunk_end(&self, c: usize, end: Clock) -> Clock {
        match &self.meta {
            Some(meta) => meta.next_start(c, end),
            None => end,
        }
    }

    #[inline]
    fn word_at(&self, index: usize) -> Option<u128> {
        let (c, off) = self.locate_index(index)?;
        Some(self.core.chunk_words(c)[off])
    }

    #[inline]
    fn word_end_at(&self, index: usize) -> Option<(u128, Clock)> {
        let (c, off) = self.locate_index(index)?;
        let words = self.core.chunk_words(c);
        let word = words[off];
        let end = if off + 1 < words.len() {
            clock_of(words[off + 1])
        } else {
            self.next_chunk_end(c, self.core.end_clock())
        };
        Some((word, end))
    }

    #[inline]
    pub fn len(&self) -> usize {
        match &self.meta {
            None => self.core.chunk_words(0).len(),
            Some(meta) => meta.total_len as usize,
        }
    }

    #[inline]
    pub fn chunk_count(&self) -> usize {
        self.core.chunk_count()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The next clock of the client: where the last block ends.
    #[inline]
    pub fn end_clock(&self) -> Clock {
        self.core.end_clock()
    }

    /// The clock the first block starts at.
    #[inline]
    pub fn first_clock(&self) -> Option<Clock> {
        self.core.chunk_words(0).first().map(|&w| clock_of(w))
    }

    /// The clock the block at `index` starts at.
    #[inline]
    pub fn clock_at(&self, index: usize) -> Clock {
        clock_of(self.word_at(index).expect("block index"))
    }

    #[inline]
    pub fn kind_at(&self, index: usize) -> BlockKind {
        BlockKind::of_word(self.word_at(index).expect("block index"))
    }

    /// Resolves `index` using a reusable backward-scan `ChunkHint`, avoiding
    /// Fenwick lookups when consecutive accesses remain in the same or
    /// immediately preceding chunk.
    #[inline]
    fn resolve_hint(&self, index: usize, hint: &mut ChunkHint) -> (&[u128], usize) {
        if self.meta.is_none() {
            return (self.core.chunk_words(0), index);
        }
        if hint.valid {
            let words = self.core.chunk_words(hint.chunk);
            if index >= hint.base && index - hint.base < words.len() {
                return (words, index - hint.base);
            }
            if hint.chunk > 0 && index < hint.base {
                let prev_c = hint.chunk - 1;
                let prev_words = self.core.chunk_words(prev_c);
                let prev_base = hint.base - prev_words.len();
                if index >= prev_base {
                    hint.chunk = prev_c;
                    hint.base = prev_base;
                    return (prev_words, index - prev_base);
                }
            }
        }
        let (c, base) = self.locate_index_with_base(index).expect("block index");
        hint.chunk = c;
        hint.base = base;
        hint.valid = true;
        (self.core.chunk_words(c), index - base)
    }

    /// The clock the block at `index` starts at, reusing `hint`.
    #[inline]
    pub fn clock_at_hinted(&self, index: usize, hint: &mut ChunkHint) -> Clock {
        let (words, off) = self.resolve_hint(index, hint);
        clock_of(words[off])
    }

    /// Returns `(kind_at(idx - 1), kind_at(idx))` for `idx > 0` using `hint`,
    /// doing O(1) slice loads when both blocks lie in the cached chunk.
    #[inline]
    pub fn kind_pair_hinted(&self, idx: usize, hint: &mut ChunkHint) -> (BlockKind, BlockKind) {
        debug_assert!(idx > 0);
        let (words, off) = self.resolve_hint(idx, hint);
        let right = BlockKind::of_word(words[off]);
        let left = if off > 0 {
            BlockKind::of_word(words[off - 1])
        } else {
            let prev_words = self.core.chunk_words(hint.chunk - 1);
            BlockKind::of_word(*prev_words.last().expect("non-empty previous chunk"))
        };
        (left, right)
    }

    /// Creates a [`Kinds`] reader pre-seeded at `hint` when valid (or chunk 0).
    #[inline]
    pub fn kinds_from_hint(&self, hint: ChunkHint) -> Kinds<'_> {
        let meta = self.meta.as_deref();
        if meta.is_some() && hint.valid {
            Kinds {
                core: &self.core,
                meta,
                cur_base: hint.base,
                cur_slice: self.core.chunk_words(hint.chunk),
            }
        } else {
            self.kinds()
        }
    }

    /// The kind of the last block, if the timeline is non-empty.
    #[inline]
    pub fn last_kind(&self) -> Option<BlockKind> {
        self.core.last_word().map(BlockKind::of_word)
    }

    /// Extends the last block by `len` clocks without adding a new block.
    #[inline]
    pub fn extend_last(&mut self, len: u64) -> JwstCodecResult {
        self.core
            .extend_last(len)
            .map_err(|err| Self::append_error(err, self.core.end_clock(), self.core.end_clock()))
    }

    #[inline]
    pub fn node(&self, client: Client, index: usize) -> Option<Node> {
        let (word, end) = self.word_end_at(index)?;
        let start = clock_of(word);
        Some(Node {
            id: Id::new(client, start),
            len: end - start,
            kind: BlockKind::of_word(word),
        })
    }

    /// Searches a non-empty chunk slice for the block holding `clock`,
    /// checking the last and first slots before falling back to binary search.
    #[inline]
    fn search_chunk_words(words: &[u128], clock: Clock) -> Option<usize> {
        let after = if let Some(&last) = words.last()
            && clock_of(last) <= clock
        {
            words.len()
        } else if words.len() > 1 && clock < clock_of(words[1]) {
            usize::from(clock_of(words[0]) <= clock)
        } else {
            words.partition_point(|word| clock_of(*word) <= clock)
        };
        after.checked_sub(1)
    }

    /// The block that holds `clock`: its index, its word and the clock it
    /// ends at. `ClientBlocksCore::find` is the same search, proved, and the
    /// tests hold the two together.
    #[inline]
    fn locate(&self, clock: Clock) -> Option<(usize, u128, Clock)> {
        let end = self.core.end_clock();
        if clock >= end {
            return None;
        }
        let Some(meta) = self.meta.as_deref() else {
            let words = self.core.chunk_words(0);
            if words.is_empty() {
                return None;
            }
            let at = Self::search_chunk_words(words, clock)?;
            let stop = words.get(at + 1).map_or(end, |next| clock_of(*next));
            return Some((at, words[at], stop));
        };
        let c = meta.find_chunk(clock)?;
        let words = self.core.chunk_words(c);
        let at = Self::search_chunk_words(words, clock)?;
        let before = if c == 0 {
            0
        } else if c + 1 == meta.starts.len() {
            meta.total_len as usize - words.len()
        } else {
            meta.prefix_sum(c)
        };
        let stop = match words.get(at + 1) {
            Some(next) => clock_of(*next),
            None => meta.next_start(c, end),
        };
        Some((before + at, words[at], stop))
    }

    /// The kind of the block holding `clock`, avoiding a second index lookup.
    #[inline]
    pub fn find_kind(&self, clock: Clock) -> Option<BlockKind> {
        let (_, word, _) = self.locate(clock)?;
        Some(BlockKind::of_word(word))
    }

    /// The node that holds `clock`, and its index.
    #[inline]
    pub fn find_node(&self, client: Client, clock: Clock) -> Option<(Node, usize)> {
        let (index, word, end) = self.locate(clock)?;
        let start = clock_of(word);
        Some((
            Node {
                id: Id::new(client, start),
                len: end - start,
                kind: BlockKind::of_word(word),
            },
            index,
        ))
    }

    /// The block that holds `clock` starting from a monotonic `hint` index:
    /// checks `hint` and `hint + 1` in one chunk lookup before falling back to
    /// binary search, so walking sorted delete-set ranges avoids repeated full
    /// binary searches.
    #[inline]
    pub fn locate_from(&self, clock: Clock, hint: usize) -> Option<(usize, u128, Clock)> {
        if let Some((c, off)) = self.locate_index(hint) {
            let words = self.core.chunk_words(c);
            let word = words[off];
            let start = clock_of(word);
            if clock >= start {
                let final_end = self.core.end_clock();
                let next_off = off + 1;
                if next_off < words.len() {
                    let word2 = words[next_off];
                    let end = clock_of(word2);
                    if clock < end {
                        return Some((hint, word, end));
                    }
                    let end2 = if next_off + 1 < words.len() {
                        clock_of(words[next_off + 1])
                    } else {
                        self.next_chunk_end(c, final_end)
                    };
                    if clock < end2 {
                        return Some((hint + 1, word2, end2));
                    }
                } else {
                    let end = self.next_chunk_end(c, final_end);
                    if clock < end {
                        return Some((hint, word, end));
                    }
                    if let Some(meta) = self.meta.as_deref()
                        && c + 1 < meta.starts.len()
                    {
                        let next_words = self.core.chunk_words(c + 1);
                        let word2 = next_words[0];
                        let end2 = if next_words.len() > 1 {
                            clock_of(next_words[1])
                        } else {
                            meta.next_start(c + 1, final_end)
                        };
                        if clock < end2 {
                            return Some((hint + 1, word2, end2));
                        }
                    }
                }
            }
        }
        self.locate(clock)
    }

    /// The node that holds `clock` and its index, starting from a monotonic
    /// `hint` index.
    #[inline]
    pub fn find_node_from(&self, client: Client, clock: Clock, hint: usize) -> Option<(Node, usize)> {
        let (index, word, end) = self.locate_from(clock, hint)?;
        let start = clock_of(word);
        Some((
            Node {
                id: Id::new(client, start),
                len: end - start,
                kind: BlockKind::of_word(word),
            },
            index,
        ))
    }

    pub fn nodes(&self, client: Client) -> impl Iterator<Item = Node> + '_ {
        self.nodes_from(client, 0)
    }

    /// The nodes of the blocks from `start` on. Unlike `nodes(..).skip(start)`
    /// it does not visit the blocks before `start`.
    pub fn nodes_from(&self, client: Client, start: usize) -> impl Iterator<Item = Node> + '_ {
        self.blocks_from(start).map(move |(word, end)| {
            let start = clock_of(word);
            Node {
                id: Id::new(client, start),
                len: end - start,
                kind: BlockKind::of_word(word),
            }
        })
    }

    /// The blocks from `start` on, each with the clock it ends at.
    fn blocks_from(&self, start: usize) -> Blocks<'_> {
        let end = self.core.end_clock();
        match self.locate_index(start) {
            Some((c, off)) => {
                let mut iter = self.core.chunk_words(c)[off..].iter();
                let next = iter.next().copied();
                Blocks {
                    core: &self.core,
                    chunk_idx: c,
                    iter,
                    next,
                    end,
                }
            }
            None => Blocks {
                core: &self.core,
                chunk_idx: self.core.chunk_count(),
                iter: (&[] as &[u128]).iter(),
                next: None,
                end,
            },
        }
    }

    /// Renames the item slots after [ItemSpace::finish] moved the items.
    pub(in crate::doc) fn remap(&mut self, moved: &Moved) {
        self.core
            .remap_slots(moved.table())
            .expect("timeline refers to a live item");
    }

    /// Whether [ClientBlocks::append] takes a block of `len` clocks at
    /// `clock`, for callers that have to know before they change anything
    /// else.
    pub fn check_append(&self, clock: Clock, len: u64) -> JwstCodecResult {
        if len == 0 {
            return Err(Self::append_error(StoreError::ZeroLength, self.end_clock(), clock));
        }
        if !self.is_empty() && clock != self.end_clock() {
            return Err(Self::append_error(StoreError::ClockMismatch, self.end_clock(), clock));
        }
        if clock.checked_add(len).is_none() {
            return Err(Self::append_error(StoreError::ClockOverflow, self.end_clock(), clock));
        }
        if self.is_full() {
            return Err(Self::append_error(StoreError::Capacity, self.end_clock(), clock));
        }
        Ok(())
    }

    pub fn append(&mut self, block: BlockRef, len: u64) -> JwstCodecResult {
        // the core refuses a block past `MAX_BLOCKS`; a test may ask for less
        #[cfg(test)]
        self.check_append(block.clock, len)?;
        let core = BlockRefCore {
            clock: block.clock,
            kind: block.kind.core(),
        };
        self.core
            .append(core, len)
            .map_err(|err| Self::append_error(err, self.core.end_clock(), block.clock))?;
        self.sync_meta_after_append(block.clock);
        Ok(())
    }

    #[cold]
    fn append_error(err: StoreError, expect: Clock, actually: Clock) -> JwstCodecError {
        match err {
            StoreError::ZeroLength => JwstCodecError::IncompleteDocument("zero-length struct".into()),
            StoreError::ClockMismatch => JwstCodecError::StructClockInvalid { expect, actually },
            StoreError::ClockOverflow => JwstCodecError::IncompleteDocument("struct clock overflow".into()),
            StoreError::MissingStruct => JwstCodecError::IncompleteDocument("missing struct".into()),
            _ => Self::full(),
        }
    }

    /// No block can be added: the timeline holds as many as a slot index can
    /// name.
    #[inline]
    pub fn is_full(&self) -> bool {
        self.len() >= Self::limit()
    }

    #[cfg(test)]
    pub fn range(&self, index: usize) -> Option<Range<Clock>> {
        self.word_end_at(index).map(|(word, end)| clock_of(word)..end)
    }

    #[inline]
    pub fn find(&self, clock: Clock) -> Option<usize> {
        self.locate(clock).map(|(index, ..)| index)
    }

    /// `find` for a clock that is most likely in the last block, as what a
    /// transaction just wrote is: checks the last chunk and its last block
    /// before anything else.
    #[inline]
    pub fn find_recent(&self, clock: Clock) -> Option<usize> {
        self.find(clock)
    }

    /// The kinds of the blocks for a run of reads, pre-seeded with chunk 0 so
    /// head-of-timeline scans hit immediately.
    #[inline]
    pub fn kinds(&self) -> Kinds<'_> {
        Kinds {
            core: &self.core,
            meta: self.meta.as_deref(),
            cur_base: 0,
            cur_slice: self.core.chunk_words(0),
        }
    }

    /// Moves the boundary between `index` and `index + 1` to `clock`, strictly
    /// inside their combined clock span, preserving block count and chunk
    /// layout (zero shifts or Fenwick updates). Checks `is_full()` first so
    /// capacity-limit parity with `split` + `merge_range` is preserved.
    #[inline]
    pub fn shift_boundary(&mut self, index: usize, clock: Clock) -> Result<(), StoreError> {
        if self.is_full() {
            return Err(StoreError::Capacity);
        }
        let (c1, o1) = self.locate_index(index).ok_or(StoreError::MissingStruct)?;
        let (c2, o2) = if o1 + 1 < self.core.chunk_words(c1).len() {
            (c1, o1 + 1)
        } else {
            self.locate_index(index + 1).ok_or(StoreError::MissingStruct)?
        };
        self.core.shift_boundary_at(c1, o1, c2, o2, clock)?;
        if c2 != c1
            && let Some(meta) = &mut self.meta
        {
            meta.starts[c2] = clock;
        }
        Ok(())
    }

    /// Splits the block at `index` at `clock`, strictly inside it; the right
    /// half is of kind `kind`.
    #[inline]
    pub fn split(&mut self, index: usize, clock: Clock, kind: BlockKind) -> Result<(), StoreError> {
        #[cfg(test)]
        if self.is_full()
            && self
                .range(index)
                .is_some_and(|range| range.start < clock && clock < range.end)
        {
            return Err(StoreError::Capacity);
        }
        let (c, off) = self.locate_index(index).ok_or(StoreError::MissingStruct)?;
        let before_chunks = self.core.chunk_count();
        self.core.split_boundary_at(c, off, clock, kind.core())?;
        if self.core.chunk_count() == before_chunks {
            if let Some(meta) = &mut self.meta {
                meta.add(c, 1);
            }
        } else {
            self.rebuild_meta();
        }
        Ok(())
    }

    /// Marks the item block at `index` deleted.
    #[inline]
    pub fn mark_deleted(&mut self, index: usize) -> Result<(), StoreError> {
        let (c, off) = self.locate_index(index).ok_or(StoreError::MissingStruct)?;
        self.core.mark_deleted_at(c, off)
    }

    /// Replaces the item block at `index` by a collected range.
    #[inline]
    pub fn collect(&mut self, index: usize) -> Result<(), StoreError> {
        let (c, off) = self.locate_index(index).ok_or(StoreError::MissingStruct)?;
        // the core collects deleted items only; the block of an item that is
        // collected is marked deleted already, and this keeps it so
        self.core.mark_deleted_at(c, off)?;
        self.core.mark_gc_at(c, off).map(|_| ())
    }

    /// Makes the blocks `first..=last`, neighbours of the same kind, one
    /// block.
    #[inline]
    pub fn merge_range(&mut self, first: usize, last: usize) -> Result<(), StoreError> {
        if first > last {
            return Err(StoreError::MissingStruct);
        }
        let (c1, o1) = self.locate_index(first).ok_or(StoreError::MissingStruct)?;
        let (c2, o2) = self.locate_index(last).ok_or(StoreError::MissingStruct)?;
        let before_chunks = self.core.chunk_count();
        self.core.merge_range_at(c1, o1, c2, o2)?;
        let gap = (last - first) as u32;
        if gap > 0 {
            if self.core.chunk_count() == before_chunks && c1 == c2 {
                if let Some(meta) = &mut self.meta {
                    meta.sub(c1, gap);
                }
            } else {
                self.rebuild_meta();
            }
        }
        Ok(())
    }

    /// Hands `f` the clocks of every block that is not a live item, in
    /// order: a scan of the chunks that reads a word and its tag for a live
    /// block and nothing else.
    pub fn each_deleted(&self, mut f: impl FnMut(Range<Clock>)) {
        fn scan(words: &[u128], end: Clock, f: &mut impl FnMut(Range<Clock>)) {
            let mut rest = words.iter();
            let Some(mut word) = rest.next() else { return };
            for next in rest {
                if deleted_word(*word) && clock_of(*word) < clock_of(*next) {
                    f(clock_of(*word)..clock_of(*next));
                }
                word = next;
            }
            if deleted_word(*word) && clock_of(*word) < end {
                f(clock_of(*word)..end);
            }
        }
        let end = self.core.end_clock();
        let n = self.core.chunk_count();
        for c in 0..n {
            let words = self.core.chunk_words(c);
            if !words.is_empty() {
                let chunk_end = self.next_chunk_end(c, end);
                scan(words, chunk_end, &mut f);
            }
        }
    }

    /// Appends coalesced deleted clock runs to `out`, keeping the active run in
    /// registers and pushing only on non-adjacent gaps.
    pub fn collect_deleted_runs(&self, out: &mut Vec<Range<Clock>>) {
        #[inline]
        fn scan_slice(
            words: &[u128],
            end: Clock,
            mut cur_run: Option<(Clock, Clock)>,
            out: &mut Vec<Range<Clock>>,
        ) -> Option<(Clock, Clock)> {
            let mut rest = words.iter();
            let Some(mut word) = rest.next() else {
                return cur_run;
            };
            for next in rest {
                if deleted_word(*word) {
                    let start = clock_of(*word);
                    let stop = clock_of(*next);
                    if start < stop {
                        match cur_run {
                            Some((rs, re)) if start <= re => cur_run = Some((rs, re.max(stop))),
                            Some((rs, re)) => {
                                out.push(rs..re);
                                cur_run = Some((start, stop));
                            }
                            None => cur_run = Some((start, stop)),
                        }
                    }
                }
                word = next;
            }
            if deleted_word(*word) {
                let start = clock_of(*word);
                if start < end {
                    match cur_run {
                        Some((rs, re)) if start <= re => cur_run = Some((rs, re.max(end))),
                        Some((rs, re)) => {
                            out.push(rs..re);
                            cur_run = Some((start, end));
                        }
                        None => cur_run = Some((start, end)),
                    }
                }
            }
            cur_run
        }
        let end = self.core.end_clock();
        let n = self.core.chunk_count();
        let mut cur_run = None;
        for c in 0..n {
            let words = self.core.chunk_words(c);
            if !words.is_empty() {
                let chunk_end = self.next_chunk_end(c, end);
                cur_run = scan_slice(words, chunk_end, cur_run, out);
            }
        }
        if let Some((start, stop)) = cur_run {
            out.push(start..stop);
        }
    }

    #[cfg(test)]
    pub fn deleted_ranges(&self) -> impl Iterator<Item = Range<Clock>> + '_ {
        self.blocks_from(0).filter_map(|(word, end)| {
            deleted_word(word)
                .then(|| clock_of(word)..end)
                .filter(|r| !r.is_empty())
        })
    }

    #[cfg(test)]
    fn assert_ends_consistent(&self) {
        let n = self.core.chunk_count();
        if n <= 1 {
            assert!(self.meta.is_none(), "single-chunk timeline should have no ChunkIndex");
        } else {
            let meta = self.meta.as_deref().expect("multi-chunk timeline must have ChunkIndex");
            assert_eq!(meta.starts.len(), n);
            assert_eq!(meta.bit.len(), n + 1);
            assert!(meta.max_bit.is_power_of_two() && meta.max_bit <= n && meta.max_bit * 2 > n);
            let mut acc = 0usize;
            for c in 0..n {
                let words = self.core.chunk_words(c);
                assert!(!words.is_empty(), "chunk {c} must be non-empty");
                assert_eq!(meta.starts[c], clock_of(words[0]));
                assert_eq!(meta.prefix_sum(c), acc);
                assert_eq!(meta.locate_index(acc), Some((c, acc)));
                assert_eq!(meta.locate_index(acc + words.len() - 1), Some((c, acc)));
                acc += words.len();
            }
            assert_eq!(meta.total_len as usize, acc);
            assert_eq!(meta.locate_index(acc), None);
            assert_eq!(acc, self.len());
        }
        assert_eq!(self.len(), self.core.len());
        assert_eq!(self.is_empty(), self.core.is_empty());
    }
}

#[cfg(test)]
mod tests {
    use y_octo_core::client_blocks::unpack;

    use super::*;

    #[test]
    fn the_search_agrees_with_the_core_on_every_clock() {
        // Both single-chunk timelines and multi-chunk timelines split across
        // several chunks.
        let cases: &[(u64, usize)] = if cfg!(miri) {
            &[(40, 0), (40, 8), (260, 4)]
        } else {
            &[(200, 0), (200, 20), (260, 0), (520, 10), (1100, 40)]
        };
        for &(blocks, front) in cases {
            let mut timeline = ClientBlocks::default();
            let mut clock = 5;
            for i in 0..blocks {
                let len = 2 + i % 4;
                let kind = if i % 3 == 0 { BlockKind::Gc } else { BlockKind::Skip };
                timeline.append(BlockRef { clock, kind }, len).unwrap();
                clock += len;
            }
            for split in 0..front {
                let index = 2 * split;
                let start = timeline.clock_at(index);
                timeline.split(index, start + 1, BlockKind::Skip).unwrap();
            }
            let total_chunk_words: usize = (0..timeline.core.chunk_count())
                .map(|c| timeline.core.chunk_words(c).len())
                .sum();
            assert_eq!(total_chunk_words, timeline.len());
            assert_eq!(timeline.core.chunk_count() > 1, blocks + front as u64 > 256);
            timeline.assert_ends_consistent();

            let mut kinds = timeline.kinds();
            for index in 0..timeline.len() {
                assert_eq!(kinds.at(index), timeline.kind_at(index));
                let block = timeline.core.get(index).unwrap();
                assert_eq!(timeline.clock_at(index), block.clock);
                assert_eq!(timeline.kind_at(index), BlockKind::of_core(block.kind));
                let (start, end) = timeline.core.range(index).unwrap();
                assert_eq!(timeline.range(index), Some(start..end));
            }
            assert_eq!(timeline.last_kind(), Some(timeline.kind_at(timeline.len() - 1)));
            assert_eq!(timeline.nodes(9).count(), timeline.len());
            for (index, node) in timeline.nodes(9).enumerate() {
                assert_eq!(Some(node), timeline.node(9, index));
            }

            let step = if cfg!(miri) && blocks > 100 { 7 } else { 1 };
            let mut probe = 0u64;
            while probe < timeline.end_clock() + 3 {
                let found = timeline.core.find(probe);
                assert_eq!(timeline.find(probe), found, "clock {probe}, ({blocks}, {front})");
                assert_eq!(timeline.find_recent(probe), found);
                let node = timeline.find_node(9, probe);
                assert_eq!(node.map(|(_, index)| index), found);
                assert_eq!(
                    node.map(|(node, _)| node),
                    found.and_then(|index| timeline.node(9, index))
                );
                probe += step;
            }
        }
    }

    #[test]
    fn a_word_reads_as_the_kind_the_core_unpacks() {
        let mut timeline = ClientBlocks::default();
        let idx = |slot: usize| ItemIdx::of_core_slot(slot as u32);
        let kinds = [
            BlockKind::Item(idx(0)),
            BlockKind::DeletedItem(idx(0)),
            BlockKind::Gc,
            BlockKind::Skip,
            BlockKind::Item(idx(7)),
            BlockKind::DeletedItem(idx(u32::MAX as usize - 1)),
            BlockKind::Item(idx(u32::MAX as usize - 1)),
        ];
        for (clock, kind) in kinds.into_iter().enumerate() {
            let clock = clock as u64;
            timeline.append(BlockRef { clock, kind }, 1).unwrap();
        }
        for (index, kind) in kinds.into_iter().enumerate() {
            let word = timeline.core.word_at(index).unwrap();
            assert_eq!(BlockKind::of_word(word), kind);
            assert_eq!(BlockKind::of_word(word), BlockKind::of_core(unpack(word).kind));
            assert_eq!(timeline.kind_at(index), kind);
        }
        // a tag no block has reads as a gap, as the core reads it
        for tag in [3u128, 4, 0xffff_ffff] {
            let word = (((9u128 << 32) | tag) << 64) | 5;
            assert_eq!(BlockKind::of_word(word), BlockKind::of_core(unpack(word).kind));
            assert_eq!(BlockKind::of_word(word), BlockKind::Skip);
        }
    }

    #[test]
    fn full_width_ranges_and_refused_blocks() {
        let mut timeline = ClientBlocks::default();
        let long = u64::from(u32::MAX) + 11;
        let block = |clock, kind| BlockRef { clock, kind };
        assert_eq!(timeline.first_clock(), None);
        assert_eq!(timeline.last_kind(), None);
        assert!(timeline.extend_last(1).is_err());
        timeline.append(block(0, BlockKind::Gc), long - 5).unwrap();
        assert_eq!(timeline.last_kind(), Some(BlockKind::Gc));
        timeline.extend_last(5).unwrap();
        assert_eq!(timeline.end_clock(), long);
        // the core holds no empty block
        assert!(timeline.extend_last(0).is_err());
        assert!(timeline.check_append(long, 0).is_err());
        assert!(matches!(
            timeline.append(block(long, BlockKind::Skip), 0),
            Err(JwstCodecError::IncompleteDocument(_))
        ));
        assert!(timeline.check_append(long + 1, 1).is_err());
        assert!(matches!(
            timeline.append(block(long + 1, BlockKind::Skip), 1),
            Err(JwstCodecError::StructClockInvalid { expect, actually }) if expect == long && actually == long + 1
        ));
        assert!(timeline.check_append(long, u64::MAX - long).is_ok());
        timeline.append(block(long, BlockKind::Skip), u64::MAX - long).unwrap();
        assert_eq!(timeline.last_kind(), Some(BlockKind::Skip));
        assert!(timeline.extend_last(1).is_err());
        assert_eq!(timeline.first_clock(), Some(0));
        assert_eq!(timeline.clock_at(1), long);
        assert_eq!(timeline.kind_at(1), BlockKind::Skip);
        assert_eq!(timeline.range(0), Some(0..long));
        assert_eq!(timeline.range(1), Some(long..u64::MAX));
        assert_eq!(timeline.range(2), None);
        assert_eq!(timeline.find(long - 1), Some(0));
        assert_eq!(timeline.find(long), Some(1));
        assert_eq!(timeline.find(u64::MAX - 1), Some(1));
        assert_eq!(timeline.find(u64::MAX), None);
        assert!(timeline.check_append(u64::MAX, 1).is_err());
        assert!(timeline.append(block(u64::MAX, BlockKind::Gc), 1).is_err());
        assert_eq!(timeline.len(), 2);
        assert_eq!(timeline.end_clock(), u64::MAX);
        assert_eq!(timeline.deleted_ranges().collect::<Vec<_>>(), [0..long, long..u64::MAX]);
    }

    #[test]
    fn item_blocks_keep_their_item_through_the_core() {
        let mut types = TypeArena::default();
        let mut idx = |clock| {
            types
                .items
                .alloc(Item {
                    id: Id::new(1, clock),
                    len: 2,
                    ..Item::default()
                })
                .unwrap()
        };
        let (a, b, c) = (idx(0), idx(2), idx(4));
        let mut timeline = ClientBlocks::default();
        let block = |clock, kind| BlockRef { clock, kind };
        timeline.append(block(0, BlockKind::Item(a)), 2).unwrap();
        timeline.append(block(2, BlockKind::DeletedItem(b)), 4).unwrap();
        assert_eq!(timeline.kind_at(0), BlockKind::Item(a));
        assert_eq!(timeline.kind_at(1), BlockKind::DeletedItem(b));
        assert_eq!(
            timeline.node(1, 1),
            Some(Node {
                id: Id::new(1, 2),
                len: 4,
                kind: BlockKind::DeletedItem(b),
            })
        );
        assert_eq!(timeline.node(1, 2), None);

        // a split strictly inside a block only
        assert_eq!(
            timeline.split(1, 2, BlockKind::DeletedItem(c)),
            Err(StoreError::InvalidSplit)
        );
        assert_eq!(
            timeline.split(1, 6, BlockKind::DeletedItem(c)),
            Err(StoreError::InvalidSplit)
        );
        assert_eq!(timeline.split(1, 4, BlockKind::DeletedItem(c)), Ok(()));
        assert_eq!(
            timeline.nodes(1).map(|n| (n.clock(), n.len())).collect::<Vec<_>>(),
            [(0, 2), (2, 2), (4, 2)]
        );
        assert_eq!(timeline.kind_at(2), BlockKind::DeletedItem(c));
        assert_eq!(timeline.nodes_from(1, 1).map(|n| n.clock()).collect::<Vec<_>>(), [2, 4]);
        assert_eq!(timeline.nodes_from(1, 3).count(), 0);
        assert_eq!(timeline.nodes_from(1, 9).count(), 0);

        assert_eq!(timeline.mark_deleted(0), Ok(()));
        assert_eq!(timeline.kind_at(0), BlockKind::DeletedItem(a));
        assert_eq!(timeline.merge_range(0, 2), Ok(()));
        assert_eq!(timeline.len(), 1);
        assert_eq!(timeline.range(0), Some(0..6));
        assert_eq!(timeline.kind_at(0), BlockKind::DeletedItem(a));
        assert_eq!(timeline.collect(0), Ok(()));
        assert_eq!(timeline.kind_at(0), BlockKind::Gc);
        assert_eq!(timeline.collect(0), Err(StoreError::NotAnItem));
        assert_eq!(timeline.merge_range(0, 1), Err(StoreError::MissingStruct));
    }

    #[test]
    fn blocks_cursor_and_collect_deleted_runs_across_chunks() {
        let idx = |slot: usize| ItemIdx::of_core_slot(slot as u32);

        // Reference coalescing over `each_deleted`.
        let reference_deleted_runs = |cb: &ClientBlocks| -> Vec<Range<Clock>> {
            let mut runs: Vec<Range<Clock>> = Vec::new();
            cb.each_deleted(|r| match runs.last_mut() {
                Some(last) if r.start <= last.end => last.end = last.end.max(r.end),
                _ => runs.push(r),
            });
            runs
        };

        // 1. Empty, all-live, and all-deleted (multi-chunk) edge cases.
        let empty = ClientBlocks::default();
        let mut out = Vec::new();
        empty.collect_deleted_runs(&mut out);
        assert!(out.is_empty());
        assert!(BlocksCursor::from_pos(&empty, 0).find_first_live(1, &(0..10)).is_none());

        let mut all_live = ClientBlocks::default();
        for i in 0..8usize {
            all_live
                .append(
                    BlockRef {
                        clock: (i as u64) * 3,
                        kind: BlockKind::Item(idx(i)),
                    },
                    3,
                )
                .unwrap();
        }
        all_live.collect_deleted_runs(&mut out);
        assert!(out.is_empty());

        let mut all_deleted = ClientBlocks::default();
        for i in 0..530u64 {
            all_deleted
                .append(
                    BlockRef {
                        clock: i * 4,
                        kind: BlockKind::Gc,
                    },
                    4,
                )
                .unwrap();
        }
        for s in 0..8usize {
            let start = all_deleted.clock_at(2 * s);
            all_deleted.split(2 * s, start + 2, BlockKind::Skip).unwrap();
        }
        assert!(all_deleted.core.chunk_count() >= 2);
        all_deleted.collect_deleted_runs(&mut out);
        assert_eq!(out.len(), 1);
        assert_eq!(out[0], 0..(530 * 4));
        assert_eq!(out, reference_deleted_runs(&all_deleted));

        // 2. Multi-chunk timeline (>= 3 chunks) with alternating live/deleted
        // blocks, >=10-block gaps, and adjacent deleted blocks straddling the
        // chunk 0 -> chunk 1 boundary.
        let mut timeline = ClientBlocks::default();
        let mut clock = 10u64;
        for i in 0..1060usize {
            timeline
                .append(
                    BlockRef {
                        clock,
                        kind: BlockKind::Item(idx(i)),
                    },
                    4,
                )
                .unwrap();
            clock += 4;
        }
        // Splits in chunk 0 trigger a chunk split, creating >= 3 chunks.
        for s in 0..20usize {
            let start = timeline.clock_at(2 * s);
            timeline.split(2 * s, start + 2, BlockKind::Gc).unwrap();
        }
        assert!(timeline.core.chunk_count() >= 3);
        let boundary = timeline.core.chunk_words(0).len();
        assert!(boundary >= 15);
        assert!(timeline.core.chunk_words(1).len() >= 30);

        // Find the first live `Item` at or after `boundary + 2`, then mark
        // `boundary - 2..live_after_chunk` deleted so adjacent deleted blocks
        // straddle `chunk 0 -> chunk 1` and immediately precede
        // `live_after_chunk`.
        let live_after_chunk = (boundary + 2..timeline.len())
            .find(|&pos| matches!(timeline.kind_at(pos), BlockKind::Item(_)))
            .expect("live item after chunk boundary");
        {
            let mut mark_del = |pos: usize, gc: bool| {
                if matches!(timeline.kind_at(pos), BlockKind::Item(_)) {
                    timeline.mark_deleted(pos).unwrap();
                }
                if gc && matches!(timeline.kind_at(pos), BlockKind::DeletedItem(_)) {
                    timeline.collect(pos).unwrap();
                }
            };
            for pos in (boundary - 2)..live_after_chunk {
                mark_del(pos, (pos & 1) == 1);
            }
            for pos in (live_after_chunk + 3)..(live_after_chunk + 16) {
                mark_del(pos, (pos & 1) == 0);
            }
            mark_del(live_after_chunk + 23, false);
        }

        // Chunk boundary must remain intact after in-place kind mutations.
        assert_eq!(timeline.core.chunk_words(0).len(), boundary);
        assert!(timeline.core.chunk_count() >= 3);
        assert!(matches!(timeline.kind_at(live_after_chunk), BlockKind::Item(_)));

        // `collect_deleted_runs` must match `each_deleted` coalesced
        // run-by-run, including the merged run crossing the chunk boundary.
        out.clear();
        timeline.collect_deleted_runs(&mut out);
        let expected_runs = reference_deleted_runs(&timeline);
        assert_eq!(out, expected_runs);
        let boundary_run_start = timeline.clock_at(boundary - 2);
        let boundary_run_end = timeline.clock_at(live_after_chunk);
        assert!(
            out.iter()
                .any(|r| r.start <= boundary_run_start && r.end >= boundary_run_end),
            "deleted runs must coalesce across the chunk boundary"
        );

        // Reference linear `find_first_live`.
        let client = 7u64;
        let ref_first_live = |range: &Range<Clock>| -> Option<(Node, usize)> {
            if range.is_empty() {
                return None;
            }
            for (pos, node) in timeline.nodes(client).enumerate() {
                let end = node.clock() + node.len();
                if end <= range.start {
                    continue;
                }
                if node.clock() >= range.end {
                    break;
                }
                if !node.deleted() {
                    return Some((node, pos));
                }
            }
            None
        };

        let chunk2_start = boundary + timeline.core.chunk_words(1).len();
        let mut cursor = BlocksCursor::from_pos(&timeline, 0);
        assert_eq!(cursor.pos(), 0);
        assert_eq!(cursor.find_first_live(client, &(10..10)), None);
        assert_eq!(cursor.find_first_live(client, &(0..10)), None);

        let probes = [
            timeline.clock_at(0)..timeline.clock_at(2),
            timeline.clock_at(2)..timeline.clock_at(4),
            // Jump >=10 blocks forward inside chunk 0 (`partition_point`).
            timeline.clock_at(14)..timeline.clock_at(16),
            // Deleted-only range crossing chunk 0 -> chunk 1.
            timeline.clock_at(boundary - 2)..timeline.clock_at(live_after_chunk),
            // Starts in deleted tail of chunk 0, crosses into chunk 1 mid-scan.
            timeline.clock_at(boundary - 2)..timeline.clock_at(live_after_chunk + 1),
            // Jump >=15 blocks forward inside chunk 1 across deleted run.
            timeline.clock_at(live_after_chunk + 3)..timeline.clock_at(live_after_chunk + 20),
            timeline.clock_at(live_after_chunk + 33)..timeline.clock_at(live_after_chunk + 38),
            // Jump into chunk 2 (across chunk boundary).
            timeline.clock_at(chunk2_start + 5)..timeline.clock_at(chunk2_start + 8),
            // Non-monotonic backwards query crossing chunks back to chunk 1.
            timeline.clock_at(live_after_chunk)..timeline.clock_at(live_after_chunk + 1),
            // Non-monotonic backwards query crossing chunks back to chunk 0.
            timeline.clock_at(2)..timeline.clock_at(4),
            // Past end_clock.
            timeline.end_clock()..(timeline.end_clock() + 5),
        ];
        for r in &probes {
            assert_eq!(
                cursor.find_first_live(client, r),
                ref_first_live(r),
                "BlocksCursor mismatch for range {r:?}"
            );
        }

        // Direct multi-chunk jump from chunk 0 into chunk 2.
        let mut jump_cursor = BlocksCursor::from_pos(&timeline, 0);
        let jump_range = timeline.clock_at(chunk2_start + 10)..timeline.clock_at(chunk2_start + 15);
        let got = jump_cursor.find_first_live(client, &jump_range);
        assert_eq!(got, ref_first_live(&jump_range));
        assert!(jump_cursor.pos() >= chunk2_start);

        // `from_pos` starting directly inside chunk 1.
        let mut sec_cursor = BlocksCursor::from_pos(&timeline, live_after_chunk + 1);
        assert_eq!(sec_cursor.pos(), live_after_chunk + 1);
        let sec_range = timeline.clock_at(live_after_chunk + 16)..timeline.clock_at(live_after_chunk + 18);
        assert_eq!(
            sec_cursor.find_first_live(client, &sec_range),
            ref_first_live(&sec_range)
        );

        // Exhaustive monotonic scan across chunk boundaries (step by 1 near
        // boundaries and step by 5 elsewhere to keep Miri fast).
        let mut mono = BlocksCursor::from_pos(&timeline, 0);
        for pos in 0..timeline.len() {
            let near_boundary = pos < 16
                || pos.abs_diff(boundary) < 16
                || pos.abs_diff(chunk2_start) < 16
                || pos + 16 >= timeline.len();
            if cfg!(miri) && !near_boundary && pos % 11 != 0 {
                continue;
            }
            let start = timeline.clock_at(pos);
            let end = (start + 3).min(timeline.end_clock());
            let r = start..end;
            assert_eq!(mono.find_first_live(client, &r), ref_first_live(&r));
        }

        // `locate_from` and `find_node_from`: hit at hint, hint + 1, and
        // fallback.
        for pos in (0..timeline.len()).step_by(if cfg!(miri) { 7 } else { 1 }) {
            let c = timeline.clock_at(pos);
            let expected = timeline.find_node(client, c);
            assert_eq!(timeline.find_node_from(client, c, pos), expected);
            assert_eq!(timeline.find_node_from(client, c, pos.saturating_sub(1)), expected);
            assert_eq!(timeline.find_node_from(client, c, 0), expected);
            assert_eq!(timeline.find_node_from(client, c, timeline.len()), expected);
        }
        timeline.assert_ends_consistent();
    }

    #[test]
    fn ends_index_stays_consistent_across_chunk_transitions() {
        #[cfg(target_pointer_width = "64")]
        assert_eq!(size_of::<ClientBlocks>(), 40);

        let mut timeline = ClientBlocks::default();
        timeline.assert_ends_consistent();
        assert!(timeline.is_empty());
        assert_eq!(timeline.merge_range(1, 0), Err(StoreError::MissingStruct));
        assert_eq!(timeline.merge_range(0, 0), Err(StoreError::MissingStruct));
        assert_eq!(timeline.mark_deleted(0), Err(StoreError::MissingStruct));
        assert_eq!(timeline.collect(0), Err(StoreError::MissingStruct));

        // Fill chunk 0 to 256: ends stays empty (zero extra allocation).
        for i in 0..256u64 {
            timeline
                .append(
                    BlockRef {
                        clock: i * 4,
                        kind: BlockKind::Gc,
                    },
                    4,
                )
                .unwrap();
        }
        assert_eq!(timeline.core.chunk_count(), 1);
        timeline.assert_ends_consistent();

        // Block 257 transitions 1 -> 2 chunks; continue to 3 chunks (518
        // blocks).
        for i in 256..518u64 {
            timeline
                .append(
                    BlockRef {
                        clock: i * 4,
                        kind: BlockKind::Gc,
                    },
                    4,
                )
                .unwrap();
            if i == 256 || i == 511 || i == 512 || i == 517 {
                timeline.assert_ends_consistent();
            }
        }
        assert_eq!(timeline.core.chunk_count(), 3);
        timeline.assert_ends_consistent();

        // `shift_boundary` same-chunk and cross-chunk keeps `ends` unchanged.
        let c10 = timeline.clock_at(10);
        timeline.shift_boundary(10, c10 + 2).unwrap();
        assert_eq!(timeline.clock_at(11), c10 + 2);
        let c255 = timeline.clock_at(255);
        timeline.shift_boundary(255, c255 + 2).unwrap();
        assert_eq!(timeline.clock_at(256), c255 + 2);
        assert_eq!(timeline.find(c255 + 1), Some(255));
        assert_eq!(timeline.find(c255 + 2), Some(256));
        assert_eq!(timeline.find_kind(c255 + 2), Some(timeline.kind_at(256)));
        assert_eq!(timeline.core.chunk_count(), 3);
        timeline.assert_ends_consistent();

        // Split inside chunk 0 (full -> triggers chunk split to 4 chunks) and
        // inside chunk 3 (non-full -> incremental Fenwick bump).
        let c0 = timeline.clock_at(10);
        timeline.split(10, c0 + 1, BlockKind::Gc).unwrap();
        assert_eq!(timeline.core.chunk_count(), 4);
        timeline.assert_ends_consistent();

        // Monotonic backward scan via `ChunkHint` across all 4 chunks.
        let mut hint = ChunkHint::default();
        for idx in (1..timeline.len()).rev() {
            assert_eq!(timeline.clock_at_hinted(idx, &mut hint), timeline.clock_at(idx));
            assert_eq!(
                timeline.kind_pair_hinted(idx, &mut hint),
                (timeline.kind_at(idx - 1), timeline.kind_at(idx))
            );
        }

        let last_idx = timeline.len() - 1;
        let cl = timeline.clock_at(last_idx);
        timeline.split(last_idx, cl + 2, BlockKind::Gc).unwrap();
        assert_eq!(timeline.core.chunk_count(), 4);
        timeline.assert_ends_consistent();

        // Reversed range and trivial range.
        assert_eq!(timeline.merge_range(10, 5), Err(StoreError::MissingStruct));
        assert_eq!(timeline.merge_range(10, 10), Ok(()));
        timeline.assert_ends_consistent();

        // Intra-chunk merge in chunk 0 and in the last chunk.
        timeline.merge_range(10, 12).unwrap();
        timeline.assert_ends_consistent();
        let last_idx = timeline.len() - 1;
        timeline.merge_range(last_idx - 2, last_idx).unwrap();
        timeline.assert_ends_consistent();

        // Cross-chunk merge that reduces chunk count without reaching 1.
        let b0 = timeline.core.chunk_words(0).len();
        timeline.merge_range(b0 - 5, b0 + 5).unwrap();
        timeline.assert_ends_consistent();

        // Cross-chunk merge collapsing all remaining chunks back to 1 chunk
        // clears `ends`.
        let total = timeline.len();
        timeline.merge_range(0, total - 1).unwrap();
        assert_eq!(timeline.len(), 1);
        assert_eq!(timeline.core.chunk_count(), 1);
        timeline.assert_ends_consistent();
        assert_eq!(timeline.range(0), Some(0..(518 * 4)));
    }
}

#[cfg(all(test, not(loom)))]
mod regressions;
