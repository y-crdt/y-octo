//! The block timeline of one client: the index half of `ClientBlocks` in
//! `y-octo/src/doc/store/client_blocks.rs`.
//!
//! A block ends where its successor starts and the last one ends at
//! `end_clock`, so a block holds no length of its own. The core refuses a
//! zero-length block, as the store of `y-octo` refuses a zero-length struct:
//! clocks are strictly increasing.
//!
//! `y-octo` keeps the timeline of every client in a `ClientBlocksCore` and
//! edits it through the methods below only; the fields cannot be read or
//! written from outside this module.
//!
//! The blocks are kept in a two-level chunked vector: each chunk holds up to
//! `CHUNK_CAP` block words, and the timeline is the concatenation of all
//! chunks in order (capped at `MAX_BLOCKS`). An interior `split_boundary` or
//! `merge_range` shifts at most `CHUNK_CAP` words in one chunk (splitting a
//! full chunk in half on overflow), keeping every edit local to L1 cache.
//!
//! Every function reads any values of the fields as a timeline
//! (`(chunks.flatMap (c => c.take CHUNK_CAP)).take MAX_BLOCKS`), even if
//! arbitrary empty or oversized chunks are present, so none of them has a
//! precondition on the representation.

use alloc::vec::Vec;

/// A timeline never holds more blocks than a `u32` slot index can name.
pub const MAX_BLOCKS: usize = 4_294_967_295;

/// Maximum blocks per chunk before `append` opens a new chunk or
/// `split_boundary` splits the chunk in half.
const CHUNK_CAP: usize = 256;

/// Maximum number of chunks for which the total logical block count is
/// guaranteed to stay strictly below `MAX_BLOCKS` without summing:
/// `MAX_FAST_CHUNKS * CHUNK_CAP = 4_294_966_784 < 4_294_967_295 = MAX_BLOCKS`.
const MAX_FAST_CHUNKS: usize = 16_777_214;

/// One more than the largest clock: a word is the clock of a block plus this
/// many times its kind.
const CLOCKS: u128 = 18_446_744_073_709_551_616;

/// One more than the largest slot: the kind of an item block is its tag plus
/// this many times the slot of its item.
const SLOTS: u64 = 4_294_967_296;

#[derive(Clone, Copy)]
#[cfg_attr(not(aeneas_extract), derive(Debug, PartialEq, Eq))]
pub enum StoreError {
    ZeroLength,
    ClockMismatch,
    ClockOverflow,
    MissingStruct,
    NotAnItem,
    InvalidSplit,
    InvalidOrigin,
    NotMergeable,
    Capacity,
}

/// What a block of the timeline is: an item of the arena (live or deleted),
/// a collected range, or a gap of an update.
#[derive(Clone, Copy)]
#[cfg_attr(not(aeneas_extract), derive(Debug, PartialEq, Eq))]
pub enum BlockKindCore {
    Item(u32),
    DeletedItem(u32),
    Gc,
    Skip,
}

impl BlockKindCore {
    /// Everything but a live item counts as deleted.
    #[inline]
    pub fn deleted(self) -> bool {
        match self {
            BlockKindCore::Item(_) => false,
            BlockKindCore::DeletedItem(_) => true,
            BlockKindCore::Gc => true,
            BlockKindCore::Skip => true,
        }
    }

    /// The arena slot of an item block.
    #[inline]
    pub fn item(self) -> Option<u32> {
        match self {
            BlockKindCore::Item(idx) => Some(idx),
            BlockKindCore::DeletedItem(idx) => Some(idx),
            BlockKindCore::Gc => None,
            BlockKindCore::Skip => None,
        }
    }

    /// Whether two neighbours of a timeline are of the same kind
    /// (`merge_with_lefts` of `y-octo`): only those can become one block.
    #[inline]
    pub fn same_kind(self, other: BlockKindCore) -> bool {
        match self {
            BlockKindCore::Item(_) => match other {
                BlockKindCore::Item(_) => true,
                BlockKindCore::DeletedItem(_) => false,
                BlockKindCore::Gc => false,
                BlockKindCore::Skip => false,
            },
            BlockKindCore::DeletedItem(_) => match other {
                BlockKindCore::Item(_) => false,
                BlockKindCore::DeletedItem(_) => true,
                BlockKindCore::Gc => false,
                BlockKindCore::Skip => false,
            },
            BlockKindCore::Gc => match other {
                BlockKindCore::Item(_) => false,
                BlockKindCore::DeletedItem(_) => false,
                BlockKindCore::Gc => true,
                BlockKindCore::Skip => false,
            },
            BlockKindCore::Skip => match other {
                BlockKindCore::Item(_) => false,
                BlockKindCore::DeletedItem(_) => false,
                BlockKindCore::Gc => false,
                BlockKindCore::Skip => true,
            },
        }
    }
}

#[derive(Clone, Copy)]
#[cfg_attr(not(aeneas_extract), derive(Debug, PartialEq, Eq))]
pub struct BlockRefCore {
    pub clock: u64,
    pub kind: BlockKindCore,
}

/// The number a kind is kept as: its tag, and for an item block `SLOTS` times
/// the slot of its item.
#[inline]
fn kind_code(kind: BlockKindCore) -> u64 {
    match kind {
        BlockKindCore::Item(slot) => (slot as u64) * SLOTS,
        BlockKindCore::DeletedItem(slot) => (slot as u64) * SLOTS + 1,
        BlockKindCore::Gc => 2,
        BlockKindCore::Skip => 3,
    }
}

/// The word of a block: its clock below `CLOCKS` and its kind above. The
/// blocks are kept as words because a run of words is moved by one slot as
/// fast as memory is copied (`slide_up`, `slide_down`).
#[inline]
fn pack(block: BlockRefCore) -> u128 {
    (kind_code(block.kind) as u128) * CLOCKS + (block.clock as u128)
}

/// The clock of the block of a word.
#[inline]
pub fn clock_of(word: u128) -> u64 {
    (word % CLOCKS) as u64
}

/// The kind of the block of a word. Every word is the word of a block: a tag
/// above 2 reads as a gap.
#[inline]
fn kind_of(word: u128) -> BlockKindCore {
    let kind = (word / CLOCKS) as u64;
    let slot = (kind / SLOTS) as u32;
    let tag = kind % SLOTS;
    if tag == 0 {
        BlockKindCore::Item(slot)
    } else if tag == 1 {
        BlockKindCore::DeletedItem(slot)
    } else if tag == 2 {
        BlockKindCore::Gc
    } else {
        BlockKindCore::Skip
    }
}

/// The block of a word: `unpack(pack(block))` is `block`.
#[inline]
pub fn unpack(word: u128) -> BlockRefCore {
    BlockRefCore {
        clock: clock_of(word),
        kind: kind_of(word),
    }
}

#[inline]
fn at_most(n: usize, most: usize) -> usize {
    if n > most { most } else { n }
}

/// Logical length of a single chunk under the per-chunk clamped model.
#[inline]
fn eff_len(chunk: &[u128]) -> usize {
    at_most(chunk.len(), CHUNK_CAP)
}

/// The words of a slice move up by one: `words[1..]` becomes what
/// `words[..len - 1]` was, and the first word stays.
///
/// Kept out of line and in this shape the loop is compiled to one `memmove`.
/// Inlined into its caller, or over blocks instead of words, it is compiled
/// to a load and a store per block: more than twice the instructions.
#[inline(never)]
fn slide_up(words: &mut [u128]) {
    if words.is_empty() {
        return;
    }
    let mut j = words.len() - 1;
    while j > 0 {
        words[j] = words[j - 1];
        j -= 1;
    }
}

/// The words of a slice move down by one: `words[..len - 1]` becomes what
/// `words[1..]` was, and the last word stays. One `memmove`, as `slide_up`.
#[inline(never)]
fn slide_down(words: &mut [u128]) {
    if words.is_empty() {
        return;
    }
    let stop = words.len() - 1;
    let mut i = 0;
    while i < stop {
        words[i] = words[i + 1];
        i += 1;
    }
}

/// Moves `words[from..]` down by `gap` slots (`gap <= from`).
fn shift_down_by(words: &mut [u128], from: usize, gap: usize) {
    let mut i = from;
    while i < words.len() {
        words[i - gap] = words[i];
        i += 1;
    }
}

/// Inserts `word` at index `at <= chunk.len()` inside one chunk.
#[inline]
fn insert_word_in_chunk(chunk: &mut Vec<u128>, at: usize, word: u128) {
    let len = chunk.len();
    chunk.push(word);
    if at < len {
        slide_up(&mut chunk[at..len + 1]);
        chunk[at] = word;
    }
}

/// How many of the words, whose blocks follow each other on the timeline,
/// are of a block that starts at or before `clock`.
#[inline]
fn count_before(words: &[u128], clock: u64) -> usize {
    let mut lo = 0;
    let mut hi = words.len();
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if clock_of(words[mid]) <= clock {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    lo
}

/// The tag of the kind of a word, where every tag above 2 is the gap's.
#[inline]
fn tag_of(word: u128) -> u64 {
    let tag = ((word / CLOCKS) as u64) % SLOTS;
    if tag > 3 { 3 } else { tag }
}

/// Whether every word in `words` has tag `tag`.
#[inline]
fn same_kind_slice(words: &[u128], tag: u64) -> bool {
    let mut i = 0;
    while i < words.len() {
        if tag_of(words[i]) != tag {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether every word in `chunks[from..to]` has tag `tag`.
fn same_kind_chunks(chunks: &[Vec<u128>], from: usize, to: usize, tag: u64) -> bool {
    let mut c = from;
    while c < to {
        let clen = eff_len(&chunks[c]);
        if !same_kind_slice(&chunks[c][0..clen], tag) {
            return false;
        }
        c += 1;
    }
    true
}

/// Whether `moved` names a new slot for the item of every item block in
/// `words[0..take]`.
fn chunk_slots_moved(words: &[u128], take: usize, moved: &[u32]) -> bool {
    let mut i = 0;
    while i < take {
        match kind_of(words[i]).item() {
            Some(slot) => match moved_slot(moved, slot) {
                Some(_) => {}
                None => return false,
            },
            None => {}
        }
        i += 1;
    }
    true
}

/// Gives every item block in `words[0..take]` the slot `moved` names for its
/// item.
fn rename_chunk_slots(words: &mut [u128], take: usize, moved: &[u32]) {
    let mut i = 0;
    while i < take {
        let block = unpack(words[i]);
        words[i] = pack(BlockRefCore {
            clock: block.clock,
            kind: moved_kind(moved, block.kind),
        });
        i += 1;
    }
}

/// Whether the block of a word is anything but a live item.
#[inline]
pub fn deleted_word(word: u128) -> bool {
    tag_of(word) != 0
}

/// First non-empty chunk index in `from..limit` (`limit <= chunks.len()`).
#[inline]
fn next_non_empty(chunks: &[Vec<u128>], from: usize, limit: usize) -> Option<usize> {
    let mut i = from;
    while i < limit {
        if eff_len(&chunks[i]) > 0 {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// Last non-empty chunk index in `0..limit` (`limit <= chunks.len()`).
#[inline]
fn prev_non_empty(chunks: &[Vec<u128>], limit: usize) -> Option<usize> {
    let mut i = limit;
    while i > 0 {
        i -= 1;
        if eff_len(&chunks[i]) > 0 {
            return Some(i);
        }
    }
    None
}

/// Sum of `eff_len(&chunks[0..end])`, capped at `MAX_BLOCKS`.
#[inline]
fn sum_prefix_len(chunks: &[Vec<u128>], end: usize) -> usize {
    let mut total: usize = 0;
    let mut i = 0;
    while i < end {
        let clen = eff_len(&chunks[i]);
        if MAX_BLOCKS - total <= clen {
            return MAX_BLOCKS;
        }
        total += clen;
        i += 1;
    }
    total
}

/// Searches for the last word in `words` (clamped to `CHUNK_CAP` and capped to
/// `MAX_BLOCKS - base`) with `clock_of(word) <= clock`, returning its global
/// index `base + off`.
#[inline]
fn search_in_chunk(words: &[u128], base: usize, clock: u64) -> Option<usize> {
    let avail = at_most(eff_len(words), MAX_BLOCKS - base);
    if avail == 0 {
        return None;
    }
    if clock_of(words[avail - 1]) <= clock {
        return Some(base + avail - 1);
    }
    let after = count_before(&words[0..avail], clock);
    if after == 0 { None } else { Some(base + after - 1) }
}

/// Where slot `slot` of a compacted arena went: `moved[slot]` is one more than
/// its new slot, and `0` for a slot that held no item.
fn moved_slot(moved: &[u32], slot: u32) -> Option<u32> {
    let at = slot as usize;
    if at >= moved.len() {
        return None;
    }
    let to = moved[at];
    if to == 0 { None } else { Some(to - 1) }
}

/// The kind of a block once the slots moved: an item block names the slot
/// `moved` gives for its item, if it gives one.
fn moved_kind(moved: &[u32], kind: BlockKindCore) -> BlockKindCore {
    match kind {
        BlockKindCore::Item(slot) => match moved_slot(moved, slot) {
            Some(to) => BlockKindCore::Item(to),
            None => kind,
        },
        BlockKindCore::DeletedItem(slot) => match moved_slot(moved, slot) {
            Some(to) => BlockKindCore::DeletedItem(to),
            None => kind,
        },
        BlockKindCore::Gc => kind,
        BlockKindCore::Skip => kind,
    }
}

#[cfg_attr(not(aeneas_extract), derive(Clone, Debug))]
pub struct ClientBlocksCore {
    /// Chunks of packed block words in timeline order.
    chunks: Vec<Vec<u128>>,
    end_clock: u64,
}

impl Default for ClientBlocksCore {
    fn default() -> Self {
        Self::new()
    }
}

impl ClientBlocksCore {
    pub fn new() -> Self {
        Self {
            chunks: Vec::new(),
            end_clock: 0,
        }
    }

    /// Where the last block ends: the next clock of the client.
    #[inline]
    pub fn end_clock(&self) -> u64 {
        self.end_clock
    }

    /// The number of blocks, capped at `MAX_BLOCKS`.
    #[inline]
    pub fn len(&self) -> usize {
        let n = self.chunks.len();
        if n == 0 {
            return 0;
        }
        if n == 1 {
            return eff_len(&self.chunks[0]);
        }
        sum_prefix_len(&self.chunks, n)
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        let mut i = 0;
        while i < self.chunks.len() {
            if eff_len(&self.chunks[i]) > 0 {
                return false;
            }
            i += 1;
        }
        true
    }

    /// Whether a block that starts at `clock` continues the timeline: the
    /// first block may start at any clock.
    #[inline]
    pub fn continues(&self, clock: u64) -> bool {
        if self.is_empty() { true } else { clock == self.end_clock }
    }

    /// Number of chunks currently stored.
    #[inline]
    pub fn chunk_count(&self) -> usize {
        self.chunks.len()
    }

    /// Packed words of chunk `chunk` (clamped to `CHUNK_CAP`), or an empty
    /// slice if out of range.
    #[inline]
    pub fn chunk_words(&self, chunk: usize) -> &[u128] {
        if chunk < self.chunks.len() {
            let clen = eff_len(&self.chunks[chunk]);
            &self.chunks[chunk][0..clen]
        } else {
            &[]
        }
    }

    /// The packed word of the last block in the timeline, if any.
    #[inline]
    pub fn last_word(&self) -> Option<u128> {
        if self.chunks.len() >= MAX_FAST_CHUNKS {
            match self.cap_chunk() {
                Some((cap_c, cap_base)) => return Some(self.chunks[cap_c][MAX_BLOCKS - 1 - cap_base]),
                None => {}
            }
        }
        match prev_non_empty(&self.chunks, self.chunks.len()) {
            Some(c) => {
                let clen = eff_len(&self.chunks[c]);
                Some(self.chunks[c][clen - 1])
            }
            None => None,
        }
    }

    /// Extends the last block's clock span by `len` without adding a new block.
    #[inline]
    pub fn extend_last(&mut self, len: u64) -> Result<(), StoreError> {
        if len == 0 {
            return Err(StoreError::ZeroLength);
        }
        if self.is_empty() {
            return Err(StoreError::MissingStruct);
        }
        if len > u64::MAX - self.end_clock {
            return Err(StoreError::ClockOverflow);
        }
        self.end_clock += len;
        Ok(())
    }

    /// Whether `(chunk, off)` addresses a block within the timeline (including
    /// the `MAX_BLOCKS` cap).
    #[inline]
    fn valid_pos(&self, chunk: usize, off: usize) -> bool {
        if chunk >= self.chunks.len() {
            return false;
        }
        if off >= eff_len(&self.chunks[chunk]) {
            return false;
        }
        if chunk < MAX_FAST_CHUNKS {
            return true;
        }
        let base = sum_prefix_len(&self.chunks, chunk);
        base < MAX_BLOCKS && off < MAX_BLOCKS - base
    }

    /// Locates global block index `index < MAX_BLOCKS` as `(chunk, offset)`.
    #[inline]
    fn locate_index(&self, index: usize) -> Option<(usize, usize)> {
        if index >= MAX_BLOCKS {
            return None;
        }
        let n = self.chunks.len();
        if n == 1 {
            return if index < eff_len(&self.chunks[0]) {
                Some((0, index))
            } else {
                None
            };
        }
        let mut rem = index;
        let mut c = 0;
        while c < n {
            let clen = eff_len(&self.chunks[c]);
            if rem < clen {
                return Some((c, rem));
            }
            rem -= clen;
            c += 1;
        }
        None
    }

    /// The word of the block at `index`; `unpack` reads it.
    #[inline]
    pub fn word_at(&self, index: usize) -> Option<u128> {
        match self.locate_index(index) {
            Some((c, off)) => Some(self.chunks[c][off]),
            None => None,
        }
    }

    /// The block at `index`.
    #[inline]
    pub fn get(&self, index: usize) -> Option<BlockRefCore> {
        match self.word_at(index) {
            Some(word) => Some(unpack(word)),
            None => None,
        }
    }

    /// The clock the block at `index` starts at.
    #[inline]
    pub fn clock_at(&self, index: usize) -> Option<u64> {
        match self.word_at(index) {
            Some(word) => Some(clock_of(word)),
            None => None,
        }
    }

    /// The block at `index` for a caller that knows it to be there
    /// (`yata_store` has the index from `find` or below `len`): past the
    /// last block it answers a gap at clock 0, so that this is a total
    /// function.
    #[inline]
    pub(crate) fn block_at(&self, index: usize) -> BlockRefCore {
        match self.get(index) {
            Some(block) => block,
            None => BlockRefCore {
                clock: 0,
                kind: BlockKindCore::Skip,
            },
        }
    }

    /// The word of the block at `index` and the clock the block ends at;
    /// `unpack` reads the word.
    #[inline]
    pub fn word_end_at(&self, index: usize) -> Option<(u128, u64)> {
        let (c, off) = match self.locate_index(index) {
            Some(pos) => pos,
            None => return None,
        };
        let word = self.chunks[c][off];
        if index + 1 >= MAX_BLOCKS {
            return Some((word, self.end_clock));
        }
        let next_off = off + 1;
        if next_off < eff_len(&self.chunks[c]) {
            return Some((word, clock_of(self.chunks[c][next_off])));
        }
        match next_non_empty(&self.chunks, c + 1, self.chunks.len()) {
            Some(nc) => Some((word, clock_of(self.chunks[nc][0]))),
            None => Some((word, self.end_clock)),
        }
    }

    /// The clocks `start..end` of the block at `index`.
    #[inline]
    pub fn range(&self, index: usize) -> Option<(u64, u64)> {
        match self.word_end_at(index) {
            Some((word, end)) => Some((clock_of(word), end)),
            None => None,
        }
    }

    /// Binary search `0..limit_c` for the last non-empty chunk whose first
    /// word starts at or before `clock`.
    fn find_chunk(&self, clock: u64, limit_c: usize) -> Option<usize> {
        let mut lo: usize = 0;
        let mut hi: usize = limit_c;
        let mut best: Option<usize> = None;
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            match next_non_empty(&self.chunks, mid, hi) {
                Some(p) => {
                    if clock_of(self.chunks[p][0]) <= clock {
                        best = Some(p);
                        lo = p + 1;
                    } else {
                        hi = mid;
                    }
                }
                None => {
                    hi = mid;
                }
            }
        }
        best
    }

    /// Locates the chunk `(c, base)` containing index `MAX_BLOCKS - 1`, when
    /// total logical words across all chunks reach or exceed `MAX_BLOCKS`.
    fn cap_chunk(&self) -> Option<(usize, usize)> {
        let mut total: usize = 0;
        let mut c = 0;
        while c < self.chunks.len() {
            let clen = eff_len(&self.chunks[c]);
            if MAX_BLOCKS - total <= clen {
                return Some((c, total));
            }
            total += clen;
            c += 1;
        }
        None
    }

    /// Fallback search when total raw words reach or exceed `MAX_BLOCKS`:
    /// restricts the search to chunks `0..=cap_c` (the first `MAX_BLOCKS`
    /// words).
    #[cold]
    fn find_capped(&self, cap_c: usize, cap_base: usize, clock: u64) -> Option<usize> {
        if clock_of(self.chunks[cap_c][0]) <= clock {
            return search_in_chunk(&self.chunks[cap_c], cap_base, clock);
        }
        let c = match self.find_chunk(clock, cap_c) {
            Some(c) => c,
            None => return None,
        };
        let base = sum_prefix_len(&self.chunks, c);
        search_in_chunk(&self.chunks[c], base, clock)
    }

    /// Index of the block that holds `clock`: the last block that starts at
    /// or before it.
    #[inline]
    pub fn find(&self, clock: u64) -> Option<usize> {
        let n = self.chunks.len();
        if clock >= self.end_clock || n == 0 {
            return None;
        }
        if n == 1 {
            return search_in_chunk(&self.chunks[0], 0, clock);
        }
        if n >= MAX_FAST_CHUNKS {
            match self.cap_chunk() {
                Some((cap_c, cap_base)) => return self.find_capped(cap_c, cap_base, clock),
                None => {}
            }
        }
        let last_c = match prev_non_empty(&self.chunks, n) {
            Some(c) => c,
            None => return None,
        };
        let c = if clock_of(self.chunks[last_c][0]) <= clock {
            last_c
        } else {
            match self.find_chunk(clock, last_c) {
                Some(c) => c,
                None => return None,
            }
        };
        let base = sum_prefix_len(&self.chunks, c);
        search_in_chunk(&self.chunks[c], base, clock)
    }

    /// End clock of the block at `(chunk, off)` (precondition:
    /// `valid_pos(chunk, off)`).
    #[inline]
    fn block_end_at(&self, chunk: usize, off: usize) -> u64 {
        if chunk >= MAX_FAST_CHUNKS && sum_prefix_len(&self.chunks, chunk) + off + 1 >= MAX_BLOCKS {
            return self.end_clock;
        }
        let clen = eff_len(&self.chunks[chunk]);
        if off + 1 < clen {
            clock_of(self.chunks[chunk][off + 1])
        } else {
            match next_non_empty(&self.chunks, chunk + 1, self.chunks.len()) {
                Some(nc) => clock_of(self.chunks[nc][0]),
                None => self.end_clock,
            }
        }
    }

    /// Appends `word` to the last chunk (or a new chunk when empty or full).
    #[inline]
    fn push_word(&mut self, word: u128) {
        let n = self.chunks.len();
        if n == 0 {
            let mut chunk = Vec::new();
            chunk.push(word);
            self.chunks.push(chunk);
        } else {
            let last = n - 1;
            if self.chunks[last].len() < CHUNK_CAP {
                self.chunks[last].push(word);
            } else {
                let mut chunk = Vec::with_capacity(CHUNK_CAP);
                chunk.push(word);
                self.chunks.push(chunk);
            }
        }
    }

    /// Inserts `word` at offset `ins` inside `chunks[chunk]`, splitting the
    /// chunk in half if it is already at or above `CHUNK_CAP`.
    #[inline]
    fn insert_at_chunk(&mut self, chunk: usize, ins: usize, word: u128) {
        if self.chunks[chunk].len() < CHUNK_CAP {
            insert_word_in_chunk(&mut self.chunks[chunk], ins, word);
        } else {
            let clen = eff_len(&self.chunks[chunk]);
            let mid = clen / 2;
            let mut right: Vec<u128> = Vec::with_capacity(CHUNK_CAP);
            right.extend_from_slice(&self.chunks[chunk][mid..clen]);
            self.chunks[chunk].resize(mid, 0);
            if ins <= mid {
                insert_word_in_chunk(&mut self.chunks[chunk], ins, word);
            } else {
                insert_word_in_chunk(&mut right, ins - mid, word);
            }
            let next_c = chunk + 1;
            if next_c < self.chunks.len() {
                self.chunks.insert(next_c, right);
            } else {
                self.chunks.push(right);
            }
        }
    }

    /// Clears any raw words past `MAX_BLOCKS` so `allWords` has length at most
    /// `MAX_BLOCKS` without changing `wordsOf`.
    #[cold]
    fn trim_to_cap(&mut self) {
        match self.cap_chunk() {
            Some((cap_c, cap_base)) => {
                let keep = MAX_BLOCKS - cap_base;
                self.chunks[cap_c].resize(keep, 0);
                let mut i = cap_c + 1;
                while i < self.chunks.len() {
                    let _ = core::mem::replace(&mut self.chunks[i], Vec::new());
                    i += 1;
                }
            }
            None => {}
        }
    }

    /// Appends a block of `len` clocks. The first block of a timeline may
    /// start at any clock; every other one has to continue the timeline.
    #[inline]
    pub fn append(&mut self, block: BlockRefCore, len: u64) -> Result<(), StoreError> {
        if len == 0 {
            return Err(StoreError::ZeroLength);
        }
        let empty = self.is_empty();
        if !empty && block.clock != self.end_clock {
            return Err(StoreError::ClockMismatch);
        }
        if len > u64::MAX - block.clock {
            return Err(StoreError::ClockOverflow);
        }
        if self.chunks.len() >= MAX_FAST_CHUNKS {
            if self.len() >= MAX_BLOCKS {
                return Err(StoreError::Capacity);
            }
            self.compact_empty_chunks();
        }
        let word = pack(block);
        self.push_word(word);
        self.end_clock = block.clock + len;
        Ok(())
    }

    /// Splits the block at `(chunk, off)` in two at `clock`, which has to lie
    /// strictly inside it; the new right half is of kind `kind`. If the chunk
    /// holding `off` is full, it is split into two halves.
    #[inline]
    pub fn split_boundary_at(
        &mut self,
        chunk: usize,
        off: usize,
        clock: u64,
        kind: BlockKindCore,
    ) -> Result<(), StoreError> {
        if !self.valid_pos(chunk, off) {
            return Err(StoreError::MissingStruct);
        }
        let start = clock_of(self.chunks[chunk][off]);
        let end = self.block_end_at(chunk, off);
        if clock <= start || clock >= end {
            return Err(StoreError::InvalidSplit);
        }
        if self.chunks.len() >= MAX_FAST_CHUNKS && (self.len() >= MAX_BLOCKS || self.chunks.len() >= MAX_BLOCKS) {
            return Err(StoreError::Capacity);
        }
        let word = pack(BlockRefCore { clock, kind });
        self.insert_at_chunk(chunk, off + 1, word);
        Ok(())
    }

    /// Splits the block at `index` in two at `clock`, which has to lie
    /// strictly inside it; the new right half is of kind `kind`. If the chunk
    /// holding `index` is full, it is split into two halves.
    #[inline]
    pub fn split_boundary(&mut self, index: usize, clock: u64, kind: BlockKindCore) -> Result<(), StoreError> {
        let (c, off) = match self.locate_index(index) {
            Some(pos) => pos,
            None => return Err(StoreError::MissingStruct),
        };
        self.split_boundary_at(c, off, clock, kind)
    }

    /// Inner body of `shift_boundary_at` once adjacency of `(c1, o1)` and
    /// `(c2, o2)` has been verified.
    #[inline]
    fn shift_boundary_inner(
        &mut self,
        c1: usize,
        o1: usize,
        c2: usize,
        o2: usize,
        clock: u64,
    ) -> Result<(), StoreError> {
        let start1 = clock_of(self.chunks[c1][o1]);
        let end2 = self.block_end_at(c2, o2);
        if clock <= start1 || clock >= end2 {
            return Err(StoreError::InvalidSplit);
        }
        let kind2 = unpack(self.chunks[c2][o2]).kind;
        self.chunks[c2][o2] = pack(BlockRefCore { clock, kind: kind2 });
        Ok(())
    }

    /// Moves the boundary between two adjacent blocks `(c1, o1)` and its
    /// immediate logical successor `(c2, o2)` to `clock`, strictly inside the
    /// span covered by those two blocks (`clock(b1) < clock < end(b2)`),
    /// keeping both blocks' kinds and all chunk lengths unchanged.
    #[inline]
    pub fn shift_boundary_at(
        &mut self,
        c1: usize,
        o1: usize,
        c2: usize,
        o2: usize,
        clock: u64,
    ) -> Result<(), StoreError> {
        if !self.valid_pos(c1, o1) || !self.valid_pos(c2, o2) {
            return Err(StoreError::MissingStruct);
        }
        let l1 = eff_len(&self.chunks[c1]);
        if c1 == c2 {
            if o2 != o1 + 1 {
                return Err(StoreError::MissingStruct);
            }
        } else {
            if c2 <= c1 || o1 + 1 != l1 || o2 != 0 {
                return Err(StoreError::MissingStruct);
            }
            if next_non_empty(&self.chunks, c1 + 1, c2).is_some() {
                return Err(StoreError::MissingStruct);
            }
        }
        self.shift_boundary_inner(c1, o1, c2, o2, clock)
    }

    /// Removes empty chunks from `self.chunks`, preserving the order of all
    /// non-empty chunks.
    fn compact_empty_chunks(&mut self) {
        let n = self.chunks.len();
        let mut kept: usize = 0;
        let mut i = 0;
        while i < n {
            if eff_len(&self.chunks[i]) > 0 {
                kept += 1;
            }
            i += 1;
        }
        if kept == n {
            return;
        }
        let mut out: Vec<Vec<u128>> = Vec::with_capacity(kept);
        let mut j = 0;
        while j < n {
            if eff_len(&self.chunks[j]) > 0 {
                let chunk = core::mem::replace(&mut self.chunks[j], Vec::new());
                out.push(chunk);
            }
            j += 1;
        }
        self.chunks = out;
    }

    /// `merge_range` inside one chunk `c` (`o1 < o2 < eff_len(&chunks[c])`).
    #[inline]
    fn merge_same_chunk(&mut self, c: usize, o1: usize, o2: usize) -> Result<(), StoreError> {
        let tag = tag_of(self.chunks[c][o1]);
        if !same_kind_slice(&self.chunks[c][o1 + 1..o2 + 1], tag) {
            return Err(StoreError::NotMergeable);
        }
        if self.chunks.len() >= MAX_FAST_CHUNKS {
            self.trim_to_cap();
        }
        let clen = eff_len(&self.chunks[c]);
        let gap = o2 - o1;
        if o2 + 1 == clen {
            self.chunks[c].resize(o1 + 1, 0);
        } else if gap == 1 {
            slide_down(&mut self.chunks[c][o1 + 1..clen]);
            self.chunks[c].resize(clen - 1, 0);
        } else {
            shift_down_by(&mut self.chunks[c][0..clen], o2 + 1, gap);
            self.chunks[c].resize(clen - gap, 0);
        }
        Ok(())
    }

    /// `merge_range` spanning chunks `c1 < c2`.
    fn merge_cross_chunks(&mut self, c1: usize, o1: usize, c2: usize, o2: usize) -> Result<(), StoreError> {
        let tag = tag_of(self.chunks[c1][o1]);
        let c1len = eff_len(&self.chunks[c1]);
        if !same_kind_slice(&self.chunks[c1][o1 + 1..c1len], tag) {
            return Err(StoreError::NotMergeable);
        }
        if !same_kind_chunks(&self.chunks, c1 + 1, c2, tag) {
            return Err(StoreError::NotMergeable);
        }
        if !same_kind_slice(&self.chunks[c2][0..o2 + 1], tag) {
            return Err(StoreError::NotMergeable);
        }
        if self.chunks.len() >= MAX_FAST_CHUNKS {
            self.trim_to_cap();
        }
        self.chunks[c1].resize(o1 + 1, 0);
        let mut mid = c1 + 1;
        while mid < c2 {
            let _ = core::mem::replace(&mut self.chunks[mid], Vec::new());
            mid += 1;
        }
        let c2len = eff_len(&self.chunks[c2]);
        let drop_n = o2 + 1;
        if drop_n == c2len {
            let _ = core::mem::replace(&mut self.chunks[c2], Vec::new());
        } else {
            shift_down_by(&mut self.chunks[c2][0..c2len], drop_n, drop_n);
            self.chunks[c2].resize(c2len - drop_n, 0);
        }
        self.compact_empty_chunks();
        Ok(())
    }

    /// Makes the blocks from `(c1, o1)` through `(c2, o2)` (inclusive) one
    /// block of the kind of the first: every two neighbours among them have to
    /// be of the same kind. `(c1, o1) == (c2, o2)` changes nothing.
    #[inline]
    pub fn merge_range_at(&mut self, c1: usize, o1: usize, c2: usize, o2: usize) -> Result<(), StoreError> {
        if c1 > c2 || (c1 == c2 && o1 > o2) {
            return Err(StoreError::MissingStruct);
        }
        if c1 >= self.chunks.len() || o1 >= eff_len(&self.chunks[c1]) {
            return Err(StoreError::MissingStruct);
        }
        if !self.valid_pos(c2, o2) {
            return Err(StoreError::MissingStruct);
        }
        if c1 == c2 && o1 == o2 {
            return Ok(());
        }
        if c1 == c2 {
            self.merge_same_chunk(c1, o1, o2)
        } else {
            self.merge_cross_chunks(c1, o1, c2, o2)
        }
    }

    /// Makes the blocks `first..=last` one block of the kind of the first
    /// (`merge_with_lefts` of `y-octo`): every two neighbours among them have
    /// to be of the same kind. `first == last` changes nothing.
    #[inline]
    pub fn merge_range(&mut self, first: usize, last: usize) -> Result<(), StoreError> {
        if first > last {
            return Err(StoreError::MissingStruct);
        }
        let (c1, o1) = match self.locate_index(first) {
            Some(pos) => pos,
            None => return Err(StoreError::MissingStruct),
        };
        let (c2, o2) = match self.locate_index(last) {
            Some(pos) => pos,
            None => return Err(StoreError::MissingStruct),
        };
        self.merge_range_at(c1, o1, c2, o2)
    }

    /// Makes the blocks at `left_index` and `left_index + 1` one block of the
    /// kind of the first; they have to be of the same kind.
    pub fn merge_adjacent(&mut self, left_index: usize) -> Result<(), StoreError> {
        if left_index == usize::MAX {
            return Err(StoreError::MissingStruct);
        }
        self.merge_range(left_index, left_index + 1)
    }

    /// Whether `moved` names a new slot for the item of every item block.
    fn slots_moved(&self, moved: &[u32]) -> bool {
        let mut rem = MAX_BLOCKS;
        let mut c = 0;
        while c < self.chunks.len() && rem > 0 {
            let take = at_most(eff_len(&self.chunks[c]), rem);
            if !chunk_slots_moved(&self.chunks[c], take, moved) {
                return false;
            }
            rem -= take;
            c += 1;
        }
        true
    }

    /// Gives every item block the slot `moved` names for its item.
    fn rename_slots(&mut self, moved: &[u32]) {
        let mut rem = MAX_BLOCKS;
        let mut c = 0;
        while c < self.chunks.len() && rem > 0 {
            let take = at_most(eff_len(&self.chunks[c]), rem);
            rename_chunk_slots(&mut self.chunks[c], take, moved);
            rem -= take;
            c += 1;
        }
    }

    /// Renames the slots of the item blocks after the arena was compacted
    /// (`ItemSpace::finish` of `y-octo`): `moved[slot]` is one more than the
    /// slot that `slot` moved to, and `0` for a slot that held no item. A
    /// block of such a slot, or of one past the end of `moved`, is refused and
    /// nothing is changed. A block keeps its clock and whether it is deleted.
    pub fn remap_slots(&mut self, moved: &[u32]) -> Result<(), StoreError> {
        if !self.slots_moved(moved) {
            return Err(StoreError::MissingStruct);
        }
        self.rename_slots(moved);
        Ok(())
    }

    /// Marks the item block at `(chunk, off)` deleted.
    #[inline]
    pub fn mark_deleted_at(&mut self, chunk: usize, off: usize) -> Result<(), StoreError> {
        if !self.valid_pos(chunk, off) {
            return Err(StoreError::MissingStruct);
        }
        let block = unpack(self.chunks[chunk][off]);
        match block.kind {
            BlockKindCore::Item(idx) => {
                self.chunks[chunk][off] = pack(BlockRefCore {
                    clock: block.clock,
                    kind: BlockKindCore::DeletedItem(idx),
                });
                Ok(())
            }
            BlockKindCore::DeletedItem(_) => Ok(()),
            BlockKindCore::Gc => Err(StoreError::NotAnItem),
            BlockKindCore::Skip => Err(StoreError::NotAnItem),
        }
    }

    /// Marks the item block at `index` deleted.
    #[inline]
    pub fn mark_deleted(&mut self, index: usize) -> Result<(), StoreError> {
        let (c, off) = match self.locate_index(index) {
            Some(pos) => pos,
            None => return Err(StoreError::MissingStruct),
        };
        self.mark_deleted_at(c, off)
    }

    /// Replaces the deleted item block at `(chunk, off)` by a collected range
    /// and returns the slot it held. A live item is not collected.
    #[inline]
    pub fn mark_gc_at(&mut self, chunk: usize, off: usize) -> Result<u32, StoreError> {
        if !self.valid_pos(chunk, off) {
            return Err(StoreError::MissingStruct);
        }
        let block = unpack(self.chunks[chunk][off]);
        match block.kind {
            BlockKindCore::DeletedItem(idx) => {
                self.chunks[chunk][off] = pack(BlockRefCore {
                    clock: block.clock,
                    kind: BlockKindCore::Gc,
                });
                Ok(idx)
            }
            BlockKindCore::Item(_) => Err(StoreError::NotAnItem),
            BlockKindCore::Gc => Err(StoreError::NotAnItem),
            BlockKindCore::Skip => Err(StoreError::NotAnItem),
        }
    }

    /// Replaces the deleted item block at `index` by a collected range and
    /// returns the slot it held. A live item is not collected.
    #[inline]
    pub fn mark_gc(&mut self, index: usize) -> Result<u32, StoreError> {
        let (c, off) = match self.locate_index(index) {
            Some(pos) => pos,
            None => return Err(StoreError::MissingStruct),
        };
        self.mark_gc_at(c, off)
    }
}

#[cfg(test)]
mod tests {
    use std::collections::VecDeque;

    use super::*;

    /// Two timelines are equal when they hold the same blocks and end at the
    /// same clock, regardless of chunk boundaries. Only the tests compare
    /// timelines.
    impl PartialEq for ClientBlocksCore {
        fn eq(&self, other: &Self) -> bool {
            self.end_clock == other.end_clock
                && self.len() == other.len()
                && (0..self.len()).all(|index| self.get(index) == other.get(index))
        }
    }

    fn block(clock: u64, kind: BlockKindCore) -> BlockRefCore {
        BlockRefCore { clock, kind }
    }

    fn blocks_of(timeline: &ClientBlocksCore) -> Vec<BlockRefCore> {
        (0..timeline.len()).map(|index| timeline.get(index).unwrap()).collect()
    }

    #[test]
    fn a_timeline_is_32_bytes() {
        if size_of::<usize>() == 8 {
            assert_eq!(size_of::<ClientBlocksCore>(), 32);
        }
        assert_eq!(size_of::<BlockRefCore>(), 16);
    }

    #[test]
    fn words_are_blocks_and_back() {
        use BlockKindCore::{DeletedItem, Gc, Item, Skip};
        for clock in [
            0,
            1,
            7,
            u64::from(u32::MAX),
            u64::from(u32::MAX) + 1,
            u64::MAX - 1,
            u64::MAX,
        ] {
            for kind in [
                Item(0),
                Item(1),
                Item(u32::MAX - 1),
                Item(u32::MAX),
                DeletedItem(0),
                DeletedItem(9),
                DeletedItem(u32::MAX),
                Gc,
                Skip,
            ] {
                let word = pack(block(clock, kind));
                assert_eq!(unpack(word), block(clock, kind));
                assert_eq!(clock_of(word), clock);
                assert_eq!(kind_of(word), kind);
            }
        }
        // the layout: the clock in the low half, the tag and the slot above
        assert_eq!(pack(block(5, Item(0))), 5);
        assert_eq!(pack(block(5, DeletedItem(3))), 5 | (1 << 64) | (3 << 96));
        assert_eq!(pack(block(u64::MAX, Gc)), u128::from(u64::MAX) | (2 << 64));
        assert_eq!(pack(block(0, Skip)), 3 << 64);
        // every word is the word of a block
        for word in [0, u128::MAX, 4 << 64, (u128::from(u32::MAX) << 64) | 9, 1 << 127] {
            let read = unpack(word);
            assert_eq!(read.clock, word as u64);
            assert_eq!(pack(read) as u64, word as u64);
            assert_eq!(unpack(pack(read)), read);
        }
        assert_eq!(unpack(u128::MAX), block(u64::MAX, Skip));
        assert_eq!(unpack((7 << 96) | (1 << 64)), block(0, DeletedItem(7)));
    }

    #[test]
    fn slides_move_every_word_but_one() {
        for len in 0..9u128 {
            let words: Vec<u128> = (0..len).map(|i| 100 + i).collect();
            let mut up = words.clone();
            slide_up(&mut up);
            let mut down = words.clone();
            slide_down(&mut down);
            for i in 0..len as usize {
                assert_eq!(up[i], if i == 0 { words[0] } else { words[i - 1] });
                assert_eq!(down[i], if i + 1 == len as usize { words[i] } else { words[i + 1] });
            }
        }
    }

    #[test]
    fn append_checks_length_continuity_and_overflow() {
        let mut timeline = ClientBlocksCore::new();
        assert_eq!(timeline.last_word(), None);
        assert_eq!(timeline.chunk_count(), 0);
        assert_eq!(timeline.chunk_words(0), &[]);
        assert_eq!(
            timeline.append(block(4, BlockKindCore::Gc), 0),
            Err(StoreError::ZeroLength)
        );
        // the first block may start anywhere
        assert_eq!(timeline.append(block(4, BlockKindCore::Item(0)), 3), Ok(()));
        assert_eq!(timeline.last_word(), Some(pack(block(4, BlockKindCore::Item(0)))));
        assert_eq!(
            timeline.append(block(8, BlockKindCore::Item(1)), 1),
            Err(StoreError::ClockMismatch)
        );
        assert_eq!(timeline.append(block(7, BlockKindCore::Skip), u64::MAX - 7), Ok(()));
        assert_eq!(timeline.end_clock(), u64::MAX);
        assert_eq!(timeline.last_word(), Some(pack(block(7, BlockKindCore::Skip))));
        assert_eq!(
            timeline.append(block(u64::MAX, BlockKindCore::Gc), 1),
            Err(StoreError::ClockOverflow)
        );
        assert_eq!(timeline.len(), 2);
        assert_eq!(timeline.range(0), Some((4, 7)));
        assert_eq!(timeline.range(1), Some((7, u64::MAX)));
        assert_eq!(timeline.range(2), None);
        assert_eq!(timeline.get(1), Some(block(7, BlockKindCore::Skip)));
        assert_eq!(timeline.get(2), None);
    }

    #[test]
    fn extend_last_checks_empty_zero_and_overflow() {
        let mut timeline = ClientBlocksCore::new();
        assert_eq!(timeline.extend_last(0), Err(StoreError::ZeroLength));
        assert_eq!(timeline.extend_last(1), Err(StoreError::MissingStruct));
        assert_eq!(timeline.end_clock(), 0);

        timeline.append(block(10, BlockKindCore::Gc), 5).unwrap();
        assert_eq!(timeline.extend_last(0), Err(StoreError::ZeroLength));
        assert_eq!(timeline.extend_last(7), Ok(()));
        assert_eq!(timeline.len(), 1);
        assert_eq!(timeline.end_clock(), 22);
        assert_eq!(timeline.range(0), Some((10, 22)));
        assert_eq!(timeline.find(21), Some(0));
        assert_eq!(timeline.find(22), None);

        assert_eq!(timeline.extend_last(u64::MAX - 22), Ok(()));
        assert_eq!(timeline.end_clock(), u64::MAX);
        assert_eq!(timeline.extend_last(1), Err(StoreError::ClockOverflow));
        assert_eq!(timeline.end_clock(), u64::MAX);
    }

    #[test]
    fn find_is_the_last_block_at_or_before_the_clock() {
        let mut timeline = ClientBlocksCore::new();
        assert_eq!(timeline.find(0), None);
        timeline.append(block(2, BlockKindCore::Item(0)), 3).unwrap();
        timeline.append(block(5, BlockKindCore::DeletedItem(1)), 1).unwrap();
        timeline.append(block(6, BlockKindCore::Gc), 10).unwrap();
        assert_eq!(timeline.find(0), None);
        assert_eq!(timeline.find(1), None);
        assert_eq!(timeline.find(2), Some(0));
        assert_eq!(timeline.find(4), Some(0));
        assert_eq!(timeline.find(5), Some(1));
        assert_eq!(timeline.find(6), Some(2));
        assert_eq!(timeline.find(15), Some(2));
        assert_eq!(timeline.find(16), None);
        assert_eq!(timeline.find(u64::MAX), None);
    }

    #[test]
    fn split_merge_and_marks() {
        let mut timeline = ClientBlocksCore::new();
        timeline.append(block(0, BlockKindCore::Item(0)), 10).unwrap();
        timeline.append(block(10, BlockKindCore::Item(1)), 5).unwrap();
        assert_eq!(
            timeline.split_boundary(0, 0, BlockKindCore::Item(2)),
            Err(StoreError::InvalidSplit)
        );
        assert_eq!(
            timeline.split_boundary(0, 10, BlockKindCore::Item(2)),
            Err(StoreError::InvalidSplit)
        );
        assert_eq!(
            timeline.split_boundary(2, 12, BlockKindCore::Item(2)),
            Err(StoreError::MissingStruct)
        );
        // an interior split and one of the last block
        assert_eq!(timeline.split_boundary(0, 4, BlockKindCore::Item(2)), Ok(()));
        assert_eq!(timeline.split_boundary(2, 12, BlockKindCore::Item(3)), Ok(()));
        assert_eq!(
            blocks_of(&timeline),
            [
                block(0, BlockKindCore::Item(0)),
                block(4, BlockKindCore::Item(2)),
                block(10, BlockKindCore::Item(1)),
                block(12, BlockKindCore::Item(3)),
            ]
        );
        assert_eq!(timeline.end_clock(), 15);

        assert_eq!(timeline.mark_gc(1), Err(StoreError::NotAnItem));
        assert_eq!(timeline.mark_deleted(1), Ok(()));
        assert_eq!(timeline.mark_deleted(1), Ok(()));
        assert_eq!(timeline.mark_deleted(4), Err(StoreError::MissingStruct));
        assert_eq!(timeline.get(1).unwrap().kind, BlockKindCore::DeletedItem(2));
        assert_eq!(timeline.merge_adjacent(0), Err(StoreError::NotMergeable));
        assert_eq!(timeline.merge_adjacent(3), Err(StoreError::MissingStruct));
        assert_eq!(timeline.merge_adjacent(usize::MAX), Err(StoreError::MissingStruct));
        assert_eq!(timeline.merge_adjacent(2), Ok(()));
        assert_eq!(timeline.range(2), Some((10, 15)));
        assert_eq!(timeline.mark_gc(1), Ok(2));
        assert_eq!(timeline.mark_gc(1), Err(StoreError::NotAnItem));
        assert_eq!(timeline.mark_deleted(1), Err(StoreError::NotAnItem));
        assert_eq!(timeline.find(9), Some(1));
        assert_eq!(timeline.len(), 3);
    }

    fn timeline_of(kinds: &[BlockKindCore]) -> ClientBlocksCore {
        let mut timeline = ClientBlocksCore::new();
        for (i, kind) in kinds.iter().enumerate() {
            timeline.append(block(10 + 2 * i as u64, *kind), 2).unwrap();
        }
        timeline
    }

    /// Builds a chunked timeline with the exact same blocks split into chunks
    /// of size `chunk_size` (and optional empty chunks interleaved).
    fn chunked(timeline: &ClientBlocksCore, sizes: &[usize]) -> ClientBlocksCore {
        let blocks = blocks_of(timeline);
        let mut chunks = Vec::new();
        let mut off = 0usize;
        for &sz in sizes {
            let take = sz.min(blocks.len() - off);
            chunks.push(blocks[off..off + take].iter().map(|b| pack(*b)).collect());
            off += take;
        }
        if off < blocks.len() {
            chunks.push(blocks[off..].iter().map(|b| pack(*b)).collect());
        }
        ClientBlocksCore {
            chunks,
            end_clock: timeline.end_clock,
        }
    }

    #[test]
    fn merge_range_closes_single_and_cross_chunk_gaps() {
        use BlockKindCore::{DeletedItem, Gc, Item, Skip};
        let kinds = [Item(0), Gc, Gc, Gc, DeletedItem(1), DeletedItem(2), Skip, Item(3)];
        let whole = timeline_of(&kinds);

        // refused, and nothing changes
        for (first, last, err) in [
            (3, 2, StoreError::MissingStruct),
            (0, 8, StoreError::MissingStruct),
            (8, 8, StoreError::MissingStruct),
            (usize::MAX, usize::MAX, StoreError::MissingStruct),
            (0, 1, StoreError::NotMergeable),
            (1, 4, StoreError::NotMergeable),
            (0, 7, StoreError::NotMergeable),
            (6, 7, StoreError::NotMergeable),
        ] {
            let mut timeline = timeline_of(&kinds);
            assert_eq!(timeline.merge_range(first, last), Err(err), "{first}..={last}");
            assert_eq!(timeline, whole);
        }

        // one block is a range of its own
        for at in 0..kinds.len() {
            let mut timeline = timeline_of(&kinds);
            assert_eq!(timeline.merge_range(at, at), Ok(()));
            assert_eq!(timeline, whole);
        }

        // every mergeable range against pair-by-pair merging across various
        // chunk splits (including empty chunks and 1-word chunks)
        let layouts: &[&[usize]] = &[
            &[8],
            &[2, 2, 2, 2],
            &[1, 1, 1, 1, 1, 1, 1, 1],
            &[0, 2, 0, 3, 0, 3, 0],
            &[3, 1, 4],
        ];
        for &layout in layouts {
            for first in 0..kinds.len() {
                for last in first + 1..kinds.len() {
                    let mut ranged = chunked(&whole, layout);
                    let result = ranged.merge_range(first, last);
                    let mut paired = chunked(&whole, layout);
                    let mergeable = (first..last).all(|i| kinds[i].same_kind(kinds[i + 1]));
                    if mergeable {
                        assert_eq!(result, Ok(()), "{layout:?} {first}..={last}");
                        for _ in first..last {
                            assert_eq!(paired.merge_adjacent(first), Ok(()));
                        }
                        assert_eq!(ranged.len(), kinds.len() - (last - first));
                        assert_eq!(ranged.range(first).unwrap().1, whole.range(last).unwrap().1);
                    } else {
                        assert_eq!(result, Err(StoreError::NotMergeable), "{layout:?} {first}..={last}");
                    }
                    assert_eq!(ranged, paired);
                    assert_eq!(ranged.end_clock(), whole.end_clock());
                }
            }
        }

        let mut timeline = timeline_of(&kinds);
        assert_eq!(timeline.merge_range(1, 3), Ok(()));
        assert_eq!(timeline.merge_range(2, 3), Ok(()));
        assert_eq!(
            blocks_of(&timeline),
            [
                block(10, Item(0)),
                block(12, Gc),
                block(18, DeletedItem(1)),
                block(22, Skip),
                block(24, Item(3)),
            ]
        );
        assert_eq!(timeline.end_clock(), 26);
    }

    #[test]
    fn chunk_split_at_256_and_cross_chunk_merge_and_find() {
        let mut timeline = ClientBlocksCore::new();
        // Fill exactly one chunk to CHUNK_CAP (256).
        for i in 0..CHUNK_CAP as u64 {
            timeline.append(block(i * 4, BlockKindCore::Gc), 4).unwrap();
        }
        assert_eq!(timeline.chunk_count(), 1);
        assert_eq!(timeline.chunk_words(0).len(), CHUNK_CAP);

        // Split inside the full chunk (left half: ins <= mid).
        timeline.split_boundary(10, 42, BlockKindCore::Gc).unwrap();
        assert_eq!(timeline.chunk_count(), 2);
        assert_eq!(timeline.chunk_words(0).len(), CHUNK_CAP / 2 + 1);
        assert_eq!(timeline.chunk_words(1).len(), CHUNK_CAP / 2);
        assert_eq!(timeline.len(), CHUNK_CAP + 1);

        // Refill chunk 1 to CHUNK_CAP and split in its right half (ins > mid).
        while timeline.chunk_words(1).len() < CHUNK_CAP {
            let c = timeline.end_clock();
            timeline.append(block(c, BlockKindCore::Gc), 4).unwrap();
        }
        let target = timeline.len() - 5;
        let t_start = timeline.clock_at(target).unwrap();
        timeline.split_boundary(target, t_start + 2, BlockKindCore::Gc).unwrap();
        assert_eq!(timeline.chunk_count(), 3);
        assert!(timeline.chunks.iter().all(|c| !c.is_empty() && c.len() <= CHUNK_CAP));

        // Verify find across all 3 chunks.
        for idx in 0..timeline.len() {
            let (s, e) = timeline.range(idx).unwrap();
            assert_eq!(timeline.find(s), Some(idx));
            assert_eq!(timeline.find(e - 1), Some(idx));
        }

        // Cross-chunk merge spanning all 3 chunks (eliminates middle chunk
        // completely).
        let total = timeline.len();
        timeline.merge_range(50, total - 10).unwrap();
        assert_eq!(timeline.len(), 51 + 9);
        assert!(timeline.chunks.iter().all(|c| !c.is_empty()));
        assert_eq!(timeline.range(50).unwrap().1, timeline.clock_at(51).unwrap());
        assert_eq!(timeline.last_word(), timeline.word_at(timeline.len() - 1));

        // Cross-chunk merge that consumes the entire last chunk (drop_n ==
        // c2len).
        let before_end = timeline.end_clock();
        let cur_len = timeline.len();
        timeline.merge_range(0, cur_len - 1).unwrap();
        assert_eq!(timeline.len(), 1);
        assert_eq!(timeline.chunk_count(), 1);
        assert_eq!(timeline.range(0), Some((0, before_end)));
    }

    #[test]
    fn remap_slots_renames_every_item_block_or_none() {
        use BlockKindCore::{DeletedItem, Gc, Item, Skip};
        let kinds = [Item(4), Gc, DeletedItem(0), Skip, Item(2)];
        let whole = timeline_of(&kinds);

        let layouts: &[&[usize]] = &[&[5], &[2, 3], &[1, 0, 2, 0, 2]];
        for &layout in layouts {
            // slot 0 -> 0, slot 2 -> 1, slot 4 -> 2; slots 1 and 3 held nothing
            let mut moved = chunked(&whole, layout);
            assert_eq!(moved.remap_slots(&[1, 0, 2, 0, 3]), Ok(()));
            assert_eq!(
                blocks_of(&moved),
                [
                    block(10, Item(2)),
                    block(12, Gc),
                    block(14, DeletedItem(0)),
                    block(16, Skip),
                    block(18, Item(1)),
                ]
            );
            assert_eq!(moved.end_clock(), whole.end_clock());

            // a block of a slot that held nothing, or of one past the table:
            // refused before any block is renamed
            for table in [&[1, 0, 0, 0, 3][..], &[1, 0, 2, 0][..], &[0, 0, 2, 0, 3][..], &[][..]] {
                let mut timeline = chunked(&whole, layout);
                assert_eq!(timeline.remap_slots(table), Err(StoreError::MissingStruct));
                assert_eq!(timeline, whole);
            }
        }

        // no item block, no table needed
        let mut collected = timeline_of(&[Gc, Skip]);
        assert_eq!(collected.remap_slots(&[]), Ok(()));
        assert_eq!(collected, timeline_of(&[Gc, Skip]));
        let mut empty = ClientBlocksCore::new();
        assert_eq!(empty.remap_slots(&[]), Ok(()));
        assert_eq!(empty.remap_slots(&[u32::MAX]), Ok(()));

        // the largest slot
        let mut last = timeline_of(&[Item(0)]);
        assert_eq!(last.remap_slots(&[u32::MAX]), Ok(()));
        assert_eq!(last.get(0).unwrap().kind, Item(u32::MAX - 1));
    }

    /// A timeline the plain way: the blocks in a deque.
    #[derive(Clone, Debug)]
    struct Model {
        blocks: VecDeque<BlockRefCore>,
        end_clock: u64,
    }

    impl Model {
        fn range(&self, index: usize) -> Option<(u64, u64)> {
            let start = self.blocks.get(index)?.clock;
            Some((
                start,
                self.blocks.get(index + 1).map_or(self.end_clock, |next| next.clock),
            ))
        }

        fn find(&self, clock: u64) -> Option<usize> {
            if clock >= self.end_clock {
                return None;
            }
            self.blocks.partition_point(|b| b.clock <= clock).checked_sub(1)
        }
    }

    fn assert_same(timeline: &ClientBlocksCore, model: &Model, what: &str) {
        assert_eq!(timeline.len(), model.blocks.len(), "{what}");
        assert_eq!(timeline.is_empty(), model.blocks.is_empty(), "{what}");
        assert_eq!(timeline.end_clock(), model.end_clock, "{what}");
        assert_eq!(
            timeline.last_word().map(unpack),
            model.blocks.back().copied(),
            "{what} last_word"
        );
        for index in 0..model.blocks.len() + 2 {
            assert_eq!(timeline.get(index), model.blocks.get(index).copied(), "{what} {index}");
            assert_eq!(timeline.range(index), model.range(index), "{what} {index}");
        }
        // normal edits never leave empty chunks or oversized chunks
        for c in 0..timeline.chunk_count() {
            let w = timeline.chunk_words(c);
            assert!(!w.is_empty(), "{what}: empty chunk {c}");
            assert!(w.len() <= CHUNK_CAP, "{what}: oversized chunk {c} len {}", w.len());
        }
    }

    fn assert_finds(timeline: &ClientBlocksCore, model: &Model, what: &str) {
        let first = model.blocks.front().map_or(0, |b| b.clock);
        for clock in first.saturating_sub(2)..model.end_clock + 2 {
            assert_eq!(timeline.find(clock), model.find(clock), "{what} {clock}");
        }
        assert_eq!(timeline.find(u64::MAX), None);
    }

    struct Rng(u64);

    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }

        fn below(&mut self, n: usize) -> usize {
            (self.next() % n as u64) as usize
        }
    }

    /// One edit on the timeline and on the model, which have to agree on
    /// whether it is taken and on what it does.
    fn edit(timeline: &mut ClientBlocksCore, model: &mut Model, rng: &mut Rng, slots: &mut u32) -> &'static str {
        use BlockKindCore::{DeletedItem, Gc, Item, Skip};
        let len = model.blocks.len();
        let place = |rng: &mut Rng| match rng.below(4) {
            0 => rng.below(len.min(3) + 1).min(len.saturating_sub(1)),
            1 => len.saturating_sub(1 + rng.below(len.min(3) + 1)),
            _ => rng.below(len.max(1)),
        };
        match rng.below(17) {
            0..=3 => {
                let kind = match rng.below(6) {
                    0 => Gc,
                    1 => Skip,
                    2 => DeletedItem(*slots),
                    _ => Item(*slots),
                };
                *slots += 1;
                let clock = if len == 0 { rng.next() % 50 } else { model.end_clock };
                let clocks = 1 + rng.next() % 6;
                assert_eq!(timeline.append(block(clock, kind), clocks), Ok(()));
                model.blocks.push_back(block(clock, kind));
                model.end_clock = clock + clocks;
                "append"
            }
            4..=9 => {
                if len == 0 {
                    assert_eq!(timeline.split_boundary(0, 1, Gc), Err(StoreError::MissingStruct));
                    return "split of nothing";
                }
                let index = place(rng);
                let (start, end) = model.range(index).unwrap();
                let clock = start + rng.next() % (end - start + 1);
                let kind = match model.blocks[index].kind {
                    Item(_) => Item(*slots),
                    DeletedItem(_) => DeletedItem(*slots),
                    other => other,
                };
                *slots += 1;
                let result = timeline.split_boundary(index, clock, kind);
                if clock > start && clock < end {
                    assert_eq!(result, Ok(()));
                    model.blocks.insert(index + 1, block(clock, kind));
                    "split"
                } else {
                    assert_eq!(result, Err(StoreError::InvalidSplit));
                    "split outside"
                }
            }
            10..=12 => {
                if len == 0 {
                    assert_eq!(timeline.merge_range(0, 0), Err(StoreError::MissingStruct));
                    return "merge of nothing";
                }
                let first = place(rng);
                let last = (first + rng.below(6)).min(len - 1);
                let mergeable = (first..last).all(|i| model.blocks[i].kind.same_kind(model.blocks[i + 1].kind));
                let result = timeline.merge_range(first, last);
                if mergeable {
                    assert_eq!(result, Ok(()));
                    model.blocks.drain(first + 1..=last);
                    "merge"
                } else {
                    assert_eq!(result, Err(StoreError::NotMergeable));
                    "merge refused"
                }
            }
            13 => {
                let index = place(rng);
                let result = timeline.mark_deleted(index);
                match model.blocks.get(index).map(|b| b.kind) {
                    None => assert_eq!(result, Err(StoreError::MissingStruct)),
                    Some(Item(slot)) => {
                        assert_eq!(result, Ok(()));
                        model.blocks[index].kind = DeletedItem(slot);
                    }
                    Some(DeletedItem(_)) => assert_eq!(result, Ok(())),
                    Some(_) => assert_eq!(result, Err(StoreError::NotAnItem)),
                }
                "delete"
            }
            14 => {
                let index = place(rng);
                let result = timeline.mark_gc(index);
                match model.blocks.get(index).map(|b| b.kind) {
                    None => assert_eq!(result, Err(StoreError::MissingStruct)),
                    Some(DeletedItem(slot)) => {
                        assert_eq!(result, Ok(slot));
                        model.blocks[index].kind = Gc;
                    }
                    Some(_) => assert_eq!(result, Err(StoreError::NotAnItem)),
                }
                "collect"
            }
            15 => {
                let clocks = 1 + rng.next() % 5;
                let result = timeline.extend_last(clocks);
                if len == 0 {
                    assert_eq!(result, Err(StoreError::MissingStruct));
                    "extend empty"
                } else {
                    assert_eq!(result, Ok(()));
                    model.end_clock += clocks;
                    "extend_last"
                }
            }
            _ => {
                let short = rng.below(3) == 0 && model.blocks.iter().any(|b| b.kind.item() == Some(*slots - 1));
                let table: Vec<u32> = (0..*slots - u32::from(short)).map(|slot| slot + 4).collect();
                let result = timeline.remap_slots(&table);
                if short {
                    assert_eq!(result, Err(StoreError::MissingStruct));
                    "remap refused"
                } else {
                    assert_eq!(result, Ok(()));
                    for block in model.blocks.iter_mut() {
                        block.kind = match block.kind {
                            Item(slot) => Item(slot + 3),
                            DeletedItem(slot) => DeletedItem(slot + 3),
                            other => other,
                        };
                    }
                    *slots += 3;
                    "remap"
                }
            }
        }
    }

    #[test]
    fn every_edit_agrees_with_a_deque() {
        let rounds = if cfg!(miri) { 3 } else { 40 };
        let steps = if cfg!(miri) { 120 } else { 700 };
        for seed in 1..=rounds {
            let mut rng = Rng(0x9E37_79B9_7F4A_7C15 ^ (seed as u64).wrapping_mul(0x1234_5678_9ABC_DEF1));
            let mut timeline = ClientBlocksCore::new();
            let mut model = Model {
                blocks: VecDeque::new(),
                end_clock: 0,
            };
            let mut slots = 0u32;
            // some rounds start past CHUNK_CAP to stress multi-chunk edits
            let initial = if !cfg!(miri) && seed % 5 == 0 {
                CHUNK_CAP + 40
            } else {
                (seed % 4) * 37
            };
            for _ in 0..initial {
                let clock = model.end_clock;
                timeline.append(block(clock, BlockKindCore::Item(slots)), 3).unwrap();
                model.blocks.push_back(block(clock, BlockKindCore::Item(slots)));
                model.end_clock = clock + 3;
                slots += 1;
            }
            for step in 0..steps {
                let what = edit(&mut timeline, &mut model, &mut rng, &mut slots);
                assert_same(&timeline, &model, what);
                if step % 32 == 0 || model.blocks.len() < 12 {
                    assert_finds(&timeline, &model, what);
                }
            }
            assert_finds(&timeline, &model, "at the end");
        }
    }

    #[test]
    fn edits_in_long_timeline_keep_chunks_bounded() {
        let mut timeline = ClientBlocksCore::new();
        let mut model = Model {
            blocks: VecDeque::new(),
            end_clock: 0,
        };
        let count = if cfg!(miri) { 600 } else { 2500 };
        for i in 0..count {
            timeline.append(block(4 * i, BlockKindCore::Item(i as u32)), 4).unwrap();
            model.blocks.push_back(block(4 * i, BlockKindCore::Item(i as u32)));
        }
        model.end_clock = 4 * count;
        assert!(timeline.chunk_count() >= 2);

        // Interior splits near the front and middle trigger chunk splits
        // without disturbing far chunks.
        let splits = 200usize.min(count as usize / 4);
        for i in 0..splits {
            let index = 2 * i;
            let (start, _) = model.range(index).unwrap();
            let kind = BlockKindCore::Item(1_000_000 + i as u32);
            assert_eq!(timeline.split_boundary(index, start + 1, kind), Ok(()));
            model.blocks.insert(index + 1, block(start + 1, kind));
        }
        assert_same(&timeline, &model, "front splits");

        // Merges across chunk boundaries compact empty chunks.
        for _ in 0..100 {
            let first = 10;
            let last = (first + 5).min(model.blocks.len() - 1);
            if (first..last).all(|i| model.blocks[i].kind.same_kind(model.blocks[i + 1].kind)) {
                assert_eq!(timeline.merge_range(first, last), Ok(()));
                model.blocks.drain(first + 1..=last);
            }
        }
        assert_same(&timeline, &model, "interior merges");
        for idx in (0..model.blocks.len()).step_by(17) {
            let (s, e) = model.range(idx).unwrap();
            assert_eq!(timeline.find(s), Some(idx));
            assert_eq!(timeline.find(e - 1), Some(idx));
        }
    }

    #[test]
    fn arbitrary_chunk_layouts_with_empty_chunks_read_as_a_timeline() {
        use BlockKindCore::{DeletedItem, Gc, Item};
        let words: Vec<u128> = [
            block(3, Item(0)),
            block(9, DeletedItem(1)),
            block(10, Gc),
            block(14, Item(2)),
            block(20, DeletedItem(3)),
        ]
        .iter()
        .map(|b| pack(*b))
        .collect();

        let layouts: Vec<Vec<Vec<u128>>> = vec![
            vec![],
            vec![vec![]],
            vec![vec![], vec![], vec![]],
            vec![vec![], words.clone(), vec![]],
            vec![
                vec![],
                words[0..2].to_vec(),
                vec![],
                vec![],
                words[2..5].to_vec(),
                vec![],
            ],
            vec![
                words[0..1].to_vec(),
                vec![],
                words[1..2].to_vec(),
                vec![],
                words[2..3].to_vec(),
                vec![],
                words[3..5].to_vec(),
            ],
        ];

        for chunks in layouts {
            let odd = ClientBlocksCore { chunks, end_clock: 30 };
            let flat: Vec<u128> = odd.chunks.iter().flat_map(|c| c.iter().copied()).collect();
            let plain = ClientBlocksCore {
                chunks: if flat.is_empty() { vec![] } else { vec![flat.clone()] },
                end_clock: 30,
            };
            assert_eq!(odd.len(), flat.len());
            assert_eq!(odd.is_empty(), flat.is_empty());
            assert_eq!(odd.last_word(), flat.last().copied());
            assert_eq!(odd, plain);

            for clock in 0..32 {
                assert_eq!(odd.find(clock), plain.find(clock));
            }
            for index in 0..7 {
                assert_eq!(odd.range(index), plain.range(index));
                let (mut a, mut b) = (odd.clone(), plain.clone());
                assert_eq!(a.mark_deleted(index), b.mark_deleted(index));
                assert_eq!(a, b);
                let (mut a, mut b) = (odd.clone(), plain.clone());
                assert_eq!(a.mark_gc(index), b.mark_gc(index));
                assert_eq!(a, b);
                for last in index..7 {
                    let (mut a, mut b) = (odd.clone(), plain.clone());
                    assert_eq!(a.merge_range(index, last), b.merge_range(index, last));
                    assert_eq!(a, b);
                }
                for clock in [0, 4, 9, 12, 15, 25, 29, 30] {
                    let (mut a, mut b) = (odd.clone(), plain.clone());
                    assert_eq!(a.split_boundary(index, clock, Gc), b.split_boundary(index, clock, Gc));
                    assert_eq!(a, b);
                }
            }
            for clock in [0, 30, 31] {
                let (mut a, mut b) = (odd.clone(), plain.clone());
                assert_eq!(a.append(block(clock, Gc), 2), b.append(block(clock, Gc), 2));
                assert_eq!(a, b);
            }
            let (mut a, mut b) = (odd.clone(), plain.clone());
            assert_eq!(a.extend_last(5), b.extend_last(5));
            assert_eq!(a, b);
            let (mut a, mut b) = (odd.clone(), plain.clone());
            assert_eq!(a.remap_slots(&[4, 3, 2, 1]), b.remap_slots(&[4, 3, 2, 1]));
            assert_eq!(a, b);
            let (mut a, mut b) = (odd.clone(), plain.clone());
            assert_eq!(a.remap_slots(&[4, 3]), b.remap_slots(&[4, 3]));
            assert_eq!(a, b);
        }
    }

    #[test]
    fn chunk_addressed_edits_and_oversized_chunk_clamping() {
        use BlockKindCore::{DeletedItem, Gc, Item};

        // Out-of-bounds and reversed arguments on `*_at` methods.
        let mut cb = ClientBlocksCore::new();
        assert_eq!(cb.mark_deleted_at(0, 0), Err(StoreError::MissingStruct));
        assert_eq!(cb.mark_gc_at(0, 0), Err(StoreError::MissingStruct));
        assert_eq!(cb.split_boundary_at(0, 0, 1, Gc), Err(StoreError::MissingStruct));
        assert_eq!(cb.merge_range_at(0, 0, 0, 0), Err(StoreError::MissingStruct));

        for i in 0..(CHUNK_CAP as u64 + 10) {
            cb.append(block(i * 4, Item(i as u32)), 4).unwrap();
        }
        assert_eq!(cb.chunk_count(), 2);
        assert_eq!(cb.mark_deleted_at(2, 0), Err(StoreError::MissingStruct));
        assert_eq!(cb.mark_deleted_at(0, CHUNK_CAP), Err(StoreError::MissingStruct));
        assert_eq!(cb.merge_range_at(1, 0, 0, 5), Err(StoreError::MissingStruct));
        assert_eq!(cb.merge_range_at(0, 5, 0, 4), Err(StoreError::MissingStruct));
        assert_eq!(cb.merge_range_at(1, 3, 1, 3), Ok(()));

        // Direct chunk-addressed mark_deleted_at, mark_gc_at,
        // split_boundary_at, merge_range_at.
        assert_eq!(cb.mark_deleted_at(1, 2), Ok(()));
        assert_eq!(cb.mark_gc_at(1, 2), Ok(CHUNK_CAP as u32 + 2));
        let split_clock = clock_of(cb.chunk_words(1)[2]) + 2;
        assert_eq!(cb.split_boundary_at(1, 2, split_clock, Gc), Ok(()));
        assert_eq!(cb.merge_range_at(1, 2, 1, 3), Ok(()));

        // Arbitrary oversized chunk (> CHUNK_CAP) clamps to `CHUNK_CAP` words.
        let mut raw: Vec<u128> = (0..(CHUNK_CAP as u64 + 8))
            .map(|i| pack(block(i * 4, Item(i as u32))))
            .collect();
        // Tail past CHUNK_CAP has wild clocks/slots that must be ignored.
        for w in &mut raw[CHUNK_CAP..] {
            *w = pack(block(u64::MAX, Item(u32::MAX)));
        }
        let oversized = ClientBlocksCore {
            chunks: vec![raw.clone()],
            end_clock: (CHUNK_CAP as u64) * 4,
        };
        let clamped = ClientBlocksCore {
            chunks: vec![raw[..CHUNK_CAP].to_vec()],
            end_clock: (CHUNK_CAP as u64) * 4,
        };
        assert_eq!(oversized.len(), CHUNK_CAP);
        assert_eq!(oversized.chunk_words(0).len(), CHUNK_CAP);
        assert_eq!(oversized.last_word(), clamped.last_word());
        assert_eq!(oversized.word_at(CHUNK_CAP), None);
        assert_eq!(oversized.word_end_at(CHUNK_CAP - 1), clamped.word_end_at(CHUNK_CAP - 1));
        assert_eq!(oversized.find((CHUNK_CAP as u64) * 4 - 1), Some(CHUNK_CAP - 1));

        // Append on oversized last chunk opens a new chunk after the clamped
        // prefix.
        let (mut a, mut b) = (oversized.clone(), clamped.clone());
        let end = a.end_clock();
        assert_eq!(a.append(block(end, Gc), 4), Ok(()));
        assert_eq!(b.append(block(end, Gc), 4), Ok(()));
        assert_eq!(a, b);

        // Split on oversized chunk splits only the clamped prefix.
        let (mut a, mut b) = (oversized.clone(), clamped.clone());
        assert_eq!(a.split_boundary_at(0, 10, 42, DeletedItem(9)), Ok(()));
        assert_eq!(b.split_boundary_at(0, 10, 42, DeletedItem(9)), Ok(()));
        assert_eq!(a, b);

        // Merge on oversized chunk shifts only the clamped prefix.
        let (mut a, mut b) = (oversized.clone(), clamped.clone());
        assert_eq!(a.merge_range_at(0, 10, 0, 14), Ok(()));
        assert_eq!(b.merge_range_at(0, 10, 0, 14), Ok(()));
        assert_eq!(a, b);

        // remap_slots ignores the clamped-out tail with slot u32::MAX.
        let table: Vec<u32> = (0..CHUNK_CAP as u32).map(|s| s + 1).collect();
        let (mut a, mut b) = (oversized, clamped);
        assert_eq!(a.remap_slots(&table), Ok(()));
        assert_eq!(b.remap_slots(&table), Ok(()));
        assert_eq!(a, b);

        // shift_boundary_at: same-chunk, cross-chunk, empty-between, and error
        // bounds.
        let mut sb = ClientBlocksCore::new();
        for i in 0..(CHUNK_CAP as u64 + 4) {
            sb.append(block(i * 10, Item(i as u32)), 10).unwrap();
        }
        assert_eq!(sb.chunk_count(), 2);
        // Same-chunk shift.
        assert_eq!(sb.shift_boundary_at(0, 1, 0, 2, 15), Ok(()));
        assert_eq!(sb.range(1), Some((10, 15)));
        assert_eq!(sb.range(2), Some((15, 30)));
        // Boundary out of range.
        assert_eq!(sb.shift_boundary_at(0, 1, 0, 2, 10), Err(StoreError::InvalidSplit));
        assert_eq!(sb.shift_boundary_at(0, 1, 0, 2, 30), Err(StoreError::InvalidSplit));
        // Non-adjacent indices rejected.
        assert_eq!(sb.shift_boundary_at(0, 1, 0, 3, 15), Err(StoreError::MissingStruct));
        assert_eq!(sb.shift_boundary_at(1, 0, 0, 0, 15), Err(StoreError::MissingStruct));
        // Cross-chunk shift between last of chunk 0 and first of chunk 1.
        let last_start = ((CHUNK_CAP as u64) - 1) * 10;
        assert_eq!(sb.shift_boundary_at(0, CHUNK_CAP - 1, 1, 0, last_start + 3), Ok(()));
        assert_eq!(sb.range(CHUNK_CAP - 1), Some((last_start, last_start + 3)));
        assert_eq!(sb.range(CHUNK_CAP), Some((last_start + 3, last_start + 20)));
        // Empty chunk in between allowed, non-empty in between rejected.
        sb.chunks.insert(1, Vec::new());
        assert_eq!(sb.shift_boundary_at(0, CHUNK_CAP - 1, 2, 0, last_start + 7), Ok(()));
        assert_eq!(sb.range(CHUNK_CAP), Some((last_start + 7, last_start + 20)));
        assert_eq!(
            sb.shift_boundary_at(0, CHUNK_CAP - 1, 2, 1, last_start + 7),
            Err(StoreError::MissingStruct)
        );
    }
}
