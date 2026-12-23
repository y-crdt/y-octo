use super::*;

const MAX_SEARCH_MARKER: usize = 80;

#[derive(Clone, Copy, Debug)]
pub(crate) struct SearchMarker {
    pub ptr: ItemRef,
    pub index: u64,
}

impl SearchMarker {
    fn new(ptr: ItemRef, index: u64) -> Self {
        SearchMarker { ptr, index }
    }
}

/// Sorted flat search-marker table for a [YType], capped at
/// `MAX_SEARCH_MARKER` entries with LRU eviction.
///
/// Storing `indices` (sorted ascending) and `ptrs` in separate contiguous
/// slices eliminates `VecDeque` ring-wrap math on every call, lets `closest`
/// and `update_marker_changes` use binary search + O(1) tail early-exit with
/// branchless contiguous suffix shifts, and packs `ptrs` into 5 cache lines
/// for `replace_marker`.
///
/// A [MarkerList] belongs to a [YType] and is only changed under the store
/// write lock. Readers holding the read lock use [MarkerList::find_readonly].
#[derive(Debug, Default)]
pub(crate) struct MarkerList {
    indices: Vec<u64>,
    ptrs: Vec<ItemRef>,
    stamps: Vec<u32>,
    next_stamp: u32,
    last_slot: usize,
    may_have_unindexed: bool,
}

impl MarkerList {
    #[inline]
    #[allow(dead_code)]
    pub fn len(&self) -> usize {
        self.indices.len()
    }

    #[inline]
    #[allow(dead_code)]
    pub fn is_empty(&self) -> bool {
        self.indices.is_empty()
    }

    #[cfg(test)]
    pub fn iter(&self) -> impl Iterator<Item = SearchMarker> + '_ {
        self.ptrs
            .iter()
            .zip(self.indices.iter())
            .map(|(&ptr, &index)| SearchMarker { ptr, index })
    }

    pub fn clear(&mut self) {
        self.indices.clear();
        self.ptrs.clear();
        self.stamps.clear();
        self.next_stamp = 0;
        self.last_slot = 0;
        self.may_have_unindexed = false;
    }

    /// Branchless 4-wide scan over `self.ptrs` (`<= 80` 4-byte
    /// `Option<ItemIdx>` words, 5 cache lines): avoiding an early-exit branch
    /// lets LLVM auto-vectorize with SSE2/NEON `pcmpeqd` + bitwise OR on the
    /// 99% miss path.
    #[inline]
    fn contains_ptr(&self, target: ItemRef) -> bool {
        let mut hit = false;
        let (chunks, rem) = self.ptrs.as_chunks::<4>();
        for c in chunks {
            hit |= (c[0] == target) | (c[1] == target) | (c[2] == target) | (c[3] == target);
        }
        for &p in rem {
            hit |= p == target;
        }
        hit
    }

    #[inline]
    pub fn mark_item_deleted(&mut self, deleted: ItemIdx) {
        if !self.may_have_unindexed && self.contains_ptr(Some(deleted)) {
            self.may_have_unindexed = true;
        }
    }

    #[cfg(test)]
    #[inline]
    pub fn may_have_unindexed(&self) -> bool {
        self.may_have_unindexed
    }

    #[inline]
    fn bump_stamp(&mut self) -> u32 {
        if self.next_stamp == u32::MAX {
            self.renumber_stamps();
        }
        let s = self.next_stamp;
        self.next_stamp += 1;
        s
    }

    #[cold]
    fn renumber_stamps(&mut self) {
        let len = self.stamps.len();
        let mut order: Vec<usize> = (0..len).collect();
        order.sort_unstable_by_key(|&i| self.stamps[i]);
        for (rank, idx) in order.into_iter().enumerate() {
            self.stamps[idx] = rank as u32;
        }
        self.next_stamp = len as u32;
    }

    /// Removes all entries with `index == 0` from the front of a sorted table.
    #[cold]
    fn evict_leading_zeros(&mut self) {
        let drop_count = self.indices.partition_point(|&m| m == 0);
        if drop_count > 0 {
            self.indices.drain(..drop_count);
            self.ptrs.drain(..drop_count);
            self.stamps.drain(..drop_count);
            self.last_slot = self.last_slot.saturating_sub(drop_count);
        }
    }

    /// Restores ascending `indices` order across parallel slices after rare
    /// out-of-order updates (repair / merge retargeting). O(N) when already
    /// sorted.
    fn restore_sorted(&mut self) {
        let len = self.indices.len();
        for i in 1..len {
            let idx = self.indices[i];
            if idx < self.indices[i - 1] {
                let ptr = self.ptrs[i];
                let stamp = self.stamps[i];
                let mut j = i;
                while j > 0 && self.indices[j - 1] > idx {
                    self.indices[j] = self.indices[j - 1];
                    self.ptrs[j] = self.ptrs[j - 1];
                    self.stamps[j] = self.stamps[j - 1];
                    j -= 1;
                }
                self.indices[j] = idx;
                self.ptrs[j] = ptr;
                self.stamps[j] = stamp;
            }
        }
        if self.last_slot >= len {
            self.last_slot = 0;
        }
    }

    /// Compacts out any entries with `index == 0` or `ptr.is_none()`.
    fn compact_invalid(&mut self) {
        let mut w = 0;
        let len = self.indices.len();
        for r in 0..len {
            if self.indices[r] > 0 && self.ptrs[r].is_some() {
                if w != r {
                    self.indices[w] = self.indices[r];
                    self.ptrs[w] = self.ptrs[r];
                    self.stamps[w] = self.stamps[r];
                }
                w += 1;
            }
        }
        self.indices.truncate(w);
        self.ptrs.truncate(w);
        self.stamps.truncate(w);
        if self.last_slot >= w {
            self.last_slot = 0;
        }
    }

    /// Overwrites an existing marker slot and slides it to preserve ascending
    /// `indices` order (typically 0–1 steps).
    fn overwrite_slot(&mut self, mut slot: usize, ptr: ItemRef, index: u64) -> SearchMarker {
        let stamp = self.bump_stamp();
        let len = self.indices.len();
        while slot > 0 && self.indices[slot - 1] > index {
            self.indices[slot] = self.indices[slot - 1];
            self.ptrs[slot] = self.ptrs[slot - 1];
            self.stamps[slot] = self.stamps[slot - 1];
            slot -= 1;
        }
        while slot + 1 < len && self.indices[slot + 1] < index {
            self.indices[slot] = self.indices[slot + 1];
            self.ptrs[slot] = self.ptrs[slot + 1];
            self.stamps[slot] = self.stamps[slot + 1];
            slot += 1;
        }
        self.indices[slot] = index;
        self.ptrs[slot] = ptr;
        self.stamps[slot] = stamp;
        self.last_slot = slot;
        SearchMarker::new(ptr, index)
    }

    /// Inserts a new marker in sorted order, evicting the least-recently-used
    /// slot if the table is at capacity.
    fn insert_marker(&mut self, ptr: ItemRef, index: u64) -> SearchMarker {
        if self.indices.len() >= MAX_SEARCH_MARKER {
            let mut oldest = 0;
            let mut min_stamp = self.stamps[0];
            for (i, &s) in self.stamps.iter().enumerate().skip(1) {
                if s < min_stamp {
                    min_stamp = s;
                    oldest = i;
                }
            }
            return self.overwrite_slot(oldest, ptr, index);
        }
        let stamp = self.bump_stamp();
        let pos = self.indices.partition_point(|&m| m < index);
        self.indices.insert(pos, index);
        self.ptrs.insert(pos, ptr);
        self.stamps.insert(pos, stamp);
        self.last_slot = pos;
        SearchMarker::new(ptr, index)
    }

    // update mark position if the index is within the range of the marker
    pub fn update_marker_changes(&mut self, items: &ItemSpace, index: u64, len: i64, inserted: ItemRef) {
        if self.indices.is_empty() {
            self.may_have_unindexed = false;
            return;
        }
        let repair = len > 0 && self.may_have_unindexed;
        debug_assert!(
            len <= 0
                || self.may_have_unindexed
                || self
                    .ptrs
                    .iter()
                    .all(|p| p.and_then(|i| items.get(i)).is_some_and(|item| item.indexable())),
            "may_have_unindexed was false while an unindexed marker existed"
        );

        if !repair {
            if self.indices[0] == 0 {
                self.evict_leading_zeros();
                if self.indices.is_empty() {
                    return;
                }
            }
            let last = *self.indices.last().unwrap();
            if len > 0 {
                if last < index {
                    return;
                }
                let start = self.indices.partition_point(|&m| m < index);
                let delta = len as u64;
                for m in &mut self.indices[start..] {
                    *m += delta;
                }
            } else if len < 0 {
                if last <= index {
                    return;
                }
                let start = self.indices.partition_point(|&m| m <= index);
                let sub = len.unsigned_abs();
                for m in &mut self.indices[start..] {
                    *m = (*m).saturating_sub(sub).max(index);
                }
                if index == 0 && self.indices[0] == 0 {
                    self.evict_leading_zeros();
                }
            }
            return;
        }

        self.update_marker_changes_repair(items, index, len, inserted);
    }

    #[cold]
    fn update_marker_changes_repair(&mut self, items: &ItemSpace, index: u64, len: i64, inserted: ItemRef) {
        let mut any_invalid = false;
        let delta = len as u64;
        for i in 0..self.indices.len() {
            while let Some(ptr) = self.ptrs[i].and_then(|id| items.get(id)) {
                if !ptr.indexable() {
                    // Marker indices still describe the list before this
                    // insertion. Walk the old predecessor edge when a
                    // format or tombstone now has the new item immediately
                    // to its left.
                    let left_ref = if ptr.left == inserted {
                        inserted.and_then(|id| items.get(id)).and_then(|item| item.left)
                    } else {
                        ptr.left
                    };
                    if let Some(left) = left_ref.and_then(|id| items.get(id)) {
                        if left.indexable() {
                            self.indices[i] -= left.len();
                        }
                        self.ptrs[i] = left_ref;
                    } else {
                        self.ptrs[i] = None;
                        self.indices[i] = 0;
                        break;
                    }
                } else {
                    break;
                }
            }

            if self.ptrs[i].is_some() && self.indices[i] >= index {
                self.indices[i] += delta;
            }
            if self.indices[i] == 0 || self.ptrs[i].is_none() {
                any_invalid = true;
            }
        }

        if any_invalid {
            self.compact_invalid();
        }
        self.restore_sorted();
        self.may_have_unindexed = false;
        debug_assert!(
            self.ptrs
                .iter()
                .all(|p| p.and_then(|i| items.get(i)).is_some_and(|item| item.indexable())),
            "surviving markers must be indexable after repair"
        );
    }

    /// Walks from the closest marker (or `start`) to an item boundary at or
    /// before `index`.
    fn walk(items: &ItemSpace, marker: Option<(ItemRef, u64)>, start: &ItemRef, index: u64) -> (ItemRef, u64) {
        let (mut item_ptr, mut marker_index) = marker.unwrap_or((*start, 0));

        // iterate to the right if possible
        while marker_index < index {
            let Some(item) = item_ptr.and_then(|i| items.get(i)) else {
                break;
            };
            let Some(right_ref) = item.right else {
                break;
            };
            // Branchless step avoids branch mispredictions on interleaved live
            // items and tombstones (verified in cachegrind/objdump).
            let step = core::hint::select_unpredictable(item.indexable(), item.len(), 0);
            let next = marker_index + step;
            if index < next {
                break;
            }
            marker_index = next;
            item_ptr = Some(right_ref);
        }

        // iterate to the left if necessary (might be that marker_index >
        // index)
        if marker_index > index
            && let Some(mut cur_item) = item_ptr.and_then(|i| items.get(i))
        {
            while marker_index > index {
                let Some(left_ref) = cur_item.left else {
                    break;
                };
                let Some(left) = items.get(left_ref) else {
                    break;
                };
                let step = core::hint::select_unpredictable(left.indexable(), left.len(), 0);
                marker_index -= step;
                item_ptr = Some(left_ref);
                cur_item = left;
            }
        }

        (item_ptr, marker_index)
    }

    #[inline]
    fn closest(&self, index: u64) -> Option<usize> {
        let len = self.indices.len();
        if len == 0 {
            return None;
        }
        let last = self.last_slot;
        // The list head at index 0 wins unless a marker is strictly closer.
        // A marker at or before the target wins exactly when its index is
        // nonzero.
        if last < len {
            let last_idx = self.indices[last];
            if last_idx == index || (last + 1 == len && index >= last_idx) {
                return (last_idx != 0).then_some(last);
            }
            if last == 0 && index < last_idx {
                return (last_idx - index < index).then_some(0);
            }
        }
        let pos = self.indices.partition_point(|&m| m < index);
        if pos == 0 {
            (self.indices[0] - index < index).then_some(0)
        } else if pos == len {
            (self.indices[len - 1] != 0).then_some(len - 1)
        } else {
            let left = self.indices[pos - 1];
            let left_dist = index - left;
            let right_dist = self.indices[pos] - index;
            if left_dist <= right_dist {
                (left != 0).then_some(pos - 1)
            } else {
                Some(pos)
            }
        }
    }

    /// Finds the marker closest to `index` and moves or adds a marker there.
    /// Only called under the store write lock.
    pub fn find_marker(
        &mut self,
        items: &ItemSpace,
        start: &ItemRef,
        parent_len: u64,
        index: u64,
    ) -> Option<SearchMarker> {
        if start.is_none() || index == 0 {
            return None;
        }

        let closest = self.closest(index);
        let start_marker = closest.map(|i| (self.ptrs[i], self.indices[i]));
        let (item_ptr, marker_index) = Self::walk(items, start_marker, start, index);
        if marker_index == 0 {
            return Some(SearchMarker::new(item_ptr, 0));
        }
        if item_ptr.and_then(|i| items.get(i)).is_none_or(|item| !item.indexable()) {
            self.may_have_unindexed = true;
        }

        match closest {
            Some(i)
                if u128::from(self.indices[i].abs_diff(marker_index)) * (MAX_SEARCH_MARKER as u128)
                    < u128::from(parent_len) =>
            {
                Some(self.overwrite_slot(i, item_ptr, marker_index))
            }
            _ => Some(self.insert_marker(item_ptr, marker_index)),
        }
    }

    /// Same search as [MarkerList::find_marker] without touching the list,
    /// for readers that only hold the store read lock.
    pub fn find_readonly(&self, items: &ItemSpace, start: &ItemRef, index: u64) -> Option<SearchMarker> {
        if start.is_none() || index == 0 {
            return None;
        }

        let closest = self.closest(index);
        let start_marker = closest.map(|i| (self.ptrs[i], self.indices[i]));
        let (ptr, index) = Self::walk(items, start_marker, start, index);
        Some(SearchMarker { ptr, index })
    }

    #[allow(dead_code)]
    pub fn get_last_marker(&self) -> Option<SearchMarker> {
        self.indices
            .last()
            .zip(self.ptrs.last())
            .map(|(&index, &ptr)| SearchMarker { ptr, index })
    }

    pub fn replace_marker(&mut self, raw: ItemRef, new: ItemRef, len_shift: i64, new_indexable: bool) {
        if !self.contains_ptr(raw) {
            return;
        }
        let mut has_zero = false;
        for i in 0..self.ptrs.len() {
            if self.ptrs[i] == raw {
                self.ptrs[i] = new;
                let updated = (self.indices[i] as i64) + len_shift;
                debug_assert!(updated >= 0, "marker index underflow on merge");
                self.indices[i] = updated.max(0) as u64;
                if self.indices[i] == 0 {
                    has_zero = true;
                }
            }
        }
        if !new_indexable {
            self.may_have_unindexed = true;
        }
        if has_zero {
            self.compact_invalid();
        }
        self.restore_sorted();
    }

    /// Retargets all markers pointing at any item in the contiguous merged
    /// clock range `(head_clock, end_clock)` of `client` onto `head`, in O(80).
    /// Must be called before retiring the merged tail items.
    pub fn replace_marker_range(
        &mut self,
        items: &ItemSpace,
        client: Client,
        head_clock: Clock,
        end_clock: Clock,
        head: ItemRef,
        head_indexable: bool,
    ) {
        let mut has_zero = false;
        let mut replaced = false;
        for (i, ptr) in self.ptrs.iter_mut().enumerate() {
            if let Some(item) = ptr.and_then(|id| items.get(id))
                && item.id.client == client
                && item.id.clock > head_clock
                && item.id.clock < end_clock
            {
                replaced = true;
                *ptr = head;
                if head_indexable {
                    let delta = item.id.clock - head_clock;
                    debug_assert!(self.indices[i] >= delta, "marker index underflow on range merge");
                    self.indices[i] = self.indices[i].saturating_sub(delta);
                }
                if self.indices[i] == 0 {
                    has_zero = true;
                }
            }
        }
        if replaced {
            if !head_indexable {
                self.may_have_unindexed = true;
            }
            if has_zero {
                self.compact_invalid();
            }
            self.restore_sorted();
        }
    }

    #[cfg(all(test, not(loom)))]
    fn push_raw_marker(&mut self, marker: SearchMarker) {
        let stamp = self.bump_stamp();
        let pos = self.indices.partition_point(|&m| m < marker.index);
        self.indices.insert(pos, marker.index);
        self.ptrs.insert(pos, marker.ptr);
        self.stamps.insert(pos, stamp);
    }
}

#[cfg(test)]
mod tests {
    #[cfg(not(loom))]
    use rand::{RngExt, SeedableRng};
    #[cfg(not(loom))]
    use rand_chacha::ChaCha20Rng;

    use super::*;

    #[test]
    fn closest_marker_must_beat_head_distance() {
        let mut markers = MarkerList::default();
        markers.insert_marker(None, 9_999);
        assert_eq!(markers.last_slot, 0);
        let cases = [(0, None), (1, None), (4_999, None), (5_000, Some(0)), (9_999, Some(0))];
        for (index, expected) in cases {
            assert_eq!(markers.closest(index), expected, "fast path at {index}");
        }

        // The last-used slot is no longer at the front, so these use binary
        // search.
        markers.insert_marker(None, 15_000);
        assert_eq!(markers.last_slot, 1);
        for (index, expected) in cases {
            assert_eq!(markers.closest(index), expected, "binary search at {index}");
        }

        markers.clear();
        markers.insert_marker(None, 10_000);
        assert_eq!(markers.closest(5_000), None, "the head wins a tie");
    }

    #[test]
    fn closest_uses_head_instead_of_zero_index_marker() {
        let mut markers = MarkerList::default();
        markers.insert_marker(None, 0);
        assert_eq!(markers.closest(0), None);
        assert_eq!(markers.closest(1), None);

        // Ignore the cached slot to exercise the end of the binary search.
        markers.last_slot = markers.len();
        assert_eq!(markers.closest(1), None);

        markers.insert_marker(None, 10);
        assert_eq!(markers.closest(0), None);
        assert_eq!(markers.closest(1), None);
        assert_eq!(markers.closest(5), None);
        assert_eq!(markers.closest(6), Some(1));
    }

    #[test]
    fn tail_marker_lookup_matches_walk_from_head() {
        loom_model!({
            let doc = Doc::with_client(1);
            let mut array = doc.get_or_create_array("array").unwrap();
            for value in (0..8).rev() {
                array.insert(0, Any::from(value)).unwrap();
            }

            array
                .0
                .read(|store, ty| {
                    let items = &store.type_arena.items;
                    let start = &ty.start;
                    let tail = MarkerList::walk(items, None, start, 7);
                    let expected = MarkerList::walk(items, None, start, 1);
                    assert_eq!(tail.1, 7);
                    assert_eq!(expected, (items.get(start.unwrap()).unwrap().right, 1));

                    let mut markers = MarkerList::default();
                    markers.insert_marker(tail.0, tail.1);
                    assert!(markers.find_readonly(items, start, 0).is_none());
                    assert!(markers.find_marker(items, start, ty.len, 0).is_none());

                    let read = markers.find_readonly(items, start, 1).unwrap();
                    assert_eq!((read.ptr, read.index), expected);
                    assert_eq!(markers.indices, [7]);

                    let write = markers.find_marker(items, start, ty.len, 1).unwrap();
                    assert_eq!((write.ptr, write.index), expected);
                    assert_eq!(markers.indices, [1, 7]);
                    assert_eq!(markers.ptrs, [expected.0, tail.0]);
                })
                .unwrap();
        });
    }

    #[test]
    fn test_marker_list() {
        let options = DocOptions::default();
        let buffer = crate::doc::yjs_fixture("marker-array");

        loom_model!({
            let client_id = 101;

            let mut decoder = RawDecoder::new(&buffer);
            let update = Update::read(&mut decoder).unwrap();

            let mut doc = Doc::with_options(options.clone());
            doc.apply_update(update).unwrap();
            let array = doc.get_or_create_array("abc").unwrap();

            let mut marker_list = MarkerList::default();

            let marker = array
                .0
                .read(|store, ty| marker_list.find_marker(&store.type_arena.items, &ty.start, ty.len, 8))
                .unwrap()
                .unwrap();

            assert_eq!(marker.index, 2);
            assert_eq!(
                marker.ptr,
                doc.store
                    .read()
                    .unwrap()
                    .get_node(Id::new(client_id, 2))
                    .unwrap()
                    .as_item()
            );
        });
    }

    #[test]
    fn test_search_marker_flaky() {
        let options = DocOptions::default();

        loom_model!({
            let doc = Doc::with_options(options.clone());
            let mut text = doc.get_or_create_text("test").unwrap();
            text.insert(0, "0").unwrap();
            text.insert(1, "1").unwrap();
            text.insert(0, "0").unwrap();
        });
    }

    #[cfg(not(loom))]
    fn search_with_seed(seed: u64) {
        let rand = ChaCha20Rng::seed_from_u64(seed);
        let iteration = 20;

        let doc = Doc::with_client(1);
        let mut text = doc.get_or_create_text("test").unwrap();
        text.insert(0, "This is a string with length 32.").unwrap();
        let mut len = text.len();

        for i in 0..iteration {
            let mut rand: ChaCha20Rng = rand.clone();
            let pos = rand.random_range(0..text.len());
            let str = format!("hello {i}");
            len += str.len() as u64;
            text.insert(pos, str).unwrap();
        }

        assert_eq!(text.len(), len);
        assert_eq!(text.to_string().len() as u64, len);
    }

    #[test]
    #[cfg(not(loom))]
    fn test_marker_list_with_seed() {
        search_with_seed(785590655803394607);
        search_with_seed(12958877733367615);
        search_with_seed(71776330571528794);
        search_with_seed(2207805473582911);
    }

    #[cfg(not(loom))]
    fn assert_markers_match_linear_scan(doc: &Doc, text: &Text) {
        let store = doc.store.read().unwrap();
        let ty = &store.type_arena[text.0.id.unwrap()];
        let items = &store.type_arena.items;
        let Some(markers) = ty.markers.as_ref() else {
            return;
        };
        for marker in markers.iter() {
            assert!(marker.index > 0, "marker invariant violated: index == 0 ({marker:?})");
            let target = marker.ptr.expect("marker ptr must be Some");
            assert!(items.get(target).is_some(), "marker ptr {target:?} is dangling");
            let mut cur = ty.start;
            let mut seen_index = 0u64;
            let mut found = false;
            while let Some(idx) = cur {
                if idx == target {
                    assert_eq!(
                        seen_index, marker.index,
                        "marker index mismatch: marker={marker:?} linear_scan={seen_index}"
                    );
                    found = true;
                    break;
                }
                let item = items.get(idx).expect("live list item");
                if item.indexable() {
                    seen_index += item.len();
                }
                cur = item.right;
            }
            assert!(found, "marker ptr {target:?} not reachable from ty.start");
        }
    }

    #[test]
    #[cfg(not(loom))]
    fn transact_mut_sequential_append_linear() {
        let n = if cfg!(miri) { 100 } else { 50_000 };
        let doc = Doc::with_client(1);
        let text = doc.get_or_create_text("t").unwrap();
        doc.transact_mut(None, |tx| {
            let mut w = tx.text(&text)?;
            for i in 0..n {
                w.insert(i, "a")?;
            }
            Ok(())
        })
        .unwrap();
        assert_eq!(text.len(), n);
        assert_eq!(text.to_string().len() as u64, n);
        assert_markers_match_linear_scan(&doc, &text);
    }

    #[test]
    #[cfg(not(loom))]
    fn randomized_marker_invariants() {
        let steps = if cfg!(miri) { 30 } else { 400 };
        for auto_gc in [false, true] {
            let mut rng = ChaCha20Rng::seed_from_u64(0x5EED_CAFE_u64 ^ u64::from(auto_gc));
            let mut doc = DocOptions::new().with_client_id(1).auto_gc(auto_gc).build();
            let mut peer = DocOptions::new().with_client_id(2).auto_gc(auto_gc).build();
            let mut text = doc.get_or_create_text("t").unwrap();
            let mut peer_text = peer.get_or_create_text("t").unwrap();

            for step in 0..steps {
                match rng.random_range(0..6u8) {
                    // Single-op insert (commits and merges)
                    0 => {
                        let pos = rng.random_range(0..=text.len());
                        let s = if rng.random_bool(0.2) { "😀" } else { "xy" };
                        text.insert(pos, s).unwrap();
                    }
                    // Batch transact_mut inserts + deletes (exercises unmerged
                    // nodes + splits)
                    1 | 2 => {
                        let ops = rng.random_range(1..=12);
                        doc.transact_mut(None, |tx| {
                            let mut w = tx.text(&text)?;
                            for _ in 0..ops {
                                let len = w.len();
                                if len == 0 || rng.random_bool(0.7) {
                                    let pos = rng.random_range(0..=len);
                                    let s = match rng.random_range(0..3u8) {
                                        0 => "a",
                                        1 => "bc",
                                        _ => "中",
                                    };
                                    w.insert(pos, s)?;
                                } else {
                                    let pos = rng.random_range(0..len);
                                    let del = rng.random_range(1..=(len - pos).min(4));
                                    w.remove(pos, del)?;
                                }
                            }
                            Ok(())
                        })
                        .unwrap();
                    }
                    // Single-op delete (splits + tombstones + merges)
                    3 => {
                        let len = text.len();
                        if len > 0 {
                            let pos = rng.random_range(0..len);
                            let del = rng.random_range(1..=(len - pos).min(5));
                            text.remove(pos, del).unwrap();
                        }
                    }
                    // Explicit GC
                    4 => {
                        doc.gc().unwrap();
                    }
                    // Remote peer edit + sync
                    _ => {
                        let sv = peer.get_state_vector();
                        let u = doc.encode_state_as_update_v1(&sv).unwrap();
                        peer.apply_update_from_binary_v1(u).unwrap();
                        let pos = rng.random_range(0..=peer_text.len());
                        peer_text.insert(pos, format!("{step}")).unwrap();
                        let sv_doc = doc.get_state_vector();
                        let u2 = peer.encode_state_as_update_v1(&sv_doc).unwrap();
                        doc.apply_update_from_binary_v1(u2).unwrap();
                    }
                }
                assert_markers_match_linear_scan(&doc, &text);
            }
        }
    }

    #[test]
    #[cfg(not(loom))]
    fn update_marker_changes_evicts_preexisting_zero_index_and_tracks_unindexed() {
        let doc = Doc::with_client(1);
        let mut text = doc.get_or_create_text("t").unwrap();
        text.insert(0, "abcdefghij").unwrap();

        // Manually inject a pre-existing index == 0 marker while
        // may_have_unindexed is false, then call update_marker_changes with an
        // index > 0 so that marker is untouched by the shift branch.
        {
            let mut store = doc.store.write().unwrap();
            let ty_id = text.0.id.unwrap();
            let start = store.type_arena[ty_id].start;
            let (ty, items) = store.type_arena.type_and_items(ty_id);
            let markers = ty.markers.as_mut().unwrap();
            markers.clear();
            markers.push_raw_marker(SearchMarker::new(start, 0));
            assert!(!markers.may_have_unindexed);
            markers.update_marker_changes(items, 5, 2, None);
            assert!(
                markers.is_empty(),
                "pre-existing index == 0 marker must be evicted even on fast path"
            );
        }

        // Verify delete sets may_have_unindexed and subsequent insert clears it
        // after repairing.
        text.insert(4, "X").unwrap();
        text.insert(8, "Y").unwrap();
        text.remove(4, 1).unwrap();
        {
            let store = doc.store.read().unwrap();
            let ty = &store.type_arena[text.0.id.unwrap()];
            assert!(ty.markers.as_ref().unwrap().may_have_unindexed);
        }
        text.insert(4, "Z").unwrap();
        {
            let store = doc.store.read().unwrap();
            let ty = &store.type_arena[text.0.id.unwrap()];
            assert!(!ty.markers.as_ref().unwrap().may_have_unindexed);
        }
        assert_markers_match_linear_scan(&doc, &text);
    }

    #[test]
    #[cfg(not(loom))]
    fn replace_marker_range_updates_head_mid_tail_and_evicts_zero() {
        let doc = Doc::with_client(1);
        let text = doc.get_or_create_text("t").unwrap();
        // Create 5 separate contiguous string items in one transaction before
        // commit: clocks 0..2, 2..4, 4..6, 6..8, 8..10
        doc.transact_mut(None, |tx| {
            let mut w = tx.text(&text)?;
            w.insert(0, "aa")?;
            w.insert(2, "bb")?;
            w.insert(4, "cc")?;
            w.insert(6, "dd")?;
            w.insert(8, "ee")?;
            // Place markers directly on clock 2 (idx 2), clock 4 (idx 4), clock
            // 8 (idx 8) When merged into clock 0 (head_clock = 0), all shift by
            // -clock -> idx 0 -> evicted!
            let store = tx.store_mut();
            let ty_id = text.0.id.unwrap();
            let i2 = store.get_node((1, 2)).unwrap().as_item();
            let i4 = store.get_node((1, 4)).unwrap().as_item();
            let i8 = store.get_node((1, 8)).unwrap().as_item();
            let markers = store.type_arena[ty_id].markers.as_mut().unwrap();
            markers.clear();
            markers.push_raw_marker(SearchMarker::new(i2, 2));
            markers.push_raw_marker(SearchMarker::new(i4, 4));
            markers.push_raw_marker(SearchMarker::new(i8, 8));
            Ok(())
        })
        .unwrap();
        assert_eq!(text.to_string(), "aabbccddee");
        assert_eq!(doc.store.read().unwrap().items[&1].len(), 1);
        assert!(
            doc.store.read().unwrap().type_arena[text.0.id.unwrap()]
                .markers
                .as_ref()
                .unwrap()
                .is_empty(),
            "markers shifted to index 0 must be evicted"
        );

        // Now test markers that stay > 0 after range merge (prefix from another
        // client)
        let doc2 = Doc::with_client(2);
        let mut t2 = doc2.get_or_create_text("t").unwrap();
        t2.insert(0, "PREFIX").unwrap();
        let seed = doc2.encode_update_v1().unwrap();

        let mut doc3 = Doc::with_client(3);
        let t3 = doc3.get_or_create_text("t").unwrap();
        doc3.apply_update_from_binary_v1(&seed).unwrap();
        doc3.transact_mut(None, |tx| {
            let mut w = tx.text(&t3)?;
            w.insert(6, "aa")?; // clock 0..2, list index 6
            w.insert(8, "bb")?; // clock 2..4, list index 8
            w.insert(10, "cc")?; // clock 4..6, list index 10
            w.insert(12, "dd")?; // clock 6..8, list index 12
            let store = tx.store_mut();
            let ty_id = t3.0.id.unwrap();
            let i0 = store.get_node((3, 0)).unwrap().as_item();
            let i2 = store.get_node((3, 2)).unwrap().as_item();
            let i6 = store.get_node((3, 6)).unwrap().as_item();
            let markers = store.type_arena[ty_id].markers.as_mut().unwrap();
            markers.clear();
            markers.push_raw_marker(SearchMarker::new(i0, 6));
            markers.push_raw_marker(SearchMarker::new(i2, 8));
            markers.push_raw_marker(SearchMarker::new(i6, 12));
            Ok(())
        })
        .unwrap();
        assert_eq!(t3.to_string(), "PREFIXaabbccdd");
        assert_markers_match_linear_scan(&doc3, &t3);
        let store = doc3.store.read().unwrap();
        let head = store.get_node((3, 0)).unwrap().as_item();
        let markers = store.type_arena[t3.0.id.unwrap()].markers.as_ref().unwrap();
        assert_eq!(markers.len(), 3);
        for m in markers.iter() {
            assert_eq!(m.ptr, head);
            assert_eq!(m.index, 6);
        }
    }

    #[test]
    #[cfg(not(loom))]
    fn mark_item_deleted_tracks_only_pointed_items_and_repairs_on_insert() {
        let mut doc = DocOptions::new().with_client_id(1).auto_gc(false).build();
        let mut text = doc.get_or_create_text("t").unwrap();
        // Create 3 distinct items by interleaving with a second client so they
        // stay separate blocks: [c1:"aa", c2:"bb", c1:"cc"].
        text.insert(0, "aa").unwrap();
        let mut peer = Doc::with_client(2);
        let mut pt = peer.get_or_create_text("t").unwrap();
        let seed = doc.encode_update_v1().unwrap();
        peer.apply_update_from_binary_v1(&seed).unwrap();
        pt.insert(2, "bb").unwrap();
        let u2 = peer.encode_state_as_update_v1(&doc.get_state_vector()).unwrap();
        doc.apply_update_from_binary_v1(&u2).unwrap();
        text.insert(4, "cc").unwrap();
        assert_eq!(text.to_string(), "aabbcc");

        let (item_aa, item_bb, item_cc) = {
            let store = doc.store.read().unwrap();
            (
                store.get_node((1, 0)).unwrap().as_item().unwrap(),
                store.get_node((2, 0)).unwrap().as_item().unwrap(),
                store.get_node((1, 2)).unwrap().as_item().unwrap(),
            )
        };

        // Place a marker ONLY on `item_cc` (index 4).
        {
            let mut store = doc.store.write().unwrap();
            let ty_id = text.0.id.unwrap();
            let markers = store.type_arena[ty_id].markers.as_mut().unwrap();
            markers.clear();
            markers.push_raw_marker(SearchMarker::new(Some(item_cc), 4));
            assert!(!markers.may_have_unindexed());

            // Directly calling `mark_item_deleted` for items NOT pointed to by
            // any marker must keep `may_have_unindexed == false`.
            markers.mark_item_deleted(item_aa);
            markers.mark_item_deleted(item_bb);
            assert!(
                !markers.may_have_unindexed(),
                "unpointed deletion must keep may_have_unindexed false"
            );
        }

        // Delete `item_aa` at index 0 through the store (`find_marker` is a
        // no-op at index 0, so our marker remains solely on `item_cc` and
        // shifts 4 -> 2 without setting `may_have_unindexed`).
        text.remove(0, 2).unwrap();
        assert_eq!(text.to_string(), "bbcc");
        {
            let store = doc.store.read().unwrap();
            let ty = &store.type_arena[text.0.id.unwrap()];
            let markers = ty.markers.as_ref().unwrap();
            assert!(
                !markers.may_have_unindexed(),
                "removing unpointed item must keep may_have_unindexed false"
            );
            assert_eq!(markers.len(), 1);
            assert_eq!(markers.iter().next().unwrap().ptr, Some(item_cc));
            assert_eq!(markers.iter().next().unwrap().index, 2);
        }

        // Now delete `item_cc` (index 2, directly pointed to by the marker):
        // `may_have_unindexed` must flip to true, and a subsequent insert must
        // repair the marker and reset `may_have_unindexed` back to false.
        text.remove(2, 2).unwrap();
        assert_eq!(text.to_string(), "bb");
        {
            let store = doc.store.read().unwrap();
            let ty = &store.type_arena[text.0.id.unwrap()];
            assert!(
                ty.markers.as_ref().unwrap().may_have_unindexed(),
                "removing pointed item must set may_have_unindexed true"
            );
        }

        text.insert(2, "dd").unwrap();
        assert_eq!(text.to_string(), "bbdd");
        {
            let store = doc.store.read().unwrap();
            let ty = &store.type_arena[text.0.id.unwrap()];
            assert!(
                !ty.markers.as_ref().unwrap().may_have_unindexed(),
                "subsequent insert must repair markers and clear may_have_unindexed"
            );
        }
        assert_markers_match_linear_scan(&doc, &text);
    }

    #[test]
    #[cfg(not(loom))]
    fn replace_marker_simd_chunks_and_remainder_match_linear_scan() {
        let mut items = ItemSpace::default();
        let mut alloc_idx = |clock: u64| -> ItemIdx {
            items
                .alloc(Item {
                    id: Id::new(1, clock),
                    len: 2,
                    ..Item::default()
                })
                .unwrap()
        };

        let pool: Vec<ItemIdx> = (0..40u64).map(&mut alloc_idx).collect();
        let missing_ptr = Some(pool[38]);
        let replacement_ptr = Some(pool[39]);

        // Reference linear implementation for `replace_marker`.
        let reference_replace =
            |entries: &[(ItemRef, u64)], raw: ItemRef, new: ItemRef, shift: i64| -> Vec<(ItemRef, u64)> {
                let mut out: Vec<(ItemRef, u64)> = entries
                    .iter()
                    .copied()
                    .filter_map(|(ptr, idx)| {
                        if ptr == raw {
                            let updated = ((idx as i64) + shift).max(0) as u64;
                            (updated > 0 && new.is_some()).then_some((new, updated))
                        } else {
                            Some((ptr, idx))
                        }
                    })
                    .collect();
                out.sort_by_key(|&(_, idx)| idx);
                out
            };

        // Cover 6 full 4-wide chunks plus every remainder length 1, 2, 3, 0.
        for count in [25usize, 26, 27, 28] {
            let build_table = |duplicate_at: Option<(usize, usize)>| -> (MarkerList, Vec<(ItemRef, u64)>) {
                let mut ml = MarkerList::default();
                let mut ref_entries = Vec::with_capacity(count);
                for i in 0..count {
                    let slot_idx = match duplicate_at {
                        Some((src, dup)) if i == dup => src,
                        _ => i,
                    };
                    let ptr = Some(pool[slot_idx]);
                    let index = ((i + 1) * 10) as u64;
                    ml.push_raw_marker(SearchMarker::new(ptr, index));
                    ref_entries.push((ptr, index));
                }
                (ml, ref_entries)
            };

            let snapshot = |ml: &MarkerList| -> Vec<(ItemRef, u64)> { ml.iter().map(|m| (m.ptr, m.index)).collect() };

            // (a) Miss across all 4-wide chunks + remainder: untouched.
            let (mut ml, ref_entries) = build_table(None);
            ml.replace_marker(missing_ptr, replacement_ptr, -4, false);
            assert_eq!(snapshot(&ml), ref_entries);
            assert!(!ml.may_have_unindexed());

            // (b) Single hit inside a full 4-wide chunk (slot 7).
            let (mut ml, ref_entries) = build_table(None);
            let target = Some(pool[7]);
            ml.replace_marker(target, replacement_ptr, -25, true);
            assert_eq!(
                snapshot(&ml),
                reference_replace(&ref_entries, target, replacement_ptr, -25)
            );
            assert!(ml.indices.windows(2).all(|w| w[0] <= w[1]));
            assert!(!ml.may_have_unindexed());

            // (c) Single hit in the last slot (hits remainder for 25, 26, 27).
            let (mut ml, ref_entries) = build_table(None);
            let rem_target = Some(pool[count - 1]);
            ml.replace_marker(rem_target, replacement_ptr, -12, true);
            assert_eq!(
                snapshot(&ml),
                reference_replace(&ref_entries, rem_target, replacement_ptr, -12)
            );
            assert!(ml.indices.windows(2).all(|w| w[0] <= w[1]));

            // (d) Multiple hits: one at slot 0 (index 10 -> shifted by -10 to 0
            // and evicted!) and a duplicate in the last slot (remainder), with
            // `new_indexable = false` setting `may_have_unindexed = true`.
            let (mut ml, ref_entries) = build_table(Some((0, count - 1)));
            let multi_target = Some(pool[0]);
            ml.replace_marker(multi_target, replacement_ptr, -10, false);
            assert_eq!(
                snapshot(&ml),
                reference_replace(&ref_entries, multi_target, replacement_ptr, -10)
            );
            assert_eq!(ml.len(), count - 1, "index-0 marker must be evicted");
            assert!(ml.indices.windows(2).all(|w| w[0] <= w[1]));
            assert!(ml.may_have_unindexed());
        }
    }

    #[test]
    #[cfg(not(loom))]
    fn walk_right_and_left_across_mixed_live_deleted_and_format_items() {
        let doc = DocOptions::new().with_client_id(1).auto_gc(false).build();
        let mut text = doc.get_or_create_text("t").unwrap();
        text.insert(0, "aabbccddeeff").unwrap();
        let bold: TextAttributes = std::collections::BTreeMap::from([("bold".into(), Any::True)]);
        // Format "ccdd" bold -> inserts live Format items around it.
        text.format(4, 4, bold).unwrap();
        // Delete "bb" (indices 2..4) and "ee" (indices 6..8 after first delete)
        // with auto_gc(false) so tombstones remain interleaved in the list.
        text.remove(2, 2).unwrap();
        text.remove(6, 2).unwrap();
        assert_eq!(text.to_string(), "aaccddff");

        let store = doc.store.read().unwrap();
        let ty = &store.type_arena[text.0.id.unwrap()];
        let items = &store.type_arena.items;
        let total_len = ty.len;
        assert_eq!(total_len, 8);

        // Collect every item in the list along with its exact linear index.
        let mut chain: Vec<(ItemIdx, u64, bool, u64)> = Vec::new();
        let mut cur = ty.start;
        let mut offset = 0u64;
        while let Some(idx) = cur {
            let item = items.get(idx).unwrap();
            let indexable = item.indexable();
            let len = item.len();
            chain.push((idx, offset, indexable, len));
            if indexable {
                offset += len;
            }
            cur = item.right;
        }
        assert_eq!(offset, total_len);
        // Confirm we genuinely have live, deleted, AND format items in the
        // list.
        assert!(chain.iter().any(|&(id, _, _, _)| items.get(id).unwrap().deleted()));
        assert!(
            chain
                .iter()
                .any(|&(id, _, _, _)| matches!(items.get(id).unwrap().content, Content::Format(_)))
        );

        let offset_of = |ptr: ItemRef| -> u64 {
            let id = ptr.expect("walk must return Some");
            chain.iter().find(|&&(i, _, _, _)| i == id).expect("item in chain").1
        };

        // 1. Right-walk from `start` (`marker = None`) for every index
        //    `0..=total_len`.
        for target in 0..=total_len {
            let (ptr, idx) = MarkerList::walk(items, None, &ty.start, target);
            assert_eq!(idx, offset_of(ptr), "right-walk offset mismatch for target {target}");
            assert!(idx <= target);
            let item = items.get(ptr.unwrap()).unwrap();
            if idx < target && item.right.is_some() {
                assert!(item.indexable());
                assert!(idx + item.len() > target);
            }
        }

        // 2. Both right-walk AND left-walk starting from EVERY item in the list
        // (including live, deleted, and format items) to EVERY target
        // `0..=total_len`.
        for &(start_id, start_off, _, _) in &chain {
            for target in 0..=total_len {
                let (ptr, idx) = MarkerList::walk(items, Some((Some(start_id), start_off)), &ty.start, target);
                assert_eq!(
                    idx,
                    offset_of(ptr),
                    "walk offset mismatch from ({start_id:?}, {start_off}) to {target}"
                );
                assert!(idx <= target);
                let item = items.get(ptr.unwrap()).unwrap();
                if idx < target && item.right.is_some() {
                    assert!(item.indexable());
                    assert!(idx + item.len() > target);
                }
            }
        }
    }
}
