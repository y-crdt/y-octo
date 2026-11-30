mod client_blocks;

mod item_space;
use std::{collections::VecDeque, mem, ops::Range};

pub(crate) use client_blocks::{BlockKind, BlockRef, BlocksCursor, ChunkHint, ClientBlocks};
pub(crate) use item_space::{ItemIdx, ItemSpace, Moved};
use y_octo_core::{
    doc_kernel::{
        self, MergeSide, can_merge_items, check_direct_cycle, check_origin, cuts_live_item, decide_integrate_link,
        follows_in_list, needs_conflict_scan, parent_precedes_item, plan_delete_range_splits, plan_split_node,
    },
    id_order::MAX_IDS,
    pending::split_delete_range,
};

use super::*;
use crate::{
    doc::StateVector,
    sync::{Arc, RwLock, Weak},
};

pub type ChangedTypeRefs = HashMap<TypeIdx, Vec<SmolStr>>;

/// Compact changed-type set that keeps a single keyless `TypeIdx` inline with
/// zero `HashMap` access (the common case for single-text/array local edits)
/// and spills to `ChangedTypeRefs` on a second distinct type or any map key.
#[derive(Debug, Default)]
pub(crate) struct ChangedTypes {
    inline: Option<TypeIdx>,
    map: ChangedTypeRefs,
}

pub(crate) struct ChangedTypesIter<'a> {
    inline: std::option::Iter<'a, TypeIdx>,
    map: std::collections::hash_map::Iter<'a, TypeIdx, Vec<SmolStr>>,
}

impl<'a> Iterator for ChangedTypesIter<'a> {
    type Item = (&'a TypeIdx, &'a [SmolStr]);

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        if let Some(ty) = self.inline.next() {
            return Some((ty, &[]));
        }
        self.map.next().map(|(ty, keys)| (ty, keys.as_slice()))
    }
}

impl<'a> IntoIterator for &'a ChangedTypes {
    type Item = (&'a TypeIdx, &'a [SmolStr]);
    type IntoIter = ChangedTypesIter<'a>;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl ChangedTypes {
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.inline.is_none() && self.map.is_empty()
    }

    #[inline]
    pub fn len(&self) -> usize {
        if self.inline.is_some() { 1 } else { self.map.len() }
    }

    #[inline]
    #[allow(dead_code)]
    pub fn total_keys(&self) -> usize {
        if self.inline.is_some() {
            0
        } else {
            self.map.values().map(Vec::len).sum()
        }
    }

    #[inline]
    #[allow(dead_code)]
    pub fn capacity(&self) -> usize {
        self.map.capacity()
    }

    #[inline]
    #[allow(dead_code)]
    pub fn clear(&mut self) {
        self.inline = None;
        self.map.clear();
    }

    #[inline]
    pub fn insert(&mut self, ty: TypeIdx, sub: Option<SmolStr>) {
        if sub.is_none() && self.map.is_empty() && (self.inline.is_none() || self.inline == Some(ty)) {
            self.inline = Some(ty);
            return;
        }
        if let Some(prev) = self.inline.take() {
            self.map.entry(prev).or_default();
        }
        let vec = self.map.entry(ty).or_default();
        if let Some(sub) = sub {
            vec.push(sub);
        }
    }

    #[inline]
    pub fn clear_or_reset(&mut self, max_cap: usize) {
        self.inline = None;
        clear_or_reset_changed(&mut self.map, max_cap);
    }

    #[inline]
    #[allow(dead_code)]
    pub fn iter_types(&self) -> impl Iterator<Item = TypeIdx> + '_ {
        self.inline.into_iter().chain(self.map.keys().copied())
    }

    #[inline]
    #[allow(dead_code)]
    pub fn keys(&self) -> impl Iterator<Item = &TypeIdx> + '_ {
        self.inline.iter().chain(self.map.keys())
    }

    #[inline]
    pub fn iter(&self) -> ChangedTypesIter<'_> {
        ChangedTypesIter {
            inline: self.inline.iter(),
            map: self.map.iter(),
        }
    }

    #[allow(dead_code)]
    pub fn into_map(mut self) -> ChangedTypeRefs {
        if let Some(ty) = self.inline.take() {
            self.map.entry(ty).or_default();
        }
        self.map
    }
}

pub(crate) const COLLECTOR_REUSE_MAX_CAP: usize = 64;

pub(crate) fn clear_or_reset_changed(changed: &mut ChangedTypeRefs, max_cap: usize) {
    if changed.capacity() <= max_cap {
        changed.clear();
    } else {
        *changed = ChangedTypeRefs::default();
    }
}

pub(crate) fn clear_or_reset_vec<T>(vec: &mut Vec<T>, max_cap: usize) {
    if vec.capacity() <= max_cap {
        vec.clear();
    } else {
        drop(mem::take(vec));
    }
}

/// What one transaction changed, collected by the store's mutation paths.
#[derive(Debug, Default)]
pub(crate) struct Collector {
    /// changed item's parent, value is the parent's sub key if exists
    pub changed: ChangedTypes,
    /// Ranges deleted for the first time: the only ranges GC looks at.
    pub deleted: DeleteSet,
    /// Merge candidates besides `deleted` and the new structs: right halves
    /// of split structs, already deleted children of deleted types, and
    /// children replaced by GC structs.
    pub merges: Vec<Id>,
    /// Subdocument items integrated by this transaction, with their GUIDs.
    pub subdocs_added: Vec<(Id, String)>,
    /// GUIDs of subdocument items integrated before this transaction and
    /// deleted by it.
    pub subdocs_removed: Vec<String>,
}

impl Collector {
    pub fn is_empty(&self) -> bool {
        self.changed.is_empty()
            && self.deleted.is_empty()
            && self.merges.is_empty()
            && self.subdocs_added.is_empty()
            && self.subdocs_removed.is_empty()
    }
}

/// A type whose children [DocStore::delete_item_inner] is deleting.
struct DeleteFrame {
    ty: TypeIdx,
    /// next list item to visit
    cursor: ItemRef,
    /// map values left to visit, once the list is done
    map_values: Option<std::vec::IntoIter<ItemRef>>,
}

impl DeleteFrame {
    fn new(types: &TypeArena, ty: TypeIdx) -> Self {
        let cursor = types.get(ty).map(|ty| ty.start).unwrap_or_default();
        Self {
            ty,
            cursor,
            map_values: None,
        }
    }
}

#[derive(Debug, Clone, Copy)]
pub(crate) struct RemoteStepBudget {
    pub(crate) default_limit: usize,
    pub(crate) remaining: usize,
}

impl Default for RemoteStepBudget {
    fn default() -> Self {
        Self {
            default_limit: Doc::DEFAULT_MAX_REMOTE_INTEGRATION_STEPS,
            remaining: usize::MAX,
        }
    }
}

pub(crate) struct RemoteStepGuard<'a> {
    store: &'a mut DocStore,
    prev: usize,
}

impl<'a> RemoteStepGuard<'a> {
    #[inline]
    pub(crate) fn enter(store: &'a mut DocStore, budget: usize) -> Self {
        let prev = store.remote_steps.remaining;
        store.remote_steps.remaining = budget;
        Self { store, prev }
    }
}

impl std::ops::Deref for RemoteStepGuard<'_> {
    type Target = DocStore;

    #[inline]
    fn deref(&self) -> &DocStore {
        self.store
    }
}

impl std::ops::DerefMut for RemoteStepGuard<'_> {
    #[inline]
    fn deref_mut(&mut self) -> &mut DocStore {
        self.store
    }
}

impl Drop for RemoteStepGuard<'_> {
    #[inline]
    fn drop(&mut self) {
        self.store.remote_steps.remaining = self.prev;
    }
}

#[derive(Default, Debug)]
pub(crate) struct DocStore {
    client: Client,
    pub items: ClientMap<ClientBlocks>,
    /// No timeline of `items` holds more blocks than this: the blocks
    /// `add_node` and `split_node`, the two places a timeline grows, ever
    /// added to any of them. An edit that adds no more blocks than a timeline
    /// of that many has room for fits every timeline, and is not looked at
    /// further (`check_blocks`); past that, each timeline is asked. It stops
    /// at `u32::MAX`, the most blocks a timeline holds, and takes no room of
    /// its own beside `has_deleted_structs`.
    longest: u32,
    // Monotonic for integrated structs, including wire GC and ContentDeleted
    // that never pass through the ordinary delete collector.
    has_deleted_structs: bool,
    /// Monotonic: at least one `Content::Format` item has been integrated into
    /// this store.
    pub has_formatted_text: bool,

    // following fields are only used in memory
    /// Every type of the document: named roots, nested types, and
    /// preliminary types that are not inserted yet.
    pub type_arena: TypeArena,
    /// The named roots, by name.
    pub types: HashMap<String, TypeIdx>,
    pub pending: Option<Update>,
    pub last_optimized_state: StateVector,
    // local redo mapping, old id range -> recreated id range
    pub redone: RedoMap,
    /// What the running transaction changed; empty between transactions.
    pub collector: Collector,
    /// ID ranges garbage collection must keep, see
    /// [DocStore::set_retained]. Owned by the history layer.
    pub retained: DeleteSet,
    /// Whether commits garbage-collect deleted content.
    pub gc: bool,
    /// Without the `random` feature: local transactions are refused until the
    /// host sets a client ID, because none was assigned (a subdocument read
    /// from a document) or a remote update showed another replica using this
    /// one. See [Doc::client_required].
    pub client_required: bool,
    /// This is the private editing store of a preliminary subtree, see
    /// [DocStore::edit_type]: it never commits and holds no types of its own.
    pub(crate) staging: bool,
    /// Sequence number of the last commit.
    pub commit_seq: u64,
    /// Post-commit cursor of the last local unformatted `Text`/`XMLText`
    /// insert or single-unit remove: `(commit_seq, ty, end_char_index,
    /// item_idx)`. Valid only while `commit_seq == self.commit_seq`,
    /// guaranteeing zero intervening store mutations while keeping `YType` at
    /// 64 bytes.
    last_text_cursor: Option<(u64, TypeIdx, u64, ItemIdx)>,
    pub events: Arc<EventHub>,
    /// History stage of the commit pipeline.
    pub history_hook: Option<Box<dyn CommitHook>>,
    /// Remote update integration step budget (`remaining == usize::MAX` outside
    /// remote update integration).
    pub(crate) remote_steps: RemoteStepBudget,
    /// A smaller number of candidates than a conflict scan takes, to reach
    /// its refusal in tests.
    #[cfg(test)]
    pub(crate) scan_limit: Option<usize>,
}

pub(crate) type StoreRef = Arc<RwLock<DocStore>>;
pub(crate) type WeakStoreRef = Weak<RwLock<DocStore>>;

impl PartialEq for DocStore {
    fn eq(&self, other: &Self) -> bool {
        self.client == other.client
    }
}

/// What [`DocStore::integrate_wire_recoverable`] needs to hand back a wire
/// item the step budget refused: the parts integration rewrites (origins,
/// parent, a type's name) as they came, and the content once it leaves the
/// wire form. Built only on the cold retry path.
struct WireItemRecovery {
    origin_left_id: Option<Id>,
    origin_right_id: Option<Id>,
    parent: Option<WireParent>,
    parent_sub: Option<SmolStr>,
    orig_type_name: Option<String>,
    recovered_content: Option<Content>,
    recovered_wire: Option<WireStruct>,
}

impl WireItemRecovery {
    #[cold]
    #[inline(never)]
    fn capture(item: &WireItem) -> Self {
        Self {
            origin_left_id: item.origin_left_id,
            origin_right_id: item.origin_right_id,
            parent: item.parent.clone(),
            parent_sub: item.parent_sub.clone(),
            orig_type_name: match &item.content {
                WireContent::Type { name, .. } => name.clone(),
                _ => None,
            },
            recovered_content: None,
            recovered_wire: None,
        }
    }

    #[cold]
    #[inline(never)]
    fn wire_item(&mut self, id: Id, len: u64, content: WireContent, flags: u8) -> WireStruct {
        WireStruct::Item(Box::new(WireItem {
            id,
            len,
            origin_left_id: self.origin_left_id,
            origin_right_id: self.origin_right_id,
            parent: self.parent.take(),
            parent_sub: self.parent_sub.take(),
            content,
            flags,
        }))
    }

    /// The struct was refused before its content left the wire form.
    #[cold]
    #[inline(never)]
    fn stash_before_into_content(&mut self, id: Id, len: u64, content: WireContent, flags: u8) {
        self.recovered_wire = Some(self.wire_item(id, len, content, flags));
    }

    /// The struct was refused after its content was saved in
    /// `recovered_content`: turn it back into wire form while `type_arena`
    /// still holds a type it may carry.
    #[cold]
    #[inline(never)]
    fn finish_from_arena(&mut self, type_arena: &TypeArena, id: Id, len: u64, flags: u8) {
        let Some(content) = self.recovered_content.take() else {
            return;
        };
        if let Ok(content) = WireContent::from_owned_content(type_arena, content, self.orig_type_name.take()) {
            self.recovered_wire = Some(self.wire_item(id, len, content, flags));
        }
    }
}

impl DocStore {
    pub fn with_client(client: Client) -> Self {
        Self {
            client,
            ..Default::default()
        }
    }

    /// The private editing store of a preliminary subtree.
    pub(crate) fn staging() -> Self {
        Self {
            staging: true,
            ..Default::default()
        }
    }

    #[inline]
    pub(crate) fn default_remote_step_limit(&self) -> usize {
        self.remote_steps.default_limit
    }

    #[inline(always)]
    pub(crate) fn charge_remote_steps(&mut self, steps: usize) -> JwstCodecResult {
        let rem = self.remote_steps.remaining;
        if rem != usize::MAX {
            if rem < steps {
                self.remote_steps.remaining = 0;
                return Err(too_many_integration_steps());
            }
            self.remote_steps.remaining = rem - steps;
        }
        Ok(())
    }

    #[inline(always)]
    pub(crate) fn charge_remote_step(&mut self) -> JwstCodecResult {
        self.charge_remote_steps(1)
    }

    pub fn client(&self) -> Client {
        self.client
    }

    pub fn set_client(&mut self, client: Client) {
        self.client = client;
        self.client_required = false;
        self.last_text_cursor = None;
    }

    pub fn clients(&self) -> Vec<Client> {
        self.items.keys().cloned().collect()
    }

    #[cfg(feature = "debug")]
    pub fn total_nodes(&self) -> usize {
        self.items.values().map(|v| v.len()).sum()
    }

    #[cfg(feature = "debug")]
    pub fn total_delete_sets(&self) -> usize {
        Self::generate_delete_set(&self.items)
            .values()
            .map(|v| v.ranges_len())
            .sum()
    }

    #[cfg(feature = "debug")]
    pub fn total_types(&self) -> usize {
        self.types.len()
    }

    /// Types the store holds besides its named roots: nested, preliminary
    /// and retired ones.
    #[cfg(feature = "debug")]
    pub fn total_dangling_types(&self) -> usize {
        self.type_arena.len().saturating_sub(self.types.len())
    }

    #[cfg(feature = "debug")]
    pub fn total_pending_nodes(&self) -> usize {
        self.pending.as_ref().map(|p| p.structs.len()).unwrap_or(0)
    }

    pub fn get_state(&self, client: Client) -> Clock {
        self.items.get(&client).map_or(0, |blocks| blocks.end_clock())
    }

    pub fn get_state_vector(&self) -> StateVector {
        Self::items_as_state_vector(&self.items)
    }

    pub fn get_delete_sets(&self) -> DeleteSet {
        Self::generate_delete_set(&self.items)
    }

    fn items_as_state_vector(items: &ClientMap<ClientBlocks>) -> StateVector {
        let mut state = StateVector::with_capacity(items.len());
        for (&client, blocks) in items {
            if !blocks.is_empty() {
                state.insert(client, blocks.end_clock());
            }
        }
        state
    }

    pub fn add_node(&mut self, node: Node) -> JwstCodecResult {
        // refused before the client gets a timeline for it
        if node.len() == 0 {
            return Err(JwstCodecError::IncompleteDocument("zero-length struct".into()));
        }
        let blocks = self.items.entry(node.client()).or_default();
        blocks.append(
            BlockRef {
                clock: node.clock(),
                kind: node.kind,
            },
            node.len(),
        )?;
        self.longest = self.longest.saturating_add(1);
        self.has_deleted_structs |= node.deleted();
        Ok(())
    }

    /// Whether the timelines take the blocks an edit is about to add:
    /// `appended` at the end of the timeline of `client`, and one for every
    /// struct it cuts in two, each named by the first id of its right half
    /// (`splits`, where `None` is a cut the edit does not make; an id that
    /// starts a struct already, or that no item holds, cuts nothing, and an
    /// id named twice cuts once).
    ///
    /// An edit of several blocks asks here before its first: a full timeline
    /// refuses the whole edit and the document is as it was. A struct that
    /// is collected takes a block and no item, so the room of the item arena
    /// does not answer this.
    #[inline]
    pub(crate) fn check_blocks(&self, client: Client, appended: usize, splits: &[Option<Id>]) -> JwstCodecResult {
        if appended.checked_add(splits.len()).is_some_and(|n| self.blocks_fit(n)) {
            return Ok(());
        }
        self.check_blocks_exact(client, appended, splits)
    }

    /// Whether every timeline takes `blocks` more blocks, wherever an edit
    /// puts them: one of as many blocks as were ever added does.
    #[inline]
    pub(crate) fn blocks_fit(&self, blocks: usize) -> bool {
        (self.longest as usize)
            .checked_add(blocks)
            .is_some_and(|n| n <= ClientBlocks::limit())
    }

    #[cold]
    fn check_blocks_exact(&self, client: Client, appended: usize, splits: &[Option<Id>]) -> JwstCodecResult {
        let mut needed: Vec<(Client, usize)> = vec![(client, appended)];
        let mut cuts: Vec<Id> = Vec::with_capacity(splits.len());
        for id in splits.iter().flatten() {
            if cuts.contains(id) || !self.get_node(*id).is_some_and(|node| node.is_item() && node.id != *id) {
                continue;
            }
            cuts.push(*id);
            match needed.iter_mut().find(|(client, _)| *client == id.client) {
                Some((_, blocks)) => *blocks += 1,
                None => needed.push((id.client, 1)),
            }
        }
        for (client, blocks) in needed {
            match self.items.get(&client) {
                Some(timeline) => timeline.check_capacity(blocks)?,
                None => ClientBlocks::default().check_capacity(blocks)?,
            }
        }
        Ok(())
    }

    pub fn get_node_index(blocks: &ClientBlocks, clock: Clock) -> Option<usize> {
        blocks.find(clock)
    }

    pub fn create_item(
        &self,
        content: Content,
        left: ItemRef,
        right: ItemRef,
        parent: Option<TypeIdx>,
        parent_sub: Option<SmolStr>,
    ) -> Item {
        Item::new(
            &self.type_arena.items,
            Id::new(self.client(), self.get_state(self.client())),
            content,
            left,
            right,
            parent,
            parent_sub,
        )
    }

    pub fn get_node<I: Into<Id>>(&self, id: I) -> Option<Node> {
        self.get_node_with_idx(id).map(|(node, _)| node)
    }

    pub(crate) fn get_node_id(&self, id: Id) -> Option<Id> {
        let blocks = self.items.get(&id.client)?;
        Some(Id::new(id.client, blocks.clock_at(blocks.find(id.clock)?)))
    }

    pub fn get_node_with_idx<I: Into<Id>>(&self, id: I) -> Option<(Node, usize)> {
        let id = id.into();
        self.items.get(&id.client)?.find_node(id.client, id.clock)
    }

    pub(crate) fn split_node_at(
        &mut self,
        left: Node,
        pos: usize,
        diff: u64,
        track_merge: bool,
    ) -> JwstCodecResult<(Node, Node, usize)> {
        let left_idx = left.as_item().ok_or(JwstCodecError::ItemSplitNotSupport)?;
        // The timeline takes the split below, after the item is cut: refuse
        // here what it would refuse there, before the arena is asked for
        // room, so that a cut that is refused stays the first answer.
        if diff == 0 || diff >= left.len {
            return Err(JwstCodecError::ItemSplitNotSupport);
        }
        let split_steps = 1usize.saturating_add(
            self.type_arena
                .items
                .get(left_idx)
                .expect("stored item")
                .content
                .split_work_steps(left.len, diff),
        );
        self.charge_remote_steps(split_steps)?;
        if !self.blocks_fit(1)
            && self
                .items
                .get(&left.id.client)
                .ok_or(JwstCodecError::StructSequenceNotExists(left.id.client))?
                .is_full()
        {
            return Err(JwstCodecError::IncompleteDocument(TOO_MANY_STRUCTS.into()));
        }
        let items = &mut self.type_arena.items;
        items.check_capacity(1)?;
        let item = items.get_mut(left_idx).expect("stored item");
        debug_assert!(item.id == left.id && item.len == left.len);
        // Where the item is cut, and whether its right half takes its map
        // key, is `plan_split_node` of `y-octo-core`
        // (`DocKernel.plan_split_node_spec` in `proofs/`), which refuses the
        // cuts refused above once more, on the item itself.
        let Some(plan) = plan_split_node(
            core_id(item.id),
            item.len,
            diff,
            item.right.is_some(),
            item.parent.is_some(),
            item.parent_sub.is_some(),
        ) else {
            return Err(JwstCodecError::ItemSplitNotSupport);
        };
        let content = item.content.split_in_place_with_len(item.len, diff)?;
        let len = plan.right_len;
        item.len = diff;
        let id = Id::new(plan.right_id.client, plan.right_id.clock);
        let next = item.right;
        debug_assert_eq!(core_id(item.last_id()), plan.right_origin_left);
        let origin_left = Id::new(plan.right_origin_left.client, plan.right_origin_left.clock);
        let mut flags = item.flags;
        flags.set(item_flags::ITEM_HAS_LEFT_ID);
        let origin_right = match item.origin_right_id() {
            Some(r) => {
                flags.set(item_flags::ITEM_HAS_RIGHT_ID);
                r
            }
            None => {
                flags.clear(item_flags::ITEM_HAS_RIGHT_ID);
                Id::default()
            }
        };
        let right = Item {
            id,
            len,
            origin_left,
            origin_right,
            left: Some(left_idx),
            right: next,
            parent: item.parent,
            parent_sub: item.parent_sub.clone(),
            content,
            flags,
        };
        let update_key = if plan.update_map_winner {
            match (&right.parent, &right.parent_sub) {
                (Some(parent), Some(key)) => Some((*parent, key.clone())),
                _ => None,
            }
        } else {
            None
        };
        let right_idx = items.alloc(right)?;
        items.get_mut(left_idx).expect("left item").right = Some(right_idx);
        if let Some(next) = next {
            items.get_mut(next).expect("right neighbor").left = Some(right_idx);
        }
        if let Some((parent, key)) = update_key {
            self.type_arena[parent].map_set_tail(key, Some(right_idx));
        }
        let kind = if left.deleted() {
            BlockKind::DeletedItem(right_idx)
        } else {
            BlockKind::Item(right_idx)
        };
        let blocks = self.items.get_mut(&id.client).expect("stored client");
        blocks
            .split(pos, id.clock, kind)
            .expect("a split inside the block, checked above");
        self.longest = self.longest.saturating_add(1);
        if track_merge {
            self.collector.merges.push(id);
        }
        Ok((Node { len: diff, ..left }, Node { id, len, kind }, pos))
    }

    fn split_node_inner(&mut self, id: Id, diff: u64, track_merge: bool) -> JwstCodecResult<(Node, Node, usize)> {
        let blocks = self
            .items
            .get(&id.client)
            .ok_or(JwstCodecError::StructSequenceNotExists(id.client))?;
        let (left, pos) = blocks
            .find_node(id.client, id.clock)
            .ok_or(JwstCodecError::StructSequenceNotExists(id.client))?;
        self.split_node_at(left, pos, diff, track_merge)
    }

    pub fn split_node<I: Into<Id>>(&mut self, id: I, diff: u64) -> JwstCodecResult<(Node, Node)> {
        let (left, right, _) = self.split_node_inner(id.into(), diff, true)?;
        Ok((left, right))
    }

    pub(crate) fn split_node_untracked(&mut self, id: Id, diff: u64) -> JwstCodecResult<(Node, Node, usize)> {
        self.split_node_inner(id, diff, false)
    }

    pub fn split_at_and_get_right<I: Into<Id>>(&mut self, id: I) -> JwstCodecResult<Node> {
        let id = id.into();
        let (node, pos) = self
            .get_node_with_idx(id)
            .ok_or(JwstCodecError::StructSequenceNotExists(id.client))?;
        let offset = id.clock - node.clock();
        if offset != 0 && node.is_item() {
            Ok(self.split_node_at(node, pos, offset, true)?.1)
        } else {
            Ok(node)
        }
    }

    pub fn split_at_and_get_left<I: Into<Id>>(&mut self, id: I) -> JwstCodecResult<Node> {
        let id = id.into();
        let (node, pos) = self
            .get_node_with_idx(id)
            .ok_or(JwstCodecError::StructSequenceNotExists(id.client))?;
        let cut = id.clock - node.clock() + 1;
        if cut < node.len() && node.is_item() {
            Ok(self.split_node_at(node, pos, cut, true)?.0)
        } else {
            Ok(node)
        }
    }

    #[cfg(test)]
    pub fn self_check(&self) -> JwstCodecResult {
        let mut owned = HashSet::new();
        let timelines = std::iter::once(self).chain(self.type_arena.types().filter_map(|ty| ty.preliminary.as_deref()));
        for timeline in timelines {
            for (&client, blocks) in &timeline.items {
                for n in blocks.nodes(client) {
                    if let Some(idx) = n.as_item() {
                        let item = self
                            .type_arena
                            .items
                            .get(idx)
                            .ok_or(JwstCodecError::StructSequenceNotExists(client))?;
                        if item.id != n.id || item.len != n.len || item.deleted() != n.deleted() || !owned.insert(idx) {
                            return Err(JwstCodecError::StructSequenceInvalid {
                                client_id: client,
                                clock: n.clock(),
                            });
                        }
                    }
                }
            }
        }
        let check = |idx| {
            if owned.contains(&idx) {
                Ok(())
            } else {
                Err(JwstCodecError::IncompleteDocument(
                    "item slot has no timeline owner".into(),
                ))
            }
        };
        for (idx, item) in self.type_arena.items.live() {
            check(idx)?;
            for link in [item.left, item.right].into_iter().flatten() {
                check(link)?;
            }
        }
        for ty in self.type_arena.types() {
            for link in [ty.start, ty.carrier_ref()]
                .into_iter()
                .flatten()
                .chain(ty.map_iter().filter_map(|(_, link)| *link))
                .chain(
                    ty.markers
                        .iter()
                        .flat_map(|markers| markers.iter().filter_map(|marker| marker.ptr)),
                )
            {
                check(link)?;
            }
            for (_, chain) in ty.map_chains() {
                if let Some(head) = chain.head {
                    check(head)?;
                    if self.type_arena.items.get(head).is_none_or(|item| item.left.is_some()) {
                        return Err(JwstCodecError::IncompleteDocument(
                            "map chain head has left neighbor".into(),
                        ));
                    }
                }
                if let Some(tail) = chain.tail {
                    check(tail)?;
                    if self.type_arena.items.get(tail).is_none_or(|item| item.right.is_some()) {
                        return Err(JwstCodecError::IncompleteDocument(
                            "map chain tail has right neighbor".into(),
                        ));
                    }
                }
                if chain.head != self.head(chain.tail) {
                    return Err(JwstCodecError::IncompleteDocument(
                        "map chain head/tail mismatch".into(),
                    ));
                }
            }
        }
        Ok(())
    }

    // only for creating named type
    pub fn get_or_create_type(&mut self, name: &str) -> JwstCodecResult<TypeIdx> {
        if let Some(ty) = self.types.get(name) {
            return Ok(*ty);
        }

        let ty = self
            .type_arena
            .alloc(YType::new_root(YTypeKind::Unknown, None, name.to_string()))?;
        self.types.insert(name.to_string(), ty);
        Ok(ty)
    }

    /// Resolve the wire origins and parent before materializing content.
    fn repair_wire(
        &mut self,
        id: Id,
        origin_left_id: &mut Option<Id>,
        origin_right_id: &mut Option<Id>,
        parent: Option<WireParent>,
        parent_sub: &mut Option<SmolStr>,
        offset: u64,
    ) -> JwstCodecResult<(ItemRef, ItemRef, Option<TypeIdx>)> {
        // Same-client origins are never deferred by the update iterator, which
        // assumes they precede the item; an item cannot anchor to a struct
        // created at or after itself (as `ReadDoc` checks): `check_origin` of
        // `y-octo-core`, the check `YataStoreCore::integrate` runs.
        let cid = core_id(id);
        for origin in [*origin_left_id, *origin_right_id] {
            if check_origin(cid, origin.map(core_id)).is_err() {
                return Err(JwstCodecError::InvalidParent);
            }
        }

        let mut left: ItemRef = None;
        if let Some(left_id) = *origin_left_id {
            if let Some(left_ref) = self.split_at_and_get_left(left_id)?.as_item() {
                *origin_left_id = self.type_arena.items.get(left_ref).map(|left| left.last_id());
                left = Some(left_ref);
            } else {
                *origin_left_id = None;
            }
        }

        let mut right: ItemRef = None;
        if let Some(right_id) = *origin_right_id {
            if let Some(right_ref) = self.split_at_and_get_right(right_id)?.as_item() {
                *origin_right_id = self.type_arena.items.get(right_ref).map(|right| right.id);
                right = Some(right_ref);
            } else {
                *origin_right_id = None;
            }
        }

        let resolved_parent = match &parent {
            // root level named type
            // doc.get_or_create_text("content");
            //                         ^^^^^^^ WireParent::Root("content")
            Some(WireParent::Root(str)) => {
                if !self.types.contains_key(str.as_str()) {
                    self.type_arena.items.check_capacity(1 + usize::from(offset > 0))?;
                }
                Some(self.get_or_create_type(str)?)
            }
            // type as item
            // let text = doc.create_text();
            // let mut map = doc.get_or_create_map("content");
            // map.insert("p1", text);
            //
            // Item { id: (1, 0), content: Content::Type(_) }
            //        ^^ WireParent::Item((1, 0))
            // A same-client parent at or after the item cannot have been
            // created before it. Only a partially integrated item (offset > 0)
            // could find such a struct in the store, possibly its own prefix;
            // treat the parent as missing, like any parent not yet integrated,
            // so the item is kept as a GC range instead of being linked.
            Some(WireParent::Item(parent_id)) if !parent_precedes_item(cid, core_id(*parent_id)) => None,
            Some(WireParent::Item(parent_id)) => {
                // Only an integrated carrier can back a stored parent identity.
                // The update iterator defers missing cross-client dependencies.
                self.get_node(*parent_id).and_then(|node| {
                    let carrier = node.as_item();
                    match &self.type_arena.items.get(carrier?)?.content {
                        Content::Type(ty) => Some(*ty),
                        _ => None,
                    }
                })
            }
            // no item.parent, borrow left.parent or right.parent
            None => {
                if let Some(left_item) = left.and_then(|i| self.type_arena.items.get(i)) {
                    *parent_sub = left_item.parent_sub.clone();
                    left_item.parent
                } else if let Some(right_item) = right.and_then(|i| self.type_arena.items.get(i)) {
                    *parent_sub = right_item.parent_sub.clone();
                    right_item.parent
                } else {
                    None
                }
            }
        };

        Ok((left, right, resolved_parent))
    }

    pub(crate) fn integrate_wire_item(&mut self, wire: WireItem, offset: u64) -> JwstCodecResult {
        self.charge_remote_step()?;
        self.integrate_wire_item_inner(wire, offset, None)
    }

    /// The one integration of a wire item, for [`Self::integrate_wire_item`]
    /// and [`Self::integrate_wire_recoverable`]. With `recovery`, a refusal
    /// for the step budget leaves the untouched struct in
    /// `recovery.recovered_wire` so the caller can retry it later.
    ///
    /// The recovery state lives in the cold caller's frame and is reached
    /// through the one pointer: this frame, inlined into the hot loop, holds
    /// no copies of the struct's origins, parent or content.
    #[inline(always)]
    fn integrate_wire_item_inner(
        &mut self,
        wire: WireItem,
        offset: u64,
        mut recovery: Option<&mut WireItemRecovery>,
    ) -> JwstCodecResult {
        let WireItem {
            id,
            len,
            mut origin_left_id,
            mut origin_right_id,
            parent,
            mut parent_sub,
            content,
            flags,
        } = wire;
        // Every type this struct adds, its own and the root it may name for
        // the first time, fits or none is added: a root is not left behind
        // for a type that found no slot.
        let new_root = matches!(&parent, Some(WireParent::Root(name)) if !self.types.contains_key(name.as_str()));
        let new_type = matches!(content, WireContent::Type { .. });
        self.type_arena
            .check_capacity(usize::from(new_root) + usize::from(new_type))?;
        if len <= offset {
            return Err(JwstCodecError::IncompleteDocument("zero-length struct".into()));
        }
        // Every block this struct adds fits or none is added: its own (as an
        // item, or as a collected range when its parent is gone) and one for
        // each struct `repair_wire` and `integrate_item` cut at its origins and
        // at the end of the part of it the store holds. A root is not left
        // behind either for a struct that found no block.
        self.check_blocks(
            id.client,
            1,
            &[
                origin_left_id.map(|left| Id::new(left.client, left.clock.saturating_add(1))),
                origin_right_id,
                (offset > 0).then(|| id + offset),
            ],
        )?;
        let (left, right, resolved_parent) = match self.repair_wire(
            id,
            &mut origin_left_id,
            &mut origin_right_id,
            parent,
            &mut parent_sub,
            offset,
        ) {
            Ok(repaired) => repaired,
            Err(err) => {
                if let Some(rec) = recovery
                    && refused_for_step_budget(&err)
                {
                    rec.stash_before_into_content(id, len, content, flags);
                }
                return Err(err);
            }
        };

        // A type decoded from the wire enters the arena with its carrier and
        // leaves it again unless that carrier ends up in the store: nothing
        // else can refer to the new slot before then.
        let types_before = self.type_arena.len();
        let content = content.into_content(&mut self.type_arena)?;
        let child = matches!(&content, Content::Type(_));

        let mut item_flags: ItemFlag = flags.into();
        let origin_left = match origin_left_id {
            Some(l) => {
                item_flags.set(item_flags::ITEM_HAS_LEFT_ID);
                l
            }
            None => {
                item_flags.clear(item_flags::ITEM_HAS_LEFT_ID);
                Id::default()
            }
        };
        let origin_right = match origin_right_id {
            Some(r) => {
                item_flags.set(item_flags::ITEM_HAS_RIGHT_ID);
                r
            }
            None => {
                item_flags.clear(item_flags::ITEM_HAS_RIGHT_ID);
                Id::default()
            }
        };
        let item = Item {
            id,
            len,
            origin_left,
            origin_right,
            left,
            right,
            parent: resolved_parent,
            parent_sub,
            content,
            flags: item_flags,
        };
        let result = self.integrate_item_inner(
            item,
            offset,
            None,
            recovery.as_deref_mut().map(|rec| &mut rec.recovered_content),
        );
        if let Err(err) = &result
            && let Some(rec) = recovery
            && refused_for_step_budget(err)
        {
            // before the rollback: a type's content is read from the arena
            rec.finish_from_arena(&self.type_arena, id, len, flags);
        }
        if child && !matches!(result, Ok(Some(_))) {
            self.type_arena.rollback(types_before);
        }
        result.map(|_| ())
    }

    pub(crate) fn integrate_wire(&mut self, wire: WireStruct, offset: u64) -> JwstCodecResult {
        let wire = match wire {
            WireStruct::Gc { id, len } => {
                let len = len
                    .checked_sub(offset)
                    .filter(|&n| n > 0)
                    .ok_or_else(|| JwstCodecError::IncompleteDocument("zero-length struct".into()))?;
                self.charge_remote_step()?;
                return self.add_node(Node::new_gc(id + offset, len));
            }
            WireStruct::Skip { id, len } => {
                self.charge_remote_step()?;
                return self.add_node(Node::new_skip(id, len));
            }
            WireStruct::Item(wire) => *wire,
        };
        self.integrate_wire_item(wire, offset)
    }

    /// Cold retry-only integration entry that returns the untouched
    /// [`WireStruct`] on step-budget exhaustion without cloning payloads.
    #[cold]
    #[inline(never)]
    pub(crate) fn integrate_wire_recoverable(
        &mut self,
        wire: WireStruct,
        offset: u64,
    ) -> Result<(), (JwstCodecError, Option<WireStruct>)> {
        let wire_box = match wire {
            WireStruct::Gc { id, len } => {
                let Some(rem_len) = len.checked_sub(offset).filter(|&n| n > 0) else {
                    return Err((JwstCodecError::IncompleteDocument("zero-length struct".into()), None));
                };
                if let Err(err) = self.charge_remote_step() {
                    return Err((err, Some(WireStruct::Gc { id, len })));
                }
                return self
                    .add_node(Node::new_gc(id + offset, rem_len))
                    .map_err(|err| (err, None));
            }
            WireStruct::Skip { id, len } => {
                if let Err(err) = self.charge_remote_step() {
                    return Err((err, Some(WireStruct::Skip { id, len })));
                }
                return self.add_node(Node::new_skip(id, len)).map_err(|err| (err, None));
            }
            WireStruct::Item(wire_box) => {
                if let Err(err) = self.charge_remote_step() {
                    return Err((err, Some(WireStruct::Item(wire_box))));
                }
                wire_box
            }
        };
        let mut rec = WireItemRecovery::capture(&wire_box);
        self.integrate_wire_item_inner(*wire_box, offset, Some(&mut rec))
            .map_err(|err| (err, rec.recovered_wire))
    }

    /// Whether the store may refuse a struct or a deletion of `update` for
    /// room ([refused_for_room]).
    ///
    /// One struct asks for no more than two types (its own and a root it is
    /// the first to name), four blocks and four items (itself, and a cut at
    /// each of its origins and at the end of the part of it the store
    /// holds), and its conflict scan walks items the arena holds, each once.
    /// One deletion asks for a block and an item at each of its two ends. A
    /// store with that much to spare for every struct and deletion of
    /// `update` refuses none of them for room.
    pub(crate) fn short_of_room_for(&self, update: &Update) -> bool {
        let structs: usize = update.structs.values().map(VecDeque::len).sum();
        let deletions: usize = update.delete_set.clients.values().map(OrderRange::ranges_len).sum();
        let types = structs.saturating_mul(2);
        let items = structs.saturating_mul(4).saturating_add(deletions.saturating_mul(2));
        #[cfg(test)]
        let candidates = self.scan_limit.map_or(MAX_IDS, |limit| limit.min(MAX_IDS));
        #[cfg(not(test))]
        let candidates = MAX_IDS;
        !(self.type_arena.check_capacity(types).is_ok()
            && self.blocks_fit(items)
            && self.type_arena.items.fits_within(items, candidates))
    }

    #[cold]
    #[inline(never)]
    fn save_item_content(slot: Option<&mut Option<Content>>, this: &mut Item) {
        if let Some(slot) = slot {
            *slot = Some(std::mem::replace(&mut this.content, Content::Deleted(0)));
        }
    }

    #[inline(always)]
    pub fn integrate_item(&mut self, this: Item, offset: u64, parent: Option<TypeIdx>) -> JwstCodecResult<ItemRef> {
        self.integrate_item_inner(this, offset, parent, None)
    }

    fn integrate_item_inner(
        &mut self,
        mut this: Item,
        offset: u64,
        parent: Option<TypeIdx>,
        recover_content: Option<&mut Option<Content>>,
    ) -> JwstCodecResult<ItemRef> {
        if this.len() <= offset {
            return Err(JwstCodecError::IncompleteDocument("zero-length struct".into()));
        }
        let rem_len = this.len - offset;
        if offset > 0 {
            this.id.clock += offset;
            let left_node = match self.split_at_and_get_left(Id::new(this.id.client, this.id.clock - 1)) {
                Ok(node) => node,
                Err(err) => {
                    Self::save_item_content(recover_content, &mut this);
                    return Err(err);
                }
            };
            if let Some(left_ref) = left_node.as_item() {
                // The integrated prefix of this item becomes its left
                // neighbor. In honest updates it is the same item, so
                // it lives in the same list; a byzantine update can
                // claim another container for the remainder, which
                // would splice two lists together (or delete the
                // parent's own carrier as the "previous map value").
                if let Some(left) = self.type_arena.items.get(left_ref)
                    && !Self::same_container(left, &this)
                {
                    return Err(JwstCodecError::InvalidParent);
                }
                this.set_origin_left_id(self.type_arena.items.get(left_ref).map(|left| left.last_id()));
                this.left = Some(left_ref);
            }
            if let Err(err) = self.charge_remote_steps(this.content.split_work_steps(this.len, offset)) {
                Self::save_item_content(recover_content, &mut this);
                return Err(err);
            }
        }

        if let Some(ty) = &this.parent {
            // Corrupt updates may nest a type into itself or one of its
            // own descendants. Deleting or collecting the items of
            // such cyclic types would never end, so reject the cycle
            // here instead.
            if let Content::Type(inner) = &this.content {
                if check_direct_cycle(inner.raw(), ty.raw()) {
                    return Err(JwstCodecError::InvalidParent);
                }
                // An update can claim any stored type as the parent,
                // so walk its ancestors. Local callers insert a type
                // they checked before (`check_insertable`) and can
                // only create direct loops, checked above.
                if parent.is_none() {
                    match self
                        .type_arena
                        .is_above_budgeted(*inner, *ty, &mut self.remote_steps.remaining)
                    {
                        Ok(true) => return Err(JwstCodecError::InvalidParent),
                        Ok(false) => {}
                        Err(err) => {
                            Self::save_item_content(recover_content, &mut this);
                            return Err(err);
                        }
                    }
                }
            }
        }

        let parent = parent.or(this.parent);

        let parent = parent.and_then(|parent| {
            let ty = self.type_arena.get(parent)?;
            let deleted = match ty.carrier(&self.type_arena.items) {
                Carrier::Live(item) => item.deleted(),
                // Named roots and private staging roots have no
                // carrier.
                Carrier::Unset if ty.root_name().is_some() || ty.is_preliminary() => false,
                // Collection either replaced the containing item or
                // dropped its type content.
                _ => return None,
            };
            Some((parent, deleted))
        });

        if let (Some(ty), Some((parent, parent_deleted))) = (this.parent, parent) {
            // Neighbors resolved from origins must share this item's
            // list; otherwise linking would cross containers.
            for neighbor in [&this.left, &this.right] {
                if let Some(neighbor) = neighbor.and_then(|i| self.type_arena.items.get(i))
                    && !Self::same_container(neighbor, &this)
                {
                    return Err(JwstCodecError::InvalidParent);
                }
            }
            let publish_child = self.type_arena[parent].published;
            let is_format = matches!(this.content, Content::Format(_));
            let mut left = this.left;
            let right = this.right;

            // Other items may sit between the two neighbours unless they
            // touch (`needs_conflict_scan` of `y-octo-core`, which
            // `YataStoreCore` runs too): the right one follows the left one,
            // or is the first item when there is no left one.
            let slot = |link: ItemRef| link.map(ItemIdx::core_slot);
            let needs_scan = match left {
                Some(left) => match self.type_arena.items.get(left) {
                    Some(left) => needs_conflict_scan(true, slot(left.right), slot(right), None),
                    None => false,
                },
                None => match right.and_then(|i| self.type_arena.items.get(i)) {
                    Some(r) => needs_conflict_scan(false, None, slot(right), slot(r.left)),
                    None => needs_conflict_scan(false, None, None, None),
                },
            };

            // conflicts
            if needs_scan {
                // set the first conflicting item
                let conflict = if let Some(left) = left.and_then(|i| self.type_arena.items.get(i)) {
                    left.right
                } else if let Some(parent_sub) = &this.parent_sub {
                    self.type_arena[parent].map_head(parent_sub)
                } else {
                    self.type_arena[parent].start
                };

                // The scan fails only when the list of its candidates is
                // full or the remote step budget is exhausted; nothing of this
                // item is linked yet, as when the timeline or the arena refuse
                // it below.
                let (new_left, scanned_steps) = match scan_conflict_left(
                    self.candidates_limit(),
                    ConflictItem {
                        id: this.id,
                        origin_left: this.origin_left_id(),
                        origin_right: this.origin_right_id(),
                    },
                    left,
                    conflict,
                    right,
                    |item| {
                        self.type_arena.items.get(*item).map(|item| ConflictItem {
                            id: item.id,
                            origin_left: item.origin_left_id(),
                            origin_right: item.origin_right_id(),
                        })
                    },
                    |item| self.type_arena.items.get(*item).and_then(|item| item.right),
                    |id| self.get_node_id(id),
                ) {
                    Ok(res) => res,
                    Err(err) => {
                        Self::save_item_content(recover_content, &mut this);
                        return Err(err);
                    }
                };
                if self.remote_steps.remaining != usize::MAX {
                    self.remote_steps.remaining = self.remote_steps.remaining.saturating_sub(scanned_steps);
                }
                left = new_left;
            }

            let right = if let Some(left) = left {
                self.type_arena.items.get(left).expect("left neighbor").right
            } else if let Some(ref key) = this.parent_sub {
                self.type_arena[parent].map_head(key)
            } else {
                self.type_arena[parent].start
            };
            this.left = left;
            this.right = right;
            let id = this.id;
            let len = rem_len;
            let key = this.parent_sub.clone();
            let child = if let Content::Type(child) = this.content {
                Some(child)
            } else {
                None
            };
            let deleted = this.deleted();
            let countable = this.countable();
            let new_subdoc = match &this.content {
                Content::Doc(doc) => Some(doc.guid.clone()),
                _ => None,
            };
            // What linking the item does besides making it the neighbour
            // of its neighbours is `decide_integrate_link` of `y-octo-core`:
            // the first item of a list, the last value of a map key (the
            // one before it is deleted), an item that is deleted as it is
            // linked, the length of its list.
            let plan = decide_integrate_link(
                left.is_some(),
                right.is_some(),
                key.is_some(),
                parent_deleted,
                countable,
            );
            if let (true, Some(left)) = (plan.delete_prev_map_winner, left)
                && let Err(err) = self.precharge_delete_item(left)
            {
                Self::save_item_content(recover_content, &mut this);
                return Err(err);
            }
            if len == 0 {
                return Err(JwstCodecError::IncompleteDocument("zero-length struct".into()));
            }
            self.check_append(id, len)?;
            self.type_arena.items.check_capacity(1)?;
            let prepared = if let Some(child_ty) = child
                && self.type_arena[child_ty].preliminary.is_some()
            {
                Some(self.prepare_preliminary(child_ty, id, len)?)
            } else {
                None
            };
            // Only split `this.content` after every step-budget and capacity
            // check has passed, so a step-budget refusal returns `this.content`
            // intact without cloning.
            if offset > 0 {
                let right_content = this.content.split_in_place_with_len(this.len, offset)?;
                this.replace_content_with_len(right_content, len);
            }
            let idx = match self.items.entry(id.client) {
                std::collections::hash_map::Entry::Occupied(mut entry) => {
                    let blocks = entry.get_mut();
                    blocks.check_append(id.clock, len)?;
                    let idx = self.type_arena.items.alloc(this)?;
                    let kind = if deleted {
                        BlockKind::DeletedItem(idx)
                    } else {
                        BlockKind::Item(idx)
                    };
                    blocks.append(BlockRef { clock: id.clock, kind }, len)?;
                    idx
                }
                std::collections::hash_map::Entry::Vacant(entry) => {
                    let mut blocks = ClientBlocks::default();
                    blocks.check_append(id.clock, len)?;
                    let idx = self.type_arena.items.alloc(this)?;
                    let kind = if deleted {
                        BlockKind::DeletedItem(idx)
                    } else {
                        BlockKind::Item(idx)
                    };
                    blocks.append(BlockRef { clock: id.clock, kind }, len)?;
                    entry.insert(blocks);
                    idx
                }
            };
            self.longest = self.longest.saturating_add(1);
            self.has_deleted_structs |= deleted;
            if is_format {
                self.type_arena[parent].has_formatting = true;
                self.has_formatted_text = true;
            }
            if let Some(left) = left {
                self.type_arena.items.get_mut(left).expect("left neighbor").right = Some(idx);
            }
            if plan.set_list_start {
                self.type_arena[parent].start = Some(idx);
            }
            if let Some(right) = right {
                self.type_arena.items.get_mut(right).expect("right neighbor").left = Some(idx);
            }
            if let Some(key) = &key {
                self.type_arena[parent].map_insert_link(key.clone(), Some(idx), left.is_some(), right.is_some());
            }
            if let (true, Some(left)) = (plan.delete_prev_map_winner, left) {
                self.delete_item(left, Some(parent));
            }
            if let Some(child) = child {
                self.type_arena[child].attach(Some(idx), Some(parent));
                if publish_child {
                    self.type_arena[child].published = true;
                }
            }
            if let Some(guid) = new_subdoc {
                self.collector.subdocs_added.push((id, guid));
            }
            if plan.delete_self {
                self.delete_item(idx, Some(parent));
            } else if plan.add_list_len {
                self.type_arena[parent].len += len;
            }
            self.collector.changed.insert(ty, key);
            if let Some(prepared) = prepared {
                prepared.mount(self)?;
            }
            Ok(Some(idx))
        } else {
            self.add_node(Node::new_gc(this.id, rem_len))?;
            Ok(None)
        }
    }

    fn check_append(&self, id: Id, len: u64) -> JwstCodecResult {
        match self.items.get(&id.client) {
            Some(blocks) => blocks.check_append(id.clock, len),
            // the first block of a client: what an empty timeline takes
            None => ClientBlocks::default().check_append(id.clock, len),
        }
    }

    #[cfg(test)]
    fn head(&self, mut cursor: ItemRef) -> ItemRef {
        while let Some(left) = cursor
            .and_then(|i| self.type_arena.items.get(i))
            .and_then(|item| item.left)
        {
            cursor = Some(left);
        }
        cursor
    }

    /// How many candidates a conflict scan of this store takes.
    #[inline]
    fn candidates_limit(&self) -> ScanLimit {
        #[cfg(test)]
        {
            ScanLimit {
                candidates: self.scan_limit,
                step_budget: self.remote_steps.remaining,
            }
        }
        #[cfg(not(test))]
        {
            ScanLimit {
                step_budget: self.remote_steps.remaining,
            }
        }
    }

    /// Whether two items are in the same list: the same parent type and, for
    /// map entries, the same key. An item whose parent was not resolved is
    /// collected instead of linked, so it matches anything
    /// (`same_container` of `y-octo-core`).
    #[inline]
    fn same_container(other: &Item, this: &Item) -> bool {
        doc_kernel::same_container(
            other.parent.map(TypeIdx::raw),
            this.parent.map(TypeIdx::raw),
            other.parent_sub == this.parent_sub,
        )
    }

    /// What `can_merge_items` of `y-octo-core` reads of an item.
    #[inline]
    fn merge_side(item: &Item) -> MergeSide {
        MergeSide {
            id: core_id(item.id),
            len: item.len,
            origin_left: item.origin_left_id().map(core_id),
            origin_right: item.origin_right_id().map(core_id),
            left: item.left.map(ItemIdx::core_slot),
            right: item.right.map(ItemIdx::core_slot),
        }
    }

    /// Read-only pre-charge for [`Self::delete_item_inner`] when `idx` carries
    /// a live nested type subtree, charging one remote step per descendant
    /// before any state mutation so budget exhaustion never leaves a partially
    /// deleted subtree. Borrows map iterators directly from `type_arena` so
    /// even huge maps incur zero per-key heap allocation before cutting off.
    fn precharge_delete_item(&mut self, idx: ItemIdx) -> JwstCodecResult {
        if self.remote_steps.remaining == usize::MAX {
            return Ok(());
        }
        let type_arena = &self.type_arena;
        let rem = &mut self.remote_steps.remaining;
        let Some(item) = type_arena.items.get(idx) else {
            return Ok(());
        };
        if item.deleted() {
            return Ok(());
        }
        let Content::Type(root_ty) = item.content else {
            return Ok(());
        };
        let mut stack = vec![(type_arena[root_ty].start, type_arena[root_ty].map_chain_values())];
        while let Some((cursor, map_values)) = stack.last_mut() {
            let next = if let Some(cur) = *cursor {
                *cursor = type_arena.items.get(cur).expect("child").right;
                Some(cur)
            } else if let Some(iter) = map_values.as_mut() {
                iter.next().and_then(|chain| chain.tail)
            } else {
                None
            };
            let Some(child) = next else {
                stack.pop();
                continue;
            };
            if *rem == 0 {
                return Err(too_many_integration_steps());
            }
            *rem -= 1;
            let child_item = type_arena.items.get(child).expect("child");
            if !child_item.deleted()
                && let Content::Type(nested) = child_item.content
            {
                stack.push((type_arena[nested].start, type_arena[nested].map_chain_values()));
            }
        }
        Ok(())
    }

    pub fn delete_item(&mut self, idx: ItemIdx, parent: Option<TypeIdx>) {
        self.delete_item_inner(idx, parent, None);
    }

    pub(crate) fn delete_item_at_pos(&mut self, idx: ItemIdx, parent: Option<TypeIdx>, block_pos: usize) {
        self.delete_item_inner(idx, parent, Some(block_pos));
    }

    fn delete_item_inner(&mut self, idx: ItemIdx, parent: Option<TypeIdx>, known_pos: Option<usize>) {
        let Some((id, len, nested)) = self.delete_one_at_pos(idx, parent, known_pos) else {
            return;
        };
        self.collector.deleted.add(id.client, id.clock, len);
        if let Some(ty) = nested {
            let mut deleted = HashMap::new();
            self.delete_subtree(ty, &mut deleted);
            self.add_deleted(deleted);
        }
    }

    fn add_deleted(&mut self, ranges: HashMap<Client, Vec<Range<u64>>>) {
        for (client, ranges) in ranges {
            self.collector.deleted.batch_add_ranges(client, ranges);
        }
    }

    fn delete_subtree(&mut self, ty: TypeIdx, deleted: &mut HashMap<Client, Vec<Range<Clock>>>) {
        let mut stack = vec![DeleteFrame::new(&self.type_arena, ty)];
        while let Some(frame) = stack.last_mut() {
            let ty = frame.ty;
            let next = if let Some(cursor) = frame.cursor {
                frame.cursor = self.type_arena.items.get(cursor).expect("child").right;
                Some(cursor)
            } else {
                frame
                    .map_values
                    .get_or_insert_with(|| {
                        self.type_arena[ty]
                            .map_values()
                            .copied()
                            .collect::<Vec<_>>()
                            .into_iter()
                    })
                    .next()
                    .flatten()
            };
            let Some(child) = next else {
                stack.pop();
                continue;
            };
            let item = self.type_arena.items.get(child).expect("child");
            if item.deleted() {
                self.collector.merges.push(item.id);
            } else if let Some((id, len, nested)) = self.delete_one(child, Some(ty)) {
                deleted.entry(id.client).or_default().push(id.clock..id.clock + len);
                if let Some(nested) = nested {
                    stack.push(DeleteFrame::new(&self.type_arena, nested));
                }
            }
        }
    }

    fn delete_one(&mut self, idx: ItemIdx, parent: Option<TypeIdx>) -> Option<(Id, Clock, Option<TypeIdx>)> {
        self.delete_one_at_pos(idx, parent, None)
    }

    fn delete_one_at_pos(
        &mut self,
        idx: ItemIdx,
        parent: Option<TypeIdx>,
        known_pos: Option<usize>,
    ) -> Option<(Id, Clock, Option<TypeIdx>)> {
        let item = self.type_arena.items.get_mut(idx).expect("stored item");
        if !item.delete() {
            return None;
        }
        let id = item.id;
        let len = item.len;
        let blocks = self.items.get_mut(&id.client).expect("stored client");
        let pos = match known_pos {
            Some(pos) => pos,
            None => blocks.find(id.clock).expect("stored clock"),
        };
        debug_assert_eq!(blocks.clock_at(pos), id.clock);
        debug_assert!(matches!(blocks.kind_at(pos), BlockKind::Item(i) | BlockKind::DeletedItem(i) if i == idx));
        blocks.mark_deleted(pos).expect("the block of an item");
        self.has_deleted_structs = true;
        let owner = item.parent;
        let visible = item.parent_sub.is_none() && item.countable();
        if let Some(owner) = owner {
            self.collector.changed.insert(owner, item.parent_sub.clone());
        }
        let nested = match &item.content {
            Content::Type(ty) => Some(*ty),
            Content::Doc(doc) => {
                let guid = &doc.guid;
                if let Some(pos) = self.collector.subdocs_added.iter().position(|(old, _)| *old == id) {
                    self.collector.subdocs_added.swap_remove(pos);
                } else {
                    self.collector.subdocs_removed.push(guid.clone());
                }
                None
            }
            _ => None,
        };
        if let Some(ty) = parent.or(owner) {
            let container = &mut self.type_arena[ty];
            if visible && container.len != 0 {
                container.len -= len;
            }
            if let Some(markers) = &mut container.markers {
                markers.mark_item_deleted(idx);
            }
        }
        Some((id, len, nested))
    }

    fn delete_range_from_live(
        &mut self,
        client: Client,
        range: Range<Clock>,
        live_node: Node,
        live_pos: usize,
        cursor: &mut usize,
    ) -> JwstCodecResult {
        let effective_start = range.start.max(live_node.clock());
        let live_end = live_node.clock() + live_node.len();
        // Live items are cut at the two ends of the range, and nothing else
        // (`cuts_live_item` and `plan_delete_range_splits` of `y-octo-core`).
        let split_start = cuts_live_item(true, live_node.clock(), effective_start);
        let split_end = if range.end < live_end {
            true
        } else if range.end == live_end {
            false
        } else {
            self.items
                .get(&client)
                .and_then(|blocks| blocks.find_node_from(client, range.end, live_pos + 1))
                .is_some_and(|(n, _)| cuts_live_item(n.is_item() && !n.deleted(), n.clock(), range.end))
        };
        let plan = plan_delete_range_splits(split_start, split_end);
        self.type_arena.items.check_capacity(plan.needed_splits)?;
        // both cuts fit the timeline or neither is made; a range that cuts no
        // struct is deleted from a full timeline as from any other
        self.check_blocks(
            client,
            0,
            &[
                plan.split_start.then(|| Id::new(client, effective_start)),
                plan.split_end.then(|| Id::new(client, range.end)),
            ],
        )?;
        let mut pos = live_pos;
        if plan.split_start {
            self.split_node_at(live_node, live_pos, effective_start - live_node.clock(), true)?;
            pos += 1;
        }
        let mut clock = effective_start;
        while clock < range.end {
            self.charge_remote_step()?;
            let Some((node, found_pos)) = self
                .items
                .get(&client)
                .and_then(|blocks| blocks.find_node_from(client, clock, pos))
            else {
                break;
            };
            let end = node.clock() + node.len();
            if !node.deleted()
                && let Some(idx) = node.as_item()
            {
                self.precharge_delete_item(idx)?;
                // An earlier carrier may already have deleted this entire item.
                if range.end < end {
                    self.split_node_at(node, found_pos, range.end - node.clock(), true)?;
                }
                self.delete_item_at_pos(idx, None, found_pos);
            }
            pos = found_pos + 1;
            clock = end;
        }
        *cursor = pos.saturating_sub(1);
        Ok(())
    }

    /// Applies all applicable ranges of `client` from `deletes` in a single
    /// monotonic pass over `client`'s timeline, moving any out-of-range tails
    /// into `pending` via `y-octo-core::pending::split_delete_range`.
    ///
    /// Consecutive already-deleted ranges are skipped while holding a single
    /// `BlocksCursor` borrow with zero HashMap lookups, `word_end_at`, `Node`
    /// construction, or temporary allocations.
    pub(crate) fn apply_client_deletes(
        &mut self,
        client: Client,
        deletes: &mut OrderRange,
        pending: &mut Option<Box<PendingUpdate>>,
    ) -> Result<(), (JwstCodecError, Range<Clock>)> {
        let Some(local_state) = self.items.get(&client).map(ClientBlocks::end_clock) else {
            while let Some(range) = deletes.pop() {
                let split = split_delete_range(range.start, range.end, 0);
                if let Some(p) = split.pending {
                    pending
                        .get_or_insert_with(Box::default)
                        .delete_set
                        .clients
                        .entry(client)
                        .or_default()
                        .push(p.start..p.end);
                }
            }
            return Ok(());
        };
        let mut cursor_pos: usize = 0;

        while let Some(blocks) = self.items.get(&client) {
            let mut cursor = BlocksCursor::from_pos(blocks, cursor_pos);
            let mut hit_live: Option<(Range<Clock>, Node, usize)> = None;
            while let Some(range) = deletes.pop() {
                let split = split_delete_range(range.start, range.end, local_state);
                if let Some(p) = split.pending {
                    let waiting = pending
                        .get_or_insert_with(Box::default)
                        .delete_set
                        .clients
                        .entry(client)
                        .or_default();
                    waiting.push(p.start..p.end);
                    let mut applicable = split.applicable;
                    while applicable.is_none() {
                        let Some(next) = deletes.pop() else { break };
                        let next_split = split_delete_range(next.start, next.end, local_state);
                        if let Some(p2) = next_split.pending {
                            waiting.push(p2.start..p2.end);
                        }
                        applicable = next_split.applicable;
                    }
                    if let Some(app) = applicable {
                        let app_range = app.start..app.end;
                        if let Some((live_node, live_pos)) = cursor.find_first_live(client, &app_range) {
                            hit_live = Some((app_range, live_node, live_pos));
                            break;
                        }
                    }
                    continue;
                }
                let Some(app) = split.applicable else {
                    continue;
                };
                let app_range = app.start..app.end;
                if let Some((live_node, live_pos)) = cursor.find_first_live(client, &app_range) {
                    hit_live = Some((app_range, live_node, live_pos));
                    break;
                }
            }
            cursor_pos = cursor.pos();
            let Some((app_range, live_node, live_pos)) = hit_live else {
                break;
            };
            if let Err(err) =
                self.delete_range_from_live(client, app_range.clone(), live_node, live_pos, &mut cursor_pos)
            {
                return Err((err, app_range));
            }
        }
        Ok(())
    }

    #[cfg(test)]
    pub fn delete_range(&mut self, client: Client, range: Range<Clock>) -> JwstCodecResult {
        if range.is_empty() {
            return Ok(());
        }
        let Some((live_node, live_pos)) = self
            .items
            .get(&client)
            .and_then(|blocks| BlocksCursor::from_pos(blocks, 0).find_first_live(client, &range))
        else {
            return Ok(());
        };
        let mut cursor = live_pos;
        self.delete_range_from_live(client, range, live_node, live_pos, &mut cursor)
    }

    pub fn write_state_as_update<W: CrdtWriter>(&self, sv: &StateVector, encoder: &mut W) -> JwstCodecResult {
        if self.pending.is_some() {
            return self.diff_state_vector(sv)?.write(encoder);
        }

        self.write_structs_since(sv, encoder)?;
        if self.has_deleted_structs {
            Self::write_delete_set_direct(&self.items, encoder)
        } else {
            encoder.write_var_u64(0)
        }
    }

    fn write_delete_set_direct<W: CrdtWriter>(refs: &ClientMap<ClientBlocks>, encoder: &mut W) -> JwstCodecResult {
        let mut flat: Vec<Range<Clock>> = Vec::new();
        let mut entries: Vec<(Client, usize, usize)> = Vec::with_capacity(refs.len());
        for (&client, nodes) in refs {
            let start = flat.len();
            nodes.collect_deleted_runs(&mut flat);
            let end = flat.len();
            if end > start {
                entries.push((client, start, end));
            }
        }
        entries.sort_unstable_by_key(|entry| std::cmp::Reverse(entry.0));
        encoder.write_var_u64(entries.len() as u64)?;
        for (client, start, end) in entries {
            encoder.write_var_u64(client)?;
            let slice = &flat[start..end];
            encoder.write_var_u64(slice.len() as u64)?;
            for range in slice {
                range.write(encoder)?;
            }
        }
        Ok(())
    }

    pub(crate) fn write_structs_since<W: CrdtWriter>(&self, sv: &StateVector, encoder: &mut W) -> JwstCodecResult {
        // The store read lock keeps the borrowed structs alive until encoding
        // finishes. Only a recipient clock inside a struct needs a split.
        let mut clients = Vec::with_capacity(self.items.len());
        for (&client, nodes) in &self.items {
            let Some(first) = nodes.first_clock() else { continue };
            let clock = sv.get(&client).max(first);
            let Some(start) = nodes.find(clock) else { continue };
            // no block of a timeline is empty
            let count = nodes.len() - start;
            clients.push((client, clock, nodes, start, count));
        }
        clients.sort_unstable_by_key(|entry| std::cmp::Reverse(entry.0));

        encoder.write_var_u64(clients.len() as u64)?;
        for (client, clock, nodes, start, count) in clients {
            encoder.write_var_u64(count as u64)?;
            encoder.write_var_u64(client)?;
            encoder.write_var_u64(clock)?;
            let first = nodes.node(client, start).expect("first block");
            let offset = clock - first.clock();
            first.write_from(&self.type_arena, offset, encoder)?;
            for node in nodes.nodes_from(client, start + 1) {
                node.write(&self.type_arena, encoder)?;
            }
        }
        Ok(())
    }

    /// Single-client variant of [`DocStore::write_structs_since`] for local
    /// commits where only `client` may have advanced from `before_clock` to
    /// `after_clock`.
    #[cfg(feature = "session")]
    pub(crate) fn write_structs_since_local<W: CrdtWriter>(
        &self,
        client: Client,
        before_clock: Clock,
        after_clock: Clock,
        encoder: &mut W,
    ) -> JwstCodecResult {
        if after_clock <= before_clock {
            return encoder.write_var_u64(0);
        }
        let Some(nodes) = self.items.get(&client) else {
            return encoder.write_var_u64(0);
        };
        let Some(first_clock) = nodes.first_clock() else {
            return encoder.write_var_u64(0);
        };
        let clock = before_clock.max(first_clock);
        let Some(start) = nodes.find(clock) else {
            return encoder.write_var_u64(0);
        };
        let count = nodes.len() - start;
        encoder.write_var_u64(1)?;
        encoder.write_var_u64(count as u64)?;
        encoder.write_var_u64(client)?;
        encoder.write_var_u64(clock)?;
        let first = nodes.node(client, start).expect("first block");
        let offset = clock - first.clock();
        first.write_from(&self.type_arena, offset, encoder)?;
        for node in nodes.nodes_from(client, start + 1) {
            node.write(&self.type_arena, encoder)?;
        }
        Ok(())
    }

    fn diff_state_vector(&self, sv: &StateVector) -> JwstCodecResult<Update> {
        let update_structs = Self::diff_structs(&self.type_arena, &self.items, sv)?;

        let mut update = Update {
            structs: update_structs,
            delete_set: Self::generate_delete_set(&self.items),
            ..Update::default()
        };

        if let Some(pending) = &self.pending {
            // Pending does not mean unknown to the recipient. Apply its SV to
            // these ranges too, while retaining deletions for missing targets.
            let pending = Update {
                structs: Self::diff_ranges(&pending.structs, sv, |n| (n.clock(), n.len()), |n| Ok(n.clone()))?,
                delete_set: pending.delete_set.clone(),
                pending: pending.pending.clone(),
            };
            Update::merge_into(&mut update, [pending]);
        }

        Ok(update)
    }

    #[cfg(test)]
    pub fn get_changed(&mut self) -> ChangedTypeRefs {
        mem::take(&mut self.collector.changed).into_map()
    }

    pub(crate) fn diff_structs(
        types: &TypeArena,
        map: &ClientMap<ClientBlocks>,
        sv: &StateVector,
    ) -> JwstCodecResult<ClientMap<VecDeque<WireStruct>>> {
        let mut diff = ClientMap::new();
        for (&client, blocks) in map {
            let Some(first) = blocks.first_clock() else { continue };
            let clock = sv.get(&client).max(first);
            let Some(start) = blocks.find(clock) else { continue };
            let mut tail = VecDeque::with_capacity(blocks.len() - start);
            for node in blocks.nodes_from(client, start) {
                let wire = WireStruct::from_node(types, &node)?;
                let offset = clock.saturating_sub(node.clock());
                tail.push_back(if offset != 0 { wire.split_at(offset)?.1 } else { wire });
            }
            diff.insert(client, tail);
        }
        Ok(diff)
    }

    fn diff_ranges<T>(
        map: &ClientMap<VecDeque<T>>,
        sv: &StateVector,
        range: impl Fn(&T) -> (Clock, u64),
        copy: impl Fn(&T) -> JwstCodecResult<WireStruct>,
    ) -> JwstCodecResult<ClientMap<VecDeque<WireStruct>>> {
        let mut diff = ClientMap::new();
        for (&client, nodes) in map {
            let Some((first, last)) = nodes.front().zip(nodes.back()) else {
                continue;
            };
            let clock = sv.get(&client).max(range(first).0);
            let (last_start, last_len) = range(last);
            if clock >= last_start + last_len {
                continue;
            }
            let Some(start) = find_clock_segment(nodes.len(), clock, |idx| nodes.get(idx).map(&range)) else {
                continue;
            };
            let mut tail = VecDeque::with_capacity(nodes.len() - start);
            let first = copy(&nodes[start])?;
            let offset = clock - first.clock();
            tail.push_back(if offset == 0 { first } else { first.split_at(offset)?.1 });
            for n in nodes.range(start + 1..) {
                tail.push_back(copy(n)?);
            }
            diff.insert(client, tail);
        }
        Ok(diff)
    }

    fn generate_delete_set(refs: &ClientMap<ClientBlocks>) -> DeleteSet {
        let mut delete_set = DeleteSet::default();

        for (&client, nodes) in refs {
            let mut current: Option<Range<Clock>> = None;
            let mut previous = VecDeque::new();
            nodes.each_deleted(|range| match &mut current {
                Some(run) if range.start <= run.end => run.end = run.end.max(range.end),
                run => {
                    if let Some(done) = run.replace(range) {
                        previous.push_back(done);
                    }
                }
            });
            let Some(current) = current else { continue };
            previous.push_back(current);
            delete_set
                .clients
                .insert(client, OrderRange::from_sorted_disjoint(previous));
        }

        delete_set
    }

    pub(crate) fn finish_item_space(&mut self) {
        if let Some(moved) = self.type_arena.items.finish() {
            for blocks in self.items.values_mut() {
                blocks.remap(&moved);
            }
            self.type_arena.remap_items(&moved);
            self.last_text_cursor = None;
        }
    }

    fn optimize_with(&mut self, gc: bool, make_continuous: impl FnOnce(&mut Self)) {
        self.last_text_cursor = None;
        // Split-borrow `self.collector.deleted` in place instead of `mem::take`
        // so we never construct throwaway `DeleteSet` / `ahash::RandomState`
        // hashers on every local transaction commit.
        let has_deleted = !self.collector.deleted.is_empty();
        if gc && has_deleted {
            Self::gc_delete_set_parts(
                &mut self.type_arena,
                &mut self.items,
                &self.retained,
                &mut self.collector.merges,
                &self.collector.deleted,
            );
        }
        // includes the children GC just replaced
        let mut merges = (!self.collector.merges.is_empty()).then(|| mem::take(&mut self.collector.merges));
        if has_deleted {
            Self::merge_delete_set_parts(&mut self.type_arena, &mut self.items, &self.collector.deleted);
            self.collector.deleted.clear_or_reset(COLLECTOR_REUSE_MAX_CAP);
        }
        make_continuous(self);
        if let Some(merges) = &mut merges {
            self.merge_split_points(merges);
            if merges.capacity() <= COLLECTOR_REUSE_MAX_CAP {
                merges.clear();
                self.collector.merges = mem::take(merges);
            }
        }
        self.finish_item_space();
    }

    /// Garbage-collects and merges what changed since the last call, after
    /// Yjs v13.6.33 `cleanupTransactions`: GC of the ranges deleted since
    /// then (`tryGcDeleteSet`), merge around them (`tryMergeDeleteSet`),
    /// merge of the structs added since `last_optimized_state` and of the
    /// recorded split points (`_mergeStructs`). The cost follows the size of
    /// the change, not of the document.
    pub fn optimize(&mut self, gc: bool, state: StateVector) {
        self.optimize_with(gc, |store| store.make_continuous(state));
    }

    /// Local fast-path variant of [`DocStore::optimize`] for single-client
    /// implicit transactions: avoids allocating `StateVector`s and reuses
    /// small `Collector` buffers in place.
    pub(crate) fn optimize_local(&mut self, gc: bool, client: Client, after_clock: Clock) {
        self.optimize_with(gc, |store| store.make_continuous_local(client, after_clock));
        self.collector.changed.clear_or_reset(COLLECTOR_REUSE_MAX_CAP);
        clear_or_reset_vec(&mut self.collector.subdocs_added, COLLECTOR_REUSE_MAX_CAP);
        clear_or_reset_vec(&mut self.collector.subdocs_removed, COLLECTOR_REUSE_MAX_CAP);
        debug_assert!(self.collector.is_empty());
    }

    /// Multi-client fast-path variant of [`DocStore::optimize`] when only
    /// `touched_clients` had structs added: avoids allocating a `StateVector`.
    pub(crate) fn optimize_clients(&mut self, gc: bool, touched_clients: &[Client]) {
        self.optimize_with(gc, |store| {
            for &client in touched_clients {
                let after_clock = store.get_state(client);
                store.make_continuous_local(client, after_clock);
            }
        });
    }

    /// Full GC and merge over the whole delete set and every struct.
    pub fn optimize_all(&mut self) {
        self.collector.deleted = Self::generate_delete_set(&self.items);
        self.last_optimized_state = StateVector::default();
        self.optimize(true, self.get_state_vector())
    }

    pub(super) fn gc_delete_set(&mut self, deleted: &DeleteSet) {
        Self::gc_delete_set_parts(
            &mut self.type_arena,
            &mut self.items,
            &self.retained,
            &mut self.collector.merges,
            deleted,
        );
    }

    fn gc_delete_set_parts(
        type_arena: &mut TypeArena,
        items_map: &mut ClientMap<ClientBlocks>,
        retained: &DeleteSet,
        merges: &mut Vec<Id>,
        deleted: &DeleteSet,
    ) {
        for (client, ranges) in deleted.iter() {
            let retained_ranges = (!retained.is_empty()).then(|| retained.get(client)).flatten();
            let mut range_iter = ranges.into_iter();
            let mut current: Option<(Range<Clock>, usize)> = None;
            loop {
                let mut type_item: Option<ItemIdx> = None;
                {
                    let Some(blocks) = items_map.get(client) else {
                        break;
                    };
                    'ranges: loop {
                        let (range, mut idx) = match current.take() {
                            Some(state) => state,
                            None => loop {
                                let Some(range) = range_iter.next() else {
                                    break 'ranges;
                                };
                                if let Some(idx) = Self::get_node_index(blocks, range.start) {
                                    break (range, idx);
                                }
                            },
                        };
                        while let Some(node) = blocks.node(*client, idx) {
                            if range.end <= node.clock() {
                                break;
                            }
                            if let Some(item_ref) = node.as_item()
                                && let Some(item) = type_arena.items.get_mut(item_ref)
                                && item.deleted()
                                && !item.keep()
                            {
                                let item_clock = item.id.clock;
                                let item_len = item.len();
                                let is_retained = retained_ranges.is_some_and(|rs| {
                                    rs.into_iter()
                                        .any(|r| r.start < item_clock + item_len && item_clock < r.end)
                                });
                                if !is_retained {
                                    if matches!(item.content, Content::Type(_)) {
                                        type_item = Some(item_ref);
                                        current = Some((range, idx + 1));
                                        break 'ranges;
                                    }
                                    if !matches!(item.content, Content::Deleted(_)) {
                                        item.replace_content(Content::Deleted(item_len));
                                    }
                                    item.flags.clear_countable();
                                }
                            }
                            idx += 1;
                        }
                    }
                }
                if let Some(item_ref) = type_item {
                    Self::gc_item_parts(type_arena, items_map, merges, item_ref, false);
                } else {
                    break;
                }
            }
        }
    }

    /// Yjs `Item.gc`: the content of a type item drops its children (which
    /// become GC structs), then the item either keeps its place with
    /// `ContentDeleted` or, when its parent type is being collected too, is
    /// replaced by a GC struct.
    /// `item_ref` is a live item of this store.
    fn gc_item_parts(
        type_arena: &mut TypeArena,
        items_map: &mut ClientMap<ClientBlocks>,
        merges: &mut Vec<Id>,
        item_ref: ItemIdx,
        parent_gced: bool,
    ) {
        // An explicit stack instead of recursing through nested types:
        // `Visit` collects an item's children (Yjs `ContentType.gc`) and queues
        // them before its own `Finish`, so children are collected first, in
        // the order Yjs recurses.
        enum Step {
            Visit(ItemIdx, bool),
            Finish(ItemIdx, bool),
        }

        let mut steps = vec![Step::Visit(item_ref, parent_gced)];
        while let Some(step) = steps.pop() {
            match step {
                Step::Visit(item_ref, parent_gced) => {
                    let children = match &type_arena
                        .items
                        .get(item_ref)
                        .expect("collected items are live")
                        .content
                    {
                        Content::Type(ty) => Self::take_type_children_in(type_arena, *ty),
                        _ => Vec::new(),
                    };
                    steps.push(Step::Finish(item_ref, parent_gced));
                    steps.extend(children.into_iter().rev().map(|child| Step::Visit(child, true)));
                }
                Step::Finish(item_ref, parent_gced) => {
                    Self::gc_item_content_parts(type_arena, items_map, merges, item_ref, parent_gced);
                }
            }
        }
    }

    /// The item half of Yjs `Item.gc`, once the children of its type have
    /// been collected.
    fn gc_item_content_parts(
        type_arena: &mut TypeArena,
        items_map: &mut ClientMap<ClientBlocks>,
        merges: &mut Vec<Id>,
        item_ref: ItemIdx,
        parent_gced: bool,
    ) {
        let item = type_arena.items.get(item_ref).expect("collected items are live");
        debug_assert!(item.deleted());
        let (id, len) = (item.id, item.len());

        // Either way the carrier stops holding its type: retire the type
        // before its item is replaced, or merged away as plain deleted
        // content, so nothing is left pointing at it.
        if let Content::Type(ty) = &item.content
            && let Some(ty) = type_arena.get_mut(*ty)
        {
            ty.retire();
        }

        if parent_gced {
            let items = items_map.get_mut(&id.client).expect("live items are in the store");
            let idx = Self::get_node_index(items, id.clock).expect("live items are in the store");
            debug_assert_eq!(items.clock_at(idx), id.clock);
            items.collect(idx).expect("the block of an item");
            type_arena.items.retire(item_ref);
            // Overwritten map values are neither in this delete set nor queued
            // by `delete_subtree`, so Yjs leaves their GC structs unmerged;
            // queue every replaced child instead.
            merges.push(id);
        } else {
            let item = type_arena.items.get_mut(item_ref).expect("live item");
            item.replace_content(Content::Deleted(len));
            item.flags.clear_countable();
        }
    }

    /// Yjs `ContentType.gc`: detaches every child of a type whose item is
    /// being collected and returns them for collection.
    fn take_type_children_in(type_arena: &mut TypeArena, ty: TypeIdx) -> Vec<ItemIdx> {
        let mut children = Vec::new();
        let parent = &type_arena[ty];
        let mut next = parent.start;
        while let Some(idx) = next {
            children.push(idx);
            next = type_arena.items.get(idx).expect("list child").right;
        }
        for value in parent.map_values() {
            let mut next = *value;
            while let Some(idx) = next {
                children.push(idx);
                next = type_arena.items.get(idx).expect("map child").left;
            }
        }
        let parent = &mut type_arena[ty];
        parent.start = None;
        parent.clear_map();
        if let Some(markers) = &mut parent.markers {
            markers.clear();
        }
        children
    }

    /// Yjs `tryMergeDeleteSet`: merges the structs in and right after each
    /// deleted range, from right to left.
    pub(super) fn merge_delete_set(&mut self, deleted: &DeleteSet) {
        Self::merge_delete_set_parts(&mut self.type_arena, &mut self.items, deleted);
    }

    fn merge_delete_set_parts(
        type_arena: &mut TypeArena,
        items_map: &mut ClientMap<ClientBlocks>,
        deleted: &DeleteSet,
    ) {
        for (client, ranges) in deleted.iter() {
            let Some(nodes) = items_map.get_mut(client) else {
                continue;
            };
            let mut hint = ChunkHint::default();
            for range in ranges.into_iter().rev() {
                let Some(last) = range
                    .end
                    .checked_sub(1)
                    .and_then(|clock| Self::get_node_index(nodes, clock))
                else {
                    continue;
                };
                let mut si = (nodes.len() - 1).min(last + 1);
                while si > 0 && nodes.clock_at_hinted(si, &mut hint) >= range.start {
                    let merged = Self::merge_with_lefts_hinted(type_arena, nodes, si, &mut hint);
                    if merged > 0 {
                        // Buddy cascade: when a deleted `Content::String` grows
                        // large enough to match its right neighbor (which
                        // previously skipped an O(N^2) tiny-into-huge copy),
                        // cascade right-to-left coalescing so block count stays
                        // O(log N) and total copies stay O(N log N).
                        let pos = si - merged;
                        while pos + 1 < nodes.len()
                            && Self::merge_with_lefts_hinted(type_arena, nodes, pos + 1, &mut hint) > 0
                        {
                        }
                    }
                    si = si.saturating_sub(1 + merged);
                }
            }
        }
    }

    /// Merges every struct added since `last_optimized_state`.
    fn make_continuous(&mut self, state: StateVector) {
        for (client, state) in state.iter() {
            let before_state = self.last_optimized_state.get(client);
            if before_state == *state {
                continue;
            }

            let nodes = self.items.get_mut(client).unwrap();
            let first_change = nodes.find_recent(before_state).unwrap_or(1).max(1);
            let mut idx = nodes.len() - 1;
            let mut hint = ChunkHint::default();

            while idx > 0 && idx >= first_change {
                idx =
                    idx.saturating_sub(Self::merge_with_lefts_hinted(&mut self.type_arena, nodes, idx, &mut hint) + 1);
            }
        }

        self.last_optimized_state = state;
    }

    /// Single-client variant of [`DocStore::make_continuous`] for local
    /// implicit transactions.
    fn make_continuous_local(&mut self, client: Client, after_clock: Clock) {
        let before_state = self.last_optimized_state.get(&client);
        if before_state == after_clock {
            return;
        }
        if let Some(nodes) = self.items.get_mut(&client)
            && !nodes.is_empty()
        {
            let first_change = nodes.find_recent(before_state).unwrap_or(1).max(1);
            let mut idx = nodes.len() - 1;
            let mut hint = ChunkHint::default();
            while idx > 0 && idx >= first_change {
                idx =
                    idx.saturating_sub(Self::merge_with_lefts_hinted(&mut self.type_arena, nodes, idx, &mut hint) + 1);
            }
        }
        if after_clock != 0 {
            self.last_optimized_state.insert(client, after_clock);
        }
    }

    /// Merges recorded split points with their neighbors (Yjs
    /// `_mergeStructs`).
    fn merge_split_points(&mut self, merges: &[Id]) {
        for id in merges.iter().rev() {
            let Some(nodes) = self.items.get_mut(&id.client) else {
                continue;
            };
            let Some(pos) = Self::get_node_index(nodes, id.clock) else {
                continue;
            };
            let mut hint = ChunkHint::default();
            if pos + 1 < nodes.len()
                && Self::merge_with_lefts_hinted(&mut self.type_arena, nodes, pos + 1, &mut hint) > 1
            {
                // both neighbors are already merged
                continue;
            }
            if pos > 0 {
                Self::merge_with_lefts_hinted(&mut self.type_arena, nodes, pos, &mut hint);
            }
        }
    }

    /// Yjs `tryToMergeWithLefts`: merges `nodes[idx]` into its left
    /// neighbors as far as possible and returns how many were merged.
    ///
    /// Scans left first to find the full mergeable span `pos..=idx`, then
    /// merges left-to-right with a single `reserve` and O(80) marker update
    /// so batch commits are O(total bytes) instead of Θ(N²).
    fn merge_with_lefts(types: &mut TypeArena, nodes: &mut ClientBlocks, idx: usize) -> usize {
        let mut hint = ChunkHint::default();
        Self::merge_with_lefts_hinted(types, nodes, idx, &mut hint)
    }

    #[inline]
    fn can_merge_kind_pair(types: &TypeArena, left: BlockKind, right: BlockKind) -> bool {
        match (left, right) {
            (BlockKind::Gc, BlockKind::Gc) | (BlockKind::Skip, BlockKind::Skip) => true,
            (BlockKind::Item(l), BlockKind::Item(r)) | (BlockKind::DeletedItem(l), BlockKind::DeletedItem(r)) => {
                Self::can_merge_pair(types, l, r)
            }
            _ => false,
        }
    }

    fn merge_with_lefts_hinted(
        types: &mut TypeArena,
        nodes: &mut ClientBlocks,
        idx: usize,
        hint: &mut ChunkHint,
    ) -> usize {
        if idx == 0 {
            return 0;
        }
        let (first_left, first_right) = nodes.kind_pair_hinted(idx, hint);
        if !Self::can_merge_kind_pair(types, first_left, first_right) {
            return 0;
        }
        let mut pos = idx - 1;
        {
            let mut kinds = nodes.kinds_from_hint(*hint);
            let mut right = first_left;
            while pos > 0 {
                let left = kinds.at(pos - 1);
                if !Self::can_merge_kind_pair(types, left, right) {
                    break;
                }
                right = left;
                pos -= 1;
            }
            match right {
                BlockKind::Gc | BlockKind::Skip => {}
                BlockKind::Item(head) | BlockKind::DeletedItem(head) => {
                    if idx - pos == 1 {
                        let right = match first_right {
                            BlockKind::Item(r) | BlockKind::DeletedItem(r) => r,
                            _ => unreachable!(),
                        };
                        Self::merge_two_items(types, head, right);
                    } else {
                        Self::merge_item_range(types, &mut kinds, pos, idx, head);
                    }
                }
            }
        }
        let before_chunks = nodes.chunk_count();
        nodes
            .merge_range(pos, idx)
            .expect("neighbours of the same kind inside the timeline");
        hint.after_merge(pos, nodes.chunk_count() == before_chunks);
        idx - pos
    }

    fn can_merge_pair(types: &TypeArena, l: ItemIdx, r: ItemIdx) -> bool {
        let left = types.items.get(l).expect("stored item");
        let right = types.items.get(r).expect("stored item");
        // `right` follows `left` in the list and continues it
        // (`can_merge_items` of `y-octo-core`, the conditions
        // `YataStoreCore::merge_adjacent` merges on), and both are in one
        // list. Whether the two are neighbours at all is asked first, on its
        // own (`follows_in_list`, the first condition of `can_merge_items`:
        // most pairs end here), and the list last, as before:
        // `can_merge_items` is its answer for one list and whether the two
        // are in one list (`DocKernel.can_merge_items_and` in `proofs/`).
        if !follows_in_list(
            left.right.map(ItemIdx::core_slot),
            l.core_slot(),
            right.left.map(ItemIdx::core_slot),
            r.core_slot(),
        ) {
            return false;
        }
        if !can_merge_items(
            Self::merge_side(left),
            l.core_slot(),
            Self::merge_side(right),
            r.core_slot(),
            true,
        ) || !Self::same_container(left, right)
        {
            return false;
        }
        match (&left.content, &right.content) {
            (Content::Deleted(_), Content::Deleted(_))
            | (Content::Json(_), Content::Json(_))
            | (Content::Any(_), Content::Any(_)) => true,
            (Content::String(a), Content::String(b)) => {
                // Avoid O(N^2) String reallocation/memcpy on right-to-left
                // backspaces when GC is disabled (`a` is a tiny freshly-split
                // tombstone, `b` is a large accumulated deleted suffix).
                // Buddy coalescing in `merge_delete_set_parts` merges equal
                // sizes in O(N log N) total copies and O(log N) blocks.
                !(left.deleted() && b.len() > a.len() && b.len() > 32)
                    && left
                        .parent
                        .is_some_and(|t| matches!(types[t].kind(), YTypeKind::Text | YTypeKind::XMLText))
            }
            _ => false,
        }
    }

    /// Merges two items already validated by [`Self::can_merge_pair`].
    fn merge_two_items(types: &mut TypeArena, l: ItemIdx, r: ItemIdx) {
        let (left, right) = types.items.get_two_mut(l, r).expect("distinct live neighbors");
        let parent = left.parent;
        let left_indexable = left.indexable();
        let shift = if left_indexable { -(left.len as i64) } else { 0 };
        match (&mut left.content, &mut right.content) {
            (Content::Deleted(a), Content::Deleted(b)) => *a += *b,
            (Content::Json(a), Content::Json(b)) => a.append(b),
            (Content::Any(a), Content::Any(b)) => a.append(b),
            (Content::String(a), Content::String(b)) => a.push_str(b),
            _ => unreachable!("validated by can_merge_pair"),
        }
        if right.keep() {
            left.flags.set_keep();
        }
        left.len += right.len;
        let next = right.right;
        left.right = next;
        let key = right.parent_sub.clone();
        if let Some(next) = next {
            types.items.get_mut(next).expect("neighbor").left = Some(l);
        }
        if let Some(parent) = parent {
            let parent = &mut types[parent];
            if let Some(markers) = &mut parent.markers {
                markers.replace_marker(Some(r), Some(l), shift, left_indexable);
            }
            if let Some(key) = key
                && parent.map_get(&key) == Some(&Some(r))
            {
                parent.map_set_tail(key, Some(l));
            }
        }
        types.items.retire(r);
    }

    /// Merges a validated contiguous span `pos..=idx` (`idx - pos >= 2`) into
    /// `head` from left to right with a single content `reserve` and a single
    /// O(80) marker range pass.
    fn merge_item_range(
        types: &mut TypeArena,
        kinds: &mut client_blocks::Kinds<'_>,
        pos: usize,
        idx: usize,
        head: ItemIdx,
    ) {
        let head_item = types.items.get(head).expect("stored item");
        let head_id = head_item.id;
        let head_indexable = head_item.indexable();
        let parent = head_item.parent;
        let parent_sub = head_item.parent_sub.clone();

        let mut total_extra_len = 0u64;
        let mut total_extra_bytes = 0usize;
        let mut total_extra_elems = 0usize;
        let mut any_keep = false;
        for k in (pos + 1)..=idx {
            let item_idx = match kinds.at(k) {
                BlockKind::Item(i) | BlockKind::DeletedItem(i) => i,
                _ => unreachable!(),
            };
            let item = types.items.get(item_idx).expect("stored item");
            total_extra_len += item.len;
            any_keep |= item.keep();
            match &item.content {
                Content::String(s) => total_extra_bytes += s.len(),
                Content::Any(v) => total_extra_elems += v.len(),
                Content::Json(v) => total_extra_elems += v.len(),
                Content::Deleted(_) => {}
                _ => unreachable!("validated by can_merge_pair"),
            }
        }
        let last_idx = match kinds.at(idx) {
            BlockKind::Item(i) | BlockKind::DeletedItem(i) => i,
            _ => unreachable!(),
        };
        let last_item = types.items.get(last_idx).expect("stored item");
        let final_right = last_item.right;
        let end_clock = last_item.id.clock + last_item.len;

        match &mut types.items.get_mut(head).expect("stored item").content {
            Content::String(s) => s.reserve(total_extra_bytes),
            Content::Any(v) => v.reserve(total_extra_elems),
            Content::Json(v) => v.reserve(total_extra_elems),
            Content::Deleted(d) => *d += total_extra_len,
            _ => unreachable!("validated by can_merge_pair"),
        }

        if total_extra_bytes > 0 || total_extra_elems > 0 {
            for k in (pos + 1)..=idx {
                let item_idx = match kinds.at(k) {
                    BlockKind::Item(i) | BlockKind::DeletedItem(i) => i,
                    _ => unreachable!(),
                };
                let (h, item) = types.items.get_two_mut(head, item_idx).expect("distinct live items");
                match (&mut h.content, &mut item.content) {
                    (Content::String(a), Content::String(b)) => a.push_str(b),
                    (Content::Any(a), Content::Any(b)) => a.append(b),
                    (Content::Json(a), Content::Json(b)) => a.append(b),
                    _ => unreachable!("validated by can_merge_pair"),
                }
            }
        }

        {
            let h = types.items.get_mut(head).expect("stored item");
            h.len += total_extra_len;
            if any_keep {
                h.flags.set_keep();
            }
            h.right = final_right;
        }
        if let Some(next) = final_right {
            types.items.get_mut(next).expect("neighbor").left = Some(head);
        }

        if let Some(parent_ty) = parent {
            if let Some(key) = parent_sub {
                let is_in_merged_tail = types[parent_ty]
                    .map_get(&key)
                    .and_then(|r| *r)
                    .and_then(|i| types.items.get(i))
                    .is_some_and(|item| {
                        item.id.client == head_id.client && item.id.clock > head_id.clock && item.id.clock < end_clock
                    });
                if is_in_merged_tail {
                    types[parent_ty].map_set_tail(key, Some(head));
                }
            }
            let (parent_ref, items) = types.type_and_items(parent_ty);
            if let Some(markers) = &mut parent_ref.markers
                && !markers.is_empty()
            {
                markers.replace_marker_range(
                    items,
                    head_id.client,
                    head_id.clock,
                    end_clock,
                    Some(head),
                    head_indexable,
                );
            }
        }

        for k in (pos + 1)..=idx {
            let item_idx = match kinds.at(k) {
                BlockKind::Item(i) | BlockKind::DeletedItem(i) => i,
                _ => unreachable!(),
            };
            types.items.retire(item_idx);
        }
    }

    /// Records the post-commit cursor for a local unformatted `Text`/`XMLText`
    /// insert so consecutive typing anywhere in the document can take
    /// [`Self::try_fast_text_append`].
    pub(crate) fn record_text_cursor(&mut self, ty: TypeIdx, end_char_index: u64) {
        let Some(ty_ref) = self.type_arena.get(ty) else {
            return;
        };
        if !ty_ref.published
            || ty_ref.has_formatting
            || !matches!(ty_ref.kind(), YTypeKind::Text | YTypeKind::XMLText)
            || end_char_index == 0
            || end_char_index > ty_ref.len
        {
            return;
        }
        if ty_ref.root_name().is_none()
            && !matches!(ty_ref.carrier(&self.type_arena.items), Carrier::Live(c) if !c.deleted())
        {
            return;
        }
        let client = self.client();
        let Some(blocks) = self.items.get(&client) else {
            return;
        };
        let Some(BlockKind::Item(last_idx)) = blocks.last_kind() else {
            return;
        };
        let last_end = blocks.end_clock();
        let Some(last_item) = self.type_arena.items.get(last_idx) else {
            return;
        };
        if last_item.parent == Some(ty)
            && last_item.parent_sub.is_none()
            && last_item.indexable()
            && !last_item.keep()
            && matches!(last_item.content, Content::String(_))
            && last_item.id.client == client
            && last_item.id.clock + last_item.len == last_end
        {
            self.last_text_cursor = Some((self.commit_seq, ty, end_char_index, last_idx));
        }
    }

    /// Failure-atomic implicit local fast path for appending plain text to an
    /// existing `Text`/`XMLText` either at EOF or directly after this client's
    /// latest `Content::String` block (tracked via `last_text_cursor`).
    pub(crate) fn try_fast_text_append(&mut self, ty: TypeIdx, char_index: u64, text: &str) -> JwstCodecResult<bool> {
        if self.client_required
            || !self.collector.is_empty()
            || self.history_hook.is_some()
            || self.events.has_subscribers_fast()
        {
            return Ok(false);
        }
        let Some(ty_ref) = self.type_arena.get(ty) else {
            return Err(JwstCodecError::DocReleased);
        };
        if !ty_ref.published || ty_ref.has_formatting || !matches!(ty_ref.kind(), YTypeKind::Text | YTypeKind::XMLText)
        {
            return Ok(false);
        }
        if ty_ref.root_name().is_none()
            && !matches!(ty_ref.carrier(&self.type_arena.items), Carrier::Live(c) if !c.deleted())
        {
            return Ok(false);
        }
        let cur_len = ty_ref.len;
        if char_index > cur_len {
            return Err(JwstCodecError::IndexOutOfBound(char_index));
        }
        if text.is_empty() {
            return Ok(true);
        }
        let cursor_hit = self
            .last_text_cursor
            .filter(|&(seq, c_ty, pos, _)| seq == self.commit_seq && c_ty == ty && pos == char_index)
            .map(|(_, _, _, idx)| idx);
        let is_eof = char_index == cur_len && cur_len > 0;
        if cursor_hit.is_none() && !is_eof {
            return Ok(false);
        }

        let client = self.client();
        let Some(blocks) = self.items.get_mut(&client) else {
            return Ok(false);
        };
        let Some(BlockKind::Item(last_idx)) = blocks.last_kind() else {
            return Ok(false);
        };
        let from_cursor = cursor_hit == Some(last_idx);
        if !from_cursor && !is_eof {
            return Ok(false);
        }
        let last_end = blocks.end_clock();
        let Some(last_item) = self.type_arena.items.get(last_idx) else {
            return Ok(false);
        };
        if last_item.parent != Some(ty)
            || last_item.parent_sub.is_some()
            || last_item.keep()
            || !last_item.indexable()
            || !matches!(last_item.content, Content::String(_))
        {
            return Ok(false);
        }
        if from_cursor {
            let expected_origin_right = match last_item.right {
                None => None,
                Some(right_idx) => {
                    let Some(right_item) = self.type_arena.items.get(right_idx) else {
                        return Ok(false);
                    };
                    if !right_item.indexable() {
                        return Ok(false);
                    }
                    Some(right_item.id)
                }
            };
            if last_item.origin_right_id() != expected_origin_right {
                return Ok(false);
            }
        } else if last_item.right.is_some() || last_item.origin_right_id().is_some() {
            return Ok(false);
        }
        debug_assert_eq!(last_item.id.client, client);
        debug_assert_eq!(last_item.id.clock + last_item.len, last_end);

        let add_len = if text.is_ascii() {
            text.len() as u64
        } else {
            text.chars().map(|c| c.len_utf16() as u64).sum()
        };
        let new_end = last_end
            .checked_add(add_len)
            .ok_or_else(|| JwstCodecError::IncompleteDocument("struct clock overflow".into()))?;
        self.type_arena.items.check_capacity(1)?;
        blocks.check_capacity(1)?;

        // Update the timeline first so a capacity/overflow error leaves every
        // structure untouched.
        blocks.extend_last(add_len)?;

        // Update/repair markers before mutating `last_item.len` so any
        // unindexed marker repair observes pre-append lengths.
        let (ty_ref, items) = self.type_arena.type_and_items(ty);
        if let Some(markers) = &mut ty_ref.markers {
            markers.update_marker_changes(items, char_index, add_len as i64, None);
        }
        let last_item = self.type_arena.items.get_mut(last_idx).expect("stored item");
        if let Content::String(s) = &mut last_item.content {
            s.push_str(text);
        } else {
            unreachable!("checked above");
        }
        last_item.len += add_len;
        self.type_arena[ty].len += add_len;
        self.last_optimized_state.insert(client, new_end);
        self.commit_seq += 1;
        self.last_text_cursor = Some((self.commit_seq, ty, char_index + add_len, last_idx));
        Ok(true)
    }

    /// Records the post-commit cursor after a single-unit local unformatted
    /// `Text`/`XMLText` remove so consecutive mid-document backspaces can take
    /// [`Self::try_fast_text_tail_remove`].
    pub(crate) fn record_text_remove_cursor(&mut self, ty: TypeIdx, char_index: u64, deleted_id: Id) {
        let Some(ty_ref) = self.type_arena.get(ty) else {
            return;
        };
        if !ty_ref.published
            || ty_ref.has_formatting
            || !matches!(ty_ref.kind(), YTypeKind::Text | YTypeKind::XMLText)
            || char_index == 0
            || char_index > ty_ref.len
        {
            return;
        }
        if ty_ref.root_name().is_none()
            && !matches!(ty_ref.carrier(&self.type_arena.items), Carrier::Live(c) if !c.deleted())
        {
            return;
        }
        let Some(blocks) = self.items.get(&deleted_id.client) else {
            return;
        };
        let Some(BlockKind::DeletedItem(tomb_idx)) = blocks.find_kind(deleted_id.clock) else {
            return;
        };
        let Some(tomb) = self.type_arena.items.get(tomb_idx) else {
            return;
        };
        let Some(left_idx) = tomb.left else {
            return;
        };
        let Some(left_item) = self.type_arena.items.get(left_idx) else {
            return;
        };
        if left_item.parent == Some(ty)
            && left_item.parent_sub.is_none()
            && left_item.indexable()
            && !left_item.keep()
            && matches!(left_item.content, Content::String(_))
            && left_item.right == Some(tomb_idx)
            && left_item.id.client == tomb.id.client
            && left_item.id.clock + left_item.len == tomb.id.clock
        {
            self.last_text_cursor = Some((self.commit_seq, ty, char_index, left_idx));
        }
    }

    /// Failure-atomic implicit local fast path for deleting ASCII text from
    /// the tail of a `Content::String` item (either at EOF or mid-document via
    /// `last_text_cursor`) when an adjacent tombstone owned by the same client
    /// already sits immediately to its right.
    pub(crate) fn try_fast_text_tail_remove(&mut self, ty: TypeIdx, idx: u64, len: u64) -> JwstCodecResult<bool> {
        if self.client_required
            || !self.collector.is_empty()
            || !self.retained.is_empty()
            || self.history_hook.is_some()
            || self.events.has_subscribers_fast()
        {
            return Ok(false);
        }
        let Some(ty_ref) = self.type_arena.get(ty) else {
            return Err(JwstCodecError::DocReleased);
        };
        if !ty_ref.published || ty_ref.has_formatting || !matches!(ty_ref.kind(), YTypeKind::Text | YTypeKind::XMLText)
        {
            return Ok(false);
        }
        if ty_ref.root_name().is_none()
            && !matches!(ty_ref.carrier(&self.type_arena.items), Carrier::Live(c) if !c.deleted())
        {
            return Ok(false);
        }
        let cur_len = ty_ref.len;
        if len == 0 || cur_len == 0 {
            return Ok(true);
        }
        if idx >= cur_len {
            return Err(JwstCodecError::IndexOutOfBound(idx));
        }
        let Some(end_idx) = idx.checked_add(len) else {
            return Ok(false);
        };
        let cursor_hit = self
            .last_text_cursor
            .filter(|&(seq, c_ty, pos, _)| seq == self.commit_seq && c_ty == ty && pos == end_idx)
            .map(|(_, _, _, item_idx)| item_idx);
        let is_eof = end_idx == cur_len;
        if cursor_hit.is_none() && !is_eof {
            return Ok(false);
        }
        let ty_start = ty_ref.start;
        let gc = self.gc;

        let mut candidate: Option<(Client, usize, ItemIdx, ItemIdx)> = None;

        // Case 0: consecutive backspace at `last_text_cursor` (mid-doc or EOF,
        // local or remote client's item).
        if let Some(item0_idx) = cursor_hit
            && let Some(item0) = self.type_arena.items.get(item0_idx)
            && let Some(tomb_idx) = item0.right
            && let Some(tomb) = self.type_arena.items.get(tomb_idx)
            && tomb.deleted()
            && item0.id.client == tomb.id.client
            && tomb.id.clock == item0.id.clock + item0.len
        {
            let item_client = item0.id.client;
            if let Some(blocks) = self.items.get(&item_client)
                && let Some(pos) = blocks.find(item0.id.clock)
                && pos + 1 < blocks.len()
                && blocks.kind_at(pos) == BlockKind::Item(item0_idx)
                && blocks.kind_at(pos + 1) == BlockKind::DeletedItem(tomb_idx)
            {
                candidate = Some((item_client, pos, item0_idx, tomb_idx));
            }
        }

        if candidate.is_none() && is_eof {
            let client = self.client();
            if let Some(blocks) = self.items.get(&client) {
                let b_len = blocks.len();
                if b_len >= 2 {
                    // Case 1: tail of this client's timeline (`[.., item0,
                    // tomb]`).
                    let tail_pos = b_len - 2;
                    if let (BlockKind::Item(item0_idx), BlockKind::DeletedItem(tomb_idx)) =
                        (blocks.kind_at(tail_pos), blocks.kind_at(tail_pos + 1))
                        && let (Some(item0), Some(tomb)) = (
                            self.type_arena.items.get(item0_idx),
                            self.type_arena.items.get(tomb_idx),
                        )
                        && item0.right == Some(tomb_idx)
                        && tomb.right.is_none()
                    {
                        candidate = Some((client, tail_pos, item0_idx, tomb_idx));
                    }
                    // Case 2: sole live item in `ty` at timeline front with
                    // buddy tombstones behind it (`[item0, tomb, ...]`).
                    if candidate.is_none()
                        && let (BlockKind::Item(item0_idx), BlockKind::DeletedItem(tomb_idx)) =
                            (blocks.kind_at(0), blocks.kind_at(1))
                        && ty_start == Some(item0_idx)
                        && let Some(item0) = self.type_arena.items.get(item0_idx)
                        && item0.len == cur_len
                        && item0.right == Some(tomb_idx)
                    {
                        candidate = Some((client, 0, item0_idx, tomb_idx));
                    }
                }
            }
        }

        let Some((item_client, pos, item0_idx, tomb_idx)) = candidate else {
            return Ok(false);
        };
        let (Some(item0), Some(tomb)) = (
            self.type_arena.items.get(item0_idx),
            self.type_arena.items.get(tomb_idx),
        ) else {
            return Ok(false);
        };
        if item0.parent != Some(ty)
            || item0.parent_sub.is_some()
            || !item0.indexable()
            || item0.keep()
            || len >= item0.len
        {
            return Ok(false);
        }
        if !matches!(&item0.content, Content::String(s) if item0.len == s.len() as u64) {
            return Ok(false);
        }
        if !tomb.deleted()
            || tomb.parent != Some(ty)
            || tomb.parent_sub.is_some()
            || tomb.keep()
            || tomb.left != Some(item0_idx)
            || tomb.id.client != item_client
            || tomb.id.clock != item0.id.clock + item0.len
            || tomb.origin_left_id() != Some(item0.last_id())
            || tomb.origin_right_id() != item0.origin_right_id()
        {
            return Ok(false);
        }
        let mode_ok = if gc {
            matches!(tomb.content, Content::Deleted(_))
        } else {
            // Match `can_merge_pair`'s buddy-coalesce guard (`!(b.len() >
            // a.len() && b.len() > 32)`) so implicit tail removal stays
            // block-for-block identical to `transact_mut`.
            matches!(&tomb.content, Content::String(ts) if ts.len() <= 32 || ts.len() <= len as usize)
        };
        if !mode_ok {
            return Ok(false);
        }

        let cut_clock = item0.id.clock + (item0.len - len);
        self.type_arena.items.check_capacity(1)?;

        // Update the timeline first so a capacity failure leaves every
        // structure untouched.
        let blocks = self.items.get_mut(&item_client).expect("stored client");
        let b_len = blocks.len();
        blocks
            .shift_boundary(pos, cut_clock)
            .map_err(|_| JwstCodecError::IncompleteDocument(TOO_MANY_STRUCTS.into()))?;

        let (item0, tomb) = self
            .type_arena
            .items
            .get_two_mut(item0_idx, tomb_idx)
            .expect("distinct live items");
        if gc {
            if let Content::String(s) = &mut item0.content {
                let cut_byte = s.len() - len as usize;
                s.truncate(cut_byte);
                shrink_string_into_new(s);
            } else {
                unreachable!("checked above");
            }
            item0.len -= len;
            tomb.id.clock = cut_clock;
            tomb.len += len;
            if let Content::Deleted(d) = &mut tomb.content {
                *d = tomb.len;
            } else {
                unreachable!("checked above");
            }
            tomb.flags.clear_countable();
            tomb.set_origin_left_id(Some(Id::new(item_client, cut_clock - 1)));
        } else {
            if let (Content::String(item0_str), Content::String(tomb_str)) = (&mut item0.content, &mut tomb.content) {
                let cut_byte = item0_str.len() - len as usize;
                tomb_str.insert_str(0, &item0_str[cut_byte..]);
                item0_str.truncate(cut_byte);
                shrink_string_into_new(item0_str);
            } else {
                unreachable!("checked above");
            }
            item0.len -= len;
            tomb.id.clock = cut_clock;
            tomb.len += len;
            tomb.set_origin_left_id(Some(Id::new(item_client, cut_clock - 1)));
        }

        let (ty_ref, items) = self.type_arena.type_and_items(ty);
        ty_ref.len -= len;
        if let Some(markers) = &mut ty_ref.markers {
            markers.update_marker_changes(items, idx, -(len as i64), None);
        }
        let mut merged_any = false;
        if !gc
            && pos + 2 < b_len
            && let Some(blocks) = self.items.get_mut(&item_client)
        {
            while pos + 2 < blocks.len() && Self::merge_with_lefts(&mut self.type_arena, blocks, pos + 2) > 0 {
                merged_any = true;
            }
        }
        self.has_deleted_structs = true;
        self.commit_seq += 1;
        self.last_text_cursor = (idx > 0).then_some((self.commit_seq, ty, idx, item0_idx));
        if merged_any {
            self.finish_item_space();
        }
        Ok(true)
    }

    pub fn deep_compare(&self, other: &Self) -> bool {
        self.items.len() == other.items.len()
            && self.items.iter().all(|(&client, blocks)| {
                let Some(others) = other.items.get(&client) else {
                    return false;
                };
                blocks.len() == others.len()
                    && blocks.nodes(client).zip(others.nodes(client)).all(|(a, b)| {
                        if a.id != b.id || a.len != b.len {
                            return false;
                        }
                        match (a.as_item(), b.as_item()) {
                            (Some(l), Some(r)) => self.type_arena.items.get(l).expect("item").deep_compare(
                                &self.type_arena.items,
                                other.type_arena.items.get(r).expect("item"),
                                &other.type_arena.items,
                            ),
                            (None, None) => a.kind == b.kind,
                            _ => false,
                        }
                    })
            })
    }
}

#[cfg(test)]
mod tests {
    use y_octo_core::yata_store::{IdCore, YataStoreCore};

    use super::*;

    #[test]
    fn wire_delete_set_includes_tombstones_received_in_structs() {
        loom_model!({
            let source = DocOptions::from_identity(101, "source".into()).auto_gc(true).build();
            let mut receiver = DocOptions::from_identity(202, "receiver".into()).auto_gc(true).build();
            let mut text = source.get_or_create_text("body").unwrap();
            text.insert(0, "abc").unwrap();
            let state = source.get_state_vector();
            text.remove(1, 1).unwrap();

            let snapshot = source.encode_update_v1().unwrap();
            receiver.apply_update_from_binary_v1(&snapshot).unwrap();
            assert_eq!(receiver.encode_update_v1().unwrap(), snapshot);
            assert_eq!(receiver.get_or_create_text("body").unwrap().to_string(), "ac");

            let deletions = receiver.encode_state_as_update_v1(&state).unwrap();
            let update = Update::decode_v1(&deletions).unwrap();
            assert!(update.structs.is_empty());
            let store = receiver.store.read().unwrap();
            let generated = DocStore::generate_delete_set(&store.items);
            assert_eq!(generated[&101], OrderRange::from(1..2));
            assert_eq!(generated, update.delete_set);
        });
    }

    #[test]
    fn borrowed_update_matches_materialized_diff_at_mid_struct_clock() {
        loom_model!({
            let source = Doc::with_client(101);
            let mut receiver = Doc::with_client(202);
            let mut text = source.get_or_create_text("body").unwrap();
            text.insert(0, "ab").unwrap();
            receiver
                .apply_update_from_binary_v1(source.encode_update_v1().unwrap())
                .unwrap();
            let receiver_state = receiver.get_state_vector();

            text.insert(2, "😀c").unwrap();
            {
                // Both inserts were merged, so the receiver's clock falls
                // inside the struct being written.
                let store = source.store.read().unwrap();
                assert_eq!(store.items[&101].len(), 1);
                assert_eq!(store.items[&101].node(101, 0).unwrap().len(), 5);
            }
            for state in [
                StateVector::default(),
                StateVector::from([(101, 0)]),
                receiver_state.clone(),
            ] {
                let materialized = source
                    .store
                    .read()
                    .unwrap()
                    .diff_state_vector(&state)
                    .unwrap()
                    .encode_v1()
                    .unwrap();
                assert_eq!(source.encode_state_as_update_v1(&state).unwrap(), materialized);
            }

            receiver
                .apply_update_from_binary_v1(source.encode_state_as_update_v1(&receiver_state).unwrap())
                .unwrap();
            assert_eq!(receiver.get_or_create_text("body").unwrap().to_string(), "ab😀c");
            assert_eq!(receiver.get_state_vector(), source.get_state_vector());
            assert_eq!(
                source.encode_state_as_update_v1(&receiver.get_state_vector()).unwrap(),
                [0, 0]
            );
        });
    }

    #[test]
    fn test_get_state() {
        loom_model!({
            let doc_store = DocStore::with_client(1);
            let state = doc_store.get_state(1);
            assert_eq!(state, 0);
        });

        loom_model!({
            let mut doc_store = DocStore::with_client(1);

            let client_id = 1;

            let struct_info1 = Node::new_gc(Id::new(1, 1), 5);
            let struct_info2 = Node::new_skip(Id::new(1, 6), 7);

            for node in [struct_info1, struct_info2] {
                doc_store.add_node(node).unwrap();
            }

            let state = doc_store.get_state(client_id);

            assert_eq!(state, struct_info2.clock() + struct_info2.len());

            assert!(doc_store.self_check().is_ok());
        });
    }

    #[test]
    fn test_get_state_vector() {
        loom_model!({
            let doc_store = DocStore::with_client(1);
            let state_map = doc_store.get_state_vector();
            assert!(state_map.is_empty());
        });

        loom_model!({
            let mut doc_store = DocStore::with_client(1);

            let client1 = 1;
            let struct_info1 = Node::new_gc((1, 0).into(), 5);

            let client2 = 2;
            let struct_info2 = Node::new_gc((2, 0).into(), 6);
            let struct_info3 = Node::new_skip((2, 6).into(), 1);

            {
                let node = struct_info1;
                doc_store.add_node(node).unwrap();
            }
            for node in [struct_info2, struct_info3] {
                doc_store.add_node(node).unwrap();
            }

            let state_map = doc_store.get_state_vector();

            assert_eq!(state_map.get(&client1), struct_info1.clock() + struct_info1.len());
            assert_eq!(state_map.get(&client2), struct_info3.clock() + struct_info3.len());

            assert!(doc_store.self_check().is_ok());
        });
    }

    #[test]
    fn test_add_item() {
        loom_model!({
            let mut doc_store = DocStore::with_client(1);

            let struct_info1 = Node::new_gc(Id::new(1, 0), 5);
            let struct_info2 = Node::new_skip(Id::new(1, 5), 1);
            let struct_info3_err = Node::new_skip(Id::new(1, 5), 1);
            let struct_info3 = Node::new_skip(Id::new(1, 6), 1);

            assert!(doc_store.add_node(struct_info1).is_ok());
            assert!(doc_store.add_node(struct_info2).is_ok());
            assert_eq!(
                doc_store.add_node(struct_info3_err),
                Err(JwstCodecError::StructClockInvalid { expect: 6, actually: 5 })
            );
            assert!(doc_store.add_node(struct_info3).is_ok());
            assert_eq!(
                doc_store.get_state(struct_info1.client()),
                struct_info3.clock() + struct_info3.len()
            );
        });
    }

    #[test]
    fn test_get_item() {
        loom_model!({
            let mut doc_store = DocStore::with_client(1);
            let struct_info = Node::new_gc(Id::new(1, 0), 10);
            doc_store.add_node(struct_info).unwrap();

            assert_eq!(doc_store.get_node(Id::new(1, 9)), Some(struct_info));
        });

        loom_model!({
            let mut doc_store = DocStore::with_client(1);
            let struct_info1 = Node::new_gc(Id::new(1, 0), 10);
            let struct_info2 = Node::new_gc(Id::new(1, 10), 20);
            doc_store.add_node(struct_info1).unwrap();
            doc_store.add_node(struct_info2).unwrap();

            assert_eq!(doc_store.get_node(Id::new(1, 25)), Some(struct_info2));
        });

        loom_model!({
            let doc_store = DocStore::with_client(1);

            assert_eq!(doc_store.get_node(Id::new(1, 0)), None);
        });

        loom_model!({
            let mut doc_store = DocStore::with_client(1);
            let struct_info1 = Node::new_gc(Id::new(1, 0), 10);
            let struct_info2 = Node::new_gc(Id::new(1, 10), 20);
            doc_store.add_node(struct_info1).unwrap();
            doc_store.add_node(struct_info2).unwrap();

            assert_eq!(doc_store.get_node(Id::new(1, 35)), None);
        });

        loom_model!({
            let mut failures: Vec<&'static str> = Vec::new();

            {
                let mut doc_store = DocStore::with_client(1);
                let struct_info = Node::new_gc(Id::new(1, 0), 1);
                doc_store.add_node(struct_info).unwrap();

                let items = doc_store.items.get(&1).unwrap();
                let result =
                    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| DocStore::get_node_index(items, 1)));

                match result {
                    Ok(index) if index.is_none() => {}
                    Ok(_) => failures.push("len=1 clock beyond end should return None"),
                    Err(_) => failures.push("len=1 clock beyond end should not panic"),
                }
            }

            {
                let mut doc_store = DocStore::with_client(1);
                let struct_info1 = Node::new_gc(Id::new(1, 0), 1);
                let struct_info2 = Node::new_gc(Id::new(1, 1), 1);
                doc_store.add_node(struct_info1).unwrap();
                doc_store.add_node(struct_info2).unwrap();

                let items = doc_store.items.get(&1).unwrap();
                let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    DocStore::get_node_index(items, u64::MAX)
                }));

                match result {
                    Ok(index) if index.is_none() => {}
                    Ok(_) => failures.push("huge clock should return None"),
                    Err(_) => failures.push("huge clock should not panic"),
                }
            }

            assert!(
                failures.is_empty(),
                "get_node_index edge cases failed: {}",
                failures.join(", ")
            );
        });
    }

    #[test]
    fn test_split_node_at() {
        loom_model!({
            let mut store = DocStore::with_client(1);
            for (client, text, expected) in [(1, "octo", ["oc", "to"]), (2, "a😀b", ["a�", "�b"])] {
                let id = Id::new(client, 0);
                let item = ItemBuilder::new().id(id).content(Content::String(text.into())).build();
                let node = Node::store_item(&mut store.type_arena, item);
                store.add_node(node).unwrap();
                let (left, right) = store.split_node(id, 2).unwrap();
                assert_eq!(left.as_item(), node.as_item());
                assert_eq!((left.len, right.len), (2, 2));
                let a = left.item(&store.type_arena);
                let b = right.item(&store.type_arena);
                assert_eq!((a.right, b.left), (right.as_item(), left.as_item()));
                assert_eq!(a.content, Content::String(expected[0].into()));
                assert_eq!(b.content, Content::String(expected[1].into()));
                assert_eq!(b.origin_left_id(), Some(Id::new(client, 1)));
            }
        });
    }

    #[test]
    fn get_or_create_type_keeps_root_after_first_handle_drops() {
        loom_model!({
            let mut store = DocStore::with_client(1);
            let first = store.get_or_create_type("root").unwrap();
            let second = store.get_or_create_type("root").unwrap();
            assert_eq!(first, second);
            assert_eq!(store.types["root"], first);
            assert_eq!(store.type_arena.len(), 1);
            assert_eq!(store.type_arena[first].root_name(), Some("root"));

            let doc = Doc::with_client(1);
            {
                let _first = doc.get_or_create_text("t").unwrap();
            }
            let mut second = doc.get_or_create_text("t").unwrap();
            second.insert(0, "alive").unwrap();
            assert_eq!(second.to_string(), "alive");
        });
    }

    #[test]
    fn remote_repair_created_root_survives_item_delete_and_gc() {
        loom_model!({
            let src = Doc::with_client(1);
            let mut src_text = src.get_or_create_text("remote_root").unwrap();
            src_text.insert(0, "hi").unwrap();
            let create_update = src.encode_update_v1().unwrap();

            let mut dst = Doc::with_client(2);
            dst.apply_update_from_binary_v1(create_update).unwrap();
            let root = dst.store.read().unwrap().types["remote_root"];

            src_text.remove(0, 2).unwrap();
            let delete_update = src.encode_update_v1().unwrap();
            dst.apply_update_from_binary_v1(delete_update).unwrap();
            dst.gc().unwrap();

            {
                let store = dst.store.read().unwrap();
                assert_eq!(store.types["remote_root"], root);
                assert_eq!(store.type_arena[root].root_name(), Some("remote_root"));
            }
            let mut dst_text = dst.get_or_create_text("remote_root").unwrap();
            dst_text.insert(0, "ok").unwrap();
            assert_eq!(dst_text.to_string(), "ok");
        });
    }

    /// A struct that names a root for the first time and carries a type
    /// needs two slots: with one left, neither is taken.
    #[test]
    fn a_full_arena_refuses_a_remote_type_without_leaving_its_root() {
        loom_model!({
            let source = Doc::with_client(1);
            source
                .get_or_create_array("fresh")
                .unwrap()
                .push(source.create_map().unwrap())
                .unwrap();
            let update = source.encode_update_v1().unwrap();

            let mut target = Doc::with_client(2);
            target.store.write().unwrap().type_arena.set_limit(Some(1));
            assert!(matches!(
                target.apply_update_from_binary_v1(&update),
                Err(JwstCodecError::IncompleteDocument(_))
            ));
            {
                let store = target.store.read().unwrap();
                assert!(store.types.is_empty());
                assert_eq!(store.type_arena.len(), 0);
                assert!(store.items.is_empty());
            }

            target.store.write().unwrap().type_arena.set_limit(None);
            target.apply_update_from_binary_v1(&update).unwrap();
            assert_eq!(target.get_or_create_array("fresh").unwrap().len(), 1);
            assert_eq!(target.store.read().unwrap().type_arena.len(), 2);
        });
    }

    #[test]
    #[cfg_attr(loom, ignore)]
    fn split_node_at_repeated_splits_do_not_amplify_capacity() {
        let (n, k) = if cfg!(miri) { (1024, 8) } else { (64 * 1024, 256) };

        let mut src = Doc::with_client(1);
        src.get_or_create_text("text")
            .unwrap()
            .insert(0, "a".repeat(n))
            .unwrap();
        let base_update = src.encode_update_v1().unwrap();

        let mut dst = Doc::with_client(2);
        dst.apply_update_from_binary_v1(base_update).unwrap();
        let mut text = dst.get_or_create_text("text").unwrap();
        for i in 0..k {
            text.insert((1 + 2 * i) as u64, "x").unwrap();
        }

        let edits = dst.encode_state_as_update_v1(&src.get_state_vector()).unwrap();
        src.apply_update_from_binary_v1(edits).unwrap();
        for doc in [&dst, &src] {
            let store = doc.store.read().unwrap();
            let client1_items = store.items.get(&1).unwrap();
            let mut fragments = 0usize;
            let mut total_cap = 0usize;
            for node in client1_items.nodes(1) {
                if let Some(item) = node.as_item().and_then(|i| store.type_arena.items.get(i))
                    && let Content::String(s) = &item.content
                {
                    fragments += 1;
                    total_cap += s.capacity();
                }
            }
            assert_eq!(fragments, k + 1);
            assert!(
                total_cap <= 2 * n,
                "split fragments amplified capacity: total_cap={total_cap} > 2*n={}",
                2 * n
            );
        }
    }

    #[test]
    fn test_split_and_get() {
        loom_model!({
            let mut doc_store = DocStore::with_client(1);
            let struct_info1 = Node::store_item(
                &mut doc_store.type_arena,
                ItemBuilder::new()
                    .id((1, 0).into())
                    .content(Content::String(String::from("octo")))
                    .build(),
            );

            let struct_info2 = Node::store_item(
                &mut doc_store.type_arena,
                ItemBuilder::new()
                    .id((1, struct_info1.len()).into())
                    .left_id(Some(struct_info1.id()))
                    .content(Content::String(String::from("base")))
                    .build(),
            );
            let s1_ref = struct_info1;
            doc_store.add_node(struct_info1).unwrap();
            doc_store.add_node(struct_info2).unwrap();

            let s1 = doc_store.get_node(Id::new(1, 0)).unwrap();
            assert_eq!(s1, s1_ref);
            let left = doc_store.split_at_and_get_left((1, 1)).unwrap();
            assert_eq!(left.len(), 2); // octo => oc_to

            // s1 used to be (1, 4), but it actually ref of first item in store,
            // so now it should be (1, 2)
            assert_eq!(
                s1.as_item(),
                left.as_item(),
                "doc internal mutation should not modify the pointer"
            );
            let right = doc_store.split_at_and_get_right((1, 5)).unwrap();
            assert_eq!(right.len(), 3); // base => b_ase
        });
    }

    #[test]
    fn should_mark_changed_items() {
        loom_model!({
            let doc = DocOptions::new().with_client_id(1).build();

            let arr = doc.get_or_create_array("arr").unwrap();
            let text = doc.create_text().unwrap();
            let map = doc.create_map().unwrap();

            // what the transaction collected so far
            fn collected(tx: &mut TransactionMut<'_>) -> ChangedTypeRefs {
                tx.store_mut().get_changed()
            }

            doc.transact_mut(None, |tx| {
                tx.array(&arr)?.insert(0, Value::from(text.clone()))?;
                tx.array(&arr)?.insert(1, Value::from(map.clone()))?;
                let changed = collected(tx);
                // for array, we will only record the type ref itself
                assert_eq!(changed.len(), 1);
                assert_eq!(changed.get(&arr.0.id.unwrap()), Some(&vec![]));

                tx.text(&text)?.insert(0, "hello world")?;
                tx.text(&text)?.remove(5, 6)?;
                let changed = collected(tx);
                assert_eq!(changed.len(), 1);
                assert_eq!(changed.get(&text.0.id.unwrap()), Some(&vec![]));

                tx.map(&map)?.insert("key".into(), 123)?;
                let changed = collected(tx);
                assert_eq!(changed.len(), 1);
                assert_eq!(changed.get(&map.0.id.unwrap()), Some(&vec!["key".into()]));

                tx.map(&map)?.remove("key");
                let changed = collected(tx);
                assert_eq!(changed.len(), 1);
                assert_eq!(changed.get(&map.0.id.unwrap()), Some(&vec!["key".into()]));

                tx.array(&arr)?.remove(0, 1)?;
                let changed = collected(tx);
                assert_eq!(changed.len(), 2);
                // text's children mark parent(text) changed
                assert_eq!(changed.get(&text.0.id.unwrap()), Some(&vec![]));
                // text mark parent(arr) changed
                assert_eq!(changed.get(&arr.0.id.unwrap()), Some(&vec![]));
                Ok(())
            })
            .unwrap();

            // the collector is per transaction
            assert!(doc.store.read().unwrap().collector.is_empty());
        });
    }

    #[test]
    fn should_replace_gc_item_with_content_deleted() {
        loom_model!({
            let mut item1 = ItemBuilder::new()
                .id((1, 0).into())
                .content(Content::String(String::from("octo")))
                .build();
            let item2 = ItemBuilder::new()
                .id((1, 4).into())
                .content(Content::String(String::from("base")))
                .build();

            item1.delete();

            let mut store = DocStore::with_client(1);

            for item in [item1, item2] {
                let node = Node::store_item(&mut store.type_arena, item);
                store.add_node(node).unwrap();
            }

            let ds = store.get_delete_sets();
            store.gc_delete_set(&ds);

            assert_eq!(
                &store.get_node((1, 0)).unwrap().item(&store.type_arena).content,
                &Content::Deleted(4)
            );
        });
    }

    #[test]
    fn should_gc_type_items() {
        loom_model!({
            let doc = DocOptions::new().with_client_id(1).build();

            let mut arr = doc.get_or_create_array("arr").unwrap();
            let mut text = doc.create_text().unwrap();

            arr.insert(0, Value::from(text.clone())).unwrap();

            text.insert(0, "hello world").unwrap();
            text.remove(5, 6).unwrap();

            arr.remove(0, 1).unwrap();
            assert_eq!(arr.len(), 0);
            let mut store = doc.store.write().unwrap();
            let ds = store.get_delete_sets();
            store.gc_delete_set(&ds);

            assert_eq!(
                &store.get_node((1, 0)).unwrap().item(&store.type_arena).content,
                &Content::Deleted(1)
            );

            // "hello" and " world" GCd, and merged by the commit
            let children = store.get_node((1, 7)).unwrap();
            assert_eq!(children, Node::new_gc((1, 1).into(), 11));
            assert_eq!(children.len(), 11);
        });
    }

    /// Yjs `Item.gc(store, parentGCd)`: children become GC structs only when
    /// their parent type item is collected. A kept (or otherwise not
    /// collected) deleted parent leaves its deleted children as items with
    /// `ContentDeleted`, so the parent's item list stays linked.
    #[test]
    fn should_only_replace_children_of_collected_types() {
        loom_model!({
            let doc = DocOptions::new().with_client_id(1).auto_gc(false).build();

            let mut arr = doc.get_or_create_array("arr").unwrap();
            let mut text = doc.create_text().unwrap();
            arr.insert(0, Value::from(text.clone())).unwrap();
            text.insert(0, "hello").unwrap();
            arr.remove(0, 1).unwrap();

            let mut store = doc.store.write().unwrap();
            // keep the text item (1, 0) itself
            let idx = store.get_node((1, 0)).unwrap().as_item().unwrap();
            store.type_arena.items.get_mut(idx).unwrap().flags.set_keep();
            let ds = store.get_delete_sets();
            store.gc_delete_set(&ds);

            assert!(matches!(
                &store.get_node((1, 0)).unwrap().item(&store.type_arena).content,
                Content::Type(_)
            ));
            let hello = store.get_node((1, 1)).unwrap();
            assert!(hello.is_item());
            assert_eq!(&hello.item(&store.type_arena).content, &Content::Deleted(5));
        });
    }

    #[test]
    fn should_gc_multi_client_ds() {
        loom_model!({
            let bin = {
                let doc = DocOptions::new().with_client_id(1).build();
                let mut pages = doc.get_or_create_map("pages").unwrap();
                let page1 = doc.create_text().unwrap();
                let mut page1_ref = page1.clone();
                pages.insert("page1".to_string(), Value::from(page1)).unwrap();
                page1_ref.insert(0, "hello").unwrap();
                doc.encode_update_v1().unwrap()
            };

            let mut doc = DocOptions::new().with_client_id(2).build();
            doc.apply_update_from_binary_v1(bin).unwrap();
            let mut pages = doc.get_or_create_map("pages").unwrap();
            if let Value::Text(mut page1) = pages.get("page1").unwrap() {
                page1.insert(5, " world").unwrap();
            }

            pages.remove("page1");

            let mut store = doc.store.write().unwrap();
            let ds = store.get_delete_sets();
            store.gc_delete_set(&ds);

            assert_eq!(
                &store.get_node((1, 0)).unwrap().item(&store.type_arena).content,
                &Content::Deleted(1)
            );

            assert_eq!(
                store.get_node((1, 1)).unwrap(), // "hello" GCd
                Node::new_gc((1, 1).into(), 5)
            );

            assert_eq!(
                store.get_node((2, 0)).unwrap(), // " world" GCd
                Node::new_gc((2, 0).into(), 6)
            );
        });
    }

    /// Splitting the merged tombstones of a map key at the origin of a remote
    /// value leaves the key's last value in the right half; the next local
    /// value must go after it, not between the halves where it is deleted.
    #[test]
    fn splitting_the_last_value_of_a_key_keeps_the_key_on_it() {
        loom_model!({
            let mut doc = DocOptions::new().with_client_id(2).build();
            let mut map = doc.get_or_create_map("map").unwrap();
            map.insert("k".into(), 1).unwrap();
            map.insert("k".into(), 2).unwrap();

            // a peer with a smaller client ID overwrites the value (2, 1)
            let mut peer = DocOptions::new().with_client_id(1).build();
            peer.apply_update_from_binary_v1(doc.encode_update_v1().unwrap())
                .unwrap();
            peer.get_or_create_map("map")
                .unwrap()
                .insert("k".into(), "peer")
                .unwrap();

            map.insert("k".into(), 3).unwrap();
            map.remove("k");
            {
                let store = doc.store.read().unwrap();
                let node = store.get_node((2, 0)).unwrap();
                assert_eq!((node.id(), node.len()), (Id::new(2, 0), 3), "merged tombstones");
            }

            // splits (2, 0..3) after (2, 1); the peer's value lands before
            // (2, 2) and is deleted
            doc.apply_update_from_binary_v1(peer.encode_update_v1().unwrap())
                .unwrap();
            assert_eq!(map.get("k"), None);

            map.insert("k".into(), "local").unwrap();
            assert_eq!(map.get("k"), Some(Value::from("local")));

            peer.apply_update_from_binary_v1(doc.encode_update_v1().unwrap())
                .unwrap();
            assert_eq!(
                peer.get_or_create_map("map").unwrap().get("k"),
                Some(Value::from("local"))
            );
        });
    }

    #[test]
    fn should_merge_same_sibling_items() {
        loom_model!({
            let mut store = DocStore::with_client(1);
            let nodes = [
                Node::new_gc((1, 0).into(), 2),
                Node::new_gc((1, 2).into(), 2),
                Node::new_skip((1, 4).into(), 2),
                Node::store_item(
                    &mut store.type_arena,
                    ItemBuilder::new()
                        .id((1, 6).into())
                        .content(Content::String(String::from("hello")))
                        .build(),
                ),
                // actually not mergable, due to runtime continuous check
                // will cover it in [test_merge_same_sibling_items2]
                Node::store_item(
                    &mut store.type_arena,
                    ItemBuilder::new()
                        .id((1, 11).into())
                        .content(Content::String(String::from("world")))
                        .left_id(Some((1, 11).into()))
                        .build(),
                ),
            ];
            for node in nodes {
                store.add_node(node).unwrap();
            }

            store.make_continuous(store.get_state_vector());

            assert_eq!(store.items.get(&1).unwrap().len(), 4);
        });
    }

    #[test]
    fn test_merge_same_sibling_items2() {
        loom_model!({
            let doc = Doc::new();

            let mut text = doc.get_or_create_text("text").unwrap();
            text.insert(0, "a").unwrap();
            text.insert(1, "b").unwrap();
            text.insert(2, "c").unwrap();
            text.insert(3, ", hello").unwrap();

            assert_eq!(text.to_string(), "abc, hello");

            // every commit merges the structs it added
            assert_eq!(doc.store.read().unwrap().items.get(&1).unwrap().len(), 1);
            assert_eq!(text.to_string(), "abc, hello");
        });
    }

    /// A conflict scan whose list is full refuses the struct before
    /// anything of it is linked: its type leaves the arena again, and the
    /// struct is taken once the list has room.
    #[test]
    fn a_full_conflict_scan_refuses_a_struct_and_leaves_nothing_of_it() {
        loom_model!({
            // three peers put a value at the start of the same empty array
            let mut target = Doc::with_client(9);
            let mut reference = Doc::with_client(8);
            for client in 1..=3 {
                let peer = Doc::with_client(client);
                peer.get_or_create_array("list").unwrap().push(client as i32).unwrap();
                let update = peer.encode_update_v1().unwrap();
                target.apply_update_from_binary_v1(&update).unwrap();
                reference.apply_update_from_binary_v1(&update).unwrap();
            }
            // a fourth, with a larger client, puts a map there: its scan
            // walks the three values
            let late = Doc::with_client(5);
            late.get_or_create_array("list")
                .unwrap()
                .push(late.create_map().unwrap())
                .unwrap();
            let update = late.encode_update_v1().unwrap();
            reference.apply_update_from_binary_v1(&update).unwrap();

            let before = target.encode_update_v1().unwrap();
            let types_before = target.store.read().unwrap().type_arena.len();
            for limit in 0..3 {
                target.store.write().unwrap().scan_limit = Some(limit);
                assert_eq!(
                    target.apply_update_from_binary_v1(&update),
                    Err(JwstCodecError::IncompleteDocument(
                        "the conflict scan holds too many candidates".into()
                    )),
                    "a scan of {limit} candidates"
                );
                let store = target.store.read().unwrap();
                assert_eq!(store.type_arena.len(), types_before, "the map left the arena");
                assert_eq!(store.get_state(5), 0);
                assert!(store.items.get(&5).is_none_or(|blocks| blocks.is_empty()));
                store.self_check().unwrap();
                drop(store);
                assert_eq!(target.get_or_create_array("list").unwrap().len(), 3);
                assert_eq!(target.encode_update_v1().unwrap(), before);
            }

            // a list that takes the three candidates: the struct is linked
            target.store.write().unwrap().scan_limit = Some(3);
            target.apply_update_from_binary_v1(&update).unwrap();
            {
                let store = target.store.read().unwrap();
                assert_eq!(store.type_arena.len(), types_before + 1);
                store.self_check().unwrap();
            }
            assert_eq!(target.get_or_create_array("list").unwrap().len(), 4);
            assert_eq!(
                target.encode_update_v1().unwrap(),
                reference.encode_update_v1().unwrap()
            );
        });
    }

    /// The clocks under the key `k` of the root map `map`, in the order of
    /// their list, with whether each is deleted.
    fn key_clocks(doc: &Doc) -> Vec<(u64, u64, bool)> {
        let store = doc.store.read().unwrap();
        let Some(ty) = store.types.get("map") else {
            return Vec::new();
        };
        let mut cursor = store.type_arena[*ty].map_get("k").copied().flatten();
        let mut clocks = Vec::new();
        while let Some(idx) = cursor {
            let item = store.type_arena.items.get(idx).expect("an item of the key");
            for clock in (item.id.clock..item.id.clock + item.len).rev() {
                clocks.push((item.id.client, clock, item.deleted()));
            }
            cursor = item.left;
        }
        clocks.reverse();
        clocks
    }

    #[test]
    fn concurrent_values_of_a_key_leave_the_last_one_whatever_the_order_of_arrival() {
        loom_model!({
            // three replicas set the key without seeing each other
            let docs: Vec<Doc> = (1..=3u64)
                .map(|client| {
                    let doc = Doc::with_client(client);
                    doc.get_or_create_map("map")
                        .unwrap()
                        .insert("k".into(), format!("value {client}"))
                        .unwrap();
                    doc
                })
                .collect();
            let updates: Vec<Vec<u8>> = docs.iter().map(|doc| doc.encode_update_v1().unwrap()).collect();
            let orders: [[usize; 3]; 6] = [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]];
            let mut states = Vec::new();
            for order in orders {
                let mut doc = Doc::with_client(9);
                for at in order {
                    doc.apply_update_from_binary_v1(&updates[at]).unwrap();
                    // at most the last value of the key is not deleted
                    let clocks = key_clocks(&doc);
                    let (last, before) = clocks.split_last().unwrap();
                    assert!(before.iter().all(|(_, _, deleted)| *deleted), "{clocks:?}");
                    assert!(!last.2, "{clocks:?}");
                }
                // the values are in the order of their clients: the last wins
                assert_eq!(key_clocks(&doc), [(1, 0, true), (2, 0, true), (3, 0, false)]);
                assert_eq!(
                    doc.get_or_create_map("map").unwrap().get("k"),
                    Some(Value::from("value 3"))
                );
                states.push((doc.get_delete_sets(), doc.encode_update_v1().unwrap()));
            }
            assert!(states.windows(2).all(|pair| pair[0] == pair[1]), "the orders diverged");
        });
    }

    /// A replica of one map key next to what `y-octo-core` makes of it: the
    /// list of the key as a `YataStoreCore`, linked as
    /// `decide_integrate_link` says.
    struct KeyReplica {
        doc: Doc,
        map: Map,
        core: YataStoreCore,
        /// the structs the replica holds, in the order it took them
        known: Vec<(IdCore, Option<IdCore>)>,
    }

    impl KeyReplica {
        fn new(client: u64, gc: bool, key: (u64, u64)) -> Self {
            let doc = DocOptions::new().with_client_id(client).auto_gc(gc).build();
            let map = doc.get_or_create_map("map").unwrap();
            Self {
                doc,
                map,
                core: YataStoreCore::with_key(key.0, key.1),
                known: Vec::new(),
            }
        }

        /// The clocks of the list of the core, with whether each is deleted.
        fn core_clocks(&self) -> Vec<(u64, u64, bool)> {
            let mut clocks = Vec::new();
            let mut cursor = self.core.start();
            while let Some(idx) = cursor {
                let item = self.core.items()[idx as usize];
                for clock in item.id.clock..item.id.clock + item.len {
                    clocks.push((item.id.client, clock, item.deleted));
                }
                cursor = item.right;
            }
            clocks
        }

        /// Links a value into the list of the core as `DocStore` links it
        /// under a map key.
        fn integrate(&mut self, id: IdCore, origin_left: Option<IdCore>) {
            let idx = self.core.integrate(id, 1, origin_left, None).unwrap();
            let item = self.core.items()[idx as usize];
            let plan = decide_integrate_link(item.left.is_some(), item.right.is_some(), true, false, true);
            assert!(!plan.set_list_start && !plan.add_list_len);
            assert_eq!(plan.set_map_winner, item.right.is_none());
            if plan.delete_prev_map_winner {
                let left = self.core.items()[item.left.unwrap() as usize];
                self.core
                    .delete_range(left.id.client, left.id.clock, left.id.clock + left.len)
                    .unwrap();
            }
            if plan.delete_self {
                self.core.delete_range(id.client, id.clock, id.clock + 1).unwrap();
            }
            self.known.push((id, origin_left));
        }

        /// The replica sets the key.
        fn set(&mut self, value: &str) {
            let client = self.doc.client();
            let id = IdCore {
                client,
                clock: self.core.get_state(client),
            };
            // a new value is typed after the last clock of the key
            let origin_left = self
                .core_clocks()
                .last()
                .map(|&(client, clock, _)| IdCore { client, clock });
            self.map.insert("k".into(), value).unwrap();
            assert_eq!(self.doc.get_state_vector().get(&client), id.clock + 1);
            self.integrate(id, origin_left);
        }

        /// The replica removes the key, if it has a value.
        fn remove(&mut self) {
            self.map.remove("k");
            if let Some(&(client, clock, false)) = self.core_clocks().last() {
                self.core.delete_range(client, clock, clock + 1).unwrap();
            }
        }

        /// The replica takes everything `from` holds.
        fn receive(&mut self, from: &KeyReplica) {
            self.doc
                .apply_update_from_binary_v1(from.doc.encode_update_v1().unwrap())
                .unwrap();
            for (id, origin_left) in from.known.clone() {
                if self.core.node_id(id).is_none() {
                    self.integrate(id, origin_left);
                }
            }
            for (client, clock, deleted) in from.core_clocks() {
                if deleted {
                    self.core.delete_range(client, clock, clock + 1).unwrap();
                }
            }
        }

        /// The document and the core hold the same list, and at most its
        /// last clock is not deleted.
        fn check(&self, values: &HashMap<(u64, u64), String>) {
            let clocks = key_clocks(&self.doc);
            assert_eq!(clocks, self.core_clocks());
            let expected = match clocks.split_last() {
                Some((last, before)) => {
                    assert!(before.iter().all(|(_, _, deleted)| *deleted), "{clocks:?}");
                    (!last.2).then(|| Value::from(values[&(last.0, last.1)].as_str()))
                }
                None => None,
            };
            assert_eq!(self.map.get("k"), expected);
            self.doc.store.read().unwrap().self_check().unwrap();
        }
    }

    /// Replicas set and remove one map key and exchange what they hold in
    /// any order. Each is held to a `YataStoreCore` (the list of the key,
    /// made with a key of its own) whose links are what
    /// `decide_integrate_link` says: the same clocks in the same order with
    /// the same deletions, of which at most the last one is not deleted, and
    /// that one is the value of the key.
    #[test]
    #[cfg_attr(loom, ignore)]
    fn a_map_key_is_the_list_of_the_core_linked_as_the_kernel_says() {
        let mut state = 0x9E37_79B9_7F4A_7C15u64;
        let mut below = move |n: u64| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state % n
        };
        let rounds = if cfg!(miri) { 2 } else { 40 };
        let steps = if cfg!(miri) { 30 } else { 120 };
        for round in 0..rounds {
            let count = 2 + below(3) as usize;
            let mut replicas: Vec<KeyReplica> = (0..count)
                .map(|at| KeyReplica::new(at as u64 + 1, (at + round) % 2 == 0, (below(u64::MAX), below(u64::MAX))))
                .collect();
            let mut values: HashMap<(u64, u64), String> = HashMap::new();
            for step in 0..steps {
                let at = below(count as u64) as usize;
                match below(10) {
                    0..=3 => {
                        let client = at as u64 + 1;
                        let value = format!("{round}/{step}");
                        values.insert((client, replicas[at].core.get_state(client)), value.clone());
                        replicas[at].set(&value);
                    }
                    4 => replicas[at].remove(),
                    _ => {
                        let from = below(count as u64) as usize;
                        if from != at {
                            let (low, high) = replicas.split_at_mut(from.max(at));
                            if from < at {
                                high[0].receive(&low[from]);
                            } else {
                                low[at].receive(&high[0]);
                            }
                        }
                    }
                }
                replicas[at].check(&values);
            }
            // everybody takes what everybody holds: one list, one value
            for _ in 0..2 {
                for at in 0..count {
                    for from in 0..count {
                        if from != at {
                            let (low, high) = replicas.split_at_mut(from.max(at));
                            if from < at {
                                high[0].receive(&low[from]);
                            } else {
                                low[at].receive(&high[0]);
                            }
                        }
                    }
                }
            }
            let first = key_clocks(&replicas[0].doc);
            for replica in &replicas {
                replica.check(&values);
                assert_eq!(key_clocks(&replica.doc), first, "round {round}");
                assert_eq!(replica.map.get("k"), replicas[0].map.get("k"));
            }
        }
    }

    /// A struct that names a type far below a root as its parent: every
    /// type above it is asked for, and none is kept in a set.
    #[test]
    #[cfg_attr(loom, ignore)]
    fn a_remote_type_under_a_deep_parent_is_linked() {
        let depth = if cfg!(miri) { 40 } else { 400 };
        let source = Doc::with_client(1);
        let mut parent = source.get_or_create_map("root").unwrap();
        for _ in 0..depth {
            let child = source.create_map().unwrap();
            parent.insert("child".into(), child.clone()).unwrap();
            parent = child;
        }
        let mut target = Doc::with_client(2);
        target
            .apply_update_from_binary_v1(source.encode_update_v1().unwrap())
            .unwrap();
        // one more type at the bottom, sent on its own
        let state = source.get_state_vector();
        parent.insert("leaf".into(), source.create_array().unwrap()).unwrap();
        target
            .apply_update_from_binary_v1(source.encode_state_as_update_v1(&state).unwrap())
            .unwrap();
        let store = target.store.read().unwrap();
        assert_eq!(store.type_arena.len(), depth + 2);
        store.self_check().unwrap();
        drop(store);
        assert_eq!(target.encode_update_v1().unwrap(), source.encode_update_v1().unwrap());
    }

    #[test]
    #[cfg_attr(loom, ignore)]
    fn delete_item_leaf_fast_path_and_nested_subtree_and_marker_flag() {
        // Leaf deletion + nested Content::Type subtree deletion
        let doc = DocOptions::new().with_client_id(1).auto_gc(false).build();
        let mut root_arr = doc.get_or_create_array("arr").unwrap();
        let mut nested_text = doc.create_text().unwrap();
        let mut nested_map = doc.create_map().unwrap();
        nested_text.insert(0, "hello").unwrap();
        nested_map.insert("k".into(), "v").unwrap();
        root_arr.push(1i32).unwrap();
        root_arr.push(nested_text.clone()).unwrap();
        root_arr.push(nested_map.clone()).unwrap();

        // Leaf remove
        root_arr.remove(0, 1).unwrap();
        assert_eq!(root_arr.len(), 2);
        doc.store.read().unwrap().self_check().unwrap();

        // Nested subtree remove (Content::Type)
        root_arr.remove(0, 2).unwrap();
        assert_eq!(root_arr.len(), 0);
        assert_eq!(nested_text.len(), 0);
        assert!(nested_map.is_empty());
        doc.store.read().unwrap().self_check().unwrap();

        // Deleting an item via delete_range / undo must mark markers as
        // may_have_unindexed so subsequent inserts repair markers pointing at
        // tombstones without hitting debug_assert or stale indices.
        let doc2 = Doc::with_client(1);
        let mut text = doc2.get_or_create_text("t").unwrap();
        let um = UndoManager::<()>::new(&doc2, [UndoScope::from(&text)], UndoOptions::default()).unwrap();
        text.insert(0, "aaaaabbbbbccccc").unwrap();
        um.stop_capturing().unwrap();
        // Create markers inside the text
        text.insert(5, "X").unwrap();
        text.insert(11, "Y").unwrap();
        um.stop_capturing().unwrap();
        // Undo deletes Y and X, then insert again to trigger marker repair
        assert!(um.undo().unwrap().is_some());
        text.insert(6, "Z").unwrap();
        assert_eq!(text.to_string(), "aaaaaXZbbbbbccccc");
        doc2.store.read().unwrap().self_check().unwrap();
    }

    #[test]
    #[cfg_attr(loom, ignore)]
    fn merge_with_lefts_range_handles_all_contents_keep_map_and_markers() {
        // 1. String + markers in head / middle / tail + shift-to-zero eviction
        let doc = Doc::with_client(1);
        let text = doc.get_or_create_text("t").unwrap();
        doc.transact_mut(None, |tx| {
            let mut w = tx.text(&text)?;
            // Insert 60 separate chunks in one transaction so they stay
            // unmerged until commit.
            for i in 0..60u64 {
                w.insert(i * 2, "ab")?;
            }
            Ok(())
        })
        .unwrap();
        assert_eq!(text.len(), 120);
        assert_eq!(doc.store.read().unwrap().items[&1].len(), 1);
        doc.store.read().unwrap().self_check().unwrap();

        // 2. Any (Array) range merge
        let arr_doc = Doc::with_client(1);
        let arr = arr_doc.get_or_create_array("a").unwrap();
        arr_doc
            .transact_mut(None, |tx| {
                let mut w = tx.array(&arr)?;
                for i in 0..20i32 {
                    w.push(i)?;
                }
                Ok(())
            })
            .unwrap();
        assert_eq!(arr.len(), 20);
        assert_eq!(arr_doc.store.read().unwrap().items[&1].len(), 1);
        for i in 0..20u64 {
            assert_eq!(arr.get(i), Some(Value::from(i as i32)));
        }
        arr_doc.store.read().unwrap().self_check().unwrap();

        // 3. Deleted + mixed keep flag + map parent_sub winner in merged tail
        let map_doc = DocOptions::new().with_client_id(1).auto_gc(false).build();
        let map = map_doc.get_or_create_map("m").unwrap();
        map_doc
            .transact_mut(None, |tx| {
                let mut w = tx.map(&map)?;
                for i in 0..10i32 {
                    w.insert("k".into(), i)?;
                }
                w.remove("k");
                // Set keep on a middle item (clock 5) before commit merges all
                // 10 tombstones
                let mid = tx.store_mut().get_node((1, 5)).unwrap().as_item().unwrap();
                tx.store_mut().type_arena.items.get_mut(mid).unwrap().flags.set_keep();
                Ok(())
            })
            .unwrap();
        {
            let store = map_doc.store.read().unwrap();
            assert_eq!(store.items[&1].len(), 1);
            let head_node = store.items[&1].node(1, 0).unwrap();
            assert_eq!(head_node.len(), 10);
            let head_idx = head_node.as_item().unwrap();
            assert!(store.type_arena.items.get(head_idx).unwrap().keep());
            let map_ty = map.0.id.unwrap();
            assert_eq!(store.type_arena[map_ty].map_get("k"), Some(&Some(head_idx)));
            store.self_check().unwrap();
        }

        // 4. Content::Json range merge directly on DocStore
        let mut store = DocStore::with_client(1);
        let ty = store.get_or_create_type("json_list").unwrap();
        let mut left = None;
        for i in 0..5u64 {
            let item = store.create_item(Content::Json(vec![Some(format!("{i}"))]), left, None, Some(ty), None);
            left = store.integrate_item(item, 0, Some(ty)).unwrap();
        }
        store.make_continuous(store.get_state_vector());
        assert_eq!(store.items[&1].len(), 1);
        let merged = store.items[&1].node(1, 0).unwrap();
        assert_eq!(merged.len(), 5);
        assert_eq!(
            merged.item(&store.type_arena).content,
            Content::Json((0..5).map(|i| Some(format!("{i}"))).collect())
        );
        store.self_check().unwrap();
    }

    #[test]
    #[cfg_attr(loom, ignore)]
    fn merge_with_lefts_batch_100k_append_linear() {
        let n = if cfg!(miri) { 100 } else { 100_000 };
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
        assert_eq!(doc.store.read().unwrap().items[&1].len(), 1);
        doc.store.read().unwrap().self_check().unwrap();
    }
}
