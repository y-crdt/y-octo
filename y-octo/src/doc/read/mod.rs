mod freeze;
mod limits;
mod resolve;
mod scan;
mod value;

use std::{ops::Range, sync::Arc};

pub use limits::{ReadError, ReadLimits};
pub use value::{ReadAny, ReadArray, ReadMap, ReadText, ReadTextRun, ReadValue};

use super::{ClientMap, HashMap, Id, Utf16Slices, YTypeKind};

type NodeId = u32;
type TypeId = u32;
type KeyId = u32;
type AnyId = u32;

pub(super) const INTEGRATION_STEPS_PER_STRUCT: usize = 32;
pub(super) const MIN_INTEGRATION_STEPS: usize = 256;
pub(super) const SLOT_SHIFTS_PER_STEP: usize = 256;

/// Shared integration step budget derived from `max_structs`, used by both
/// read-only [`ReadDoc`] resolution and writable [`crate::Doc`] remote update
/// integration.
pub(crate) const fn integration_steps_for_max_structs(max_structs: usize) -> usize {
    let scaled = max_structs.saturating_mul(INTEGRATION_STEPS_PER_STRUCT);
    if scaled < MIN_INTEGRATION_STEPS {
        MIN_INTEGRATION_STEPS
    } else {
        scaled
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Span {
    start: u32,
    end: u32,
}

impl Span {
    fn new(range: Range<usize>) -> Result<Self, ReadError> {
        Ok(Self {
            start: range
                .start
                .try_into()
                .map_err(|_| ReadError::ResourceLimit("input bytes"))?,
            end: range
                .end
                .try_into()
                .map_err(|_| ReadError::ResourceLimit("input bytes"))?,
        })
    }

    fn bytes(self, input: &[u8]) -> &[u8] {
        &input[self.start as usize..self.end as usize]
    }

    fn str(self, input: &[u8]) -> &str {
        std::str::from_utf8(self.bytes(input)).expect("read snapshot strings are validated during scan")
    }
}

#[derive(Debug, Clone)]
enum RawContent {
    None,
    Deleted,
    Json(Range<u32>),
    Binary(Span),
    String(Span),
    StringOwned(AnyId),
    Embed(Span),
    Format { key: Span, value: Span },
    Type(TypeId),
    Any(Range<u32>),
    Doc { guid: Span, options: Span },
}

#[derive(Debug, Clone, Copy)]
enum RawParent {
    Root(KeyId),
    Item(Id),
    Inherit,
}

#[derive(Debug, Clone)]
struct RawNode {
    id: Id,
    len: u64,
    content_offset: u64,
    origin_left: Id,
    origin_right: Id,
    wire_parent_id: Id,
    content: RawContent,
    wire_parent_key: KeyId,
    parent_sub: KeyId,
    parent: TypeId,
    left: NodeId,
    right: NodeId,
    flags: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum RawNodeKind {
    Item,
    Gc,
    Skip,
}

impl RawNode {
    const KIND_MASK: u32 = 0b11;
    const DELETED: u32 = 1 << 2;
    const COUNTABLE: u32 = 1 << 3;
    const INTEGRATED: u32 = 1 << 4;
    const ORIGIN_LEFT: u32 = 1 << 5;
    const ORIGIN_RIGHT: u32 = 1 << 6;
    const PARENT_ROOT: u32 = 1 << 7;
    const PARENT_ITEM: u32 = 1 << 8;
    const PARENT_SUB: u32 = 1 << 9;
    const PARENT: u32 = 1 << 10;
    const LEFT: u32 = 1 << 11;
    const RIGHT: u32 = 1 << 12;

    #[allow(clippy::too_many_arguments)]
    fn new(
        kind: RawNodeKind,
        id: Id,
        len: u64,
        origin_left: Option<Id>,
        origin_right: Option<Id>,
        wire_parent: RawParent,
        parent_sub: Option<KeyId>,
        content: Option<RawContent>,
        countable: bool,
        deleted: bool,
    ) -> Self {
        let mut node = Self {
            id,
            len,
            content_offset: 0,
            origin_left: origin_left.unwrap_or_default(),
            origin_right: origin_right.unwrap_or_default(),
            wire_parent_id: Id::default(),
            content: content.unwrap_or(RawContent::None),
            wire_parent_key: 0,
            parent_sub: parent_sub.unwrap_or(0),
            parent: 0,
            left: 0,
            right: 0,
            flags: kind as u32,
        };
        node.set_flag(Self::ORIGIN_LEFT, origin_left.is_some());
        node.set_flag(Self::ORIGIN_RIGHT, origin_right.is_some());
        node.set_flag(Self::PARENT_SUB, parent_sub.is_some());
        node.set_flag(Self::COUNTABLE, countable);
        node.set_flag(Self::DELETED, deleted);
        match wire_parent {
            RawParent::Root(key) => {
                node.wire_parent_key = key;
                node.flags |= Self::PARENT_ROOT;
            }
            RawParent::Item(id) => {
                node.wire_parent_id = id;
                node.flags |= Self::PARENT_ITEM;
            }
            RawParent::Inherit => {}
        }
        node
    }

    fn flag(&self, flag: u32) -> bool {
        self.flags & flag != 0
    }

    fn set_flag(&mut self, flag: u32, value: bool) {
        if value {
            self.flags |= flag;
        } else {
            self.flags &= !flag;
        }
    }

    fn kind(&self) -> RawNodeKind {
        match self.flags & Self::KIND_MASK {
            0 => RawNodeKind::Item,
            1 => RawNodeKind::Gc,
            2 => RawNodeKind::Skip,
            _ => unreachable!(),
        }
    }

    fn set_kind(&mut self, kind: RawNodeKind) {
        self.flags = (self.flags & !Self::KIND_MASK) | kind as u32;
    }

    fn origin_left(&self) -> Option<Id> {
        self.flag(Self::ORIGIN_LEFT).then_some(self.origin_left)
    }

    fn set_origin_left(&mut self, value: Option<Id>) {
        if let Some(value) = value {
            self.origin_left = value;
        }
        self.set_flag(Self::ORIGIN_LEFT, value.is_some());
    }

    fn origin_right(&self) -> Option<Id> {
        self.flag(Self::ORIGIN_RIGHT).then_some(self.origin_right)
    }

    fn set_origin_right(&mut self, value: Option<Id>) {
        if let Some(value) = value {
            self.origin_right = value;
        }
        self.set_flag(Self::ORIGIN_RIGHT, value.is_some());
    }

    fn wire_parent(&self) -> RawParent {
        if self.flag(Self::PARENT_ROOT) {
            RawParent::Root(self.wire_parent_key)
        } else if self.flag(Self::PARENT_ITEM) {
            RawParent::Item(self.wire_parent_id)
        } else {
            RawParent::Inherit
        }
    }

    fn parent_sub(&self) -> Option<KeyId> {
        self.flag(Self::PARENT_SUB).then_some(self.parent_sub)
    }

    fn set_parent_sub(&mut self, value: Option<KeyId>) {
        if let Some(value) = value {
            self.parent_sub = value;
        }
        self.set_flag(Self::PARENT_SUB, value.is_some());
    }

    fn parent(&self) -> Option<TypeId> {
        self.flag(Self::PARENT).then_some(self.parent)
    }

    fn set_parent(&mut self, value: Option<TypeId>) {
        if let Some(value) = value {
            self.parent = value;
        }
        self.set_flag(Self::PARENT, value.is_some());
    }

    fn left(&self) -> Option<NodeId> {
        self.flag(Self::LEFT).then_some(self.left)
    }

    fn set_left(&mut self, value: Option<NodeId>) {
        if let Some(value) = value {
            self.left = value;
        }
        self.set_flag(Self::LEFT, value.is_some());
    }

    fn right(&self) -> Option<NodeId> {
        self.flag(Self::RIGHT).then_some(self.right)
    }

    fn set_right(&mut self, value: Option<NodeId>) {
        if let Some(value) = value {
            self.right = value;
        }
        self.set_flag(Self::RIGHT, value.is_some());
    }

    fn integrated(&self) -> bool {
        self.flag(Self::INTEGRATED)
    }

    fn set_integrated(&mut self, value: bool) {
        self.set_flag(Self::INTEGRATED, value);
    }

    fn deleted(&self) -> bool {
        self.flag(Self::DELETED)
    }

    fn set_deleted(&mut self, value: bool) {
        self.set_flag(Self::DELETED, value);
    }

    fn countable(&self) -> bool {
        self.flag(Self::COUNTABLE)
    }

    fn set_countable(&mut self, value: bool) {
        self.set_flag(Self::COUNTABLE, value);
    }

    fn last_id(&self) -> Id {
        debug_assert!(self.len > 0);
        Id::new(self.id.client, self.id.clock + self.len - 1)
    }
}

#[derive(Clone, Copy, Debug)]
struct MapChain {
    head: NodeId,
    tail: NodeId,
}

#[derive(Debug)]
struct RawType {
    kind: YTypeKind,
    tag: Option<Span>,
    owner: Option<NodeId>,
    start: Option<NodeId>,
    map: HashMap<KeyId, MapChain>,
}

impl RawType {
    fn nested(kind: YTypeKind, tag: Option<Span>, owner: NodeId) -> Self {
        Self {
            kind,
            tag,
            owner: Some(owner),
            start: None,
            map: HashMap::default(),
        }
    }

    fn root() -> Self {
        Self {
            kind: YTypeKind::Unknown,
            tag: None,
            owner: None,
            start: None,
            map: HashMap::default(),
        }
    }
}

struct Builder {
    input: Arc<[u8]>,
    nodes: Vec<RawNode>,
    clients: ClientMap<Vec<NodeId>>,
    types: Vec<RawType>,
    roots: HashMap<KeyId, TypeId>,
    keys: KeyTable,
    parts: Vec<Span>,
    deletes: Vec<(u64, Range<u64>)>,
    limits: ReadLimits,
    remaining_steps: usize,
    incomplete: bool,
}

#[derive(Debug)]
enum FrozenContent {
    Any(Range<u32>),
    Binary(Span),
    String(Span),
    // A surrogate-half replacement cannot borrow the original UTF-8 span.
    // Store it in the existing Any arena; normal text stays borrowed.
    StringOwned(AnyId),
    Format { key: Span, value: AnyId },
    Type(TypeId),
    Doc { guid: Span, options: AnyId },
}

#[derive(Debug)]
struct FrozenType {
    kind: YTypeKind,
    tag: Option<Span>,
    map: Vec<(KeyId, FrozenContent)>,
    list: Vec<FrozenContent>,
    len: u64,
}

#[derive(Debug)]
pub struct ReadDoc {
    input: Arc<[u8]>,
    roots: HashMap<KeyId, TypeId>,
    keys: KeyTable,
    any: Vec<super::Any>,
    types: Vec<FrozenType>,
    incomplete: bool,
}

// Map keys come from the update; a fixed hash would let an attacker precompute
// colliding keys and make interning quadratic, so each table seeds its own.
#[cfg(not(loom))]
type KeyHasherState = ahash::RandomState;
#[cfg(loom)]
type KeyHasherState = std::hash::BuildHasherDefault<ahash::AHasher>;

#[derive(Default)]
struct KeyTable {
    spans: Vec<Span>,
    buckets: HashMap<u64, Vec<KeyId>>,
    hasher: KeyHasherState,
}

impl std::fmt::Debug for KeyTable {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("KeyTable")
            .field("spans", &self.spans)
            .field("buckets", &self.buckets)
            .finish_non_exhaustive()
    }
}

impl KeyTable {
    fn intern(&mut self, input: &[u8], span: Span) -> Result<KeyId, ReadError> {
        let bytes = span.bytes(input);
        let hash = self.hash_key(bytes);
        if let Some(ids) = self.buckets.get(&hash) {
            for id in ids {
                if self.spans[*id as usize].bytes(input) == bytes {
                    return Ok(*id);
                }
            }
        }
        let id = self
            .spans
            .len()
            .try_into()
            .map_err(|_| ReadError::ResourceLimit("map keys"))?;
        self.spans.push(span);
        self.buckets.entry(hash).or_default().push(id);
        Ok(id)
    }

    fn find(&self, input: &[u8], key: &str) -> Option<KeyId> {
        self.buckets.get(&self.hash_key(key.as_bytes())).and_then(|ids| {
            ids.iter()
                .copied()
                .find(|id| self.spans[*id as usize].bytes(input) == key.as_bytes())
        })
    }

    fn str<'a>(&self, input: &'a [u8], id: KeyId) -> &'a str {
        self.spans[id as usize].str(input)
    }
}

impl KeyTable {
    fn hash_key(&self, bytes: &[u8]) -> u64 {
        std::hash::BuildHasher::hash_one(&self.hasher, bytes)
    }
}

impl ReadDoc {
    /// Builds an immutable document from a complete Update V1 snapshot.
    ///
    /// `Vec<u8>` transfers its bytes and `Arc<[u8]>` shares them. Converting a
    /// borrowed slice to `Arc<[u8]>` copies the input. The update must resolve
    /// from an empty state; a valid incremental update can return
    /// [`ReadError::IncompleteSnapshot`]. `Any` values nested deeper than
    /// [`Any::DEFAULT_MAX_DEPTH`](crate::Any::DEFAULT_MAX_DEPTH) fail with
    /// `ReadError::ResourceLimit("Any nesting depth")`; raise
    /// [`ReadLimits::max_any_depth`] with
    /// [`ReadDoc::from_full_update_v1_with_limits`] for trusted documents
    /// nested deeper. Pathological Phase-2 conflict scans, client-index slot
    /// shifts, or subtree traversals fail with
    /// `ReadError::ResourceLimit("integration steps")`.
    pub fn from_full_update_v1(input: impl Into<Arc<[u8]>>) -> Result<Self, ReadError> {
        Self::from_full_update_v1_with_limits(input, ReadLimits::default())
    }

    /// Builds an immutable document from a complete Update V1 snapshot under
    /// explicit resource limits.
    pub fn from_full_update_v1_with_limits(input: impl Into<Arc<[u8]>>, limits: ReadLimits) -> Result<Self, ReadError> {
        let builder = scan::scan(input.into(), limits)?;
        resolve::resolve(builder)
    }

    /// Builds an immutable document from any valid Update V1 payload by
    /// integrating the causally ready prefix from clock `0` for each client.
    ///
    /// Semantics match
    /// [`Doc::try_from_binary_v1_with_options`](crate::Doc::try_from_binary_v1_with_options)
    /// (and `Doc::try_from_binary_v1`): each client integrates its causally
    /// ready prefix from clock `0`, and only delete-set ranges falling within
    /// each client's integrated `[0, state)` prefix are applied. Unlike
    /// [`ReadDoc::from_full_update_v1`], this entry never returns
    /// [`ReadError::IncompleteSnapshot`]; call [`ReadDoc::is_incomplete`] to
    /// check whether any non-`Skip` structs or delete-set ranges were left
    /// unintegrated.
    ///
    /// Wire-format validation, [`ReadLimits`] resource budgets, and Phase-2
    /// structural invariants (including virtual struct split limits,
    /// `"integration steps"` budgets, and JSON / [`Any`](crate::Any) decoding
    /// for live integrated nodes; deleted or unintegrated `Embed` / `Format`
    /// JSON payloads are not materialized) still fail strictly with
    /// [`ReadError::InvalidUpdate`] or [`ReadError::ResourceLimit`].
    pub fn from_update_v1(input: impl Into<Arc<[u8]>>) -> Result<Self, ReadError> {
        Self::from_update_v1_with_limits(input, ReadLimits::default())
    }

    /// Builds an immutable document from any valid Update V1 payload under
    /// explicit resource limits, integrating the causally ready prefix from
    /// clock `0` for each client.
    ///
    /// See [`ReadDoc::from_update_v1`] for readiness, delete-set clipping, and
    /// validation guarantees.
    pub fn from_update_v1_with_limits(input: impl Into<Arc<[u8]>>, limits: ReadLimits) -> Result<Self, ReadError> {
        let builder = scan::scan(input.into(), limits)?;
        resolve::resolve_partial(builder)
    }

    /// Returns `true` when built via [`ReadDoc::from_update_v1`] or
    /// [`ReadDoc::from_update_v1_with_limits`] from an update that left at
    /// least one non-`Skip` struct (`Item` or `Gc`) unintegrated or had a
    /// non-empty delete-set range beyond the client's integrated state.
    ///
    /// Unreferenced trailing `Skip` ranges do not mark a document incomplete
    /// (matching `Doc::try_from_binary_v1`, which retains no pending work for
    /// `Skip` structs), whereas [`ReadDoc::from_full_update_v1_with_limits`]
    /// still rejects mixed `[Item, Skip]` client histories with
    /// [`ReadError::IncompleteSnapshot`]. Whenever `from_full_update_v1*`
    /// succeeds, `is_incomplete()` is `false`; documents built via
    /// `from_full_update_v1*` always return `false`.
    pub fn is_incomplete(&self) -> bool {
        self.incomplete
    }

    /// Returns all root names in unspecified order without allocating.
    pub fn root_names(&self) -> impl Iterator<Item = &str> {
        self.roots.keys().map(|key| self.keys.str(&self.input, *key))
    }

    /// Projects an existing root as a map according to caller-owned schema.
    ///
    /// Update V1 does not encode root kind; `None` only means the name does not
    /// exist.
    pub fn map(&self, name: &str) -> Option<ReadMap<'_>> {
        self.root(name).map(ReadMap::new)
    }

    /// Projects an existing root as an array according to caller-owned schema.
    pub fn array(&self, name: &str) -> Option<ReadArray<'_>> {
        self.root(name).map(ReadArray::new)
    }

    /// Projects an existing root as text according to caller-owned schema.
    pub fn text(&self, name: &str) -> Option<ReadText<'_>> {
        self.root(name).map(ReadText::new)
    }

    fn root(&self, name: &str) -> Option<(&Self, TypeId)> {
        let key = self.keys.find(&self.input, name)?;
        let id = self.roots.get(&key).copied()?;
        Some((self, id))
    }
}

#[cfg(test)]
mod tests {
    use std::{
        collections::{BTreeSet, VecDeque},
        ops::Range,
    };

    use rand::{RngExt, SeedableRng};
    use rand_chacha::ChaCha8Rng;
    use serde_json::{Map as JsonMap, Value as JsonValue};
    use smol_str::SmolStr;

    use super::*;
    use crate::{
        Any, Content, CrdtWrite, CrdtWriter, Doc, DocOptions, Id, Map, RawEncoder, StateVector, TextAttributes,
        TextDeltaOp, TextInsert, Update, Value,
        doc::{DeleteSet, HashMap, TypeArena, TypeCx, WireContent, WireItem, WireParent, WireStruct, YType, YTypeRef},
    };

    type UpdateCase = (&'static str, fn() -> Vec<u8>);

    fn map_json(map: ReadMap<'_>) -> JsonValue {
        JsonValue::Object(
            map.iter()
                .map(|(key, value)| (key.to_string(), value_json(value)))
                .collect::<JsonMap<_, _>>(),
        )
    }

    fn value_json(value: ReadValue<'_>) -> JsonValue {
        match value {
            ReadValue::Any(value) => serde_json::to_value(value.to_owned()).unwrap(),
            ReadValue::Array(value) => JsonValue::Array(value.iter().map(value_json).collect()),
            ReadValue::Map(value) => map_json(value),
            ReadValue::Text(value) => JsonValue::String(format!("{:?}", value.to_delta())),
            ReadValue::Xml { kind, tag, map, array } => serde_json::json!({
                "kind": kind.as_str(),
                "tag": tag,
                "map": map_json(map),
                "list": array.iter().map(value_json).collect::<Vec<_>>(),
            }),
            ReadValue::Doc { guid, options } => serde_json::json!({
                "guid": guid,
                "options": options.to_owned(),
            }),
        }
    }

    fn mutable_value_json(value: Value) -> JsonValue {
        match value {
            Value::Any(value) => serde_json::to_value(value).unwrap(),
            Value::Array(value) => JsonValue::Array(value.iter().map(mutable_value_json).collect()),
            Value::Map(value) => mutable_map_json(value),
            Value::Text(value) => JsonValue::String(format!("{:?}", value.to_delta())),
            Value::Doc(value) => serde_json::json!({
                "guid": value.guid(),
                "options": Any::from(value.options().clone()),
            }),
            Value::XMLElement(value) => mutable_xml_json(&value.0),
            Value::XMLFragment(value) => mutable_xml_json(&value.0),
            Value::XMLHook(value) => mutable_xml_json(&value.0),
            Value::XMLText(value) => mutable_xml_json(&value.0),
        }
    }

    /// A stored value read under the store lock: a subdocument as its JSON, or
    /// a value to project once the lock is released (the public readers of a
    /// nested type take it again).
    type Snapshot = Result<JsonValue, Value>;

    fn snapshot(cx: TypeCx<'_>, content: &Content) -> Snapshot {
        match content {
            Content::Doc(doc) => Ok(serde_json::json!({
                "guid": doc.guid,
                "options": doc.opts,
            })),
            content => Err(Value::from_content(cx, content)),
        }
    }

    fn snapshot_json(snapshot: Snapshot) -> JsonValue {
        snapshot.unwrap_or_else(mutable_value_json)
    }

    fn mutable_map_json(map: Map) -> JsonValue {
        mutable_type_map_json(&map.0)
    }

    fn mutable_type_map_json(ty: &YTypeRef) -> JsonValue {
        let entries = ty
            .read_cx(|cx, ty| {
                ty.map_iter()
                    .filter_map(|(key, item)| {
                        let item = cx.types.items.get((*item)?)?;
                        (!item.deleted()).then(|| (key.to_string(), snapshot(cx, &item.content)))
                    })
                    .collect::<Vec<_>>()
            })
            .unwrap();
        JsonValue::Object(
            entries
                .into_iter()
                .map(|(key, value)| (key, snapshot_json(value)))
                .collect(),
        )
    }

    fn mutable_xml_json(ty_ref: &YTypeRef) -> JsonValue {
        let (kind, tag, list) = ty_ref
            .read_cx(|cx, ty| {
                let mut list = Vec::new();
                let mut cursor = ty.start;
                while let Some(item) = cursor.and_then(|i| cx.types.items.get(i)) {
                    let right = item.right;
                    if !(item.deleted() || matches!(item.content, Content::Format(_))) {
                        list.push(snapshot(cx, &item.content));
                    }
                    cursor = right;
                }
                (ty.kind(), ty.name().map(str::to_owned), list)
            })
            .unwrap();
        serde_json::json!({
            "kind": kind.as_str(),
            "tag": tag,
            "map": mutable_type_map_json(ty_ref),
            "list": list.into_iter().map(snapshot_json).collect::<Vec<_>>(),
        })
    }

    fn assert_read_matches_mutable(update: &[u8], case: &str) {
        let readonly = ReadDoc::from_full_update_v1(update).unwrap();
        assert_readonly_doc_matches_mutable(&readonly, update, case);
    }

    fn assert_partial_read_matches_mutable(update: &[u8], case: &str) {
        let readonly = ReadDoc::from_update_v1(update).unwrap();
        assert_readonly_doc_matches_mutable(&readonly, update, case);
    }

    fn assert_readonly_doc_matches_mutable(readonly: &ReadDoc, update: &[u8], case: &str) {
        // each projection casts the root's kind inside the mutable doc, so
        // every projection kind needs its own pristine doc
        let mutables = [
            Doc::try_from_binary_v1(update).unwrap(),
            Doc::try_from_binary_v1(update).unwrap(),
            Doc::try_from_binary_v1(update).unwrap(),
        ];
        let read_roots = readonly.root_names().map(str::to_owned).collect::<BTreeSet<_>>();
        let mutable_roots = mutables[0].keys().into_iter().collect::<BTreeSet<_>>();
        assert_eq!(read_roots, mutable_roots, "{case} root names");

        for key in &read_roots {
            assert_eq!(
                map_json(readonly.map(key).unwrap()),
                mutable_map_json(mutables[0].get_map(key).unwrap()),
                "{case} map root {key}"
            );

            assert_eq!(
                JsonValue::Array(readonly.array(key).unwrap().iter().map(value_json).collect()),
                JsonValue::Array(
                    mutables[1]
                        .get_or_create_array(key)
                        .unwrap()
                        .iter()
                        .map(mutable_value_json)
                        .collect()
                ),
                "{case} array root {key}"
            );

            assert_eq!(
                readonly.text(key).unwrap().to_delta(),
                mutables[2].get_or_create_text(key).unwrap().to_delta(),
                "{case} text root {key}"
            );
        }
    }

    std::thread_local! {
        /// The types of the hand-built items below: an item refers to its
        /// type by the slot in the arena it is converted with.
        static TYPES: std::cell::RefCell<TypeArena> = std::cell::RefCell::default();
    }

    fn type_content(kind: YTypeKind, name: Option<&str>) -> Content {
        TYPES.with(|types| {
            Content::Type(
                types
                    .borrow_mut()
                    .alloc(YType::new(kind, name.map(str::to_owned)))
                    .unwrap(),
            )
        })
    }

    fn item(clock: u64, content: Content, parent: Option<WireParent>, parent_sub: Option<&str>) -> WireItem {
        let len = content.clock_len();
        let content = TYPES.with(|types| WireContent::from_content(&types.borrow(), &content).unwrap());
        WireItem {
            id: Id::new(1, clock),
            len,
            origin_left_id: None,
            origin_right_id: None,
            parent,
            parent_sub: parent_sub.map(SmolStr::from),
            flags: content.wire_flags(),
            content,
        }
    }

    fn root_item(clock: u64, content: Content, root: &str, parent_sub: Option<&str>) -> WireItem {
        item(clock, content, Some(WireParent::Root(root.into())), parent_sub)
    }

    fn update_bytes(items: Vec<WireItem>, delete_set: DeleteSet) -> Vec<u8> {
        let mut update = Update::default();
        update
            .structs
            .insert(1, items.into_iter().map(|n| WireStruct::Item(Box::new(n))).collect());
        update.delete_set = delete_set;
        update.encode_v1().unwrap()
    }

    fn any_spectrum_update() -> Vec<u8> {
        let doc = Doc::new();
        let mut map = doc.get_or_create_map("map").unwrap();
        map.insert("null".into(), Any::Null).unwrap();
        map.insert("undefined".into(), Any::Undefined).unwrap();
        map.insert("false".into(), Any::False).unwrap();
        map.insert("true".into(), Any::True).unwrap();
        map.insert("int".into(), Any::Integer(-42)).unwrap();
        map.insert("bigint".into(), Any::BigInt64(i64::MAX)).unwrap();
        map.insert("f32".into(), Any::Float32(1.5.into())).unwrap();
        map.insert("f64".into(), Any::Float64((-0.25).into())).unwrap();
        map.insert("string".into(), Any::String("hello 😀".into())).unwrap();
        map.insert("binary".into(), Any::Binary(vec![0, 159, 146, 150]))
            .unwrap();
        map.insert(
            "array".into(),
            Any::Array(vec![Any::Integer(1), "two".into(), Any::True]),
        )
        .unwrap();
        map.insert(
            "object".into(),
            Any::Object(Box::new(HashMap::from_iter([
                ("nested".into(), Any::Array(vec![Any::Null, Any::Undefined])),
                (
                    "deep".into(),
                    Any::Object(Box::new(HashMap::from_iter([(
                        "leaf".into(),
                        Any::Float64(0.5.into()),
                    )]))),
                ),
            ]))),
        )
        .unwrap();
        let mut array = doc.get_or_create_array("array").unwrap();
        array.push(Any::Binary(vec![1, 2, 3])).unwrap();
        array.push(Any::Array(vec![Any::Null])).unwrap();
        doc.encode_update_v1().unwrap()
    }

    fn embed_text_update() -> Vec<u8> {
        let doc = Doc::new();
        let mut text = doc.get_or_create_text("text").unwrap();
        text.apply_delta(&[
            TextDeltaOp::Insert {
                insert: TextInsert::Text("a=".into()),
                format: None,
            },
            TextDeltaOp::Insert {
                insert: TextInsert::Embed(vec![Any::Integer(42), Any::String("x".into())]),
                format: None,
            },
        ])
        .unwrap();
        doc.encode_update_v1().unwrap()
    }

    fn surrogate_pair_update() -> Vec<u8> {
        let doc = Doc::new();
        let mut text = doc.get_or_create_text("text").unwrap();
        text.insert(0, "a😀b🎉c").unwrap();
        text.remove(3, 2).unwrap();
        doc.encode_update_v1().unwrap()
    }

    fn misc_content_update() -> Vec<u8> {
        update_bytes(
            vec![
                root_item(
                    0,
                    Content::doc("sub".into(), Any::from(DocOptions::new().with_guid("sub".into()))),
                    "docs",
                    Some("sub"),
                ),
                root_item(1, Content::Binary(vec![0, 159, 146, 150]), "docs", Some("blob")),
                root_item(
                    2,
                    Content::Json(vec![Some("a".into()), None, Some("1".into())]),
                    "docs",
                    Some("json"),
                ),
            ],
            DeleteSet::default(),
        )
    }

    fn xml_update() -> Vec<u8> {
        update_bytes(
            vec![
                root_item(0, type_content(YTypeKind::XMLElement, Some("div")), "xml", Some("root")),
                item(
                    1,
                    Content::Any(vec![Any::String("container".into())]),
                    Some(WireParent::Item(Id::new(1, 0))),
                    Some("class"),
                ),
                item(
                    2,
                    type_content(YTypeKind::XMLText, None),
                    Some(WireParent::Item(Id::new(1, 0))),
                    None,
                ),
                item(
                    3,
                    Content::String("hello".into()),
                    Some(WireParent::Item(Id::new(1, 2))),
                    None,
                ),
                item(
                    4,
                    type_content(YTypeKind::XMLElement, Some("span")),
                    Some(WireParent::Item(Id::new(1, 0))),
                    None,
                ),
                item(
                    5,
                    type_content(YTypeKind::XMLText, None),
                    Some(WireParent::Item(Id::new(1, 4))),
                    None,
                ),
                item(
                    6,
                    Content::String("inner".into()),
                    Some(WireParent::Item(Id::new(1, 5))),
                    None,
                ),
                root_item(7, type_content(YTypeKind::XMLFragment, None), "xml-fragment", None),
                root_item(8, type_content(YTypeKind::XMLHook, Some("hook")), "xml-hook", None),
                root_item(9, type_content(YTypeKind::XMLText, None), "xml-text", None),
                item(
                    10,
                    Content::String("tail".into()),
                    Some(WireParent::Item(Id::new(1, 9))),
                    None,
                ),
            ],
            DeleteSet::default(),
        )
    }

    fn gc_deleted_subtree() -> Vec<u8> {
        let doc = Doc::new();
        let mut map = doc.get_or_create_map("map").unwrap();
        map.insert("keep".into(), "alive").unwrap();
        let mut child = doc.create_map().unwrap();
        child.insert("a".into(), 1).unwrap();
        child.insert("b".into(), 2).unwrap();
        map.insert("drop".into(), child).unwrap();
        map.remove("drop");
        doc.gc().unwrap();
        let bytes = doc.encode_update_v1().unwrap();
        let update = Update::decode_v1(&bytes).unwrap();
        assert!(
            update
                .structs
                .values()
                .flatten()
                .any(|n| matches!(n, WireStruct::Gc { .. }))
        );
        bytes
    }

    fn deleted_text_content() -> Vec<u8> {
        let doc = Doc::new();
        let mut text = doc.get_or_create_text("text").unwrap();
        text.insert(0, "hello world").unwrap();
        text.remove(5, 6).unwrap();
        let bytes = doc.encode_update_v1().unwrap();
        assert!(!Update::decode_v1(&bytes).unwrap().delete_set.is_empty());
        bytes
    }

    fn gc_deleted_text_content() -> Vec<u8> {
        let doc = Doc::new();
        let mut text = doc.get_or_create_text("text").unwrap();
        text.insert(0, "hello world").unwrap();
        text.remove(5, 6).unwrap();
        doc.gc().unwrap();
        let bytes = doc.encode_update_v1().unwrap();
        let update = Update::decode_v1(&bytes).unwrap();
        assert!(update.structs.values().flatten().any(|node| {
            node.as_item()
                .is_some_and(|item| matches!(item.content, WireContent::Deleted(_)))
        }));
        bytes
    }

    fn map_overwrite() -> Vec<u8> {
        let doc1 = Doc::with_client(1);
        doc1.get_or_create_map("map")
            .unwrap()
            .insert("key".into(), "from-1")
            .unwrap();
        let doc2 = Doc::with_client(2);
        doc2.get_or_create_map("map")
            .unwrap()
            .insert("key".into(), "from-2")
            .unwrap();
        Update::merge(
            [doc1.encode_update_v1().unwrap(), doc2.encode_update_v1().unwrap()]
                .map(|bytes| Update::decode_v1(bytes).unwrap()),
        )
        .encode_v1()
        .unwrap()
    }

    fn concurrent_array_insert() -> Vec<u8> {
        let base = Doc::with_client(9);
        base.get_or_create_array("array").unwrap().push("base").unwrap();
        let base_update = base.encode_update_v1().unwrap();
        let base_state = base.get_state_vector();

        let mut increments = vec![Update::decode_v1(&base_update).unwrap()];
        for (index, client) in [1, 2].into_iter().enumerate() {
            let mut replica = Doc::with_client(client);
            replica.apply_update_from_binary_v1(&base_update).unwrap();
            replica
                .get_or_create_array("array")
                .unwrap()
                .insert(1, format!("r{index}"))
                .unwrap();
            increments.push(Update::decode_v1(replica.encode_state_as_update_v1(&base_state).unwrap()).unwrap());
        }
        Update::merge(increments).encode_v1().unwrap()
    }

    fn mid_struct_split() -> Vec<u8> {
        let base = Doc::with_client(9);
        base.get_or_create_text("text").unwrap().insert(0, "abcdef").unwrap();
        let base_update = base.encode_update_v1().unwrap();

        let mut replica1 = Doc::with_client(1);
        replica1.apply_update_from_binary_v1(&base_update).unwrap();
        let base_state = replica1.get_state_vector();
        replica1.get_or_create_text("text").unwrap().insert(3, "XY").unwrap();
        let inc1 = replica1.encode_state_as_update_v1(&base_state).unwrap();

        let mut replica2 = Doc::with_client(2);
        replica2.apply_update_from_binary_v1(&base_update).unwrap();
        let base_state = replica2.get_state_vector();
        replica2.get_or_create_text("text").unwrap().insert(4, "Z").unwrap();
        let inc2 = replica2.encode_state_as_update_v1(&base_state).unwrap();

        // insert again after seeing the other replica, origins point into
        // struct middles
        replica1.apply_update_from_binary_v1(&inc2).unwrap();
        let state = replica1.get_state_vector();
        replica1.get_or_create_text("text").unwrap().insert(1, "!").unwrap();
        let inc3 = replica1.encode_state_as_update_v1(&state).unwrap();

        Update::merge([base_update, inc1, inc2, inc3].map(|bytes| Update::decode_v1(bytes).unwrap()))
            .encode_v1()
            .unwrap()
    }

    fn overlapping_delete_ranges() -> Vec<u8> {
        let mut encoder = RawEncoder::default();
        encoder.write_var_u64(1).unwrap();
        encoder.write_var_u64(1).unwrap();
        encoder.write_var_u64(1).unwrap();
        encoder.write_var_u64(0).unwrap();
        root_item(0, Content::String("hello world".into()), "text", None)
            .write(&mut encoder)
            .unwrap();
        // unsorted overlapping ranges: the read side must normalize before
        // applying
        encoder.write_var_u64(1).unwrap();
        encoder.write_var_u64(1).unwrap();
        encoder.write_var_u64(3).unwrap();
        for range in [5..9, 3..8, 9..10] {
            encoder.write_var_u64(range.start).unwrap();
            encoder.write_var_u64(range.end - range.start).unwrap();
        }
        encoder.into_inner()
    }

    #[test]
    #[cfg_attr(loom, ignore)]
    fn updates_match_mutable_views() {
        let cases: [UpdateCase; 13] = [
            ("empty", || Doc::new().encode_update_v1().unwrap()),
            ("any scalars and containers", any_spectrum_update),
            ("text with embeds", embed_text_update),
            ("surrogate pairs", surrogate_pair_update),
            ("subdoc binary json", misc_content_update),
            ("xml all kinds", xml_update),
            ("gc of deleted subtree", gc_deleted_subtree),
            ("deleted text content", deleted_text_content),
            ("gc turns tombstones into Deleted content", gc_deleted_text_content),
            ("map overwrite by two clients", map_overwrite),
            ("concurrent array inserts", concurrent_array_insert),
            ("mid-struct split origins", mid_struct_split),
            ("overlapping delete ranges", overlapping_delete_ranges),
        ];
        for (name, build) in cases {
            assert_read_matches_mutable(&build(), name);
        }

        for deleted_clock in [1, 2] {
            let source = Doc::with_client(1);
            source.get_or_create_text("text").unwrap().insert(0, "a😀b").unwrap();
            let mut update = Update::decode_v1(source.encode_update_v1().unwrap()).unwrap();
            update.delete_set.add(1, deleted_clock, 1);
            let bytes = update.encode_v1().unwrap();
            let snapshot = ReadDoc::from_full_update_v1(bytes.as_slice()).unwrap();
            assert_eq!(snapshot.text("text").unwrap().to_string(), "a\u{FFFD}b");
            assert_eq!(snapshot.text("text").unwrap().len(), 3);
            assert_eq!(
                snapshot.text("text").unwrap().to_delta(),
                vec![TextDeltaOp::Insert {
                    insert: TextInsert::Text("a\u{FFFD}b".into()),
                    format: None
                }],
            );
            assert_read_matches_mutable(&bytes, "raw UTF16 half deletion");
        }

        for (text, deleted, expected) in [
            ("abcdef", &[1, 3, 5][..], "ace"),
            ("中文测试", &[1, 3][..], "中测"),
            ("中😀文🎉尾", &[1, 5][..], "中\u{FFFD}文\u{FFFD}尾"),
            ("中😀文🎉尾", &[2, 4][..], "中\u{FFFD}文\u{FFFD}尾"),
            ("中😀文🎉尾", &[0, 1, 5, 6][..], "\u{FFFD}文\u{FFFD}"),
        ] {
            let source = Doc::with_client(1);
            source.get_or_create_text("text").unwrap().insert(0, text).unwrap();
            let mut update = Update::decode_v1(source.encode_update_v1().unwrap()).unwrap();
            for &clock in deleted {
                update.delete_set.add(1, clock, 1);
            }
            let bytes = update.encode_v1().unwrap();
            let snapshot = ReadDoc::from_full_update_v1(bytes.as_slice()).unwrap();
            assert_eq!(snapshot.text("text").unwrap().to_string(), expected);
            assert_read_matches_mutable(&bytes, "disjoint UTF16 deletions");
        }

        let subdoc = update_bytes(
            vec![root_item(
                0,
                Content::doc(
                    "wire-guid".into(),
                    Any::Object(Box::new(HashMap::from_iter([("gc".into(), Any::False)]))),
                ),
                "docs",
                Some("sub"),
            )],
            DeleteSet::default(),
        );
        let doc = Doc::try_from_binary_v1(&subdoc).unwrap();
        let map = doc.get_map("docs").unwrap();
        for _ in 0..2 {
            let Value::Doc(child) = map.get("sub").unwrap() else {
                panic!("expected subdocument");
            };
            assert_eq!(child.guid(), "wire-guid");
            assert!(!child.options().gc);
        }
        let encoded = Update::decode_v1(doc.encode_update_v1().unwrap()).unwrap();
        let item = encoded.structs[&1][0].as_item();
        let WireContent::Doc { guid, opts } = &item.unwrap().content else {
            panic!("expected subdocument content");
        };
        assert_eq!(guid, "wire-guid");
        assert_eq!(
            opts.as_ref(),
            &Any::Object(Box::new(HashMap::from_iter([("gc".into(), Any::False)])))
        );

        let empty = ReadDoc::from_full_update_v1(Doc::new().encode_update_v1().unwrap()).unwrap();
        assert_eq!(empty.root_names().count(), 0);
    }

    #[test]
    #[cfg_attr(loom, ignore)]
    fn skip_structs_mark_snapshot_incomplete() {
        // merge fills coverage holes of a client with Skip structs, so an
        // update carrying a Skip can never resolve from an empty state:
        // the read side rejects it while the mutable side parks the
        // tail as pending.
        let doc1 = Doc::with_client(1);
        doc1.get_or_create_text("text").unwrap().insert(0, "ab").unwrap();
        let low = Update::decode_v1(doc1.encode_update_v1().unwrap()).unwrap();
        doc1.get_or_create_text("text").unwrap().insert(2, "cd").unwrap();
        let middle = Update::decode_v1(doc1.encode_state_as_update_v1(&StateVector::from([(1, 2)])).unwrap()).unwrap();
        doc1.get_or_create_text("text").unwrap().insert(4, "ef").unwrap();
        let high = Update::decode_v1(doc1.encode_state_as_update_v1(&StateVector::from([(1, 4)])).unwrap()).unwrap();

        let doc2 = Doc::with_client(2);
        doc2.get_or_create_map("map").unwrap().insert("key".into(), 1).unwrap();
        let other = Update::decode_v1(doc2.encode_update_v1().unwrap()).unwrap();

        let gapped = Update::merge([low, high, other]);
        assert!(gapped.structs.get(&1).unwrap().iter().any(WireStruct::is_skip));

        let bytes = gapped.encode_v1().unwrap();
        assert!(Doc::try_from_binary_v1(&bytes).unwrap().has_pending_updates());
        assert_eq!(
            ReadDoc::from_full_update_v1(bytes).unwrap_err().to_string(),
            "incomplete snapshot: client clock gap"
        );

        // filling the hole replaces the Skip with real structs and the
        // differential holds
        let complete = Update::merge([gapped, middle]).encode_v1().unwrap();
        assert_read_matches_mutable(&complete, "skip gap filled");
    }

    #[test]
    #[cfg_attr(loom, ignore)]
    fn random_multi_client_histories_match() {
        let mut rng = ChaCha8Rng::seed_from_u64(0x5EED);

        let base = Doc::with_client(9);
        base.get_or_create_text("text").unwrap().insert(0, "base").unwrap();
        base.get_or_create_map("map").unwrap().insert("k0".into(), 0).unwrap();
        base.get_or_create_array("array").unwrap().push("base").unwrap();
        let base_update = base.encode_update_v1().unwrap();

        let mut replicas = [1, 2, 3].map(|client| {
            let mut doc = Doc::with_client(client);
            doc.apply_update_from_binary_v1(&base_update).unwrap();
            doc
        });

        // Keep a short history under Miri; native tests cover the full semantic
        // sample.
        let steps = if cfg!(miri) { 10 } else { 50 };
        for _ in 0..steps {
            let index = rng.random_range(0..replicas.len());
            let doc = &mut replicas[index];
            match rng.random_range(0..5) {
                0 => {
                    let mut text = doc.get_or_create_text("text").unwrap();
                    let position = rng.random_range(0..=text.len());
                    text.insert(position, format!("t{index}")).unwrap();
                }
                1 => {
                    let mut text = doc.get_or_create_text("text").unwrap();
                    if !text.is_empty() {
                        let start = rng.random_range(0..text.len());
                        text.remove(start, 1).unwrap();
                    }
                }
                2 => {
                    let mut map = doc.get_or_create_map("map").unwrap();
                    let key = format!("k{}", rng.random_range(0..5));
                    let value = match rng.random_range(0..3) {
                        0 => Any::Integer(rng.random_range(-100..100)),
                        1 => Any::String(format!("v{}", rng.random_range(0..10))),
                        _ => Any::True,
                    };
                    map.insert(key, value).unwrap();
                }
                3 => {
                    let mut array = doc.get_or_create_array("array").unwrap();
                    let position = rng.random_range(0..=array.len());
                    array.insert(position, Any::Integer(rng.random_range(0..100))).unwrap();
                }
                _ => {
                    let mut array = doc.get_or_create_array("array").unwrap();
                    if !array.is_empty() {
                        let start = rng.random_range(0..array.len());
                        array.remove(start, 1).unwrap();
                    }
                }
            }

            if rng.random_bool(0.5) {
                let source = rng.random_range(0..replicas.len());
                let target = rng.random_range(0..replicas.len());
                if source != target {
                    let update = replicas[source]
                        .encode_state_as_update_v1(&replicas[target].get_state_vector())
                        .unwrap();
                    replicas[target].apply_update_from_binary_v1(update).unwrap();
                }
            }
        }

        for _ in 0..3 {
            for source in 0..replicas.len() {
                for target in 0..replicas.len() {
                    if source != target {
                        let update = replicas[source]
                            .encode_state_as_update_v1(&replicas[target].get_state_vector())
                            .unwrap();
                        replicas[target].apply_update_from_binary_v1(update).unwrap();
                    }
                }
            }
        }

        let states = replicas.iter().map(Doc::get_state_vector).collect::<Vec<_>>();
        assert!(
            states.windows(2).all(|pair| pair[0] == pair[1]),
            "replicas diverged: {states:?}"
        );
        assert!(replicas.iter().all(|doc| !doc.has_pending_updates()));

        for doc in &replicas {
            assert_read_matches_mutable(&doc.encode_update_v1().unwrap(), "random replica");
        }
    }

    #[test]
    #[cfg_attr(loom, ignore)]
    fn invalid_or_incomplete_updates_are_classified() {
        let cycle = [
            1, 3, 1, 0, 40, 1, 1, 114, 1, 120, 1, 125, 1, 200, 1, 1, 1, 0, 1, 125, 2, 40, 1, 1, 114, 1, 120, 1, 125, 3,
            0,
        ];
        let limits = ReadLimits {
            max_structs: 8,
            ..ReadLimits::default()
        };
        assert!(matches!(
            ReadDoc::from_full_update_v1_with_limits(cycle.as_slice(), limits),
            Err(ReadError::InvalidUpdate(_))
        ));
        for clock in [0, 1, 2, 99] {
            for right in [false, true] {
                let mut invalid = root_item(0, Content::String("x".into()), "text", None);
                if right {
                    invalid.origin_right_id = Some(Id::new(1, clock));
                } else {
                    invalid.origin_left_id = Some(Id::new(1, clock));
                }
                let bytes = update_bytes(vec![invalid], DeleteSet::default());
                assert!(matches!(
                    ReadDoc::from_full_update_v1(bytes),
                    Err(ReadError::InvalidUpdate(_))
                ));
            }
        }

        let mut dependent = root_item(0, Content::String("x".into()), "text", None);
        dependent.origin_left_id = Some(Id::new(99, 0));
        let missing_dependency = update_bytes(vec![dependent], DeleteSet::default());

        // wire-legal types nesting in a cycle: the first names a parent at or
        // after itself in its own client, which counts as missing (as in
        // DocStore), so both become GC instead of forming the cycle
        let cyclic = update_bytes(
            vec![
                item(
                    0,
                    type_content(YTypeKind::Map, None),
                    Some(WireParent::Item(Id::new(1, 1))),
                    None,
                ),
                item(
                    1,
                    type_content(YTypeKind::Map, None),
                    Some(WireParent::Item(Id::new(1, 0))),
                    None,
                ),
            ],
            DeleteSet::default(),
        );

        let mut beyond_state = DeleteSet::default();
        beyond_state.add_range(1, 0..100);
        let deletes_beyond_state = update_bytes(
            vec![root_item(0, Content::String("hi".into()), "text", None)],
            beyond_state,
        );

        let mut unknown_client = DeleteSet::default();
        unknown_client.add_range(99, 0..1);
        let deletes_unknown_client = update_bytes(
            vec![root_item(0, Content::String("hi".into()), "text", None)],
            unknown_client,
        );

        // a valid incremental update is an incomplete snapshot from the empty
        // state
        let incremental = {
            let doc = Doc::new();
            let mut text = doc.get_or_create_text("text").unwrap();
            text.insert(0, "base").unwrap();
            let state = doc.get_state_vector();
            text.insert(4, " increment").unwrap();
            doc.encode_state_as_update_v1(&state).unwrap()
        };

        let cases = [
            (
                "missing struct dependency",
                missing_dependency,
                "incomplete snapshot: missing struct dependency",
            ),
            (
                "incremental update",
                incremental,
                "incomplete snapshot: client clock gap",
            ),
            (
                "delete range beyond state",
                deletes_beyond_state,
                "incomplete snapshot: delete-set range exceeds state",
            ),
            (
                "delete set unknown client",
                deletes_unknown_client,
                "incomplete snapshot: delete-set client not found",
            ),
        ];
        for (name, update, expected) in cases {
            let error = ReadDoc::from_full_update_v1(update).unwrap_err();
            assert_eq!(error.to_string(), expected, "{name}");
        }

        let read = ReadDoc::from_full_update_v1(cyclic.clone()).unwrap();
        assert_eq!(read.root_names().count(), 0);
        let doc = Doc::try_from_binary_v1(&cyclic).unwrap();
        assert_eq!(doc.get_state_vector().get(&1), 2);
        let store = doc.store.read().unwrap();
        assert!(store.get_node(Id::new(1, 0)).unwrap().is_gc());
        assert!(store.get_node(Id::new(1, 1)).unwrap().is_gc());
    }

    #[test]
    #[cfg_attr(loom, ignore)]
    fn reads_map_array_text_and_nested_types() {
        let doc = Doc::new();
        let mut map = doc.get_or_create_map("map").unwrap();
        map.insert("title".into(), "hello").unwrap();
        map.insert("visible".into(), true).unwrap();

        let mut child = doc.create_map().unwrap();
        child.insert("value".into(), 42).unwrap();
        map.insert("child".into(), child).unwrap();

        let mut array = doc.get_or_create_array("array").unwrap();
        array.push("a").unwrap();
        array.push("b").unwrap();
        array.remove(0, 1).unwrap();

        let mut text = doc.get_or_create_text("text").unwrap();
        text.insert(0, "hello world").unwrap();
        text.remove(5, 1).unwrap();

        let mut attributes = TextAttributes::new();
        attributes.insert("bold".to_string(), Any::True);
        let mut formatted = doc.get_or_create_text("formatted").unwrap();
        formatted
            .apply_delta(&[
                TextDeltaOp::Insert {
                    insert: TextInsert::Text("bold".to_string()),
                    format: Some(attributes),
                },
                TextDeltaOp::Insert {
                    insert: TextInsert::Text(" plain".to_string()),
                    format: None,
                },
            ])
            .unwrap();

        let update = doc.encode_update_v1().unwrap();
        let snapshot = ReadDoc::from_full_update_v1(update.clone()).unwrap();
        let map = snapshot.map("map").unwrap();
        assert_eq!(map.get("title").unwrap().as_any().unwrap().as_str(), Some("hello"));
        assert_eq!(map.get("visible").unwrap().as_any().unwrap().as_bool(), Some(true));
        assert_eq!(
            map.get("child")
                .unwrap()
                .as_map()
                .unwrap()
                .get("value")
                .unwrap()
                .as_any()
                .unwrap()
                .as_i64(),
            Some(42)
        );
        let array = snapshot.array("array").unwrap();
        assert_eq!(array.iter().next().unwrap().as_any().unwrap().as_str(), Some("b"));
        let text = snapshot.text("text").unwrap();
        let runs = text
            .runs()
            .filter_map(|run| match run {
                ReadTextRun::Text(value) => Some(value),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(runs, ["hello", "world"]);
        assert_eq!(text.to_string(), "helloworld");
        assert_eq!(snapshot.text("formatted").unwrap().to_delta(), formatted.to_delta());
        assert_eq!(
            snapshot.root_names().collect::<BTreeSet<_>>(),
            ["array", "formatted", "map", "text"].into_iter().collect()
        );

        assert!(map.get("missing").is_none());
    }

    #[test]
    #[cfg_attr(any(miri, loom), ignore)]
    fn fixtures_match_mutable_views() {
        let fixtures: [&[u8]; 5] = [
            include_bytes!("../../fixtures/basic.bin"),
            include_bytes!("../../fixtures/database.bin"),
            include_bytes!("../../fixtures/large.bin"),
            include_bytes!("../../fixtures/with-subdoc.bin"),
            include_bytes!("../../fixtures/edge-case-left-right-same-node.bin"),
        ];

        for (index, fixture) in fixtures.into_iter().enumerate() {
            assert_read_matches_mutable(fixture, &format!("fixture {index}"));
        }

        // Official Yjs 13.6.21 snapshots: complete map conflicts and the six
        // anonymized compacted-origin graphs from real-world failures.
        let conflicts: &[(&[u8], JsonValue)] = &[
            (
                &[
                    5, 1, 5, 0, 161, 3, 1, 1, 1, 4, 0, 161, 2, 0, 1, 1, 3, 0, 161, 2, 0, 2, 1, 2, 0, 33, 1, 4, 109,
                    101, 116, 97, 1, 120, 1, 1, 1, 0, 168, 4, 0, 1, 125, 42, 4, 5, 1, 0, 1, 4, 1, 0, 1, 3, 1, 0, 2, 2,
                    1, 0, 1,
                ],
                serde_json::json!({"x": 42}),
            ),
            (
                &[
                    2, 2, 2, 0, 39, 1, 4, 109, 101, 116, 97, 5, 112, 97, 103, 101, 115, 0, 8, 0, 2, 0, 1, 118, 1, 2,
                    105, 100, 119, 1, 98, 1, 1, 0, 33, 1, 4, 109, 101, 116, 97, 5, 112, 97, 103, 101, 115, 1, 1, 1, 1,
                    0, 1,
                ],
                serde_json::json!({"pages": [{"id": "b"}]}),
            ),
            (
                &[
                    4, 1, 4, 0, 161, 1, 1, 2, 1, 3, 0, 33, 1, 4, 109, 101, 116, 97, 1, 120, 2, 1, 2, 0, 168, 3, 1, 1,
                    125, 42, 1, 1, 0, 161, 3, 1, 2, 0,
                ],
                serde_json::json!({"x": 42}),
            ),
            (
                &[
                    6, 1, 6, 0, 161, 5, 1, 2, 1, 5, 0, 161, 3, 0, 2, 1, 4, 0, 161, 2, 1, 2, 1, 3, 0, 161, 2, 1, 1, 1,
                    2, 0, 33, 1, 4, 109, 101, 116, 97, 1, 120, 2, 1, 1, 0, 168, 4, 1, 1, 125, 42, 0,
                ],
                serde_json::json!({"x": 42}),
            ),
            (
                &[
                    6, 1, 6, 0, 161, 5, 1, 2, 1, 5, 0, 161, 3, 0, 2, 1, 4, 0, 161, 1, 1, 2, 1, 3, 0, 161, 1, 1, 1, 1,
                    2, 0, 168, 4, 1, 1, 125, 42, 1, 1, 0, 33, 1, 4, 109, 101, 116, 97, 1, 120, 2, 0,
                ],
                serde_json::json!({"x": 42}),
            ),
            (
                &[
                    4, 1, 4, 0, 161, 2, 1, 2, 1, 3, 0, 168, 1, 1, 1, 125, 42, 1, 2, 0, 161, 1, 1, 2, 1, 1, 0, 33, 1, 4,
                    109, 101, 116, 97, 1, 120, 2, 0,
                ],
                serde_json::json!({"x": 42}),
            ),
            (
                &[
                    4, 1, 4, 0, 161, 1, 1, 1, 1, 3, 0, 33, 1, 4, 109, 101, 116, 97, 1, 120, 2, 1, 2, 0, 168, 3, 1, 1,
                    125, 42, 1, 1, 0, 161, 3, 1, 2, 0,
                ],
                serde_json::json!({"x": 42}),
            ),
            (
                &[
                    4, 2, 4, 0, 161, 1, 0, 2, 161, 4, 1, 1, 1, 3, 0, 168, 2, 0, 1, 125, 42, 1, 2, 0, 33, 1, 4, 109,
                    101, 116, 97, 1, 120, 1, 1, 1, 0, 161, 2, 0, 1, 0,
                ],
                serde_json::json!({"x": 42}),
            ),
        ];
        for (index, (bytes, expected)) in conflicts.iter().enumerate() {
            let snapshot = ReadDoc::from_full_update_v1(*bytes).unwrap();
            assert_eq!(&map_json(snapshot.map("meta").unwrap()), expected, "readonly {index}");
            assert_read_matches_mutable(bytes, &format!("map conflict {index}"));

            let mut split = Update::decode_v1(bytes).unwrap();
            let mut clients = split.structs.keys().copied().collect::<Vec<_>>();
            clients.sort_unstable();
            let mut parts = [Update::default(), Update::default(), Update::default()];
            for (position, client) in clients.into_iter().enumerate() {
                parts[position % 3]
                    .structs
                    .insert(client, split.structs.remove(&client).unwrap());
            }
            parts[0].delete_set = split.delete_set;
            let parts = parts.map(|part| part.encode_v1().unwrap());
            for gc in [false, true] {
                for order in [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]] {
                    let mut doc = DocOptions::new().auto_gc(gc).build();
                    for part in order {
                        doc.apply_update_from_binary_v1(&parts[part]).unwrap();
                    }
                    assert!(!doc.has_pending_updates(), "pending {index} gc={gc} order={order:?}");
                    assert_eq!(
                        &mutable_map_json(doc.get_map("meta").unwrap()),
                        expected,
                        "mutable {index} gc={gc} order={order:?}"
                    );
                    let roundtrip = doc.encode_update_v1().unwrap();
                    let snapshot = ReadDoc::from_full_update_v1(roundtrip).unwrap();
                    assert_eq!(&map_json(snapshot.map("meta").unwrap()), expected);
                }
            }
        }
    }

    #[test]
    fn compact_layout_sizes() {
        assert!(std::mem::size_of::<RawNode>() <= 128);
        assert!(std::mem::size_of::<RawContent>() <= 24);
        assert!(std::mem::size_of::<RawType>() <= 96);
        assert!(std::mem::size_of::<FrozenContent>() <= 16);
    }

    #[test]
    fn read_limits_are_enforced() {
        let fixture = include_bytes!("../../fixtures/basic.bin");
        let limits = ReadLimits {
            max_input_bytes: fixture.len() - 1,
            ..ReadLimits::default()
        };
        assert!(matches!(
            ReadDoc::from_full_update_v1_with_limits(fixture.as_slice(), limits),
            Err(ReadError::ResourceLimit("input bytes"))
        ));

        // One "abcd" struct with a delete at clock 1, requiring virtual splits.
        let fragmented = [
            1, 1, 1, 0, 4, 1, 4, 116, 101, 120, 116, 4, 97, 98, 99, 100, 1, 1, 1, 1, 1,
        ];
        let limits = ReadLimits {
            max_structs: 1,
            ..ReadLimits::default()
        };
        assert!(matches!(
            ReadDoc::from_full_update_v1_with_limits(fragmented.as_slice(), limits),
            Err(ReadError::ResourceLimit("virtual struct splits"))
        ));

        let limits = ReadLimits {
            max_structs: 0,
            ..ReadLimits::default()
        };
        assert!(matches!(
            ReadDoc::from_full_update_v1_with_limits(fixture.as_slice(), limits),
            Err(ReadError::ResourceLimit("structs"))
        ));
    }

    /// Two text structs, `abcd` at clocks 0..4 and `efgh` at 4..8.
    fn two_text_structs(delete_set: DeleteSet) -> Vec<u8> {
        let first = root_item(0, Content::String("abcd".into()), "t", None);
        let mut second = root_item(4, Content::String("efgh".into()), "t", None);
        second.origin_left_id = Some(Id::new(1, 3));
        update_bytes(vec![first, second], delete_set)
    }

    #[test]
    #[cfg_attr(loom, ignore)]
    #[allow(clippy::single_range_in_vec_init)]
    fn delete_set_cuts_structs_at_every_boundary() {
        let cases: [(&[Range<u64>], &str); 6] = [
            // several cuts in one struct, and a range crossing into the next
            (&[1..2, 3..6], "acgh"),
            // starting on, and ending on, an existing boundary
            (&[4..5], "abcdfgh"),
            (&[2..4], "abefgh"),
            (&[0..4], "efgh"),
            (&[0..8], ""),
            (&[1..2, 3..4, 5..6, 7..8], "aceg"),
        ];
        for (ranges, expected) in cases {
            let mut delete_set = DeleteSet::default();
            delete_set.batch_add_ranges(1, ranges.to_vec());
            let update = two_text_structs(delete_set);
            let read = ReadDoc::from_full_update_v1(update.clone()).unwrap();
            assert_eq!(read.text("t").unwrap().to_string(), expected, "{ranges:?}");
            assert_read_matches_mutable(&update, "boundary cuts");
        }
    }

    #[test]
    fn delete_set_splits_stop_at_max_structs() {
        // 1..2 and 3..6 cut at clocks 1, 2, 3 and 6: 2 structs become 6
        let mut delete_set = DeleteSet::default();
        delete_set.batch_add_ranges(1, vec![1..2, 3..6]);
        let update = two_text_structs(delete_set);
        let limits = |max_structs| ReadLimits {
            max_structs,
            ..ReadLimits::default()
        };

        let read = ReadDoc::from_full_update_v1_with_limits(update.clone(), limits(6)).unwrap();
        assert_eq!(read.text("t").unwrap().to_string(), "acgh");
        assert!(matches!(
            ReadDoc::from_full_update_v1_with_limits(update, limits(5)),
            Err(ReadError::ResourceLimit("virtual struct splits"))
        ));
    }

    /// The nodes and each client's index after applying the delete set, or
    /// the error, so two ways of applying it can be compared exactly.
    fn delete_set_outcome(
        update: &[u8],
        limits: &ReadLimits,
        apply: fn(&mut Builder) -> Result<(), ReadError>,
    ) -> Result<String, String> {
        let mut builder = scan::scan(update.into(), limits.clone()).map_err(|e| e.to_string())?;
        builder.integrate_all::<false>().map_err(|e| e.to_string())?;
        apply(&mut builder).map_err(|e| e.to_string())?;
        let mut clients = builder.clients.iter().collect::<Vec<_>>();
        clients.sort_unstable_by_key(|(client, _)| **client);
        Ok(format!("{clients:?} {:?}", builder.nodes))
    }

    #[test]
    #[cfg_attr(loom, ignore)]
    fn delete_set_single_pass_matches_range_at_a_time() {
        let mut rng = ChaCha8Rng::seed_from_u64(0x0de1_e7e5);
        let rounds = if cfg!(miri) { 12 } else { 3000 };
        let (mut applied, mut failed) = (0, 0);
        for round in 0..rounds {
            let mut structs = VecDeque::new();
            let mut clock = 0u64;
            let mut after_item = false;
            for _ in 0..rng.random_range(1..12) {
                let len = rng.random_range(1..5u64);
                if rng.random_bool(0.2) {
                    structs.push_back(WireStruct::Gc {
                        id: Id::new(1, clock),
                        len,
                    });
                    after_item = false;
                } else {
                    let text = "x".repeat(len as usize);
                    let mut next = root_item(clock, Content::String(text), "t", None);
                    if after_item {
                        next.origin_left_id = Some(Id::new(1, clock - 1));
                    }
                    structs.push_back(WireStruct::Item(Box::new(next)));
                    after_item = true;
                }
                clock += len;
            }
            let has_skip = rng.random_bool(0.2);
            if has_skip {
                structs.push_back(WireStruct::Skip {
                    id: Id::new(1, clock),
                    len: 2,
                });
                clock += 2;
            }
            let struct_count = structs.len();
            let mut update = Update::default();
            update.structs.insert(1, structs);
            let mut bytes = update.encode_v1().unwrap();
            assert_eq!(bytes.pop(), Some(0), "encoded with an empty delete set");

            // out of order, overlapping, in repeated blocks, sometimes past
            // the state or for an unknown client
            let mut deletes = RawEncoder::default();
            let blocks = rng.random_range(1..4u64);
            deletes.write_var_u64(blocks).unwrap();
            for _ in 0..blocks {
                let client = if rng.random_bool(0.05) { 9 } else { 1 };
                let ranges = rng.random_range(0..6u64);
                deletes.write_var_u64(client).unwrap();
                deletes.write_var_u64(ranges).unwrap();
                for _ in 0..ranges {
                    let start = rng.random_range(0..clock + 1);
                    let len = rng.random_range(0..4u64).min((clock + 1).saturating_sub(start));
                    deletes.write_var_u64(start).unwrap();
                    deletes.write_var_u64(len).unwrap();
                }
            }
            bytes.extend(deletes.into_inner());

            let limits = ReadLimits {
                max_structs: if rng.random_bool(0.2) {
                    struct_count + rng.random_range(0..4)
                } else {
                    ReadLimits::default().max_structs
                },
                ..ReadLimits::default()
            };
            let single_pass = delete_set_outcome(&bytes, &limits, Builder::apply_delete_set::<false>);
            let by_splits = delete_set_outcome(&bytes, &limits, Builder::apply_delete_set_by_splits);
            assert_eq!(single_pass, by_splits, "round {round}");

            if single_pass.is_ok() {
                applied += 1;
                if !has_skip && limits.max_structs == ReadLimits::default().max_structs {
                    assert_read_matches_mutable(&bytes, "random delete set");
                }
            } else {
                failed += 1;
            }
        }
        assert!(
            applied > 0 && (cfg!(miri) || failed > 0),
            "{applied} applied, {failed} failed"
        );
    }

    fn client_item(
        client: u64,
        clock: u64,
        content: Content,
        parent: Option<WireParent>,
        parent_sub: Option<&str>,
    ) -> WireItem {
        let mut built = item(clock, content, parent, parent_sub);
        built.id.client = client;
        built
    }

    #[test]
    fn full_update_reads_any_and_json_across_many_clients() {
        let client_count = if cfg!(miri) { 16 } else { 500 };
        let mut update = Update::default();
        let mut expected = Vec::new();
        for client in 1..=client_count {
            let any_root = format!("any-{client}");
            let json_root = format!("json-{client}");
            let any = (0..5)
                .map(|offset| Any::Integer(client * 5 + offset))
                .collect::<Vec<_>>();
            let json = (0..5)
                .map(|offset| (client * 5 + offset).to_string())
                .collect::<Vec<_>>();
            let any_item = client_item(
                client as u64,
                0,
                Content::Any(any.clone()),
                Some(WireParent::Root(any_root.as_str().into())),
                None,
            );
            let json_item = client_item(
                client as u64,
                any_item.len,
                Content::Json(json.iter().cloned().map(Some).collect()),
                Some(WireParent::Root(json_root.as_str().into())),
                None,
            );
            update.structs.insert(
                client as u64,
                VecDeque::from([
                    WireStruct::Item(Box::new(any_item)),
                    WireStruct::Item(Box::new(json_item)),
                ]),
            );
            expected.push((any_root, any));
            expected.push((json_root, json.into_iter().map(Any::String).collect()));
        }

        let snapshot = ReadDoc::from_full_update_v1(update.encode_v1().unwrap()).unwrap();
        assert_eq!(snapshot.root_names().count(), expected.len());
        for (root, expected) in expected {
            let values = snapshot
                .array(&root)
                .unwrap()
                .iter()
                .map(|value| value.as_any().unwrap().to_owned())
                .collect::<Vec<_>>();
            assert_eq!(values, expected, "{root}");
        }
    }

    #[test]
    #[cfg_attr(loom, ignore)]
    fn partial_update_accepts_incomplete_and_rejects_invalid() {
        let cycle = [
            1, 3, 1, 0, 40, 1, 1, 114, 1, 120, 1, 125, 1, 200, 1, 1, 1, 0, 1, 125, 2, 40, 1, 1, 114, 1, 120, 1, 125, 3,
            0,
        ];
        let limits = ReadLimits {
            max_structs: 8,
            ..ReadLimits::default()
        };
        assert!(matches!(
            ReadDoc::from_update_v1_with_limits(cycle.as_slice(), limits),
            Err(ReadError::InvalidUpdate(_))
        ));

        for clock in [0, 1, 2, 99] {
            for right in [false, true] {
                let mut invalid = root_item(0, Content::String("x".into()), "text", None);
                if right {
                    invalid.origin_right_id = Some(Id::new(1, clock));
                } else {
                    invalid.origin_left_id = Some(Id::new(1, clock));
                }
                let bytes = update_bytes(vec![invalid], DeleteSet::default());
                assert!(matches!(
                    ReadDoc::from_update_v1(bytes),
                    Err(ReadError::InvalidUpdate(_))
                ));
            }
        }

        let mut dependent = root_item(0, Content::String("x".into()), "text", None);
        dependent.origin_left_id = Some(Id::new(99, 0));
        let missing_dependency = update_bytes(vec![dependent], DeleteSet::default());

        let mut beyond_state = DeleteSet::default();
        beyond_state.add_range(1, 0..100);
        let deletes_beyond_state = update_bytes(
            vec![root_item(0, Content::String("hi".into()), "text", None)],
            beyond_state,
        );

        let mut unknown_client = DeleteSet::default();
        unknown_client.add_range(99, 0..1);
        let deletes_unknown_client = update_bytes(
            vec![root_item(0, Content::String("hi".into()), "text", None)],
            unknown_client,
        );

        let incremental = {
            let doc = Doc::new();
            let mut text = doc.get_or_create_text("text").unwrap();
            text.insert(0, "base").unwrap();
            let state = doc.get_state_vector();
            text.insert(4, " increment").unwrap();
            doc.encode_state_as_update_v1(&state).unwrap()
        };

        for (name, bytes) in [
            ("missing_dependency", missing_dependency),
            ("incremental", incremental),
            ("deletes_beyond_state", deletes_beyond_state),
            ("deletes_unknown_client", deletes_unknown_client),
        ] {
            assert_partial_read_matches_mutable(&bytes, name);
        }
    }

    #[test]
    #[cfg_attr(loom, ignore)]
    fn blocked_client_split_by_later_client_stays_blocked() {
        let item_a = client_item(
            5,
            0,
            Content::String("hello".into()),
            Some(WireParent::Root("text".into())),
            None,
        );
        let mut item_b = client_item(5, 6, Content::String("tail".into()), None, None);
        item_b.origin_left_id = Some(Id::new(5, 4));

        // Client 3 splits client 5's integrated Item_A (0..5) at clock 1,
        // growing builder.clients[&5] from length 2 to 3 after client 5 is
        // already blocked at its clock-5 gap.
        let mut split_insert = client_item(3, 0, Content::String("X".into()), None, None);
        split_insert.origin_left_id = Some(Id::new(5, 1));
        split_insert.origin_right_id = Some(Id::new(5, 2));

        // Client 1 runs after client 3 and calls order.next_for(self, 5)
        // because it depends on client 5's unintegrated Item_B at clock 6.
        let mut tail_dep = client_item(1, 0, Content::String("Y".into()), None, None);
        tail_dep.origin_left_id = Some(Id::new(5, 6));

        let mut update = Update::default();
        update.structs.insert(
            5,
            VecDeque::from([
                WireStruct::Item(Box::new(item_a)),
                WireStruct::Skip {
                    id: Id::new(5, 5),
                    len: 1,
                },
                WireStruct::Item(Box::new(item_b)),
            ]),
        );
        update
            .structs
            .insert(3, VecDeque::from([WireStruct::Item(Box::new(split_insert))]));
        update
            .structs
            .insert(1, VecDeque::from([WireStruct::Item(Box::new(tail_dep))]));

        let bytes = update.encode_v1().unwrap();
        let read = ReadDoc::from_update_v1(bytes.as_slice()).unwrap();
        assert_eq!(read.text("text").unwrap().to_string(), "heXllo");
        assert_partial_read_matches_mutable(&bytes, "blocked client split by later client");
    }

    #[test]
    #[cfg_attr(loom, ignore)]
    fn partial_update_handles_cross_client_cycle_skip_and_gc_parent() {
        let mut c3_0 = client_item(
            3,
            0,
            Content::String("c3".into()),
            Some(WireParent::Root("cycle".into())),
            None,
        );
        c3_0.origin_left_id = Some(Id::new(2, 0));

        let mut c2_0 = client_item(
            2,
            0,
            Content::String("c2".into()),
            Some(WireParent::Root("cycle".into())),
            None,
        );
        c2_0.origin_left_id = Some(Id::new(3, 0));
        let mut c2_1 = client_item(
            2,
            2,
            Content::String("after".into()),
            Some(WireParent::Root("cycle".into())),
            None,
        );
        c2_1.origin_left_id = Some(Id::new(2, 1));

        let c4_0 = client_item(
            4,
            0,
            Content::String("abc".into()),
            Some(WireParent::Root("gapped".into())),
            None,
        );
        let mut c4_2 = client_item(
            4,
            5,
            Content::String("def".into()),
            Some(WireParent::Root("gapped".into())),
            None,
        );
        c4_2.origin_left_id = Some(Id::new(4, 2));

        let c5_gc = WireStruct::Gc {
            id: Id::new(5, 0),
            len: 1,
        };
        let c5_gc_child = client_item(
            5,
            1,
            Content::String("zz".into()),
            Some(WireParent::Item(Id::new(5, 0))),
            None,
        );
        let c5_alive = client_item(
            5,
            3,
            Content::String("ok".into()),
            Some(WireParent::Root("alive".into())),
            None,
        );

        let mut update = Update::default();
        update
            .structs
            .insert(3, VecDeque::from([WireStruct::Item(Box::new(c3_0))]));
        update.structs.insert(
            2,
            VecDeque::from([WireStruct::Item(Box::new(c2_0)), WireStruct::Item(Box::new(c2_1))]),
        );
        update.structs.insert(
            4,
            VecDeque::from([
                WireStruct::Item(Box::new(c4_0)),
                WireStruct::Skip {
                    id: Id::new(4, 3),
                    len: 2,
                },
                WireStruct::Item(Box::new(c4_2)),
            ]),
        );
        update.structs.insert(
            5,
            VecDeque::from([
                c5_gc,
                WireStruct::Item(Box::new(c5_gc_child)),
                WireStruct::Item(Box::new(c5_alive)),
            ]),
        );
        update.delete_set.add_range(4, 1..7);

        let bytes = update.encode_v1().unwrap();
        let read = ReadDoc::from_update_v1(bytes.as_slice()).unwrap();
        assert_eq!(read.text("gapped").unwrap().to_string(), "a");
        assert_eq!(read.text("alive").unwrap().to_string(), "ok");
        assert!(read.text("cycle").is_none());
        assert_partial_read_matches_mutable(&bytes, "cross-client cycle + skip + gc parent");
    }

    #[test]
    #[cfg_attr(any(miri, loom), ignore)]
    fn partial_update_scale_and_resource_limits() {
        // 1. Outside-in out-of-order large delete set (T3 N2)
        const DELETE_COUNT: usize = 25_000;
        let base_bytes = {
            let mut update = Update::default();
            update.structs.insert(
                1,
                VecDeque::from([WireStruct::Item(Box::new(client_item(
                    1,
                    0,
                    Content::String("a".repeat(50_002)),
                    Some(WireParent::Root("t".into())),
                    None,
                )))]),
            );
            update.structs.insert(
                2,
                VecDeque::from([WireStruct::Item(Box::new(client_item(
                    2,
                    1,
                    Content::String("gap".into()),
                    Some(WireParent::Root("t".into())),
                    None,
                )))]),
            );
            let mut bytes = update.encode_v1().unwrap();
            assert_eq!(bytes.pop(), Some(0));
            bytes
        };

        let encode_with_delete_order = |order: Vec<u64>| -> Vec<u8> {
            let mut bytes = base_bytes.clone();
            let mut deletes = RawEncoder::default();
            deletes.write_var_u64(1).unwrap();
            deletes.write_var_u64(1).unwrap();
            deletes.write_var_u64(order.len() as u64).unwrap();
            for clock in order {
                deletes.write_var_u64(clock).unwrap();
                deletes.write_var_u64(1).unwrap();
            }
            bytes.extend(deletes.into_inner());
            bytes
        };

        let asc: Vec<u64> = (0..DELETE_COUNT as u64).map(|i| i * 2).collect();
        let desc: Vec<u64> = asc.iter().copied().rev().collect();
        let mut outside_in = Vec::with_capacity(DELETE_COUNT);
        let (mut lo, mut hi) = (0usize, DELETE_COUNT - 1);
        while lo <= hi {
            outside_in.push(asc[lo]);
            if lo != hi {
                outside_in.push(asc[hi]);
            }
            lo += 1;
            hi = hi.saturating_sub(1);
        }

        let mut results = Vec::new();
        for order in [asc, desc, outside_in] {
            let bytes = encode_with_delete_order(order);
            let read = ReadDoc::from_update_v1(bytes).unwrap();
            let text = read.text("t").unwrap();
            assert_eq!(text.len(), 25_002);
            results.push(text.to_string());
        }
        assert_eq!(results[0], results[1]);
        assert_eq!(results[1], results[2]);

        // 2. Many gapped clients (T2 #3 / T3 A)
        {
            let mut update = Update::default();
            update.structs.insert(
                1,
                VecDeque::from([WireStruct::Item(Box::new(client_item(
                    1,
                    0,
                    Content::String("alive".into()),
                    Some(WireParent::Root("t".into())),
                    None,
                )))]),
            );
            for client in 2..10_002u64 {
                update.structs.insert(
                    client,
                    VecDeque::from([WireStruct::Item(Box::new(client_item(
                        client,
                        1,
                        Content::String("g".into()),
                        Some(WireParent::Root("t".into())),
                        None,
                    )))]),
                );
            }
            let bytes = update.encode_v1().unwrap();
            let read = ReadDoc::from_update_v1(bytes).unwrap();
            assert_eq!(read.text("t").unwrap().to_string(), "alive");
        }

        // 3. Large rich-text attribute + IncompleteSnapshot (T3 N1)
        {
            let doc = Doc::with_client(1);
            let mut text = doc.get_or_create_text("rich").unwrap();
            text.insert(0, "a".repeat(1001)).unwrap();

            let mut big_attrs = TextAttributes::new();
            big_attrs.insert("meta".into(), Any::String("v".repeat(100 * 1024)));
            text.format(0, 1000, big_attrs).unwrap();

            for i in 0..1000u64 {
                let mut attrs = TextAttributes::new();
                attrs.insert("bold".into(), if i % 2 == 0 { Any::True } else { Any::Null });
                text.format(i, 1, attrs).unwrap();
            }

            let mut update = Update::decode_v1(doc.encode_update_v1().unwrap()).unwrap();
            update.structs.insert(
                2,
                VecDeque::from([WireStruct::Item(Box::new(client_item(
                    2,
                    1,
                    Content::String("gap".into()),
                    Some(WireParent::Root("rich".into())),
                    None,
                )))]),
            );
            let bytes = update.encode_v1().unwrap();
            let read = ReadDoc::from_update_v1(bytes.as_slice()).unwrap();
            let format_events = read
                .text("rich")
                .unwrap()
                .runs()
                .filter(|run| matches!(run, ReadTextRun::Format { .. }))
                .count();
            assert_eq!(format_events, 1002);
        }

        // 4. Phase-2 virtual struct splits limit (T3 #1)
        {
            let mut update = Update::default();
            update.structs.insert(
                1,
                VecDeque::from([WireStruct::Item(Box::new(client_item(
                    1,
                    0,
                    Content::String("x".repeat(40)),
                    Some(WireParent::Root("t".into())),
                    None,
                )))]),
            );
            update.structs.insert(
                2,
                VecDeque::from([WireStruct::Item(Box::new(client_item(
                    2,
                    1,
                    Content::String("gap".into()),
                    Some(WireParent::Root("t".into())),
                    None,
                )))]),
            );
            for i in 0..20u64 {
                update.delete_set.add(1, i * 2, 1);
            }
            let bytes = update.encode_v1().unwrap();
            let limits = ReadLimits {
                max_structs: 16,
                ..ReadLimits::default()
            };
            assert!(matches!(
                ReadDoc::from_update_v1_with_limits(bytes, limits),
                Err(ReadError::ResourceLimit("virtual struct splits"))
            ));
        }
    }

    #[test]
    #[cfg_attr(loom, ignore)]
    fn random_partial_multi_client_updates_match_mutable() {
        let mut rng = ChaCha8Rng::seed_from_u64(0x9A27_1A15);
        let rounds = if cfg!(miri) { 12 } else { 1500 };

        for round in 0..rounds {
            let replica_count = rng.random_range(2..=5usize);
            let mut replicas: Vec<Doc> = (1..=replica_count as u64).map(Doc::with_client).collect();

            let ops = if cfg!(miri) { 4 } else { rng.random_range(4..14) };
            for _ in 0..ops {
                let idx = rng.random_range(0..replica_count);
                let doc = &mut replicas[idx];
                match rng.random_range(0..9) {
                    0 => {
                        let mut text = doc.get_or_create_text("text").unwrap();
                        let pos = rng.random_range(0..=text.len());
                        let sample = match rng.random_range(0..4) {
                            0 => "ab",
                            1 => "😀x",
                            2 => "🎉",
                            _ => "中文",
                        };
                        text.insert(pos, sample).unwrap();
                    }
                    1 => {
                        let mut text = doc.get_or_create_text("text").unwrap();
                        if !text.is_empty() {
                            let start = rng.random_range(0..text.len());
                            let len = rng.random_range(1..=(text.len() - start).min(3));
                            text.remove(start, len).unwrap();
                        }
                    }
                    2 => {
                        let mut text = doc.get_or_create_text("text").unwrap();
                        if !text.is_empty() {
                            let start = rng.random_range(0..text.len());
                            let len = rng.random_range(1..=(text.len() - start).min(3));
                            let mut attrs = TextAttributes::new();
                            attrs.insert("bold".into(), Any::from(rng.random_bool(0.5)));
                            text.format(start, len, attrs).unwrap();
                        }
                    }
                    3 => {
                        let mut text = doc.get_or_create_text("text").unwrap();
                        let pos = rng.random_range(0..=text.len());
                        text.insert_embed(pos, Any::Integer(rng.random_range(-50..50))).unwrap();
                    }
                    4 => {
                        let mut map = doc.get_or_create_map("map").unwrap();
                        let key = format!("k{}", rng.random_range(0..4));
                        if rng.random_bool(0.25) {
                            let mut nested = doc.create_map().unwrap();
                            nested.insert("inner".into(), rng.random_range(0..100)).unwrap();
                            map.insert(key, nested).unwrap();
                        } else if rng.random_bool(0.2) {
                            map.remove(&key);
                        } else {
                            map.insert(key, Any::Integer(rng.random_range(-100..100))).unwrap();
                        }
                    }
                    5 => {
                        let mut array = doc.get_or_create_array("array").unwrap();
                        let pos = rng.random_range(0..=array.len());
                        if rng.random_bool(0.25) {
                            let mut nested = doc.create_array().unwrap();
                            nested.push(Any::String("n".into())).unwrap();
                            array.insert(pos, nested).unwrap();
                        } else {
                            array.insert(pos, Any::Integer(rng.random_range(0..100))).unwrap();
                        }
                    }
                    6 => {
                        let mut array = doc.get_or_create_array("array").unwrap();
                        if !array.is_empty() {
                            let start = rng.random_range(0..array.len());
                            array.remove(start, 1).unwrap();
                        }
                    }
                    7 => {
                        let _ = doc.gc();
                    }
                    _ => {
                        let src = rng.random_range(0..replica_count);
                        let dst = rng.random_range(0..replica_count);
                        if src != dst {
                            let update = replicas[src]
                                .encode_state_as_update_v1(&replicas[dst].get_state_vector())
                                .unwrap();
                            replicas[dst].apply_update_from_binary_v1(update).unwrap();
                        }
                    }
                }
            }

            // Build a merged partial update with dropped prefixes, gaps/Skips,
            // and out-of-order / out-of-bounds / unknown-client delete blocks.
            let mut merged = Update::merge(
                replicas
                    .iter()
                    .map(|doc| Update::decode_v1(doc.encode_update_v1().unwrap()).unwrap()),
            );

            let clients: Vec<u64> = merged.structs.keys().copied().collect();
            for client in clients {
                let Some(list) = merged.structs.get_mut(&client) else {
                    continue;
                };
                if list.is_empty() {
                    continue;
                }
                match rng.random_range(0..5) {
                    0 => {
                        // Drop a non-empty prefix to create a clock gap from 0.
                        let drop_count = rng.random_range(1..=list.len());
                        for _ in 0..drop_count {
                            list.pop_front();
                        }
                    }
                    1 if list.len() >= 2 => {
                        // Replace a middle struct with a Skip node.
                        let pos = rng.random_range(0..list.len());
                        let (id, len) = match &list[pos] {
                            WireStruct::Item(item) => (item.id, item.len),
                            WireStruct::Gc { id, len } | WireStruct::Skip { id, len } => (*id, *len),
                        };
                        list[pos] = WireStruct::Skip { id, len };
                    }
                    2 => {
                        // Truncate a random suffix.
                        let keep = rng.random_range(0..=list.len());
                        list.truncate(keep);
                    }
                    _ => {}
                }
                if list.is_empty() {
                    merged.structs.remove(&client);
                }
            }

            let mut bytes = merged.encode_v1().unwrap();
            if rng.random_bool(0.6) {
                // Re-encode with extra unsorted, out-of-bounds, and
                // unknown-client delete-set blocks appended.
                let decoded = Update::decode_v1(&bytes).unwrap();
                let mut empty_ds = decoded.clone();
                empty_ds.delete_set = DeleteSet::default();
                let mut raw = empty_ds.encode_v1().unwrap();
                assert_eq!(raw.pop(), Some(0));

                let mut extra_blocks: Vec<(u64, Vec<(u64, u64)>)> = Vec::new();
                for (&client, ranges) in decoded.delete_set.iter() {
                    let mut list: Vec<(u64, u64)> = ranges
                        .canonical_ranges()
                        .into_iter()
                        .map(|r| (r.start, r.end - r.start))
                        .collect();
                    list.reverse();
                    extra_blocks.push((client, list));
                }
                let unknown_client = 99 + rng.random_range(0..5u64);
                extra_blocks.push((unknown_client, vec![(0, 3), (10, 2)]));
                if let Some(&client) = decoded.structs.keys().next() {
                    extra_blocks.push((client, vec![(500, 5), (0, 2)]));
                }

                let mut ds_enc = RawEncoder::default();
                ds_enc.write_var_u64(extra_blocks.len() as u64).unwrap();
                for (client, ranges) in extra_blocks {
                    ds_enc.write_var_u64(client).unwrap();
                    ds_enc.write_var_u64(ranges.len() as u64).unwrap();
                    for (start, len) in ranges {
                        ds_enc.write_var_u64(start).unwrap();
                        ds_enc.write_var_u64(len).unwrap();
                    }
                }
                raw.extend(ds_enc.into_inner());
                bytes = raw;
            }

            let readonly = ReadDoc::from_update_v1(bytes.as_slice()).unwrap();
            let full = ReadDoc::from_full_update_v1(bytes.as_slice());
            match &full {
                Ok(full_doc) => {
                    assert!(
                        !full_doc.is_incomplete(),
                        "random partial round {round} full doc must not be incomplete"
                    );
                    assert!(
                        !readonly.is_incomplete(),
                        "random partial round {round} expected complete"
                    );
                }
                Err(ReadError::IncompleteSnapshot(_)) => {}
                Err(other) => panic!("random partial round {round} unexpected full error: {other:?}"),
            }
            if readonly.is_incomplete() {
                assert!(
                    matches!(full, Err(ReadError::IncompleteSnapshot(_))),
                    "random partial round {round} incomplete partial doc must fail full read"
                );
            }
            let mutables = [
                Doc::try_from_binary_v1(&bytes).unwrap(),
                Doc::try_from_binary_v1(&bytes).unwrap(),
                Doc::try_from_binary_v1(&bytes).unwrap(),
            ];
            let read_roots = readonly.root_names().map(str::to_owned).collect::<BTreeSet<_>>();
            let mutable_roots = mutables[0].keys().into_iter().collect::<BTreeSet<_>>();
            assert_eq!(read_roots, mutable_roots, "random partial round {round} root names");

            for key in &read_roots {
                assert_eq!(
                    map_json(readonly.map(key).unwrap()),
                    mutable_map_json(mutables[0].get_map(key).unwrap()),
                    "random partial round {round} map root {key}"
                );
                assert_eq!(
                    JsonValue::Array(readonly.array(key).unwrap().iter().map(value_json).collect()),
                    JsonValue::Array(
                        mutables[1]
                            .get_or_create_array(key)
                            .unwrap()
                            .iter()
                            .map(mutable_value_json)
                            .collect()
                    ),
                    "random partial round {round} array root {key}"
                );
                if key == "text" {
                    assert_eq!(
                        readonly.text(key).unwrap().to_delta(),
                        mutables[2].get_or_create_text(key).unwrap().to_delta(),
                        "random partial round {round} text delta"
                    );
                    assert_eq!(
                        readonly.text(key).unwrap().to_string(),
                        mutables[2].get_or_create_text(key).unwrap().to_string(),
                        "random partial round {round} text string"
                    );
                }
            }
        }
    }

    #[test]
    #[cfg_attr(loom, ignore)]
    fn integration_step_budget_and_o1_map_chain() {
        // 1a. Map chain head O(1): raw wire originless writes to the same map
        // key complete in linear time without heap-per-item overhead under
        // ASan.
        {
            let map_writes: u64 = if cfg!(miri) { 64 } else { 50_000 };
            let mut bytes = Vec::with_capacity((map_writes as usize) * 10 + 16);
            crate::write_var_u64(&mut bytes, 1).unwrap();
            crate::write_var_u64(&mut bytes, map_writes).unwrap();
            crate::write_var_u64(&mut bytes, 1).unwrap();
            crate::write_var_u64(&mut bytes, 0).unwrap();
            for i in 0..map_writes {
                // ContentAny + parent_sub, root "m", key "k", 1 integer value
                bytes.extend_from_slice(&[0x20 | 8, 1, 1, b'm', 1, b'k', 1, 125]);
                let mut enc = RawEncoder::default();
                enc.write_var_i64(i as i64).unwrap();
                bytes.extend(enc.into_inner());
            }
            crate::write_var_u64(&mut bytes, 0).unwrap();

            let full = ReadDoc::from_full_update_v1(bytes.as_slice()).unwrap();
            let partial = ReadDoc::from_update_v1(bytes.as_slice()).unwrap();
            assert!(!full.is_incomplete());
            assert!(!partial.is_incomplete());
            assert_eq!(
                full.map("m").unwrap().get("k").unwrap().as_any().unwrap().to_owned(),
                Any::Integer(0)
            );
            assert_eq!(
                partial.map("m").unwrap().get("k").unwrap().as_any().unwrap().to_owned(),
                Any::Integer(0)
            );
        }

        // 1b. Splitting a multi-clock map tail updates `MapChain.tail` to the
        // new rightmost fragment (matching `Doc` and Yjs `splitItem`).
        {
            let val = client_item(
                1,
                0,
                Content::String("abcd".into()),
                Some(WireParent::Root("m".into())),
                Some("k"),
            );
            let mut splitter = client_item(2, 0, Content::Any(vec![Any::Integer(7)]), None, Some("k"));
            splitter.origin_left_id = Some(Id::new(1, 0));
            splitter.origin_right_id = Some(Id::new(1, 1));
            let mut update = Update::default();
            update
                .structs
                .insert(1, VecDeque::from([WireStruct::Item(Box::new(val))]));
            update
                .structs
                .insert(2, VecDeque::from([WireStruct::Item(Box::new(splitter))]));
            let bytes = update.encode_v1().unwrap();
            assert_read_matches_mutable(&bytes, "split map tail updates chain.tail to right half");
            assert_partial_read_matches_mutable(&bytes, "partial split map tail updates chain.tail");
        }

        // 1c. Repeated map conflict scanning exceeds integration step budget at
        // max_structs = 80 (budget = 2,560 steps; 44 * ~72 = ~3,168 steps).
        {
            let mut update = Update::default();
            let mut c1 = VecDeque::new();
            for clock in 0..35u64 {
                let mut it = client_item(
                    1,
                    clock,
                    Content::Any(vec![Any::Integer(clock as i32)]),
                    Some(WireParent::Root("m".into())),
                    Some("k"),
                );
                if clock > 0 {
                    it.origin_left_id = Some(Id::new(1, clock - 1));
                }
                c1.push_back(WireStruct::Item(Box::new(it)));
            }
            let mut c2 = VecDeque::new();
            let mut c2_dep = client_item(
                2,
                0,
                Content::Any(vec![Any::Integer(1000)]),
                Some(WireParent::Root("m".into())),
                Some("k"),
            );
            c2_dep.origin_left_id = Some(Id::new(1, 34));
            c2.push_back(WireStruct::Item(Box::new(c2_dep)));
            for clock in 1..45u64 {
                c2.push_back(WireStruct::Item(Box::new(client_item(
                    2,
                    clock,
                    Content::Any(vec![Any::Integer(1000 + clock as i32)]),
                    Some(WireParent::Root("m".into())),
                    Some("k"),
                ))));
            }
            update.structs.insert(1, c1);
            update.structs.insert(2, c2);
            let bytes = update.encode_v1().unwrap();
            let tight = ReadLimits {
                max_structs: 80,
                ..ReadLimits::default()
            };
            assert!(matches!(
                ReadDoc::from_full_update_v1_with_limits(bytes.as_slice(), tight.clone()),
                Err(ReadError::ResourceLimit("integration steps"))
            ));
            assert!(matches!(
                ReadDoc::from_update_v1_with_limits(bytes.as_slice(), tight),
                Err(ReadError::ResourceLimit("integration steps"))
            ));
            assert_read_matches_mutable(&bytes, "map conflict scan under default limits");
        }

        // 2. YATA array-head originless conflict storm (Shape B):
        // client 1 inserts 80 items at head, client 2 depends on client 1 then
        // inserts 80 originless items (~6,480 conflict steps > 165 * 32 =
        // 5,280).
        {
            let mut update = Update::default();
            let mut c1 = VecDeque::new();
            for clock in 0..80u64 {
                c1.push_back(WireStruct::Item(Box::new(client_item(
                    1,
                    clock,
                    Content::Any(vec![Any::Integer(clock as i32)]),
                    Some(WireParent::Root("arr".into())),
                    None,
                ))));
            }
            let mut c2 = VecDeque::new();
            let mut c2_dep = client_item(
                2,
                0,
                Content::Any(vec![Any::Integer(-1)]),
                Some(WireParent::Root("arr".into())),
                None,
            );
            c2_dep.origin_left_id = Some(Id::new(1, 79));
            c2.push_back(WireStruct::Item(Box::new(c2_dep)));
            for clock in 1..81u64 {
                c2.push_back(WireStruct::Item(Box::new(client_item(
                    2,
                    clock,
                    Content::Any(vec![Any::Integer(100 + clock as i32)]),
                    Some(WireParent::Root("arr".into())),
                    None,
                ))));
            }
            update.structs.insert(1, c1);
            update.structs.insert(2, c2);
            let bytes = update.encode_v1().unwrap();
            let tight = ReadLimits {
                max_structs: 165,
                ..ReadLimits::default()
            };
            assert!(matches!(
                ReadDoc::from_full_update_v1_with_limits(bytes.as_slice(), tight.clone()),
                Err(ReadError::ResourceLimit("integration steps"))
            ));
            assert!(matches!(
                ReadDoc::from_update_v1_with_limits(bytes.as_slice(), tight),
                Err(ReadError::ResourceLimit("integration steps"))
            ));
            assert_read_matches_mutable(&bytes, "shape B array conflict under default limits");
        }

        // 3. Adversarial reverse single-character splits (Shape C'):
        // client 1 writes a 34,005-char string; client 0 splits its first node
        // 34,000 times in descending order (~2,274,800 calibrated steps >
        // 70,000 * 32 = 2,240,000 budget, while total nodes = 68,001 < 70,000).
        if !cfg!(miri) {
            let k: u64 = 34_000;
            let mut bytes = Vec::with_capacity((k as usize) * 12 + 35_000);
            crate::write_var_u64(&mut bytes, 2).unwrap();
            crate::write_var_u64(&mut bytes, 1).unwrap();
            crate::write_var_u64(&mut bytes, 1).unwrap();
            crate::write_var_u64(&mut bytes, 0).unwrap();
            bytes.extend_from_slice(&[4, 1, 1, b't']);
            crate::write_var_u64(&mut bytes, k + 5).unwrap();
            bytes.resize(bytes.len() + (k as usize) + 5, b'a');
            crate::write_var_u64(&mut bytes, k).unwrap();
            crate::write_var_u64(&mut bytes, 0).unwrap();
            crate::write_var_u64(&mut bytes, 0).unwrap();
            for i in 0..k {
                bytes.push(0x80 | 4);
                crate::write_var_u64(&mut bytes, 1).unwrap();
                crate::write_var_u64(&mut bytes, k - 1 - i).unwrap();
                bytes.extend_from_slice(&[1, b'x']);
            }
            crate::write_var_u64(&mut bytes, 0).unwrap();

            let tight = ReadLimits {
                max_structs: 70_000,
                ..ReadLimits::default()
            };
            assert!(matches!(
                ReadDoc::from_full_update_v1_with_limits(bytes.as_slice(), tight.clone()),
                Err(ReadError::ResourceLimit("integration steps"))
            ));
            assert!(matches!(
                ReadDoc::from_update_v1_with_limits(bytes, tight),
                Err(ReadError::ResourceLimit("integration steps"))
            ));
        }

        // 4. `is_incomplete()` exactness across complete, gapped, missing-dep,
        // out-of-bounds delete, unknown-client delete, Skip-only client, and
        // same-client integrated prefix followed by trailing Skip (T2 case).
        {
            let complete = update_bytes(
                vec![root_item(0, Content::String("ok".into()), "t", None)],
                DeleteSet::default(),
            );
            assert!(
                !ReadDoc::from_full_update_v1(complete.as_slice())
                    .unwrap()
                    .is_incomplete()
            );
            assert!(!ReadDoc::from_update_v1(complete.as_slice()).unwrap().is_incomplete());

            let gapped = update_bytes(
                vec![root_item(2, Content::String("gap".into()), "t", None)],
                DeleteSet::default(),
            );
            assert!(matches!(
                ReadDoc::from_full_update_v1(gapped.as_slice()),
                Err(ReadError::IncompleteSnapshot(_))
            ));
            assert!(ReadDoc::from_update_v1(gapped.as_slice()).unwrap().is_incomplete());

            let mut dep = root_item(0, Content::String("dep".into()), "t", None);
            dep.origin_left_id = Some(Id::new(99, 0));
            let missing_dep = update_bytes(vec![dep], DeleteSet::default());
            assert!(matches!(
                ReadDoc::from_full_update_v1(missing_dep.as_slice()),
                Err(ReadError::IncompleteSnapshot(_))
            ));
            assert!(ReadDoc::from_update_v1(missing_dep.as_slice()).unwrap().is_incomplete());

            let mut oob_ds = DeleteSet::default();
            oob_ds.add_range(1, 0..10);
            let oob_delete = update_bytes(vec![root_item(0, Content::String("hi".into()), "t", None)], oob_ds);
            assert!(matches!(
                ReadDoc::from_full_update_v1(oob_delete.as_slice()),
                Err(ReadError::IncompleteSnapshot(_))
            ));
            assert!(ReadDoc::from_update_v1(oob_delete.as_slice()).unwrap().is_incomplete());

            let mut unknown_ds = DeleteSet::default();
            unknown_ds.add_range(77, 0..1);
            let unknown_delete = update_bytes(vec![root_item(0, Content::String("hi".into()), "t", None)], unknown_ds);
            assert!(matches!(
                ReadDoc::from_full_update_v1(unknown_delete.as_slice()),
                Err(ReadError::IncompleteSnapshot(_))
            ));
            assert!(
                ReadDoc::from_update_v1(unknown_delete.as_slice())
                    .unwrap()
                    .is_incomplete()
            );

            let mut skip_only_client = Update::default();
            skip_only_client.structs.insert(
                1,
                VecDeque::from([WireStruct::Item(Box::new(root_item(
                    0,
                    Content::String("ok".into()),
                    "t",
                    None,
                )))]),
            );
            skip_only_client.structs.insert(
                2,
                VecDeque::from([WireStruct::Skip {
                    id: Id::new(2, 0),
                    len: 3,
                }]),
            );
            let skip_only_bytes = skip_only_client.encode_v1().unwrap();
            assert!(
                !ReadDoc::from_full_update_v1(skip_only_bytes.as_slice())
                    .unwrap()
                    .is_incomplete()
            );
            assert!(
                !ReadDoc::from_update_v1(skip_only_bytes.as_slice())
                    .unwrap()
                    .is_incomplete()
            );

            let mut trailing_skip_same_client = Update::default();
            trailing_skip_same_client.structs.insert(
                1,
                VecDeque::from([
                    WireStruct::Item(Box::new(root_item(0, Content::String("ok".into()), "t", None))),
                    WireStruct::Skip {
                        id: Id::new(1, 2),
                        len: 2,
                    },
                ]),
            );
            let trailing_skip_bytes = trailing_skip_same_client.encode_v1().unwrap();
            assert!(matches!(
                ReadDoc::from_full_update_v1(trailing_skip_bytes.as_slice()),
                Err(ReadError::IncompleteSnapshot("unintegrated client structs"))
            ));
            let trailing_skip_doc = ReadDoc::from_update_v1(trailing_skip_bytes.as_slice()).unwrap();
            assert!(!trailing_skip_doc.is_incomplete());
            assert_eq!(trailing_skip_doc.text("t").unwrap().to_string(), "ok");
            assert_partial_read_matches_mutable(&trailing_skip_bytes, "same-client trailing Skip");

            let mut item_after_skip_same_client = Update::default();
            item_after_skip_same_client.structs.insert(
                1,
                VecDeque::from([
                    WireStruct::Item(Box::new(root_item(0, Content::String("ok".into()), "t", None))),
                    WireStruct::Skip {
                        id: Id::new(1, 2),
                        len: 2,
                    },
                    WireStruct::Item(Box::new(root_item(4, Content::String("tail".into()), "t", None))),
                ]),
            );
            let item_after_skip_bytes = item_after_skip_same_client.encode_v1().unwrap();
            let item_after_skip_doc = ReadDoc::from_update_v1(item_after_skip_bytes.as_slice()).unwrap();
            assert!(item_after_skip_doc.is_incomplete());
            assert_eq!(item_after_skip_doc.text("t").unwrap().to_string(), "ok");
        }
    }

    #[test]
    #[cfg_attr(any(miri, loom), ignore)]
    fn merged_collaborative_paragraph_splits_succeed_under_default_limits() {
        // Public-API regression (T3 N1): author creates 10,000 paragraphs in a
        // root array, a collaborator Syncs and inserts 1 char into the middle
        // of 8,000 paragraphs, and the server compacts via `merge_updates_v1`.
        const PARAGRAPHS: usize = 10_000;
        const EDITS: usize = 8_000;

        let author = Doc::with_client(1);
        {
            let mut blocks = author.get_or_create_array("blocks").unwrap();
            let sample = "p".repeat(90);
            for _ in 0..PARAGRAPHS {
                let mut para = author.create_text().unwrap();
                para.insert(0, &sample).unwrap();
                blocks.push(para).unwrap();
            }
        }
        let base_update = author.encode_update_v1().unwrap();

        let mut editor = Doc::with_client(2);
        editor.apply_update_from_binary_v1(&base_update).unwrap();
        let sv_before = editor.get_state_vector();
        {
            let blocks = editor.get_or_create_array("blocks").unwrap();
            for i in 0..EDITS {
                let Value::Text(mut para) = blocks.get(i as u64).unwrap() else {
                    panic!("expected nested text at {i}");
                };
                para.insert(45, "X").unwrap();
            }
        }
        let edit_delta = editor.encode_state_as_update_v1(&sv_before).unwrap();
        let merged = crate::merge_updates_v1([base_update, edit_delta])
            .unwrap()
            .encode_v1()
            .unwrap();

        let full = ReadDoc::from_full_update_v1(merged.as_slice()).unwrap();
        let partial = ReadDoc::from_update_v1(merged.as_slice()).unwrap();
        assert!(!full.is_incomplete());
        assert!(!partial.is_incomplete());
        assert_eq!(full.array("blocks").unwrap().len(), PARAGRAPHS as u64);
        assert_eq!(partial.array("blocks").unwrap().len(), PARAGRAPHS as u64);
        let first_text = full.array("blocks").unwrap().get(0).unwrap().as_text().unwrap();
        assert_eq!(first_text.len(), 91);
        let untouched_text = full
            .array("blocks")
            .unwrap()
            .get((PARAGRAPHS - 1) as u64)
            .unwrap()
            .as_text()
            .unwrap();
        assert_eq!(untouched_text.len(), 90);
    }
}
