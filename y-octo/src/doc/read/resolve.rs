use std::cell::Cell;

use super::{Builder, MapChain, NodeId, RawContent, RawNodeKind, RawParent, RawType, ReadDoc, ReadError, TypeId};
use crate::{
    Id, JwstCodecError, StateVector,
    doc::{
        ConflictItem, DeleteSet, HashMap, OrderRange, find_clock_segment, find_conflict_left, find_missing_dependency,
    },
};

pub(super) fn resolve(builder: Builder) -> Result<ReadDoc, ReadError> {
    resolve_inner::<false>(builder)
}

pub(super) fn resolve_partial(builder: Builder) -> Result<ReadDoc, ReadError> {
    resolve_inner::<true>(builder)
}

fn resolve_inner<const ALLOW_INCOMPLETE: bool>(mut builder: Builder) -> Result<ReadDoc, ReadError> {
    builder.integrate_all::<ALLOW_INCOMPLETE>()?;
    builder.apply_delete_set::<ALLOW_INCOMPLETE>()?;
    builder.freeze()
}

impl Builder {
    #[inline]
    fn charge_steps(&mut self, steps: usize) -> Result<(), ReadError> {
        self.remaining_steps = self
            .remaining_steps
            .checked_sub(steps)
            .ok_or(ReadError::ResourceLimit("integration steps"))?;
        Ok(())
    }

    pub(super) fn integrate_all<const ALLOW_INCOMPLETE: bool>(&mut self) -> Result<(), ReadError> {
        let mut order = IntegrationOrder::new(&self.clients);
        let mut state = StateVector::default();
        let mut stack = Vec::new();
        let mut current = order.next(self);

        while let Some(node_id) = current.take() {
            let node = &self.nodes[node_id as usize];
            if node.kind() == RawNodeKind::Skip {
                current = stack.pop().or_else(|| order.next(self));
                continue;
            }

            let local_clock = state.get(&node.id.client);
            if node.id.clock > local_clock {
                if ALLOW_INCOMPLETE {
                    order.block_client(node.id.client);
                    order.unwind_blocked(&mut stack, &self.nodes);
                    current = order.next(self);
                    continue;
                }
                return Err(ReadError::IncompleteSnapshot("client clock gap"));
            }
            if node.id.clock.saturating_add(node.len) <= local_clock {
                current = stack.pop().or_else(|| order.next(self));
                continue;
            }

            if let Some(dependency) = self.missing_dependency(node_id, &state) {
                stack.push(node_id);
                current = order.next_for(self, dependency);
                if current.is_none() {
                    if ALLOW_INCOMPLETE {
                        order.unwind_blocked(&mut stack, &self.nodes);
                        current = order.next(self);
                    } else {
                        return Err(ReadError::IncompleteSnapshot("missing struct dependency"));
                    }
                }
                continue;
            }

            // `scan` (`decoder::v1`) rejects duplicate client blocks and
            // enforces strictly monotonic, non-overlapping clocks within each
            // client block; `ReadDoc` starts from an empty `StateVector` and
            // `split_node` only splits already-integrated `< local_clock`
            // prefixes, so partial overlap cannot occur here. Keep defensive
            // blocking in release builds.
            if node.id.clock != local_clock {
                if ALLOW_INCOMPLETE {
                    debug_assert!(
                        false,
                        "wire decoder guarantees monotonic non-overlapping client structs"
                    );
                    order.block_client(node.id.client);
                    order.unwind_blocked(&mut stack, &self.nodes);
                    current = order.next(self);
                    continue;
                }
                return Err(ReadError::IncompleteSnapshot("overlapping client structs"));
            }
            let end = node.id.clock.checked_add(node.len).ok_or(ReadError::InvalidUpdate(
                JwstCodecError::StructClockInvalid {
                    expect: node.id.clock,
                    actually: u64::MAX,
                },
            ))?;
            state.set_max(node.id.client, end);
            if self.nodes[node_id as usize].kind() == RawNodeKind::Item {
                self.repair(node_id)?;
                self.integrate_item(node_id)?;
            } else {
                self.nodes[node_id as usize].set_integrated(true);
            }

            current = stack.pop().or_else(|| order.next(self));
        }

        if !ALLOW_INCOMPLETE {
            if !stack.is_empty() {
                return Err(ReadError::IncompleteSnapshot("unresolved struct dependencies"));
            }
            for (client, nodes) in &self.clients {
                let Some(last) = nodes.last().map(|id| &self.nodes[*id as usize]) else {
                    continue;
                };
                let expected = last.id.clock.saturating_add(last.len);
                if state.get(client) < expected
                    && nodes
                        .iter()
                        .any(|id| self.nodes[*id as usize].kind() != RawNodeKind::Skip)
                {
                    return Err(ReadError::IncompleteSnapshot("unintegrated client structs"));
                }
            }
        } else {
            debug_assert!(stack.is_empty());
            let mut incomplete = false;
            self.clients.retain(|&client, nodes| {
                let client_state = state.get(&client);
                let prefix_len = if client_state == 0 {
                    0
                } else {
                    nodes.partition_point(|&id| self.nodes[id as usize].id.clock < client_state)
                };
                if nodes[prefix_len..]
                    .iter()
                    .any(|&id| self.nodes[id as usize].kind() != RawNodeKind::Skip)
                {
                    incomplete = true;
                }
                if prefix_len == 0 {
                    return false;
                }
                nodes.truncate(prefix_len);
                true
            });
            self.incomplete |= incomplete;
        }
        Ok(())
    }

    fn missing_dependency(&self, node_id: NodeId, state: &StateVector) -> Option<u64> {
        let node = &self.nodes[node_id as usize];
        let parent = match node.wire_parent() {
            RawParent::Item(parent) => Some(parent),
            _ => None,
        };
        find_missing_dependency(node.id, node.origin_left(), node.origin_right(), parent, state)
    }

    fn repair(&mut self, node_id: NodeId) -> Result<(), ReadError> {
        let (origin_left, origin_right, wire_parent) = {
            let node = &self.nodes[node_id as usize];
            (node.origin_left(), node.origin_right(), node.wire_parent())
        };

        // Same-client scheduling assumes earlier clocks; reject before locating
        // predecoded nodes.
        let item_id = self.nodes[node_id as usize].id;
        for origin in [origin_left, origin_right].into_iter().flatten() {
            if origin.client == item_id.client && origin.clock >= item_id.clock {
                return Err(ReadError::InvalidUpdate(JwstCodecError::InvalidParent));
            }
        }

        if let Some(id) = origin_left {
            let left = self.split_left(id)?;
            if self.nodes[left as usize].kind() == RawNodeKind::Item {
                let id = self.nodes[left as usize].last_id();
                self.nodes[node_id as usize].set_origin_left(Some(id));
                self.nodes[node_id as usize].set_left(Some(left));
            } else {
                self.nodes[node_id as usize].set_origin_left(None);
            }
        }
        if let Some(id) = origin_right {
            let right = self.split_right(id)?;
            if self.nodes[right as usize].kind() == RawNodeKind::Item {
                let id = self.nodes[right as usize].id;
                self.nodes[node_id as usize].set_origin_right(Some(id));
                self.nodes[node_id as usize].set_right(Some(right));
            } else {
                self.nodes[node_id as usize].set_origin_right(None);
            }
        }

        let parent = match wire_parent {
            RawParent::Root(key) => Some(self.get_or_create_root(key)?),
            // A same-client parent at or after the item cannot have been
            // created before it. All structs are predecoded, so locating it
            // would find a future node, possibly this one; treat it as missing
            // like DocStore does, and the item becomes a GC range.
            RawParent::Item(id) if id.client == item_id.client && id.clock >= item_id.clock => None,
            RawParent::Item(id) => {
                self.locate(id)
                    .ok()
                    .and_then(|(_, target)| match &self.nodes[target as usize].content {
                        RawContent::Type(ty) => Some(*ty),
                        _ => None,
                    })
            }
            RawParent::Inherit => self.nodes[node_id as usize]
                .left()
                .and_then(|left| self.nodes[left as usize].parent())
                .or_else(|| {
                    self.nodes[node_id as usize]
                        .right()
                        .and_then(|right| self.nodes[right as usize].parent())
                }),
        };
        if matches!(wire_parent, RawParent::Inherit) {
            let inherited_sub = self.nodes[node_id as usize]
                .left()
                .and_then(|left| self.nodes[left as usize].parent_sub())
                .or_else(|| {
                    self.nodes[node_id as usize]
                        .right()
                        .and_then(|right| self.nodes[right as usize].parent_sub())
                });
            self.nodes[node_id as usize].set_parent_sub(inherited_sub);
        }
        self.nodes[node_id as usize].set_parent(parent);

        if let (Some(parent), RawContent::Type(inner)) = (parent, &self.nodes[node_id as usize].content) {
            let inner = *inner;
            if self.type_is_ancestor(inner, parent)? {
                return Err(ReadError::InvalidUpdate(JwstCodecError::InvalidParent));
            }
        }
        Ok(())
    }

    fn type_is_ancestor(&mut self, target: TypeId, mut current: TypeId) -> Result<bool, ReadError> {
        let mut remaining = self.types.len();
        while remaining > 0 {
            self.charge_steps(1)?;
            if current == target {
                return Ok(true);
            }
            let Some(owner) = self.types[current as usize].owner else {
                return Ok(false);
            };
            let Some(parent) = self.nodes[owner as usize].parent() else {
                return Ok(false);
            };
            current = parent;
            remaining -= 1;
        }
        Ok(true)
    }

    fn get_or_create_root(&mut self, key: u32) -> Result<TypeId, ReadError> {
        if let Some(id) = self.roots.get(&key) {
            return Ok(*id);
        }
        let id = self
            .types
            .len()
            .try_into()
            .map_err(|_| ReadError::ResourceLimit("types"))?;
        self.types.push(RawType::root());
        self.roots.insert(key, id);
        Ok(id)
    }

    fn integrate_item(&mut self, node_id: NodeId) -> Result<(), ReadError> {
        let Some(parent_id) = self.nodes[node_id as usize].parent() else {
            let node = &mut self.nodes[node_id as usize];
            node.set_kind(RawNodeKind::Gc);
            node.content = RawContent::None;
            node.set_deleted(true);
            node.set_countable(false);
            node.set_integrated(true);
            return Ok(());
        };

        let mut left = self.nodes[node_id as usize].left();
        let mut right = self.nodes[node_id as usize].right();
        let parent_sub = self.nodes[node_id as usize].parent_sub();
        // Neighbors resolved from origins must share this item's list;
        // otherwise linking would cross containers.
        for neighbor in [left, right].into_iter().flatten() {
            let neighbor = &self.nodes[neighbor as usize];
            if neighbor.parent() != Some(parent_id) || neighbor.parent_sub() != parent_sub {
                return Err(ReadError::InvalidUpdate(JwstCodecError::InvalidParent));
            }
        }
        let right_is_null_or_has_left =
            right.is_none() || right.is_some_and(|id| self.nodes[id as usize].left().is_some());
        let left_has_other_right = left.is_some_and(|id| self.nodes[id as usize].right() != right);

        if (left.is_none() && right_is_null_or_has_left) || left_has_other_right {
            let conflict = if let Some(left) = left {
                self.nodes[left as usize].right()
            } else if let Some(key) = parent_sub {
                self.types[parent_id as usize].map.get(&key).map(|chain| chain.head)
            } else {
                self.types[parent_id as usize].start
            };
            let this = self.conflict_item(node_id);
            let remaining_steps = Cell::new(self.remaining_steps);
            let steps_exhausted = Cell::new(false);
            let nodes = &self.nodes;
            let clients = &self.clients;
            let charge = || {
                let rem = remaining_steps.get();
                if rem == 0 {
                    steps_exhausted.set(true);
                    return false;
                }
                remaining_steps.set(rem - 1);
                true
            };
            let result = find_conflict_left(
                this,
                left,
                conflict,
                right,
                |id| {
                    if !charge() {
                        return None;
                    }
                    let node = &nodes[*id as usize];
                    Some(ConflictItem {
                        id: node.id,
                        origin_left: node.origin_left(),
                        origin_right: node.origin_right(),
                    })
                },
                |id| nodes[*id as usize].right(),
                |id| {
                    if !charge() {
                        return None;
                    }
                    locate_in(clients, nodes, id)
                        .ok()
                        .map(|(_, node_id)| nodes[node_id as usize].id)
                },
            );
            self.remaining_steps = remaining_steps.get();
            if steps_exhausted.get() {
                return Err(ReadError::ResourceLimit("integration steps"));
            }
            left = result?;
        }

        if let Some(left_id) = left {
            right = self.nodes[left_id as usize].right();
            self.nodes[left_id as usize].set_right(Some(node_id));
            self.nodes[node_id as usize].set_left(Some(left_id));
        } else if let Some(key) = parent_sub {
            right = self.types[parent_id as usize].map.get(&key).map(|chain| chain.head);
            self.nodes[node_id as usize].set_left(None);
        } else {
            right = self.types[parent_id as usize].start.replace(node_id);
            self.nodes[node_id as usize].set_left(None);
        }

        if let Some(right_id) = right {
            self.nodes[right_id as usize].set_left(Some(node_id));
        }
        self.nodes[node_id as usize].set_right(right);
        self.nodes[node_id as usize].set_integrated(true);

        let mut overwritten = None;
        if let Some(key) = parent_sub {
            match (left.is_none(), right.is_none()) {
                (true, true) => {
                    self.types[parent_id as usize].map.insert(
                        key,
                        MapChain {
                            head: node_id,
                            tail: node_id,
                        },
                    );
                }
                (true, false) => {
                    self.types[parent_id as usize]
                        .map
                        .get_mut(&key)
                        .expect("non-empty map chain exists when right is some")
                        .head = node_id;
                }
                (false, true) => {
                    let chain = self.types[parent_id as usize]
                        .map
                        .get_mut(&key)
                        .expect("non-empty map chain exists when left is some");
                    debug_assert_eq!(Some(chain.tail), left);
                    overwritten = Some(chain.tail);
                    chain.tail = node_id;
                }
                (false, false) => {}
            }
        }

        let parent_deleted = self.types[parent_id as usize]
            .owner
            .is_some_and(|owner| self.nodes[owner as usize].deleted());
        if parent_deleted || (parent_sub.is_some() && right.is_some()) {
            self.delete_node(node_id)?;
        } else if let Some(overwritten) = overwritten {
            self.delete_node(overwritten)?;
        }
        Ok(())
    }

    fn conflict_item(&self, node_id: NodeId) -> ConflictItem {
        let node = &self.nodes[node_id as usize];
        ConflictItem {
            id: node.id,
            origin_left: node.origin_left(),
            origin_right: node.origin_right(),
        }
    }

    fn locate(&self, id: Id) -> Result<(usize, NodeId), ReadError> {
        locate_in(&self.clients, &self.nodes, id)
    }

    fn split_right(&mut self, id: Id) -> Result<NodeId, ReadError> {
        let (index, node_id) = self.locate(id)?;
        let node = &self.nodes[node_id as usize];
        let offset = id.clock - node.id.clock;
        if offset > 0 && node.kind() == RawNodeKind::Item {
            return self.split_node(id.client, index, offset).map(|(_, right)| right);
        }
        Ok(node_id)
    }

    fn split_left(&mut self, id: Id) -> Result<NodeId, ReadError> {
        let (index, node_id) = self.locate(id)?;
        let node = &self.nodes[node_id as usize];
        let offset = id.clock - node.id.clock;
        if offset + 1 < node.len && node.kind() == RawNodeKind::Item {
            return self.split_node(id.client, index, offset + 1).map(|(left, _)| left);
        }
        Ok(node_id)
    }

    fn split_node(&mut self, client: u64, index: usize, offset: u64) -> Result<(NodeId, NodeId), ReadError> {
        let shifted = self.clients[&client].len().saturating_sub(index + 1);
        self.charge_steps(1 + shifted / super::SLOT_SHIFTS_PER_STEP)?;
        let left_id = self.clients[&client][index];
        let right_id = self.split_off(client, left_id, offset)?;
        self.clients.get_mut(&client).unwrap().insert(index + 1, right_id);
        Ok((left_id, right_id))
    }

    /// Splits `left_id` at `offset` and links the new right half, leaving the
    /// client's node index to the caller.
    fn split_off(&mut self, client: u64, left_id: NodeId, offset: u64) -> Result<NodeId, ReadError> {
        if self.nodes.len() >= self.limits.max_structs {
            return Err(ReadError::ResourceLimit("virtual struct splits"));
        }
        let original = self.nodes[left_id as usize].clone();
        if offset == 0 || offset >= original.len || original.kind() != RawNodeKind::Item {
            return Err(ReadError::InvalidUpdate(JwstCodecError::ItemSplitNotSupport));
        }
        if matches!(original.content, RawContent::Type(_)) {
            return Err(ReadError::InvalidUpdate(JwstCodecError::ContentSplitNotSupport(offset)));
        }
        let right_id: NodeId = self
            .nodes
            .len()
            .try_into()
            .map_err(|_| ReadError::ResourceLimit("virtual struct splits"))?;
        let right_clock = original.id.clock.checked_add(offset).ok_or(ReadError::InvalidUpdate(
            JwstCodecError::StructClockInvalid {
                expect: original.id.clock,
                actually: u64::MAX,
            },
        ))?;
        let mut right = original.clone();
        right.id = Id::new(client, right_clock);
        right.len = original.len - offset;
        right.content_offset = original.content_offset + offset;
        right.set_origin_left(Some(Id::new(client, right_clock - 1)));
        right.set_origin_right(original.origin_right());
        right.set_left(original.integrated().then_some(left_id));
        right.set_right(original.right());
        {
            let left = &mut self.nodes[left_id as usize];
            left.len = offset;
            if left.integrated() {
                left.set_right(Some(right_id));
            }
        }
        if original.integrated()
            && let Some(old_right) = original.right()
        {
            self.nodes[old_right as usize].set_left(Some(right_id));
        }
        if original.integrated()
            && original.right().is_none()
            && let (Some(parent_id), Some(key)) = (original.parent(), original.parent_sub())
            && let Some(chain) = self.types[parent_id as usize].map.get_mut(&key)
            && chain.tail == left_id
        {
            chain.tail = right_id;
        }
        self.nodes.push(right);
        Ok(right_id)
    }

    pub(super) fn apply_delete_set<const ALLOW_INCOMPLETE: bool>(&mut self) -> Result<(), ReadError> {
        let delete_sets = DeleteSet::from_flat_ranges(std::mem::take(&mut self.deletes));
        let mut clients = delete_sets.keys().copied().collect::<Vec<_>>();
        clients.sort_unstable();
        for client in clients {
            self.apply_client_deletes::<ALLOW_INCOMPLETE>(client, &delete_sets[&client])?;
        }
        Ok(())
    }

    /// Applies one client's sorted ranges in a single pass over its nodes,
    /// rebuilding the node index so a split never shifts the nodes after it.
    /// On error the index is left incomplete: the builder is dropped then.
    fn apply_client_deletes<const ALLOW_INCOMPLETE: bool>(
        &mut self,
        client: u64,
        ranges: &OrderRange,
    ) -> Result<(), ReadError> {
        const NOT_FOUND: ReadError = ReadError::IncompleteSnapshot("struct clock not found");

        let Some(nodes) = self.clients.get_mut(&client) else {
            if ALLOW_INCOMPLETE {
                if !ranges.is_empty() {
                    self.incomplete = true;
                }
                return Ok(());
            }
            return Err(ReadError::IncompleteSnapshot("delete-set client not found"));
        };
        let nodes = std::mem::take(nodes);
        let state = nodes.last().map_or(0, |id| self.node_span(*id).1);
        let mut rebuilt = Vec::with_capacity(nodes.len());
        let mut rest = nodes.into_iter();
        let mut current = rest.next();

        for range in ranges {
            let range = if ALLOW_INCOMPLETE {
                let split = y_octo_core::pending::split_delete_range(range.start, range.end, state);
                if split.pending.is_some() {
                    self.incomplete = true;
                }
                let Some(applicable) = split.applicable else {
                    break;
                };
                applicable.start..applicable.end
            } else {
                if range.end > state {
                    return Err(ReadError::IncompleteSnapshot("delete-set range exceeds state"));
                }
                range
            };

            // keep the nodes before the range, then cut the one it starts in
            let node = loop {
                let node = current.ok_or(NOT_FOUND)?;
                if self.node_span(node).1 > range.start {
                    break node;
                }
                rebuilt.push(node);
                current = rest.next();
            };
            let clock = self.node_span(node).0;
            if clock > range.start {
                return Err(NOT_FOUND);
            }
            if clock < range.start && self.nodes[node as usize].kind() == RawNodeKind::Item {
                let right = self.split_off(client, node, range.start - clock)?;
                rebuilt.push(node);
                current = Some(right);
            }

            // Gc and Skip are not cut: one reaching past the range stays
            // current, as the next range may fall in it too
            let first = rebuilt.len();
            let uncut = loop {
                let node = current.ok_or(NOT_FOUND)?;
                let (clock, end) = self.node_span(node);
                if clock >= range.end {
                    return Err(NOT_FOUND);
                }
                if end > range.end {
                    if self.nodes[node as usize].kind() != RawNodeKind::Item {
                        break Some(node);
                    }
                    let right = self.split_off(client, node, range.end - clock)?;
                    rebuilt.push(node);
                    current = Some(right);
                    break None;
                }
                rebuilt.push(node);
                current = rest.next();
                if end == range.end {
                    break None;
                }
            };

            for &id in &rebuilt[first..] {
                self.delete_target(id)?;
            }
            if let Some(node) = uncut {
                self.delete_target(node)?;
            }
        }

        rebuilt.extend(current);
        rebuilt.extend(rest);
        self.clients.insert(client, rebuilt);
        Ok(())
    }

    /// First clock of a node and the clock just past it.
    fn node_span(&self, id: NodeId) -> (u64, u64) {
        let node = &self.nodes[id as usize];
        (node.id.clock, node.id.clock.saturating_add(node.len))
    }

    fn delete_target(&mut self, id: NodeId) -> Result<(), ReadError> {
        match self.nodes[id as usize].kind() {
            RawNodeKind::Item => self.delete_node(id),
            RawNodeKind::Gc => Ok(()),
            RawNodeKind::Skip => Err(ReadError::IncompleteSnapshot("delete-set targets missing skip range")),
        }
    }

    /// The range-at-a-time form of [Self::apply_delete_set], kept as the
    /// reference its single pass is compared against.
    #[cfg(test)]
    pub(super) fn apply_delete_set_by_splits(&mut self) -> Result<(), ReadError> {
        let delete_sets = DeleteSet::from_flat_ranges(std::mem::take(&mut self.deletes));
        let mut clients = delete_sets.keys().copied().collect::<Vec<_>>();
        clients.sort_unstable();
        for client in clients {
            for range in delete_sets[&client].canonical_ranges() {
                let Some(nodes) = self.clients.get(&client) else {
                    return Err(ReadError::IncompleteSnapshot("delete-set client not found"));
                };
                let state = nodes
                    .last()
                    .map(|id| {
                        let node = &self.nodes[*id as usize];
                        node.id.clock.saturating_add(node.len)
                    })
                    .unwrap_or(0);
                if range.end > state {
                    return Err(ReadError::IncompleteSnapshot("delete-set range exceeds state"));
                }
                self.split_right(Id::new(client, range.start))?;
                self.split_left(Id::new(client, range.end - 1))?;
                let start = self.locate(Id::new(client, range.start))?.0;
                let end = self.locate(Id::new(client, range.end - 1))?.0;
                let ids = self.clients[&client][start..=end].to_vec();
                for id in ids {
                    match self.nodes[id as usize].kind() {
                        RawNodeKind::Item => self.delete_node(id)?,
                        RawNodeKind::Gc => {}
                        RawNodeKind::Skip => {
                            return Err(ReadError::IncompleteSnapshot("delete-set targets missing skip range"));
                        }
                    }
                }
            }
        }
        Ok(())
    }

    fn delete_node(&mut self, node_id: NodeId) -> Result<(), ReadError> {
        let mut pending = vec![node_id];
        let mut visited = 0usize;
        while let Some(node_id) = pending.pop() {
            self.charge_steps(1)?;
            if self.nodes[node_id as usize].deleted() {
                continue;
            }
            self.nodes[node_id as usize].set_deleted(true);
            visited += 1;
            if visited > self.nodes.len() {
                return Err(ReadError::InvalidUpdate(JwstCodecError::InvalidParent));
            }
            let RawContent::Type(ty) = &self.nodes[node_id as usize].content else {
                continue;
            };
            let ty = *ty;
            let mut cursor = self.types[ty as usize].start;
            let mut remaining = self.nodes.len();
            while let Some(child) = cursor {
                self.charge_steps(1)?;
                pending.push(child);
                cursor = self.nodes[child as usize].right();
                if remaining == 0 {
                    return Err(ReadError::InvalidUpdate(JwstCodecError::InvalidParent));
                }
                remaining -= 1;
            }
            pending.extend(self.types[ty as usize].map.values().map(|chain| chain.tail));
        }
        Ok(())
    }
}

fn locate_in(
    clients: &crate::doc::ClientMap<Vec<NodeId>>,
    nodes: &[super::RawNode],
    id: Id,
) -> Result<(usize, NodeId), ReadError> {
    let client_nodes = clients
        .get(&id.client)
        .ok_or(ReadError::IncompleteSnapshot("struct client not found"))?;
    let index = find_clock_segment(client_nodes.len(), id.clock, |index| {
        client_nodes.get(index).map(|id| {
            let node = &nodes[*id as usize];
            (node.id.clock, node.len)
        })
    })
    .ok_or(ReadError::IncompleteSnapshot("struct clock not found"))?;
    Ok((index, client_nodes[index]))
}

struct IntegrationOrder {
    clients: Vec<u64>,
    current: Option<u64>,
    cursors: HashMap<u64, usize>,
}

impl IntegrationOrder {
    fn new(clients: &crate::doc::ClientMap<Vec<NodeId>>) -> Self {
        let mut ids = clients.keys().copied().collect::<Vec<_>>();
        ids.sort_unstable();
        let current = ids.pop();
        Self {
            clients: ids,
            current,
            cursors: HashMap::default(),
        }
    }

    fn next(&mut self, builder: &Builder) -> Option<NodeId> {
        while let Some(client) = self.current {
            if let Some(node) = self.next_for(builder, client) {
                return Some(node);
            }
            self.current = self.clients.pop();
        }
        None
    }

    fn next_for(&mut self, builder: &Builder, client: u64) -> Option<NodeId> {
        let cursor = self.cursors.entry(client).or_default();
        let result = builder.clients.get(&client)?.get(*cursor).copied();
        if result.is_some() {
            *cursor += 1;
        }
        result
    }

    fn block_client(&mut self, client: u64) {
        self.cursors.insert(client, usize::MAX);
    }

    fn unwind_blocked(&mut self, stack: &mut Vec<NodeId>, nodes: &[super::RawNode]) {
        for id in stack.drain(..) {
            self.block_client(nodes[id as usize].id.client);
        }
    }
}
