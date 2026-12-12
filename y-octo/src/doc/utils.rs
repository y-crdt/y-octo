use super::*;

pub fn encode_awareness_as_message(awareness: AwarenessStates) -> JwstCodecResult<Vec<u8>> {
    let mut buffer = Vec::new();
    write_sync_message(&mut buffer, &SyncMessage::Awareness(awareness))
        .map_err(|e| JwstCodecError::InvalidWriteBuffer(e.to_string()))?;

    Ok(buffer)
}

pub fn encode_update_as_message(update: Vec<u8>) -> JwstCodecResult<Vec<u8>> {
    let mut buffer = Vec::new();
    write_sync_message(&mut buffer, &SyncMessage::Doc(DocMessage::Update(update)))
        .map_err(|e| JwstCodecError::InvalidWriteBuffer(e.to_string()))?;

    Ok(buffer)
}

/// Merges multiple V1 binary updates into a single [`Update`].
///
/// If any frame in the batch strips a validated historical zero-length item,
/// colliding-origin, overlap-slicing, same-clock successor, and reference
/// invariants are also enforced across both the raw decoded frames and the
/// normalized merged output. Per-frame validation remains intentionally strict
/// (for example, a tag-4 `ContentString("")` still requires strict raw
/// DeleteSet coverage within its own frame).
pub fn merge_updates_v1<V: AsRef<[u8]>, I: IntoIterator<Item = V>>(updates: I) -> JwstCodecResult<Update> {
    let mut decoded = Vec::new();
    let mut skipped_zero_origins = Vec::new();
    for raw in updates {
        let (update, frame_skipped) = Update::decode_v1_with_skipped_zero_origins(raw)?;
        if !frame_skipped.is_empty() {
            skipped_zero_origins.extend(frame_skipped);
        }
        decoded.push(update);
    }

    merge_decoded_updates(decoded, skipped_zero_origins)
}

/// Merges multiple V1 binary updates into a single [`Update`] under cumulative
/// [`ReadLimits`].
///
/// Budgets (`max_input_bytes`, `max_structs`, `max_clients`,
/// `max_collection_entries`, `max_content_bytes`, `max_any_depth`) are enforced
/// cumulatively across all frames while streaming each frame so oversized or
/// fragmented floods fail immediately with [`ReadError::ResourceLimit`]. The
/// merged output is also checked against `limits.max_structs` in case merging
/// non-contiguous client ranges inserts gap `Skip` structs.
pub fn merge_updates_v1_with_limits<V: AsRef<[u8]>, I: IntoIterator<Item = V>>(
    updates: I,
    limits: &ReadLimits,
) -> Result<Update, ReadError> {
    let mut arena = RawMergeFrames::default();
    let mut total_input_bytes = 0usize;
    let mut usage = MergeDecodeUsage::new(limits.max_clients);

    for raw in updates {
        let bytes = raw.as_ref();
        total_input_bytes = total_input_bytes
            .checked_add(bytes.len())
            .filter(|&total| total <= limits.max_input_bytes)
            .ok_or(ReadError::ResourceLimit("input bytes"))?;
        if bytes == [0, 0] {
            continue;
        }
        Update::decode_v1_into_merge_arena_with_limits(bytes, limits, &mut usage, &mut arena)?;
    }

    let mut merged = Update::default();
    DeleteSet::from_flat_ranges_into(&mut merged.delete_set, std::mem::take(&mut arena.deletes));
    let skipped_zero_origins = std::mem::take(&mut arena.skipped_zero_origins);

    if skipped_zero_origins.is_empty() {
        arena.merge_structs_into(&mut merged);
    } else {
        merge_arena_with_skipped_zeros(arena, &mut merged, &skipped_zero_origins).map_err(ReadError::InvalidUpdate)?;
    }

    let merged_structs: usize = merged
        .structs
        .values()
        .chain(merged.pending.iter().flat_map(|p| p.structs.values()))
        .map(std::collections::VecDeque::len)
        .sum();
    if merged_structs > limits.max_structs {
        return Err(ReadError::ResourceLimit("structs"));
    }

    Ok(merged)
}

#[cold]
#[inline(never)]
fn merge_arena_with_skipped_zeros(
    arena: RawMergeFrames,
    merged: &mut Update,
    skipped_zero_origins: &[Id],
) -> JwstCodecResult<()> {
    let (skipped_set, skipped_by_client) = build_skipped_zero_index(skipped_zero_origins);
    let mut colliding_ids: HashSet<Id> = HashSet::default();
    validate_wires_against_skipped_zeros(
        &arena.structs,
        &skipped_set,
        &skipped_by_client,
        &merged.delete_set,
        &mut colliding_ids,
    )?;
    if !colliding_ids.is_empty() && wires_reference_any(&arena.structs, &colliding_ids) {
        return Err(JwstCodecError::IncompleteDocument("zero-length struct".into()));
    }

    arena.merge_structs_into(merged);

    validate_update_against_skipped_zeros(
        merged,
        &skipped_set,
        &skipped_by_client,
        &merged.delete_set,
        &mut colliding_ids,
    )?;
    if !colliding_ids.is_empty()
        && (!colliding_ids.is_disjoint(&skipped_set) || update_references_any(merged, &colliding_ids))
    {
        return Err(JwstCodecError::IncompleteDocument("zero-length struct".into()));
    }
    Ok(())
}

#[inline(always)]
fn build_skipped_zero_index(skipped_zero_origins: &[Id]) -> (HashSet<Id>, ClientMap<Vec<u64>>) {
    let skipped_set: HashSet<Id> = skipped_zero_origins.iter().copied().collect();
    let mut skipped_by_client: ClientMap<Vec<u64>> = ClientMap::default();
    for ol in &skipped_set {
        skipped_by_client.entry(ol.client).or_default().push(ol.clock);
    }
    for clocks in skipped_by_client.values_mut() {
        clocks.sort_unstable();
    }
    (skipped_set, skipped_by_client)
}

fn merge_decoded_updates(decoded: Vec<Update>, skipped_zero_origins: Vec<Id>) -> JwstCodecResult<Update> {
    if skipped_zero_origins.is_empty() {
        return Ok(Update::merge(decoded));
    }

    let mut combined_ds = DeleteSet::default();
    for update in &decoded {
        combined_ds.merge(&update.delete_set);
        if let Some(pending) = &update.pending {
            combined_ds.merge(&pending.delete_set);
        }
    }

    let (skipped_set, skipped_by_client) = build_skipped_zero_index(&skipped_zero_origins);

    let mut colliding_ids: HashSet<Id> = HashSet::default();
    for update in &decoded {
        validate_update_against_skipped_zeros(
            update,
            &skipped_set,
            &skipped_by_client,
            &combined_ds,
            &mut colliding_ids,
        )?;
    }
    if !colliding_ids.is_empty() && decoded.iter().any(|u| update_references_any(u, &colliding_ids)) {
        return Err(JwstCodecError::IncompleteDocument("zero-length struct".into()));
    }

    let merged = Update::merge(decoded);
    validate_update_against_skipped_zeros(
        &merged,
        &skipped_set,
        &skipped_by_client,
        &combined_ds,
        &mut colliding_ids,
    )?;

    if !colliding_ids.is_empty()
        && (!colliding_ids.is_disjoint(&skipped_set) || update_references_any(&merged, &colliding_ids))
    {
        return Err(JwstCodecError::IncompleteDocument("zero-length struct".into()));
    }

    Ok(merged)
}

#[cold]
#[inline(never)]
fn validate_update_against_skipped_zeros(
    update: &Update,
    skipped_set: &HashSet<Id>,
    skipped_by_client: &ClientMap<Vec<u64>>,
    combined_ds: &DeleteSet,
    colliding_ids: &mut HashSet<Id>,
) -> JwstCodecResult<()> {
    for structs in update.structs.values() {
        let (a, b) = structs.as_slices();
        validate_wires_against_skipped_zeros(a, skipped_set, skipped_by_client, combined_ds, colliding_ids)?;
        validate_wires_against_skipped_zeros(b, skipped_set, skipped_by_client, combined_ds, colliding_ids)?;
    }
    if let Some(pending) = &update.pending {
        for structs in pending.structs.values() {
            let (a, b) = structs.as_slices();
            validate_wires_against_skipped_zeros(a, skipped_set, skipped_by_client, combined_ds, colliding_ids)?;
            validate_wires_against_skipped_zeros(b, skipped_set, skipped_by_client, combined_ds, colliding_ids)?;
        }
    }
    Ok(())
}

#[inline(always)]
fn validate_wires_against_skipped_zeros(
    wires: &[WireStruct],
    skipped_set: &HashSet<Id>,
    skipped_by_client: &ClientMap<Vec<u64>>,
    combined_ds: &DeleteSet,
    colliding_ids: &mut HashSet<Id>,
) -> JwstCodecResult<()> {
    for wire in wires {
        let (wire_id, wire_len) = match wire {
            WireStruct::Gc { id, len } | WireStruct::Skip { id, len } => (*id, *len),
            WireStruct::Item(item) => (item.id, item.len),
        };
        if let Some(ol_clocks) = skipped_by_client.get(&wire_id.client) {
            let end = wire_id.clock.saturating_add(wire_len);
            let idx = ol_clocks.partition_point(|&c| c < wire_id.clock);
            if let Some(&ol_clk) = ol_clocks.get(idx)
                && ol_clk.checked_add(1).is_some_and(|z_clk| z_clk < end)
            {
                return Err(JwstCodecError::IncompleteDocument("zero-length struct".into()));
            }
        }
        if let WireStruct::Item(item) = wire
            && let Some(ol) = item.origin_left_id
            && skipped_set.contains(&ol)
        {
            if item.id.client == ol.client && ol.clock.checked_add(1) == Some(item.id.clock) {
                return Err(JwstCodecError::IncompleteDocument("zero-length struct".into()));
            }
            let is_deleted = matches!(item.content, WireContent::Deleted(_))
                || combined_ds
                    .get(&item.id.client)
                    .is_some_and(|r| r.contains(item.id.clock));
            if item.len != 1 || !is_deleted {
                return Err(JwstCodecError::IncompleteDocument("zero-length struct".into()));
            }
            colliding_ids.insert(item.id);
        }
    }
    Ok(())
}

#[cold]
#[inline(never)]
fn update_references_any(update: &Update, target_ids: &HashSet<Id>) -> bool {
    for structs in update.structs.values() {
        let (a, b) = structs.as_slices();
        if wires_reference_any(a, target_ids) || wires_reference_any(b, target_ids) {
            return true;
        }
    }
    if let Some(pending) = &update.pending {
        for structs in pending.structs.values() {
            let (a, b) = structs.as_slices();
            if wires_reference_any(a, target_ids) || wires_reference_any(b, target_ids) {
                return true;
            }
        }
    }
    false
}

#[inline(always)]
fn wires_reference_any(wires: &[WireStruct], target_ids: &HashSet<Id>) -> bool {
    wires.iter().any(|wire| {
        if let WireStruct::Item(item) = wire {
            item.origin_left_id.is_some_and(|id| target_ids.contains(&id))
                || item.origin_right_id.is_some_and(|id| target_ids.contains(&id))
                || matches!(item.parent, Some(WireParent::Item(pid)) if target_ids.contains(&pid))
        } else {
            false
        }
    })
}

/// Generate a uniform, nonzero client ID representable exactly by JavaScript.
#[cfg(feature = "random")]
pub fn random_client_id() -> u64 {
    rand::random_range(1..=(1_u64 << 53) - 1)
}
