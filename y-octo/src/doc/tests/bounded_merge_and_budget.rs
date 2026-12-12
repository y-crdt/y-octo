use std::sync::{
    Arc,
    atomic::{AtomicBool, Ordering},
};

use super::*;

struct WireEnc(Vec<u8>);

impl WireEnc {
    fn new() -> Self {
        Self(Vec::new())
    }

    fn write(mut self, f: impl FnOnce(&mut RawEncoder) -> JwstCodecResult) -> Self {
        let mut enc = RawEncoder::default();
        f(&mut enc).unwrap();
        self.0.extend_from_slice(&enc.into_inner());
        self
    }

    fn byte(self, b: u8) -> Self {
        self.write(|e| e.write_u8(b))
    }

    fn varu(self, n: u64) -> Self {
        self.write(|e| e.write_var_u64(n))
    }

    fn vstr(self, s: &str) -> Self {
        self.write(|e| e.write_var_string(s))
    }

    fn raw(mut self, bytes: &[u8]) -> Self {
        self.0.extend_from_slice(bytes);
        self
    }

    fn bytes(self) -> Vec<u8> {
        self.0
    }
}

fn single_string_update(client: u64, clock: u64, root: &str, text: &str) -> Vec<u8> {
    WireEnc::new()
        .varu(1)
        .varu(1)
        .varu(client)
        .varu(clock)
        .byte(4)
        .varu(1)
        .vstr(root)
        .vstr(text)
        .varu(0)
        .bytes()
}

fn single_gc_update(client: u64, clock: u64, len: u64) -> Vec<u8> {
    WireEnc::new()
        .varu(1)
        .varu(1)
        .varu(client)
        .varu(clock)
        .byte(0)
        .varu(len)
        .varu(0)
        .bytes()
}

fn single_delete_update(client: u64, start: u64, len: u64) -> Vec<u8> {
    WireEnc::new()
        .varu(0)
        .varu(1)
        .varu(client)
        .varu(1)
        .varu(start)
        .varu(len)
        .bytes()
}

fn nested_any_update(client: u64, depth: usize) -> Vec<u8> {
    let mut payload = [117u8, 1].repeat(depth);
    payload.push(126); // null
    WireEnc::new()
        .varu(1)
        .varu(1)
        .varu(client)
        .varu(0)
        .byte(8)
        .varu(1)
        .vstr("r")
        .varu(1)
        .raw(&payload)
        .varu(0)
        .bytes()
}

/// Builds a mapchain update with `n` overwrites on key `"k"` in root map `"m"`
/// without `origin_left` (each write conflicts with the whole existing chain if
/// head lookup were O(N)).
fn mapchain_overwrite_update(n: usize) -> Vec<u8> {
    let mut enc = RawEncoder::default();
    enc.write_var_u64(1).unwrap();
    enc.write_var_u64(n as u64).unwrap();
    enc.write_var_u64(1).unwrap();
    enc.write_var_u64(0).unwrap();
    for _ in 0..n {
        // tag 4 (String), has parent_sub (0x20), explicit root parent "m", key
        // "k", val "a"
        enc.write_u8(0x24).unwrap();
        enc.write_var_u64(1).unwrap();
        enc.write_var_string("m").unwrap();
        enc.write_var_string("k").unwrap();
        enc.write_var_string("a").unwrap();
    }
    enc.write_var_u64(0).unwrap();
    enc.into_inner()
}

/// Builds a YATA same-origin conflict update with two clients (`1` and `2`),
/// `pairs` items each: client 1 inserts `pairs` items at `origin_left = None`
/// plus a tail anchor `(1, pairs)`, and client 2 inserts `pairs` items with
/// `origin_left = None, origin_right = Some((1, pairs))`. Because client 2
/// depends on `(1, pairs)`, client 1 always integrates first and each of
/// client 2's `pairs` items scans all `pairs` items of client 1 (`>= pairs^2`
/// conflict scan steps, deterministic regardless of map iteration order).
fn yata_conflict_update(pairs: usize) -> Vec<u8> {
    let mut enc = RawEncoder::default();
    enc.write_var_u64(2).unwrap();
    // Client 1: `pairs` items at origin_left = None, plus anchor at clock
    // `pairs`
    enc.write_var_u64((pairs + 1) as u64).unwrap();
    enc.write_var_u64(1).unwrap();
    enc.write_var_u64(0).unwrap();
    for _ in 0..pairs {
        enc.write_u8(4).unwrap();
        enc.write_var_u64(1).unwrap();
        enc.write_var_string("t").unwrap();
        enc.write_var_string("x").unwrap();
    }
    // Tail anchor (1, pairs) with origin_left = (1, 0)
    enc.write_u8(0x84).unwrap();
    enc.write_var_u64(1).unwrap();
    enc.write_var_u64(0).unwrap();
    enc.write_var_string("a").unwrap();

    // Client 2: `pairs` items with origin_left = None, origin_right = (1,
    // pairs)
    enc.write_var_u64(pairs as u64).unwrap();
    enc.write_var_u64(2).unwrap();
    enc.write_var_u64(0).unwrap();
    for _ in 0..pairs {
        // has right_id (0x40) | tag 4 (String)
        enc.write_u8(0x44).unwrap();
        enc.write_var_u64(1).unwrap();
        enc.write_var_u64(pairs as u64).unwrap();
        enc.write_var_string("y").unwrap();
    }
    enc.write_var_u64(0).unwrap();
    enc.into_inner()
}

/// Builds a deep nested map chain of `depth` types: root `"r"` -> child 0 ->
/// child 1 -> ... -> child `depth - 1`.
fn deep_nested_types_update(depth: usize) -> Vec<u8> {
    let mut enc = RawEncoder::default();
    enc.write_var_u64(1).unwrap();
    enc.write_var_u64(depth as u64).unwrap();
    enc.write_var_u64(1).unwrap();
    enc.write_var_u64(0).unwrap();
    for i in 0..depth as u64 {
        // tag 7 (ContentType), has parent_sub (0x20)
        enc.write_u8(0x27).unwrap();
        if i == 0 {
            enc.write_var_u64(1).unwrap();
            enc.write_var_string("r").unwrap();
        } else {
            enc.write_var_u64(0).unwrap();
            enc.write_var_u64(1).unwrap();
            enc.write_var_u64(i - 1).unwrap();
        }
        enc.write_var_string("c").unwrap();
        // YTypeKind::Map = 1
        enc.write_var_u64(1).unwrap();
    }
    enc.write_var_u64(0).unwrap();
    enc.into_inner()
}

#[test]
fn decode_v1_with_limits_enforces_all_single_frame_budgets() {
    let sample = single_string_update(1, 0, "t", "hello");
    assert!(Update::decode_v1_with_limits(&sample, &ReadLimits::default()).is_ok());

    // max_input_bytes
    let limits = ReadLimits {
        max_input_bytes: sample.len() - 1,
        ..ReadLimits::default()
    };
    assert!(matches!(
        Update::decode_v1_with_limits(&sample, &limits),
        Err(ReadError::ResourceLimit("input bytes"))
    ));

    // max_structs
    let two_structs = WireEnc::new()
        .varu(1)
        .varu(2)
        .varu(1)
        .varu(0)
        .byte(0)
        .varu(1)
        .byte(0)
        .varu(1)
        .varu(0)
        .bytes();
    let limits = ReadLimits {
        max_structs: 1,
        ..ReadLimits::default()
    };
    assert!(matches!(
        Update::decode_v1_with_limits(&two_structs, &limits),
        Err(ReadError::ResourceLimit("structs"))
    ));

    // max_content_bytes: "hello" is 1-byte varint + 5 bytes = 6 bytes
    let ok_limits = ReadLimits {
        max_content_bytes: 6,
        ..ReadLimits::default()
    };
    assert!(Update::decode_v1_with_limits(&sample, &ok_limits).is_ok());
    let fail_limits = ReadLimits {
        max_content_bytes: 5,
        ..ReadLimits::default()
    };
    assert!(matches!(
        Update::decode_v1_with_limits(&sample, &fail_limits),
        Err(ReadError::ResourceLimit("content bytes"))
    ));

    // max_any_depth
    let deep = nested_any_update(1, 4);
    assert!(
        Update::decode_v1_with_limits(
            &deep,
            &ReadLimits {
                max_any_depth: 4,
                ..ReadLimits::default()
            }
        )
        .is_ok()
    );
    assert!(matches!(
        Update::decode_v1_with_limits(
            &deep,
            &ReadLimits {
                max_any_depth: 3,
                ..ReadLimits::default()
            }
        ),
        Err(ReadError::ResourceLimit("Any nesting depth"))
    ));

    // Codec error maps to InvalidUpdate
    assert!(matches!(
        Update::decode_v1_with_limits([0x80], &ReadLimits::default()),
        Err(ReadError::InvalidUpdate(_))
    ));
}

#[test]
fn merge_updates_v1_with_limits_enforces_cumulative_cross_frame_budgets() {
    let f1 = single_string_update(1, 0, "t", "hello");
    let f2 = single_string_update(2, 0, "t", "world");

    // 1. Cumulative max_input_bytes
    assert!(
        merge_updates_v1_with_limits(
            [&f1, &f2],
            &ReadLimits {
                max_input_bytes: f1.len() + f2.len(),
                ..ReadLimits::default()
            }
        )
        .is_ok()
    );
    assert!(matches!(
        merge_updates_v1_with_limits(
            [&f1, &f2],
            &ReadLimits {
                max_input_bytes: f1.len() + f2.len() - 1,
                ..ReadLimits::default()
            }
        ),
        Err(ReadError::ResourceLimit("input bytes"))
    ));

    // 2. Cumulative max_structs across frames
    assert!(
        merge_updates_v1_with_limits(
            [&f1, &f2],
            &ReadLimits {
                max_structs: 2,
                ..ReadLimits::default()
            }
        )
        .is_ok()
    );
    assert!(matches!(
        merge_updates_v1_with_limits(
            [&f1, &f2],
            &ReadLimits {
                max_structs: 1,
                ..ReadLimits::default()
            }
        ),
        Err(ReadError::ResourceLimit("structs"))
    ));

    // 3. Cumulative distinct struct clients across frames
    let f1_b = single_string_update(1, 5, "t", "!");
    // Same client across 2 frames -> 1 distinct client, passes max_clients = 1
    assert!(
        merge_updates_v1_with_limits(
            [&f1, &f1_b],
            &ReadLimits {
                max_clients: 1,
                ..ReadLimits::default()
            }
        )
        .is_ok()
    );
    // Two distinct clients across 2 frames -> fails max_clients = 1
    assert!(matches!(
        merge_updates_v1_with_limits(
            [&f1, &f2],
            &ReadLimits {
                max_clients: 1,
                ..ReadLimits::default()
            }
        ),
        Err(ReadError::ResourceLimit("clients"))
    ));

    // 4. Cumulative distinct delete clients across frames
    let d1 = single_delete_update(10, 0, 1);
    let d2 = single_delete_update(20, 0, 1);
    let d1_b = single_delete_update(10, 2, 1);
    assert!(
        merge_updates_v1_with_limits(
            [&d1, &d1_b],
            &ReadLimits {
                max_clients: 1,
                ..ReadLimits::default()
            }
        )
        .is_ok()
    );
    assert!(matches!(
        merge_updates_v1_with_limits(
            [&d1, &d2],
            &ReadLimits {
                max_clients: 1,
                ..ReadLimits::default()
            }
        ),
        Err(ReadError::ResourceLimit("delete clients"))
    ));

    // 5. Cumulative max_collection_entries across frames (1 struct + 1 struct +
    //    1 delete range = 3)
    assert!(
        merge_updates_v1_with_limits(
            [&f1, &f2, &d1],
            &ReadLimits {
                max_collection_entries: 3,
                ..ReadLimits::default()
            }
        )
        .is_ok()
    );
    assert!(matches!(
        merge_updates_v1_with_limits(
            [&f1, &f2, &d1],
            &ReadLimits {
                max_collection_entries: 2,
                ..ReadLimits::default()
            }
        ),
        Err(ReadError::ResourceLimit("collection entries"))
    ));

    // 6. Cumulative max_content_bytes across frames (6 + 6 = 12)
    assert!(
        merge_updates_v1_with_limits(
            [&f1, &f2],
            &ReadLimits {
                max_content_bytes: 12,
                ..ReadLimits::default()
            }
        )
        .is_ok()
    );
    assert!(matches!(
        merge_updates_v1_with_limits(
            [&f1, &f2],
            &ReadLimits {
                max_content_bytes: 11,
                ..ReadLimits::default()
            }
        ),
        Err(ReadError::ResourceLimit("content bytes"))
    ));

    // 7. max_any_depth across frames
    let deep = nested_any_update(3, 5);
    assert!(matches!(
        merge_updates_v1_with_limits(
            [&f1, &deep],
            &ReadLimits {
                max_any_depth: 4,
                ..ReadLimits::default()
            }
        ),
        Err(ReadError::ResourceLimit("Any nesting depth"))
    ));

    // 8. Non-contiguous merge inserts a Skip gap -> 2 input structs become 3
    //    merged structs
    let gap_a = single_gc_update(7, 0, 1);
    let gap_b = single_gc_update(7, 10, 1);
    assert!(
        merge_updates_v1_with_limits(
            [&gap_a, &gap_b],
            &ReadLimits {
                max_structs: 3,
                ..ReadLimits::default()
            }
        )
        .is_ok()
    );
    assert!(matches!(
        merge_updates_v1_with_limits(
            [&gap_a, &gap_b],
            &ReadLimits {
                max_structs: 2,
                ..ReadLimits::default()
            }
        ),
        Err(ReadError::ResourceLimit("structs"))
    ));

    // 9. Non-canonical 10-byte varint in content after a 2-byte origin_left is
    //    counted byte-for-byte against cumulative max_content_bytes.
    let overlong_len_1: [u8; 10] = [0x81, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00];
    let frame_overlong = WireEnc::new()
        .varu(1)
        .varu(1)
        .varu(3)
        .varu(0)
        // tag 4 (String) | has origin_left (0x80), 2-byte origin_left (1, 0),
        // 10-byte overlong varint length 1 + 1-byte "a" => 11 content bytes
        .byte(0x84)
        .varu(1)
        .varu(0)
        .raw(&overlong_len_1)
        .byte(b'a')
        .varu(0)
        .bytes();
    // 11 content bytes + 6 content bytes ("hello") = 17 exact wire content
    // bytes
    assert!(
        merge_updates_v1_with_limits(
            [&frame_overlong, &f1],
            &ReadLimits {
                max_content_bytes: 17,
                ..ReadLimits::default()
            }
        )
        .is_ok()
    );
    assert!(matches!(
        merge_updates_v1_with_limits(
            [&frame_overlong, &f1],
            &ReadLimits {
                max_content_bytes: 16,
                ..ReadLimits::default()
            }
        ),
        Err(ReadError::ResourceLimit("content bytes"))
    ));
}

#[test]
fn merge_updates_v1_with_limits_preserves_skipped_zero_origin_checks() {
    let overlong_zero: [u8; 10] = [0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00];
    let unrelated = single_string_update(2, 0, "other", "ok"); // 3 content bytes ("ok")
    // Frame 2 has a live colliding item from client 2 with origin_left = (1, 2)
    // -> must be rejected!
    let colliding = WireEnc::new()
        .varu(1)
        .varu(1)
        .varu(2)
        .varu(0)
        .byte(0x84)
        .varu(1)
        .varu(2)
        .vstr("boom")
        .varu(0)
        .bytes();

    // Test both stripped historical zero-length tags (0x81 ContentDeleted(0)
    // and 0x84 ContentString("")) with canonical 1-byte and 10-byte overlong
    // zero varints.
    for info in [0x81u8, 0x84u8] {
        for (zero_bytes, expected_total_content_bytes) in [(&[0x00u8][..], 8usize), (&overlong_zero[..], 17usize)] {
            let mut enc = WireEnc::new()
                .varu(1)
                .varu(3)
                .varu(1)
                .varu(0)
                // 0..1: blocks["b1"] = Y.Text (kind=2) -> 1 content byte
                .byte(0x27)
                .varu(1)
                .vstr("blocks")
                .vstr("b1")
                .varu(2)
                // 1..3: nested Y.Text "hi" -> 3 content bytes
                .byte(0x04)
                .varu(0)
                .varu(1)
                .varu(0)
                .vstr("hi")
                // 3..3: zero-len struct with origin_left=(1,2) -> 1 or 10 content bytes
                .byte(info)
                .varu(1)
                .varu(2)
                .raw(zero_bytes);
            if info == 0x84 {
                // Historical zero-length ContentString("") must be strictly
                // enclosed by a DeleteSet range (`start < clock < end`, e.g.
                // 2..4 for clock 3) to be stripped.
                enc = enc.varu(1).varu(1).varu(1).varu(2).varu(2);
            } else {
                enc = enc.varu(0);
            }
            let frame_with_zero = enc.bytes();

            // Exact boundary passes and matches unbounded merge_updates_v1.
            let merged = merge_updates_v1_with_limits(
                [&frame_with_zero, &unrelated],
                &ReadLimits {
                    max_content_bytes: expected_total_content_bytes,
                    ..ReadLimits::default()
                },
            )
            .unwrap();
            let expected = merge_updates_v1([&frame_with_zero, &unrelated]).unwrap();
            assert_eq!(merged.encode_v1().unwrap(), expected.encode_v1().unwrap());

            // 1 byte below exact boundary must fail with content bytes limit.
            assert!(matches!(
                merge_updates_v1_with_limits(
                    [&frame_with_zero, &unrelated],
                    &ReadLimits {
                        max_content_bytes: expected_total_content_bytes - 1,
                        ..ReadLimits::default()
                    },
                ),
                Err(ReadError::ResourceLimit("content bytes"))
            ));

            // Cross-frame origin_left collision is still rejected.
            assert!(matches!(
                merge_updates_v1_with_limits([&frame_with_zero, &colliding], &ReadLimits::default()),
                Err(ReadError::InvalidUpdate(JwstCodecError::IncompleteDocument(msg))) if msg == "zero-length struct"
            ));
        }
    }
}

#[test]
fn mapchain_o1_overwrites_and_all_chain_mutations() {
    // 1. Overwrites without left-neighbor conflict: matches ReadDoc and passes
    //    self_check.
    let count = if cfg!(miri) { 64 } else { 20_000 };
    let update = mapchain_overwrite_update(count);
    let doc = Doc::try_from_binary_v1(&update).unwrap();
    let read_doc = ReadDoc::from_full_update_v1(update).unwrap();
    assert_eq!(
        doc.get_or_create_map("m").unwrap().get("k"),
        Some(Value::Any(Any::String("a".into())))
    );
    assert!(matches!(
        read_doc.map("m").unwrap().get("k"),
        Some(ReadValue::Any(v)) if v.as_str() == Some("a")
    ));
    doc.store.read().unwrap().self_check().unwrap();

    // 2. Concurrent head prepend (false, true), tail append (true, false), and
    //    middle conflict insert (true, true) on the same map key.
    let make_entry = |client: u64, val: &str| {
        WireEnc::new()
            .varu(1)
            .varu(1)
            .varu(client)
            .varu(0)
            .byte(0x24)
            .varu(1)
            .vstr("m")
            .vstr("k")
            .vstr(val)
            .varu(0)
            .bytes()
    };
    let mut doc = DocOptions::from_identity(100, "mapchain".into()).auto_gc(false).build();
    // Insert middle client 20 first -> (false, false)
    doc.apply_update_from_binary_v1(make_entry(20, "mid")).unwrap();
    doc.store.read().unwrap().self_check().unwrap();
    // Insert smaller client 10 -> prepends before head: (false, true)
    doc.apply_update_from_binary_v1(make_entry(10, "low")).unwrap();
    doc.store.read().unwrap().self_check().unwrap();
    // Insert larger client 30 -> appends after tail: (true, false)
    doc.apply_update_from_binary_v1(make_entry(30, "high")).unwrap();
    doc.store.read().unwrap().self_check().unwrap();
    // Insert client 15 -> inserts between 10 and 20: (true, true)
    doc.apply_update_from_binary_v1(make_entry(15, "mid-low")).unwrap();
    doc.store.read().unwrap().self_check().unwrap();
    assert_eq!(
        doc.get_or_create_map("m").unwrap().get("k"),
        Some(Value::Any(Any::String("high".into())))
    );

    // 3. split_node_at + merge_two_items (2 segments) + merge_item_range (3
    //    segments) on a mergeable multi-element Content::Any map chain item.
    let multi_any = WireEnc::new()
        .varu(1)
        .varu(1)
        .varu(5)
        .varu(0)
        // tag 8 (ContentAny), has parent_sub (0x20), root "m", key "split", 4
        // Any::Null elements (0x7e = 126)
        .byte(0x28)
        .varu(1)
        .vstr("m")
        .vstr("split")
        .varu(4)
        .raw(&[126, 126, 126, 126])
        .varu(0)
        .bytes();
    let mut split_doc = DocOptions::from_identity(101, "split".into()).auto_gc(false).build();
    split_doc.apply_update_from_binary_v1(&multi_any).unwrap();
    // 2-segment split -> gc() exercises merge_two_items and coalesces back to 1
    // block.
    {
        let mut store = split_doc.store.write().unwrap();
        store.split_node(Id::new(5, 0), 2).unwrap();
        assert_eq!(store.items.get(&5).unwrap().len(), 2);
        store.self_check().unwrap();
    }
    split_doc.gc().unwrap();
    {
        let store = split_doc.store.read().unwrap();
        assert_eq!(store.items.get(&5).unwrap().len(), 1);
        store.self_check().unwrap();
    }
    // 3-segment split -> gc() exercises merge_item_range and coalesces back to
    // 1 block.
    {
        let mut store = split_doc.store.write().unwrap();
        store.split_node(Id::new(5, 0), 1).unwrap();
        store.split_node(Id::new(5, 1), 1).unwrap();
        assert_eq!(store.items.get(&5).unwrap().len(), 3);
        store.self_check().unwrap();
    }
    split_doc.gc().unwrap();
    {
        let store = split_doc.store.read().unwrap();
        assert_eq!(store.items.get(&5).unwrap().len(), 1);
        store.self_check().unwrap();
    }

    // 4. UndoManager undo/redo on map overwrites maintains MapChain invariants.
    let undo_doc = DocOptions::from_identity(1, "undo-map".into()).auto_gc(true).build();
    let mut map = undo_doc.get_or_create_map("m").unwrap();
    let um = UndoManager::<()>::new(&undo_doc, [(&map).into()], UndoOptions::default()).unwrap();
    map.insert("k".into(), "v1").unwrap();
    um.stop_capturing().unwrap();
    map.insert("k".into(), "v2").unwrap();
    um.stop_capturing().unwrap();
    map.insert("k".into(), "v3").unwrap();
    undo_doc.store.read().unwrap().self_check().unwrap();
    assert!(um.undo().unwrap().is_some());
    assert_eq!(map.get("k"), Some(Value::Any(Any::String("v2".into()))));
    undo_doc.store.read().unwrap().self_check().unwrap();
    assert!(um.undo().unwrap().is_some());
    assert_eq!(map.get("k"), Some(Value::Any(Any::String("v1".into()))));
    undo_doc.store.read().unwrap().self_check().unwrap();
    assert!(um.redo().unwrap().is_some());
    assert_eq!(map.get("k"), Some(Value::Any(Any::String("v2".into()))));
    undo_doc.store.read().unwrap().self_check().unwrap();
}

#[test]
fn remote_integration_step_budget_cuts_off_yata_and_deep_types_and_preserves_state() {
    // 1. YATA same-origin conflict chain: 60 pairs -> ~3600 conflict scan
    //    steps.
    let yata = yata_conflict_update(60);

    // Tight Doc step budget rejects with TOO_MANY_INTEGRATION_STEPS.
    let mut tight_doc = DocOptions::from_identity(999, "tight".into())
        .build()
        .with_max_remote_integration_steps(500);
    assert_eq!(tight_doc.max_remote_integration_steps(), 500);
    let err = tight_doc.apply_update_from_binary_v1(&yata).unwrap_err();
    assert_eq!(
        err,
        JwstCodecError::IncompleteDocument(TOO_MANY_INTEGRATION_STEPS.into())
    );

    // Bounded binary API maps step budget exhaustion to
    // ReadError::ResourceLimit("integration steps").
    let tight_limits = ReadLimits {
        max_structs: 250, // step budget = 250 * 32 = 8000; 100 pairs -> ~10,000 steps
        ..ReadLimits::default()
    };
    let yata_100 = yata_conflict_update(100);
    assert!(matches!(
        Doc::try_from_binary_v1_with_limits(&yata_100, &tight_limits),
        Err(ReadError::ResourceLimit("integration steps"))
    ));

    // Unlimited Doc step budget allows trusted updates through.
    let mut unlimited_doc = DocOptions::from_identity(999, "unlimited".into()).build();
    unlimited_doc.set_max_remote_integration_steps(usize::MAX);
    assert_eq!(unlimited_doc.max_remote_integration_steps(), usize::MAX);
    unlimited_doc.apply_update_from_binary_v1(&yata_100).unwrap();
    assert_eq!(unlimited_doc.get_or_create_text("t").unwrap().len(), 201);
    unlimited_doc.store.read().unwrap().self_check().unwrap();

    // 2. Deep nested type parent chain walk triggers step budget cutoff.
    let deep_types = deep_nested_types_update(80);
    // 80 nested types walk 0 + 1 + ... + 79 = 3160 parent hops.
    let mut deep_doc = DocOptions::from_identity(998, "deep".into())
        .build()
        .with_max_remote_integration_steps(500);
    let err = deep_doc.apply_update_from_binary_v1(&deep_types).unwrap_err();
    assert_eq!(
        err,
        JwstCodecError::IncompleteDocument(TOO_MANY_INTEGRATION_STEPS.into())
    );
    let deep_limits = ReadLimits {
        max_structs: 80, // budget = 80 * 32 = 2560 < 3160
        ..ReadLimits::default()
    };
    assert!(matches!(
        Doc::try_from_binary_v1_with_limits(&deep_types, &deep_limits),
        Err(ReadError::ResourceLimit("integration steps"))
    ));

    // 3. Local transact_mut is NOT restricted by remote step budget.
    let local_doc = DocOptions::from_identity(1, "local".into())
        .build()
        .with_max_remote_integration_steps(1);
    let text = local_doc.get_or_create_text("t").unwrap();
    local_doc
        .transact_mut(None, |tx| {
            let mut t = tx.text(&text)?;
            for _ in 0..20 {
                t.insert(0, "a")?;
            }
            Ok(())
        })
        .unwrap();
    assert_eq!(text.len(), 20);
    local_doc.store.read().unwrap().self_check().unwrap();

    // 4. Exhausting remote step budget leaves store valid (self_check) and does
    //    NOT lose previously waiting pending updates.
    let mut doc = DocOptions::from_identity(500, "pending-preserve".into())
        .build()
        .with_max_remote_integration_steps(500);
    // Queue a pending update for client 777 starting at clock 5 (missing 0..5).
    let pending_frame = single_string_update(777, 5, "p", "later");
    doc.apply_update_from_binary_v1(&pending_frame).unwrap();
    assert!(doc.has_pending_updates());

    // Now apply an update that exhausts the remote step budget.
    let err = doc.apply_update_from_binary_v1(&yata).unwrap_err();
    assert_eq!(
        err,
        JwstCodecError::IncompleteDocument(TOO_MANY_INTEGRATION_STEPS.into())
    );
    // Pending update must still be there and store must pass self_check.
    assert!(doc.has_pending_updates());
    doc.store.read().unwrap().self_check().unwrap();

    // Deliver the missing prefix for client 777 -> pending unblocks cleanly.
    let prefix = single_string_update(777, 0, "p", "12345");
    doc.apply_update_from_binary_v1(&prefix).unwrap();
    assert!(!doc.has_pending_updates());
    assert_eq!(doc.get_or_create_text("p").unwrap().to_string(), "later12345");
    doc.store.read().unwrap().self_check().unwrap();
}

#[test]
fn delete_range_from_live_respects_remote_step_budget() {
    // Populate 60 distinct single-char items on client 1 (distinct origins so
    // they stay separate blocks on client 1's timeline).
    let mut enc = RawEncoder::default();
    enc.write_var_u64(1).unwrap();
    enc.write_var_u64(60).unwrap();
    enc.write_var_u64(1).unwrap();
    enc.write_var_u64(0).unwrap();
    for _ in 0..60 {
        enc.write_u8(4).unwrap();
        enc.write_var_u64(1).unwrap();
        enc.write_var_string("t").unwrap();
        enc.write_var_string("x").unwrap();
    }
    enc.write_var_u64(0).unwrap();
    let inserts = enc.into_inner();

    let mut doc = DocOptions::from_identity(2, "del-budget".into()).build();
    doc.apply_update_from_binary_v1(&inserts).unwrap();
    assert_eq!(doc.get_or_create_text("t").unwrap().len(), 60);

    // Pure DeleteSet deleting all 60 blocks with a step budget of 10 must cut
    // off inside delete_range_from_live and leave the store valid.
    doc.set_max_remote_integration_steps(10);
    let del_all = single_delete_update(1, 0, 60);
    let err = doc.apply_update_from_binary_v1(&del_all).unwrap_err();
    assert_eq!(
        err,
        JwstCodecError::IncompleteDocument(TOO_MANY_INTEGRATION_STEPS.into())
    );
    doc.store.read().unwrap().self_check().unwrap();

    // Raising the budget allows the DeleteSet to finish cleanly.
    doc.set_max_remote_integration_steps(Doc::DEFAULT_MAX_REMOTE_INTEGRATION_STEPS);
    doc.apply_update_from_binary_v1(&del_all).unwrap();
    assert_eq!(doc.get_or_create_text("t").unwrap().len(), 0);
    doc.store.read().unwrap().self_check().unwrap();

    // Pure GC remote update also respects the step budget (both fast
    // single-client path and general integrate_wire path).
    let mut gc_enc = RawEncoder::default();
    gc_enc.write_var_u64(1).unwrap();
    gc_enc.write_var_u64(20).unwrap();
    gc_enc.write_var_u64(9).unwrap();
    gc_enc.write_var_u64(0).unwrap();
    for _ in 0..20 {
        gc_enc.write_u8(0).unwrap();
        gc_enc.write_var_u64(1).unwrap();
    }
    gc_enc.write_var_u64(0).unwrap();
    let gc_update = gc_enc.into_inner();
    let mut gc_doc = DocOptions::from_identity(10, "gc-budget".into())
        .build()
        .with_max_remote_integration_steps(5);
    assert_eq!(
        gc_doc.apply_update_from_binary_v1(&gc_update).unwrap_err(),
        JwstCodecError::IncompleteDocument(TOO_MANY_INTEGRATION_STEPS.into())
    );
    gc_doc.store.read().unwrap().self_check().unwrap();
}

#[test]
fn apply_update_from_binary_v1_with_origin_and_limits_drops_origin_outside_lock() {
    #[derive(Clone)]
    struct ReadingDrop {
        id: u64,
        doc: Doc,
        ran: Arc<AtomicBool>,
    }

    impl PartialEq for ReadingDrop {
        fn eq(&self, other: &Self) -> bool {
            self.id == other.id
        }
    }

    impl Eq for ReadingDrop {}

    impl std::hash::Hash for ReadingDrop {
        fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
            self.id.hash(state);
        }
    }

    impl Drop for ReadingDrop {
        fn drop(&mut self) {
            // Would return Reentrant / panic if dropped while store write lock
            // is held.
            let _ = self.doc.get_state_vector();
            self.ran.store(true, Ordering::SeqCst);
        }
    }

    let doc = DocOptions::from_identity(1, "origin-drop".into()).build();
    let ran = Arc::new(AtomicBool::new(false));
    let origin = Origin::new(ReadingDrop {
        id: 1,
        doc: doc.clone(),
        ran: Arc::clone(&ran),
    });

    // Empty [0, 0] fast path
    doc.apply_update_from_binary_v1_with_origin_and_limits([0, 0], origin, &ReadLimits::default())
        .unwrap();
    assert!(ran.load(Ordering::SeqCst));

    // Normal update path
    ran.store(false, Ordering::SeqCst);
    let origin2 = Origin::new(ReadingDrop {
        id: 2,
        doc: doc.clone(),
        ran: Arc::clone(&ran),
    });
    let frame = single_string_update(2, 0, "t", "hi");
    doc.apply_update_from_binary_v1_with_origin_and_limits(&frame, origin2, &ReadLimits::default())
        .unwrap();
    assert!(ran.load(Ordering::SeqCst));
    assert_eq!(doc.get_or_create_text("t").unwrap().to_string(), "hi");

    // Early max_input_bytes error while an outer read transaction holds the
    // document lock still defers Origin::drop until the outer lock unlocks.
    ran.store(false, Ordering::SeqCst);
    let origin3 = Origin::new(ReadingDrop {
        id: 3,
        doc: doc.clone(),
        ran: Arc::clone(&ran),
    });
    let tiny_limits = ReadLimits {
        max_input_bytes: 1,
        ..ReadLimits::default()
    };
    doc.transact(|_| {
        assert!(matches!(
            doc.apply_update_from_binary_v1_with_origin_and_limits(&frame, origin3, &tiny_limits),
            Err(ReadError::ResourceLimit("input bytes"))
        ));
        assert!(!ran.load(Ordering::SeqCst));
    })
    .unwrap();
    assert!(ran.load(Ordering::SeqCst));
}

/// `pairs` YATA conflict pairs of clients 1 and 2 that wait for the struct
/// `(1, 0)` (`single_string_update(1, 0, "t", "0")` brings it).
fn pending_yata_update(pairs: usize) -> Vec<u8> {
    let mut enc = RawEncoder::default();
    enc.write_var_u64(2).unwrap();
    // Client 1: clocks 1..=(pairs + 1) (missing clock 0)
    enc.write_var_u64((pairs + 1) as u64).unwrap();
    enc.write_var_u64(1).unwrap();
    enc.write_var_u64(1).unwrap();
    for _ in 0..pairs {
        enc.write_u8(4).unwrap();
        enc.write_var_u64(1).unwrap();
        enc.write_var_string("t").unwrap();
        enc.write_var_string("x").unwrap();
    }
    // Tail anchor (1, pairs + 1) with origin_left = (1, 1)
    enc.write_u8(0x84).unwrap();
    enc.write_var_u64(1).unwrap();
    enc.write_var_u64(1).unwrap();
    enc.write_var_string("a").unwrap();
    // Client 2: `pairs` items with origin_left = None, origin_right = (1, pairs
    // + 1)
    enc.write_var_u64(pairs as u64).unwrap();
    enc.write_var_u64(2).unwrap();
    enc.write_var_u64(0).unwrap();
    for _ in 0..pairs {
        enc.write_u8(0x44).unwrap();
        enc.write_var_u64(1).unwrap();
        enc.write_var_u64((pairs + 1) as u64).unwrap();
        enc.write_var_string("y").unwrap();
    }
    enc.write_var_u64(0).unwrap();
    enc.into_inner()
}

#[test]
fn pending_flush_budget_exhaustion_preserves_and_completes_on_retry() {
    // 1. Pending structs waiting on (1, 0): 40 YATA conflict pairs (~1600
    //    steps).
    let pending_yata = pending_yata_update(40);
    let unblock = single_string_update(1, 0, "t", "0");
    let unrelated = single_string_update(9, 0, "u", "ok");

    let mut control_empty_retry = DocOptions::from_identity(100, "ctrl1".into()).build();
    control_empty_retry.apply_update_from_binary_v1(&pending_yata).unwrap();
    control_empty_retry.apply_update_from_binary_v1(&unblock).unwrap();

    let mut control_unrelated_retry = DocOptions::from_identity(101, "ctrl2".into()).build();
    control_unrelated_retry
        .apply_update_from_binary_v1(&pending_yata)
        .unwrap();
    control_unrelated_retry.apply_update_from_binary_v1(&unblock).unwrap();
    control_unrelated_retry.apply_update_from_binary_v1(&unrelated).unwrap();

    // 1a. Via set_max_remote_integration_steps + [0, 0] retry (no resend of
    //     unblock or pending_yata).
    let mut doc_budget = DocOptions::from_identity(100, "b1".into()).build();
    doc_budget.apply_update_from_binary_v1(&pending_yata).unwrap();
    assert!(doc_budget.has_pending_updates());
    doc_budget.set_max_remote_integration_steps(200);
    assert_eq!(
        doc_budget.apply_update_from_binary_v1(&unblock).unwrap_err(),
        JwstCodecError::IncompleteDocument(TOO_MANY_INTEGRATION_STEPS.into())
    );
    assert!(doc_budget.has_pending_updates());
    doc_budget.store.read().unwrap().self_check().unwrap();
    doc_budget.set_max_remote_integration_steps(Doc::DEFAULT_MAX_REMOTE_INTEGRATION_STEPS);
    doc_budget.apply_update_from_binary_v1([0, 0]).unwrap();
    assert!(!doc_budget.has_pending_updates());
    assert_eq!(doc_budget.get_state_vector(), control_empty_retry.get_state_vector());
    assert_eq!(
        doc_budget.encode_update_v1().unwrap(),
        control_empty_retry.encode_update_v1().unwrap()
    );
    doc_budget.store.read().unwrap().self_check().unwrap();

    // 1b. Via apply_update_from_binary_v1_with_limits + unrelated update retry.
    let mut doc_limits = DocOptions::from_identity(101, "b2".into()).build();
    doc_limits.apply_update_from_binary_v1(&pending_yata).unwrap();
    assert!(doc_limits.has_pending_updates());
    assert!(matches!(
        doc_limits.apply_update_from_binary_v1_with_limits(
            &unblock,
            &ReadLimits {
                max_structs: 1,
                ..ReadLimits::default()
            }
        ),
        Err(ReadError::ResourceLimit("integration steps"))
    ));
    assert!(doc_limits.has_pending_updates());
    doc_limits.store.read().unwrap().self_check().unwrap();
    doc_limits
        .apply_update_from_binary_v1_with_limits(&unrelated, &ReadLimits::default())
        .unwrap();
    assert!(!doc_limits.has_pending_updates());
    assert_eq!(
        doc_limits.get_state_vector(),
        control_unrelated_retry.get_state_vector()
    );
    assert_eq!(
        doc_limits.encode_update_v1().unwrap(),
        control_unrelated_retry.encode_update_v1().unwrap()
    );
    doc_limits.store.read().unwrap().self_check().unwrap();

    // 2a. Direct pending delete_set flush exhaustion, resumed by [0, 0].
    let mut enc40 = RawEncoder::default();
    enc40.write_var_u64(1).unwrap();
    enc40.write_var_u64(40).unwrap();
    enc40.write_var_u64(1).unwrap();
    enc40.write_var_u64(0).unwrap();
    for i in 0..40u64 {
        if i == 0 {
            enc40.write_u8(4).unwrap();
            enc40.write_var_u64(1).unwrap();
            enc40.write_var_string("t").unwrap();
        } else {
            // Link to previous item so integration is O(1) per struct (40
            // steps total) rather than an O(N^2) conflict scan.
            enc40.write_u8(0x84).unwrap();
            enc40.write_var_u64(1).unwrap();
            enc40.write_var_u64(i - 1).unwrap();
        }
        enc40.write_var_string("x").unwrap();
    }
    enc40.write_var_u64(0).unwrap();
    let inserts_40 = enc40.into_inner();
    let del_40 = single_delete_update(1, 0, 40);

    let mut ctrl_del = DocOptions::from_identity(102, "ctrl-del".into()).build();
    ctrl_del.apply_update_from_binary_v1(&del_40).unwrap();
    ctrl_del.apply_update_from_binary_v1(&inserts_40).unwrap();

    let mut doc_del = DocOptions::from_identity(102, "doc-del".into()).build();
    doc_del.apply_update_from_binary_v1(&del_40).unwrap();
    assert!(doc_del.has_pending_updates());
    // Budget 55 integrates all 40 inserts (~40 steps) then exhausts mid-delete.
    doc_del.set_max_remote_integration_steps(55);
    assert_eq!(
        doc_del.apply_update_from_binary_v1(&inserts_40).unwrap_err(),
        JwstCodecError::IncompleteDocument(TOO_MANY_INTEGRATION_STEPS.into())
    );
    assert!(doc_del.has_pending_updates());
    doc_del.store.read().unwrap().self_check().unwrap();
    doc_del.set_max_remote_integration_steps(Doc::DEFAULT_MAX_REMOTE_INTEGRATION_STEPS);
    doc_del.apply_update_from_binary_v1([0, 0]).unwrap();
    assert!(!doc_del.has_pending_updates());
    assert_eq!(doc_del.get_or_create_text("t").unwrap().len(), 0);
    assert_eq!(doc_del.get_state_vector(), ctrl_del.get_state_vector());
    assert_eq!(
        doc_del.encode_update_v1().unwrap(),
        ctrl_del.encode_update_v1().unwrap()
    );
    doc_del.store.read().unwrap().self_check().unwrap();

    // 2b. Combined pending structs + pending delete_set (`retry == true`
    // branch): unblocking (1, 0) integrates the 39 pending structs then
    // exhausts budget mid-delete_set; raising budget + [0, 0] finishes all
    // deletes.
    let mut enc_combo = RawEncoder::default();
    enc_combo.write_var_u64(1).unwrap();
    enc_combo.write_var_u64(39).unwrap();
    enc_combo.write_var_u64(1).unwrap();
    enc_combo.write_var_u64(1).unwrap();
    for i in 1..40u64 {
        enc_combo.write_u8(0x84).unwrap();
        enc_combo.write_var_u64(1).unwrap();
        enc_combo.write_var_u64(i - 1).unwrap();
        enc_combo.write_var_string("x").unwrap();
    }
    // DeleteSet: client 1, range 0..40
    enc_combo.write_var_u64(1).unwrap();
    enc_combo.write_var_u64(1).unwrap();
    enc_combo.write_var_u64(1).unwrap();
    enc_combo.write_var_u64(0).unwrap();
    enc_combo.write_var_u64(40).unwrap();
    let pending_combo = enc_combo.into_inner();

    let mut ctrl_combo = DocOptions::from_identity(103, "ctrl-combo".into()).build();
    ctrl_combo.apply_update_from_binary_v1(&pending_combo).unwrap();
    ctrl_combo.apply_update_from_binary_v1(&unblock).unwrap();

    let mut doc_combo = DocOptions::from_identity(103, "doc-combo".into()).build();
    doc_combo.apply_update_from_binary_v1(&pending_combo).unwrap();
    assert!(doc_combo.has_pending_updates());
    doc_combo.set_max_remote_integration_steps(55);
    assert_eq!(
        doc_combo.apply_update_from_binary_v1(&unblock).unwrap_err(),
        JwstCodecError::IncompleteDocument(TOO_MANY_INTEGRATION_STEPS.into())
    );
    assert!(doc_combo.has_pending_updates());
    doc_combo.store.read().unwrap().self_check().unwrap();
    doc_combo.set_max_remote_integration_steps(Doc::DEFAULT_MAX_REMOTE_INTEGRATION_STEPS);
    doc_combo.apply_update_from_binary_v1([0, 0]).unwrap();
    assert!(!doc_combo.has_pending_updates());
    assert_eq!(doc_combo.get_or_create_text("t").unwrap().len(), 0);
    assert_eq!(doc_combo.get_state_vector(), ctrl_combo.get_state_vector());
    assert_eq!(
        doc_combo.encode_update_v1().unwrap(),
        ctrl_combo.encode_update_v1().unwrap()
    );
    doc_combo.store.read().unwrap().self_check().unwrap();
}

#[test]
fn delete_subtree_precharge_leaves_container_intact_on_budget_exhaustion() {
    // Build a root map "m" with key "box" -> Y.Array containing 100 child
    // items.
    let src = DocOptions::from_identity(1, "subtree-src".into()).build();
    let mut root = src.get_or_create_map("m").unwrap();
    let mut arr = src.create_array().unwrap();
    root.insert("box".into(), arr.clone()).unwrap();
    // Insert at index 0 so each element has a distinct origin and stays a
    // separate Item node (100 distinct child items in the subtree).
    for i in 0..100i64 {
        arr.insert(0, i).unwrap();
    }
    let snapshot = src.encode_update_v1().unwrap();

    // (a) DeleteSet deleting container (1, 0) under budget 20 must cut off
    // before mutating or detaching the container or any of its 100 children.
    let mut doc_del = DocOptions::from_identity(2, "subtree-del".into()).build();
    doc_del.apply_update_from_binary_v1(&snapshot).unwrap();
    assert_eq!(
        doc_del
            .get_or_create_map("m")
            .unwrap()
            .get("box")
            .unwrap()
            .to_array()
            .unwrap()
            .len(),
        100
    );
    doc_del.set_max_remote_integration_steps(20);
    let del_container = single_delete_update(1, 0, 1);
    assert_eq!(
        doc_del.apply_update_from_binary_v1(&del_container).unwrap_err(),
        JwstCodecError::IncompleteDocument(TOO_MANY_INTEGRATION_STEPS.into())
    );
    assert_eq!(
        doc_del
            .get_or_create_map("m")
            .unwrap()
            .get("box")
            .unwrap()
            .to_array()
            .unwrap()
            .len(),
        100
    );
    doc_del.store.read().unwrap().self_check().unwrap();
    // Raise budget and replay -> deletes cleanly.
    doc_del.set_max_remote_integration_steps(Doc::DEFAULT_MAX_REMOTE_INTEGRATION_STEPS);
    doc_del.apply_update_from_binary_v1(&del_container).unwrap();
    assert!(doc_del.get_or_create_map("m").unwrap().get("box").is_none());
    doc_del.store.read().unwrap().self_check().unwrap();

    // (b) Remote map overwrite replacing container winner "box" under budget 20
    //     must cut off before detaching or deleting the old container/children.
    let mut doc_ow = DocOptions::from_identity(3, "subtree-ow".into()).build();
    doc_ow.apply_update_from_binary_v1(&snapshot).unwrap();
    let overwrite = WireEnc::new()
        .varu(1)
        .varu(1)
        .varu(2)
        .varu(0)
        // tag 4 (String), has parent_sub (0x20), root "m", key "box", val "new"
        .byte(0x24)
        .varu(1)
        .vstr("m")
        .vstr("box")
        .vstr("new")
        .varu(0)
        .bytes();
    doc_ow.set_max_remote_integration_steps(20);
    assert_eq!(
        doc_ow.apply_update_from_binary_v1(&overwrite).unwrap_err(),
        JwstCodecError::IncompleteDocument(TOO_MANY_INTEGRATION_STEPS.into())
    );
    assert_eq!(
        doc_ow
            .get_or_create_map("m")
            .unwrap()
            .get("box")
            .unwrap()
            .to_array()
            .unwrap()
            .len(),
        100
    );
    doc_ow.store.read().unwrap().self_check().unwrap();
    // Raise budget and replay -> overwrites cleanly.
    doc_ow.set_max_remote_integration_steps(Doc::DEFAULT_MAX_REMOTE_INTEGRATION_STEPS);
    doc_ow.apply_update_from_binary_v1(&overwrite).unwrap();
    assert_eq!(
        doc_ow.get_or_create_map("m").unwrap().get("box"),
        Some(Value::Any(Any::String("new".into())))
    );
    doc_ow.store.read().unwrap().self_check().unwrap();
}

#[test]
fn split_work_steps_cuts_off_long_content_splits_and_allows_normal_edits() {
    // 1. Repeated mid-splits on a 64 KiB ASCII string hit step budget and leave
    //    store valid.
    let big_str = "a".repeat(64 * 1024);
    let init = single_string_update(1, 0, "t", &big_str);
    let mut doc = DocOptions::from_identity(2, "split-str".into()).build();
    doc.apply_update_from_binary_v1(&init).unwrap();

    // 40 alternating single-clock deletions starting near the start (moving
    // ~64 KB each time -> ~64 steps per split -> ~2560 steps total).
    let mut ds = RawEncoder::default();
    ds.write_var_u64(0).unwrap();
    ds.write_var_u64(1).unwrap();
    ds.write_var_u64(1).unwrap();
    ds.write_var_u64(40).unwrap();
    for i in 0..40u64 {
        ds.write_var_u64(i * 2 + 1).unwrap();
        ds.write_var_u64(1).unwrap();
    }
    let del_40 = ds.into_inner();
    doc.set_max_remote_integration_steps(300);
    assert_eq!(
        doc.apply_update_from_binary_v1(&del_40).unwrap_err(),
        JwstCodecError::IncompleteDocument(TOO_MANY_INTEGRATION_STEPS.into())
    );
    doc.store.read().unwrap().self_check().unwrap();

    // Raising budget allows replay to finish cleanly.
    doc.set_max_remote_integration_steps(Doc::DEFAULT_MAX_REMOTE_INTEGRATION_STEPS);
    doc.apply_update_from_binary_v1(&del_40).unwrap();
    assert_eq!(doc.get_or_create_text("t").unwrap().len(), 64 * 1024 - 40);
    doc.store.read().unwrap().self_check().unwrap();

    // 2. Repeated mid-splits on a 4096-element Content::Any hit step budget.
    let any_len = if cfg!(miri) { 512 } else { 4096 };
    let mut any_enc = RawEncoder::default();
    any_enc.write_var_u64(1).unwrap();
    any_enc.write_var_u64(1).unwrap();
    any_enc.write_var_u64(1).unwrap();
    any_enc.write_var_u64(0).unwrap();
    any_enc.write_u8(8).unwrap();
    any_enc.write_var_u64(1).unwrap();
    any_enc.write_var_string("a").unwrap();
    any_enc.write_var_u64(any_len as u64).unwrap();
    for _ in 0..any_len {
        any_enc.write_u8(126).unwrap(); // Any::Null
    }
    any_enc.write_var_u64(0).unwrap();
    let init_any = any_enc.into_inner();

    let mut any_doc = DocOptions::from_identity(3, "split-any".into()).build();
    any_doc.apply_update_from_binary_v1(&init_any).unwrap();
    any_doc.set_max_remote_integration_steps(100);
    assert_eq!(
        any_doc.apply_update_from_binary_v1(&del_40).unwrap_err(),
        JwstCodecError::IncompleteDocument(TOO_MANY_INTEGRATION_STEPS.into())
    );
    any_doc.store.read().unwrap().self_check().unwrap();

    // 3. integrate_item with offset > 0 charges split_work_steps and splits in
    //    place.
    let prefix = single_string_update(1, 0, "t", "a");
    let mut off_doc = DocOptions::from_identity(4, "offset-split".into()).build();
    off_doc.apply_update_from_binary_v1(&prefix).unwrap();
    off_doc.set_max_remote_integration_steps(10);
    assert_eq!(
        off_doc.apply_update_from_binary_v1(&init).unwrap_err(),
        JwstCodecError::IncompleteDocument(TOO_MANY_INTEGRATION_STEPS.into())
    );
    off_doc.store.read().unwrap().self_check().unwrap();
}

#[cfg(feature = "session")]
#[test]
fn doc_session_apply_update_v1_respects_remote_step_budget() {
    let mut session: DocSession = DocSession::new(DocOptions::from_identity(99, "sess".into()), 0);
    session.set_max_remote_integration_steps(500);
    let yata = yata_conflict_update(60);
    assert_eq!(
        session.apply_update_v1(&yata).unwrap_err(),
        JwstCodecError::IncompleteDocument(TOO_MANY_INTEGRATION_STEPS.into())
    );
    // Raising budget allows normal updates and replay through DocSession.
    session.set_max_remote_integration_steps(Doc::DEFAULT_MAX_REMOTE_INTEGRATION_STEPS);
    let commits = session.apply_update_v1(&yata).unwrap();
    assert!(!commits.is_empty());
    let sv = StateVector::decode_v1(session.encode_state_vector_v1().unwrap()).unwrap();
    assert_eq!(sv.get(&1), 61);
    assert_eq!(sv.get(&2), 60);
}

#[test]
fn merge_updates_v1_with_limits_carry_merge_and_empty_frames() {
    // Mix 1,100 non-empty frames (exceeding BATCH = 512 so carry-merge merges
    // levels 0 and 1) with [0, 0] empty frames and assert byte-exact parity
    // with merge_updates_v1.
    let n = if cfg!(miri) { 64 } else { 1_100 };
    let mut frames: Vec<Vec<u8>> = Vec::with_capacity(n + 20);
    for i in 0..n as u64 {
        frames.push(single_gc_update(1, i * 2, 1));
        if i % 100 == 0 {
            frames.push(vec![0, 0]);
        }
    }
    let total_bytes: usize = frames.iter().map(Vec::len).sum();
    let merged = merge_updates_v1_with_limits(
        &frames,
        &ReadLimits {
            max_input_bytes: total_bytes,
            ..ReadLimits::default()
        },
    )
    .unwrap();
    let expected = merge_updates_v1(&frames).unwrap();
    assert_eq!(merged.encode_v1().unwrap(), expected.encode_v1().unwrap());

    // [0, 0] empty frames still count against max_input_bytes.
    assert!(matches!(
        merge_updates_v1_with_limits(
            &frames,
            &ReadLimits {
                max_input_bytes: total_bytes - 1,
                ..ReadLimits::default()
            },
        ),
        Err(ReadError::ResourceLimit("input bytes"))
    ));
}

#[test]
fn merge_usage_sink_randomized_multi_frame_exact_budget_boundaries() {
    let mut seed = 0x9e37_79b9_7f4a_7c15u64;
    let mut next_u64 = || -> u64 {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    let overlong_zero: [u8; 10] = [0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00];
    let overlong_one: [u8; 10] = [0x81, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00];

    let iterations = if cfg!(miri) { 20 } else { 300 };
    for iter in 0..iterations {
        let frame_count = 2 + (next_u64() as usize % 3); // 2..=4 frames
        let mut frames = Vec::with_capacity(frame_count);
        let mut total_content_bytes = 0usize;
        let mut total_entries = 0usize;

        for f in 0..frame_count {
            let client = (iter as u64) * 10 + (f as u64) + 1;
            let kind = next_u64() % 6;
            match kind {
                0 => {
                    // Normal ASCII/UTF-8 string item (root parent)
                    let text = if next_u64() & 1 == 0 { "hello" } else { "héllo" };
                    let f_bytes = single_string_update(client, 0, "r", text);
                    // varint len (1 byte) + utf8 bytes
                    total_content_bytes += 1 + text.len();
                    total_entries += 1;
                    frames.push(f_bytes);
                }
                1 => {
                    // Overlong 10-byte varint string length (1 char "a") with
                    // origin_left
                    let f_bytes = WireEnc::new()
                        .varu(1)
                        .varu(1)
                        .varu(client)
                        .varu(0)
                        .byte(0x84)
                        .varu(client + 1000)
                        .varu(0)
                        .raw(&overlong_one)
                        .byte(b'a')
                        .varu(0)
                        .bytes();
                    total_content_bytes += 11;
                    total_entries += 1;
                    frames.push(f_bytes);
                }
                2 => {
                    // Content::Any with a 2-element array [null, true]
                    // content bytes: count(1) + array tag 117(1) + len 2(1) +
                    // null 126(1) + true 120(1) = 5
                    // entries: 1 struct + 1 any_content_start(1) +
                    // BeginArray(2) = 4
                    let f_bytes = WireEnc::new()
                        .varu(1)
                        .varu(1)
                        .varu(client)
                        .varu(0)
                        .byte(8)
                        .varu(1)
                        .vstr("a")
                        .varu(1)
                        .raw(&[117, 2, 126, 120])
                        .varu(0)
                        .bytes();
                    total_content_bytes += 5;
                    total_entries += 4;
                    frames.push(f_bytes);
                }
                3 => {
                    // Gc + DeleteSet range (0 content bytes, 1 struct + 1
                    // delete range = 2 entries)
                    let f_bytes = WireEnc::new()
                        .varu(1)
                        .varu(1)
                        .varu(client)
                        .varu(0)
                        .byte(0)
                        .varu(3)
                        .varu(1)
                        .varu(client)
                        .varu(1)
                        .varu(0)
                        .varu(2)
                        .bytes();
                    total_entries += 2;
                    frames.push(f_bytes);
                }
                4 => {
                    // Content::Binary (3 bytes) + Skip (0 content bytes)
                    let f_bytes = WireEnc::new()
                        .varu(1)
                        .varu(2)
                        .varu(client)
                        .varu(0)
                        .byte(3)
                        .varu(1)
                        .vstr("b")
                        .varu(3)
                        .raw(&[1, 2, 3])
                        .byte(10)
                        .varu(5)
                        .varu(0)
                        .bytes();
                    total_content_bytes += 4;
                    total_entries += 2;
                    frames.push(f_bytes);
                }
                _ => {
                    // Validated historical zero-length struct (0x81 or 0x84)
                    // with canonical 1B or overlong 10B zero varint
                    let is_str = (next_u64() & 1) == 1;
                    let is_overlong = (next_u64() & 1) == 1;
                    let zero = if is_overlong { &overlong_zero[..] } else { &[0x00][..] };
                    let mut enc = WireEnc::new()
                        .varu(1)
                        .varu(3)
                        .varu(client)
                        .varu(0)
                        .byte(0x27)
                        .varu(1)
                        .vstr("blocks")
                        .vstr("b1")
                        .varu(2)
                        .byte(0x04)
                        .varu(0)
                        .varu(client)
                        .varu(0)
                        .vstr("hi")
                        .byte(if is_str { 0x84 } else { 0x81 })
                        .varu(client)
                        .varu(2)
                        .raw(zero);
                    if is_str {
                        enc = enc.varu(1).varu(client).varu(1).varu(2).varu(2);
                        total_entries += 1;
                    } else {
                        enc = enc.varu(0);
                    }
                    // 1 (kind=2) + 3 ("hi") + zero.len()
                    total_content_bytes += 1 + 3 + zero.len();
                    total_entries += 3;
                    frames.push(enc.bytes());
                }
            }
        }

        // Exact content_bytes passes; total_content_bytes - 1 fails.
        assert!(
            merge_updates_v1_with_limits(
                &frames,
                &ReadLimits {
                    max_content_bytes: total_content_bytes,
                    ..ReadLimits::default()
                },
            )
            .is_ok(),
            "iter {iter}: exact content_bytes={total_content_bytes} should pass"
        );
        if total_content_bytes > 0 {
            assert!(
                matches!(
                    merge_updates_v1_with_limits(
                        &frames,
                        &ReadLimits {
                            max_content_bytes: total_content_bytes - 1,
                            ..ReadLimits::default()
                        },
                    ),
                    Err(ReadError::ResourceLimit("content bytes"))
                ),
                "iter {iter}: content_bytes={} should fail",
                total_content_bytes - 1
            );
        }

        // Exact collection_entries passes; total_entries - 1 fails.
        assert!(
            merge_updates_v1_with_limits(
                &frames,
                &ReadLimits {
                    max_collection_entries: total_entries,
                    ..ReadLimits::default()
                },
            )
            .is_ok(),
            "iter {iter}: exact entries={total_entries} should pass"
        );
        if total_entries > 0 {
            assert!(
                matches!(
                    merge_updates_v1_with_limits(
                        &frames,
                        &ReadLimits {
                            max_collection_entries: total_entries - 1,
                            ..ReadLimits::default()
                        },
                    ),
                    Err(ReadError::ResourceLimit("collection entries"))
                ),
                "iter {iter}: entries={} should fail",
                total_entries - 1
            );
        }
    }
}

#[test]
fn raw_merge_frames_matches_unbounded_across_512_frame_boundary() {
    let pad = if cfg!(miri) { 8usize } else { 515usize };

    // Base frame with validated historical zero-length ContentDeleted(0) at
    // (1, 3) with origin_left = (1, 2) inside a proven Y.Text.
    let frame_with_zero = WireEnc::new()
        .varu(1)
        .varu(3)
        .varu(1)
        .varu(0)
        .byte(0x27)
        .varu(1)
        .vstr("blocks")
        .vstr("b1")
        .varu(2)
        .byte(0x04)
        .varu(0)
        .varu(1)
        .varu(0)
        .vstr("hi")
        .byte(0x81)
        .varu(1)
        .varu(2)
        .varu(0)
        .varu(0)
        .bytes();

    // 1. FP: valid non-contiguous clocks bridged across >512 frames must NOT
    //    falsely reject and must match merge_updates_v1 byte-for-byte.
    {
        let mut frames = Vec::with_capacity(pad + 3);
        frames.push(frame_with_zero.clone());
        frames.push(single_gc_update(1, 5, 1));
        for i in 0..pad as u64 {
            frames.push(single_gc_update(50, i, 1));
        }
        frames.push(single_gc_update(1, 3, 2));
        let bounded = merge_updates_v1_with_limits(&frames, &ReadLimits::default()).unwrap();
        let unbounded = merge_updates_v1(&frames).unwrap();
        assert_eq!(bounded.encode_v1().unwrap(), unbounded.encode_v1().unwrap());
    }

    // 2. FN1: Gc(1, 2..4) in frame >512 crosses ol_clk=2 -> z_clk=3 and MUST be
    //    rejected just like merge_updates_v1.
    {
        let mut frames = Vec::with_capacity(pad + 2);
        frames.push(frame_with_zero.clone());
        for i in 0..pad as u64 {
            frames.push(single_gc_update(60, i, 1));
        }
        frames.push(single_gc_update(1, 2, 2));
        assert!(matches!(
            merge_updates_v1_with_limits(&frames, &ReadLimits::default()),
            Err(ReadError::InvalidUpdate(JwstCodecError::IncompleteDocument(msg))) if msg == "zero-length struct"
        ));
        assert!(merge_updates_v1(&frames).is_err());
    }

    // 3. FN2: Earlier Gc(2, 0..1) in frame 0 covering a colliding live Item(2,
    //    0) with origin_left=(1, 2) in frame >512 MUST be rejected just like
    //    merge_updates_v1.
    {
        let colliding = WireEnc::new()
            .varu(1)
            .varu(1)
            .varu(2)
            .varu(0)
            .byte(0x84)
            .varu(1)
            .varu(2)
            .vstr("boom")
            .varu(0)
            .bytes();
        let mut frames = Vec::with_capacity(pad + 3);
        frames.push(single_gc_update(2, 0, 1));
        frames.push(frame_with_zero);
        for i in 0..pad as u64 {
            frames.push(single_gc_update(70, i, 1));
        }
        frames.push(colliding);
        assert!(matches!(
            merge_updates_v1_with_limits(&frames, &ReadLimits::default()),
            Err(ReadError::InvalidUpdate(JwstCodecError::IncompleteDocument(msg))) if msg == "zero-length struct"
        ));
        assert!(merge_updates_v1(&frames).is_err());
    }

    // 4. Cross->512-frame conflicting Gc/Item & partial overlap split priority
    //    must match merge_updates_v1 byte-for-byte.
    {
        let mut frames = Vec::with_capacity(pad + 6);
        frames.push(single_string_update(1, 0, "t", "abc"));
        frames.push(single_string_update(1, 1, "t", "WXYZ"));
        for i in 0..pad as u64 {
            frames.push(single_gc_update(80, i * 2, 1));
        }
        frames.push(single_gc_update(1, 0, 6));
        frames.push(single_string_update(1, 0, "t", "12345678"));
        let bounded = merge_updates_v1_with_limits(&frames, &ReadLimits::default()).unwrap();
        let unbounded = merge_updates_v1(&frames).unwrap();
        assert_eq!(bounded.encode_v1().unwrap(), unbounded.encode_v1().unwrap());
    }
}

#[test]
fn pending_zero_clone_recovery_preserves_owned_payloads_across_all_cutoff_points() {
    let big_str = "z".repeat(4096);
    let rich_pending = WireEnc::new()
        .varu(3)
        // Client 1: 5 structs starting at clock 1 (missing clock 0)
        .varu(5)
        .varu(1)
        .varu(1)
        // 1..5: String "abcd"
        .byte(4)
        .varu(1)
        .vstr("t")
        .vstr("abcd")
        // 5..6: Binary [1,2,3,4]
        .byte(3)
        .varu(1)
        .vstr("b")
        .varu(4)
        .raw(&[1, 2, 3, 4])
        // 6..8: Json ["x", "y"]
        .byte(2)
        .varu(1)
        .vstr("j")
        .varu(2)
        .vstr("\"x\"")
        .vstr("\"y\"")
        // 8..10: Any [1, 2]
        .byte(8)
        .varu(1)
        .vstr("a")
        .varu(2)
        .byte(125)
        .varu(1)
        .byte(125)
        .varu(2)
        // 10..11: Type(Map) under root "m" key "sub"
        .byte(0x27)
        .varu(1)
        .vstr("m")
        .vstr("sub")
        .varu(1)
        // Client 2: long string at clock 0..4096 with origin_left = (1, 1)
        .varu(1)
        .varu(2)
        .varu(0)
        .byte(0x84)
        .varu(1)
        .varu(1)
        .vstr(&big_str)
        // Client 99: still waiting on (99, 0)
        .varu(1)
        .varu(99)
        .varu(1)
        .byte(4)
        .varu(1)
        .vstr("w")
        .vstr("wait")
        // DeleteSet: delete (1, 1..3)
        .varu(1)
        .varu(1)
        .varu(1)
        .varu(1)
        .varu(2)
        .bytes();

    let unblock_1 = single_string_update(1, 0, "t", "0");
    let unblock_99 = single_string_update(99, 0, "w", "0");

    let mut ctrl = DocOptions::from_identity(200, "ctrl-zc".into()).build();
    ctrl.apply_update_from_binary_v1(&rich_pending).unwrap();
    ctrl.apply_update_from_binary_v1(&unblock_1).unwrap();
    ctrl.apply_update_from_binary_v1(&unblock_99).unwrap();

    // Budgets 2..=14 allow the 1-struct `unblock_1` to integrate and cut off at
    // every point inside the `retry == true` pending flush (queue scan,
    // remaining==0, repair_wire, integrate_item, delete_set).
    for budget in 2..=14usize {
        let mut doc = DocOptions::from_identity(200, "zc".into()).build();
        doc.apply_update_from_binary_v1(&rich_pending).unwrap();
        assert!(doc.has_pending_updates());

        doc.set_max_remote_integration_steps(budget);
        if let Err(err) = doc.apply_update_from_binary_v1(&unblock_1) {
            assert_eq!(
                err,
                JwstCodecError::IncompleteDocument(TOO_MANY_INTEGRATION_STEPS.into())
            );
        }
        assert!(doc.has_pending_updates());
        doc.store.read().unwrap().self_check().unwrap();

        doc.set_max_remote_integration_steps(Doc::DEFAULT_MAX_REMOTE_INTEGRATION_STEPS);
        doc.apply_update_from_binary_v1([0, 0]).unwrap();
        doc.apply_update_from_binary_v1(&unblock_99).unwrap();
        assert!(!doc.has_pending_updates());
        assert_eq!(doc.get_state_vector(), ctrl.get_state_vector());
        assert_eq!(doc.encode_update_v1().unwrap(), ctrl.encode_update_v1().unwrap());
        doc.store.read().unwrap().self_check().unwrap();
    }
}

#[cfg(feature = "session")]
#[test]
fn doc_session_public_budget_api_unclaimed_commits_and_undo_preservation() {
    let fmt_update = WireEnc::new()
        .varu(1)
        .varu(3)
        .varu(50)
        .varu(0)
        .byte(6)
        .varu(1)
        .vstr("body")
        .vstr("bold")
        .vstr("true")
        .byte(0x86)
        .varu(50)
        .varu(0)
        .vstr("bold")
        .vstr("true")
        .byte(0x84)
        .varu(50)
        .varu(1)
        .vstr("hi")
        .varu(0)
        .bytes();
    let yata = yata_conflict_update(40);
    let combined = merge_updates_v1([&fmt_update, &yata]).unwrap().encode_v1().unwrap();

    // Path A: call drain_unclaimed_commits() immediately after Err, raise
    // budget, replay to converge, and verify local undo history is intact.
    {
        let mut session: DocSession = DocSession::new(DocOptions::from_identity(10, "sess-a".into()), 0);
        assert_eq!(
            session.max_remote_integration_steps(),
            Doc::DEFAULT_MAX_REMOTE_INTEGRATION_STEPS
        );
        let root = session.ensure_root("local", YTypeKind::Text).unwrap();
        session.ensure_root("body", YTypeKind::Text).unwrap();
        let target = TypeTarget::Identity(root);
        session.text_insert(&target, 0, "mine").unwrap();
        assert_eq!(session.read_text_string(&target).unwrap(), "mine");

        session.set_max_remote_integration_steps(200);
        assert_eq!(session.max_remote_integration_steps(), 200);
        assert_eq!(
            session.apply_update_v1(&combined).unwrap_err(),
            JwstCodecError::IncompleteDocument(TOO_MANY_INTEGRATION_STEPS.into())
        );

        let unclaimed = session.drain_unclaimed_commits();
        assert_eq!(unclaimed.len(), 2);
        assert_eq!(unclaimed[0].origin_kind, SessionOriginKind::RemoteSync);
        assert_eq!(unclaimed[1].origin_kind, SessionOriginKind::FormattingCleanup);
        assert!(session.drain_unclaimed_commits().is_empty());

        session.set_max_remote_integration_steps(Doc::DEFAULT_MAX_REMOTE_INTEGRATION_STEPS);
        let rest = session.apply_update_v1(&combined).unwrap();
        assert!(!rest.is_empty());

        let undone = session.undo().unwrap();
        assert!(undone.is_some());
        assert_eq!(session.read_text_string(&target).unwrap(), "");
    }

    // Path B: do NOT call drain_unclaimed_commits(); raising budget and
    // replaying automatically prepends the unclaimed commits in revision order.
    {
        let mut session: DocSession = DocSession::new(DocOptions::from_identity(11, "sess-b".into()), 0);
        session.ensure_root("body", YTypeKind::Text).unwrap();
        session.set_max_remote_integration_steps(200);
        assert_eq!(
            session.apply_update_v1(&combined).unwrap_err(),
            JwstCodecError::IncompleteDocument(TOO_MANY_INTEGRATION_STEPS.into())
        );
        session.set_max_remote_integration_steps(Doc::DEFAULT_MAX_REMOTE_INTEGRATION_STEPS);
        let delivered = session.apply_update_v1(&combined).unwrap();
        assert!(delivered.len() >= 3);
        assert_eq!(delivered[0].origin_kind, SessionOriginKind::RemoteSync);
        assert_eq!(delivered[1].origin_kind, SessionOriginKind::FormattingCleanup);
        for w in delivered.windows(2) {
            assert!(w[0].revision < w[1].revision);
        }
        assert!(session.drain_unclaimed_commits().is_empty());
    }

    // Path C: public from_update_v1_with_limits, apply_update_v1_with_limits,
    // and from_update_v1_with_max_remote_integration_steps.
    {
        let tight = ReadLimits {
            max_structs: 250,
            ..ReadLimits::default()
        };
        let big_yata = yata_conflict_update(100);
        assert!(matches!(
            DocSession::<Vec<u8>>::from_update_v1_with_limits(
                &big_yata,
                DocOptions::from_identity(12, "sess-c".into()),
                SessionConfig::default(),
                &tight,
            ),
            Err(ReadError::ResourceLimit("integration steps"))
        ));
        let mut s = DocSession::<Vec<u8>>::from_update_v1_with_max_remote_integration_steps(
            &big_yata,
            DocOptions::from_identity(12, "sess-c".into()),
            SessionConfig::default(),
            usize::MAX,
        )
        .unwrap();
        assert_eq!(s.max_remote_integration_steps(), usize::MAX);
        assert!(matches!(
            s.apply_update_v1_with_limits(
                &big_yata,
                &ReadLimits {
                    max_input_bytes: 1,
                    ..ReadLimits::default()
                }
            ),
            Err(ReadError::ResourceLimit("input bytes"))
        ));
    }
}

/// Client 1 holds one struct over clocks `[0, 2n + 2)` in root "a": a string
/// of `x` (`any == false`) or a `ContentAny` of nulls. The delete set removes
/// clock `2i + 1` for each `i < n`, in rising order (`mid == false`) or from
/// both ends inwards, so every range cuts a long run near one of its ends.
fn split_delete_update(n: u64, any: bool, mid: bool) -> Vec<u8> {
    let len = 2 * n + 2;
    let mut enc = WireEnc::new().varu(1).varu(1).varu(1).varu(0);
    enc = if any {
        let mut enc = enc.byte(8).varu(1).vstr("a").varu(len);
        for _ in 0..len {
            enc = enc.byte(126);
        }
        enc
    } else {
        enc.byte(4).varu(1).vstr("a").vstr(&"x".repeat(len as usize))
    };
    enc = enc.varu(1).varu(1).varu(n);
    for i in 0..n {
        let idx = if !mid {
            i
        } else if i % 2 == 0 {
            i / 2
        } else {
            n - 1 - i / 2
        };
        enc = enc.varu(2 * idx + 1).varu(1);
    }
    enc.bytes()
}

fn split_delete_outcome(doc: &Doc, any: bool) -> (u64, Vec<u8>) {
    let len = if any {
        doc.get_or_create_array("a").unwrap().len()
    } else {
        doc.get_or_create_text("a").unwrap().len()
    };
    (len, doc.encode_update_v1().unwrap())
}

#[test]
fn split_deletes_of_long_runs_agree_across_entries() {
    let n = if cfg!(miri) { 64 } else { 2_000 };
    for (any, mid) in [(false, false), (false, true), (true, false), (true, true)] {
        let bytes = split_delete_update(n, any, mid);

        let mut doc = DocOptions::from_identity(99, "split-doc".into()).build();
        doc.apply_update_from_binary_v1(&bytes).unwrap();
        doc.store.read().unwrap().self_check().unwrap();
        let from_binary = split_delete_outcome(&doc, any);
        assert_eq!(from_binary.0, n + 2, "any={any} mid={mid}");
        if !any {
            assert_eq!(
                doc.get_or_create_text("a").unwrap().to_string(),
                "x".repeat(n as usize + 2)
            );
        }

        let mut doc = DocOptions::from_identity(99, "split-update".into()).build();
        doc.apply_update(Update::decode_v1(&bytes).unwrap()).unwrap();
        doc.store.read().unwrap().self_check().unwrap();
        assert_eq!(split_delete_outcome(&doc, any), from_binary, "any={any} mid={mid}");

        #[cfg(feature = "session")]
        {
            let mut session: DocSession = DocSession::new(DocOptions::from_identity(99, "split-sess".into()), 0);
            session.apply_update_v1(&bytes).unwrap();
            if !any {
                assert_eq!(session.read_text_len_root("a").unwrap(), n + 2);
            }
            assert_eq!(
                StateVector::decode_v1(session.encode_state_vector_v1().unwrap()).unwrap(),
                doc.get_state_vector()
            );
        }
    }
}

/// Mappings of this process, from `/proc/self/maps`.
#[cfg(all(target_os = "linux", not(miri)))]
fn mappings() -> usize {
    std::fs::read_to_string("/proc/self/maps").unwrap().lines().count()
}

/// Cutting a run above glibc's 128 KiB `mmap` threshold one unit off its
/// front at a time used to leave every cut-off unit in its own 4 KiB mapping
/// (`shrink_to_fit` on a `mmap`ed block is a `mremap`): 16 413 mappings for a
/// 1.2 MB string, and past `vm.max_map_count` the allocation fails. The split
/// helpers move the long side into a fresh buffer instead, so the mappings
/// stay a handful.
///
/// glibc raises its threshold for good once a `mmap`ed block larger than it
/// is freed, which any earlier test in this process may have done, so the
/// workload runs in a child process of this test binary with the threshold
/// pinned at its 128 KiB default.
#[cfg(all(target_os = "linux", not(miri)))]
#[test]
fn split_deletes_of_long_runs_keep_mappings_bounded() {
    const CHILD: &str = "Y_OCTO_SPLIT_MAPS_CHILD";
    if std::env::var_os(CHILD).is_none() {
        let name = "doc::tests::bounded_merge_and_budget::split_deletes_of_long_runs_keep_mappings_bounded";
        let out = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", name, "--nocapture", "--test-threads=1"])
            .env(CHILD, "1")
            .env("MALLOC_MMAP_THRESHOLD_", "131072")
            .output()
            .unwrap();
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(
            out.status.success() && stdout.contains("1 passed"),
            "child {}:\n{stdout}\n{}",
            out.status,
            String::from_utf8_lossy(&out.stderr)
        );
        return;
    }
    // a 200 KB string, and 400 KB of `Any`
    for (n, any, mid) in [(100_000, false, false), (100_000, false, true), (12_500, true, true)] {
        let bytes = split_delete_update(n, any, mid);
        let mut doc = DocOptions::from_identity(99, "split-maps".into()).build();
        let before = mappings();
        doc.apply_update_from_binary_v1(&bytes).unwrap();
        let after = mappings();
        assert_eq!(split_delete_outcome(&doc, any).0, n + 2);
        println!("n={n} any={any} mid={mid}: {before} mappings before, {after} after");
        assert!(
            after < before + 256,
            "n={n} any={any} mid={mid}: {before} mappings before, {after} after"
        );
    }
}

#[test]
fn integration_step_budget_errors_are_recognized() {
    let mut doc = DocOptions::from_identity(98, "budget".into())
        .build()
        .with_max_remote_integration_steps(500);
    let error = doc.apply_update_from_binary_v1(yata_conflict_update(60)).unwrap_err();
    assert!(error.is_integration_step_budget());

    for other in [
        JwstCodecError::IncompleteDocument("zero-length struct".into()),
        JwstCodecError::IncompleteDocument("the document holds too many items".into()),
        JwstCodecError::IndexOutOfBound(1),
    ] {
        assert!(!other.is_integration_step_budget(), "{other:?}");
    }
}

#[test]
fn revert_update_v1_takes_a_remote_integration_step_budget() {
    // reverting the conflict update to the empty document integrates it into
    // the shadow document
    let current = yata_conflict_update(60);
    let target = [0, 0];

    let error = revert_update_v1_with_max_remote_integration_steps(&current, &target, 500).unwrap_err();
    assert!(error.is_integration_step_budget());

    let unbounded = revert_update_v1_with_max_remote_integration_steps(&current, &target, usize::MAX).unwrap();
    assert_eq!(unbounded, revert_update_v1(&current, &target).unwrap());

    // the revert empties the document
    let mut doc = Doc::try_from_binary_v1(&current).unwrap();
    doc.apply_update_from_binary_v1(&unbounded).unwrap();
    assert!(doc.get_or_create_text("t").unwrap().to_string().is_empty());
}

/// An update refused for the step budget can let in structs that waited before
/// it: they are committed with it, so the bytes of the refused update do not
/// rebuild the document, the commits do.
#[cfg(feature = "session")]
#[test]
fn refused_update_commits_what_waited_and_the_commits_rebuild_it() {
    let pending_yata = pending_yata_update(40);
    let unblock = single_string_update(1, 0, "t", "0");
    let full = {
        let mut doc = DocOptions::from_identity(50, "peer".into()).build();
        doc.apply_update_from_binary_v1(&pending_yata).unwrap();
        doc.apply_update_from_binary_v1(&unblock).unwrap();
        doc
    };
    let text = |doc: &Doc| doc.get_or_create_text("t").unwrap().to_string();

    let mut session: DocSession = DocSession::new(DocOptions::from_identity(51, "sess".into()), 0);
    assert!(session.apply_update_v1(&pending_yata).unwrap().is_empty());
    session.set_max_remote_integration_steps(200);
    let error = session.apply_update_v1(&unblock).unwrap_err();
    assert!(error.is_integration_step_budget());
    let commits = session.drain_unclaimed_commits();
    assert_eq!(commits.len(), 1);
    let sv = StateVector::decode_v1(session.encode_state_vector_v1().unwrap()).unwrap();
    assert_eq!(sv.get(&1), 42);
    assert_eq!(sv.get(&2), 2);
    let diff = full.encode_state_as_update_v1(&sv).unwrap();

    // the refused bytes and the diff miss what waited before them
    let mut from_bytes = DocOptions::from_identity(52, "bytes".into()).build();
    from_bytes.apply_update_from_binary_v1(&unblock).unwrap();
    from_bytes.apply_update_from_binary_v1(&diff).unwrap();
    assert!(from_bytes.has_pending_updates());
    assert_eq!(text(&from_bytes).len(), 1);

    // the commits and the diff rebuild it
    let mut from_commits = DocOptions::from_identity(53, "commits".into()).build();
    for commit in &commits {
        from_commits.apply_update_from_binary_v1(&commit.update).unwrap();
    }
    from_commits.apply_update_from_binary_v1(&diff).unwrap();
    assert!(!from_commits.has_pending_updates());
    assert_eq!(text(&from_commits), text(&full));
    assert_eq!(text(&full).len(), 82);
}
