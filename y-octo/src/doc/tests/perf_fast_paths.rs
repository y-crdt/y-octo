//! Exhaustive unit tests for Wave 1 + Wave 2 performance fast paths and their
//! guard / bailout invariants:
//! - `try_fast_text_append` and `try_fast_text_tail_remove` parity with
//!   explicit `transact_mut` (for both `Text` and `XMLText`, `auto_gc(true)`
//!   and `auto_gc(false)`, plus all guard/bailout and failure-atomicity cases)
//! - `Update::decode_batch_v1` and `Doc::apply_update_from_binary_v1` fast
//!   paths (empty updates, single-client Gc/Skip/Item/overlap/pending/format,
//!   multi-client overflow & duplicate client rejection, unsorted/overlapping
//!   delete sets, own-client collision, pre-pending `Update`)
//! - `ChangedTypes` inline/spill/iter/reset behavior

use std::{
    collections::BTreeMap,
    sync::{Arc, Mutex},
};

use super::{store::ChangedTypes, *};

const GC_TAG: u8 = 0;
const STRING_TAG: u8 = 4;
const SKIP_TAG: u8 = 10;
const HAS_LEFT: u8 = item_flags::ITEM_HAS_LEFT_ID;

#[derive(Default)]
struct Wire(RawEncoder);

impl Wire {
    fn u(mut self, value: u64) -> Self {
        self.0.write_var_u64(value).unwrap();
        self
    }

    fn s(mut self, value: &str) -> Self {
        self.0.write_var_string(value).unwrap();
        self
    }

    fn b(mut self, value: u8) -> Self {
        self.0.write_u8(value).unwrap();
        self
    }

    fn raw(mut self, bytes: &[u8]) -> Self {
        self.0.write_raw(bytes).unwrap();
        self
    }

    fn bytes(self) -> Vec<u8> {
        self.0.into_inner()
    }
}

fn wire_root_string(root: &str, text: &str) -> Vec<u8> {
    Wire::default().b(STRING_TAG).u(1).s(root).s(text).bytes()
}

fn wire_after_string(left: Id, text: &str) -> Vec<u8> {
    Wire::default()
        .b(STRING_TAG | HAS_LEFT)
        .u(left.client)
        .u(left.clock)
        .s(text)
        .bytes()
}

fn wire_gc(len: u64) -> Vec<u8> {
    Wire::default().b(GC_TAG).u(len).bytes()
}

fn wire_skip(len: u64) -> Vec<u8> {
    Wire::default().b(SKIP_TAG).u(len).bytes()
}

fn encode_custom_v1(blocks: &[(u64, u64, Vec<Vec<u8>>)], deletes: &[(u64, Vec<(u64, u64)>)]) -> Vec<u8> {
    let mut wire = Wire::default().u(blocks.len() as u64);
    for (client, clock, structs) in blocks {
        wire = wire.u(structs.len() as u64).u(*client).u(*clock);
        for item in structs {
            wire = wire.raw(item);
        }
    }
    wire = wire.u(deletes.len() as u64);
    for (client, ranges) in deletes {
        wire = wire.u(*client).u(ranges.len() as u64);
        for &(start, len) in ranges {
            wire = wire.u(start).u(len);
        }
    }
    wire.bytes()
}

fn commit_seq(doc: &Doc) -> u64 {
    doc.store.read().unwrap().commit_seq
}

fn assert_doc_self_check(doc: &Doc) {
    doc.store.read().unwrap().self_check().unwrap();
}

/// Checks full logical and (when `strict_blocks` is true) exact block-level
/// parity between two docs, including an encode-decode round-trip into fresh
/// docs.
fn assert_docs_parity(imp: &Doc, exp: &Doc, root: &str, is_xml: bool, strict_blocks: bool) {
    assert_doc_self_check(imp);
    assert_doc_self_check(exp);

    if is_xml {
        let a = imp.get_or_create_xml_text(root).unwrap();
        let b = exp.get_or_create_xml_text(root).unwrap();
        assert_eq!(a.to_string(), b.to_string());
        assert_eq!(a.len(), b.len());
        assert_eq!(a.to_delta(), b.to_delta());
    } else {
        let a = imp.get_or_create_text(root).unwrap();
        let b = exp.get_or_create_text(root).unwrap();
        assert_eq!(a.to_string(), b.to_string());
        assert_eq!(a.len(), b.len());
        assert_eq!(a.to_delta(), b.to_delta());
    }

    assert_eq!(imp.get_state_vector(), exp.get_state_vector());
    assert_eq!(imp.get_delete_sets(), exp.get_delete_sets());
    assert_eq!(commit_seq(imp), commit_seq(exp));
    assert!(imp.store.read().unwrap().collector.is_empty());

    let imp_bin = imp.encode_update_v1().unwrap();
    let exp_bin = exp.encode_update_v1().unwrap();
    if strict_blocks {
        assert_eq!(imp_bin, exp_bin);
        assert!(imp.store_compare(exp), "store deep_compare mismatch");
    }

    // Round-trip both encoded updates into fresh docs (default gc: true) and
    // verify exact convergence.
    let fresh_imp = Doc::try_from_binary_v1(&imp_bin).unwrap();
    let fresh_exp = Doc::try_from_binary_v1(&exp_bin).unwrap();
    assert_doc_self_check(&fresh_imp);
    assert_doc_self_check(&fresh_exp);
    assert_eq!(fresh_imp.get_state_vector(), fresh_exp.get_state_vector());
    assert_eq!(fresh_imp.get_delete_sets(), fresh_exp.get_delete_sets());
    assert!(fresh_imp.store_compare(&fresh_exp));
    assert_eq!(
        fresh_imp.encode_update_v1().unwrap(),
        fresh_exp.encode_update_v1().unwrap()
    );
    if is_xml {
        assert_eq!(
            fresh_imp.get_or_create_xml_text(root).unwrap().to_string(),
            fresh_exp.get_or_create_xml_text(root).unwrap().to_string()
        );
    } else {
        assert_eq!(
            fresh_imp.get_or_create_text(root).unwrap().to_string(),
            fresh_exp.get_or_create_text(root).unwrap().to_string()
        );
    }
}

fn record_events(doc: &Doc) -> (Subscription, Arc<Mutex<Vec<CommitEvent>>>) {
    let events = Arc::new(Mutex::new(Vec::new()));
    let sink = Arc::clone(&events);
    let sub = doc.subscribe(move |event| sink.lock().unwrap().push(event.clone()));
    (sub, events)
}

// ===========================================================================
// 1. `try_fast_text_append` & `try_fast_text_tail_remove` parity + guards
// ===========================================================================

#[test]
fn fast_text_append_and_tail_remove_parity_text_and_xml_text() {
    for auto_gc in [true, false] {
        // --- Text ---
        {
            let imp = DocOptions::new().with_client_id(1).auto_gc(auto_gc).build();
            let exp = DocOptions::new().with_client_id(1).auto_gc(auto_gc).build();
            let mut ti = imp.get_or_create_text("t").unwrap();
            let te = exp.get_or_create_text("t").unwrap();

            // Empty insert on empty text: must not bump commit_seq.
            ti.insert(0, "").unwrap();
            exp.transact_mut(None, |tx| tx.text(&te)?.insert(0, "")).unwrap();
            assert_eq!(commit_seq(&imp), 0);
            assert_docs_parity(&imp, &exp, "t", false, true);

            // Remove on empty text (`cur_len == 0`) & zero-len remove: no
            // commit_seq bump.
            ti.remove(0, 5).unwrap();
            exp.transact_mut(None, |tx| tx.text(&te)?.remove(0, 5)).unwrap();
            ti.remove(0, 0).unwrap();
            exp.transact_mut(None, |tx| tx.text(&te)?.remove(0, 0)).unwrap();
            assert_eq!(commit_seq(&imp), 0);

            // Out-of-bounds insert on empty text.
            assert_eq!(ti.insert(1, "x"), Err(JwstCodecError::IndexOutOfBound(1)));
            assert_eq!(
                exp.transact_mut(None, |tx| tx.text(&te)?.insert(1, "x")),
                Err(JwstCodecError::IndexOutOfBound(1))
            );
            assert_eq!(commit_seq(&imp), 0);

            // Phase 1: ASCII + multi-byte UTF-8 + astral emoji (UTF-16 len = 2)
            // appends.
            for chunk in ["hello", " world", " 中文", "😀", "🚀a", ""] {
                let pos = ti.len();
                let seq_before = commit_seq(&imp);
                ti.insert(pos, chunk).unwrap();
                exp.transact_mut(None, |tx| tx.text(&te)?.insert(pos, chunk)).unwrap();
                if chunk.is_empty() {
                    assert_eq!(commit_seq(&imp), seq_before, "empty append must not bump commit_seq");
                } else {
                    assert_eq!(commit_seq(&imp), seq_before + 1);
                }
            }
            assert_eq!(ti.to_string(), "hello world 中文😀🚀a");
            // Out-of-bounds insert at end + 1.
            let oob = ti.len() + 1;
            assert_eq!(ti.insert(oob, "!"), Err(JwstCodecError::IndexOutOfBound(oob)));
            assert_eq!(
                exp.transact_mut(None, |tx| tx.text(&te)?.insert(oob, "!")),
                Err(JwstCodecError::IndexOutOfBound(oob))
            );
            assert_docs_parity(&imp, &exp, "t", false, true);

            // Phase 2: Fresh ASCII text with 140 chars, tail-removing 1 char at
            // a time for >100 chars (crosses ts.len() <= 64 buddy threshold in
            // gc: false, exercising both Case 1 `[item0, tomb]` and Case 2
            // `[item0, tomb, ...]`), then multi-char tail remove, clamped
            // `idx + len > cur_len`, `len == 0`, `idx >= cur_len`, and removing
            // the entire remaining item (`len == item0.len`).
            let imp2 = DocOptions::new().with_client_id(10).auto_gc(auto_gc).build();
            let exp2 = DocOptions::new().with_client_id(10).auto_gc(auto_gc).build();
            let mut ti2 = imp2.get_or_create_text("t").unwrap();
            let te2 = exp2.get_or_create_text("t").unwrap();

            // Seed with fast appends so item0 is a single 140-byte ASCII item.
            ti2.insert(0, "a".repeat(40)).unwrap();
            exp2.transact_mut(None, |tx| tx.text(&te2)?.insert(0, "a".repeat(40)))
                .unwrap();
            for _ in 0..10 {
                let p = ti2.len();
                ti2.insert(p, "0123456789").unwrap();
                exp2.transact_mut(None, |tx| tx.text(&te2)?.insert(p, "0123456789"))
                    .unwrap();
            }
            assert_eq!(ti2.len(), 140);
            assert_docs_parity(&imp2, &exp2, "t", false, true);

            // Remove 1 char at a time for 115 chars (crosses 32 and 64
            // thresholds).
            for step in 0..115u64 {
                let idx = ti2.len() - 1;
                ti2.remove(idx, 1).unwrap();
                exp2.transact_mut(None, |tx| tx.text(&te2)?.remove(idx, 1)).unwrap();
                if step == 10 || step == 31 || step == 64 || step == 65 || step == 80 || step == 114 {
                    // In gc: true (and in gc: false before buddy split
                    // threshold 32), block boundaries match strictly; after
                    // buddy split in gc: false,
                    assert_docs_parity(&imp2, &exp2, "t", false, true);
                }
            }
            assert_eq!(ti2.len(), 25);

            // In gc: false, after crossing 32 chars removed, Case 2 has
            // multiple buddy tombstones (`blocks.len() >= 3`).
            if !auto_gc {
                assert!(imp2.store.read().unwrap().items[&10].len() >= 3);
            }

            // Multi-char tail remove (5 chars).
            let idx = ti2.len() - 5;
            ti2.remove(idx, 5).unwrap();
            exp2.transact_mut(None, |tx| tx.text(&te2)?.remove(idx, 5)).unwrap();
            assert_eq!(ti2.len(), 20);
            assert_docs_parity(&imp2, &exp2, "t", false, true);

            // `len == 0` must not bump commit_seq.
            let seq_before = commit_seq(&imp2);
            ti2.remove(5, 0).unwrap();
            exp2.transact_mut(None, |tx| tx.text(&te2)?.remove(5, 0)).unwrap();
            assert_eq!(commit_seq(&imp2), seq_before);

            // `idx >= cur_len` must return `Err(IndexOutOfBound)`.
            let cur = ti2.len();
            assert_eq!(ti2.remove(cur, 1), Err(JwstCodecError::IndexOutOfBound(cur)));
            assert_eq!(
                exp2.transact_mut(None, |tx| tx.text(&te2)?.remove(cur, 1)),
                Err(JwstCodecError::IndexOutOfBound(cur))
            );
            assert_eq!(commit_seq(&imp2), seq_before);

            // `idx + len > cur_len` (clamped tail remove bails out safely).
            ti2.remove(15, 100).unwrap();
            exp2.transact_mut(None, |tx| tx.text(&te2)?.remove(15, 100)).unwrap();
            assert_eq!(ti2.len(), 15);
            assert_docs_parity(&imp2, &exp2, "t", false, true);

            // Remove entire remaining item (`len == item0.len`).
            ti2.remove(0, 15).unwrap();
            exp2.transact_mut(None, |tx| tx.text(&te2)?.remove(0, 15)).unwrap();
            assert_eq!(ti2.len(), 0);
            assert_eq!(ti2.to_string(), "");
            assert_docs_parity(&imp2, &exp2, "t", false, true);
        }

        // --- XMLText ---
        {
            let imp = DocOptions::new().with_client_id(2).auto_gc(auto_gc).build();
            let exp = DocOptions::new().with_client_id(2).auto_gc(auto_gc).build();
            let mut xi = imp.get_or_create_xml_text("x").unwrap();
            let xe = exp.get_or_create_xml_text("x").unwrap();

            // Empty insert -> no commit_seq bump.
            xi.insert(0, "").unwrap();
            exp.transact_mut(None, |tx| tx.xml_text(&xe)?.insert(0, "")).unwrap();
            assert_eq!(commit_seq(&imp), 0);

            // ASCII + astral emoji appends.
            for chunk in ["abc", "def", "😀", "xyz"] {
                let p = xi.len();
                xi.insert(p, chunk).unwrap();
                exp.transact_mut(None, |tx| tx.xml_text(&xe)?.insert(p, chunk)).unwrap();
            }
            assert_docs_parity(&imp, &exp, "x", true, true);

            // Out-of-bounds insert & remove.
            let oob = xi.len() + 1;
            assert_eq!(xi.insert(oob, "z"), Err(JwstCodecError::IndexOutOfBound(oob)));
            assert_eq!(xi.remove(xi.len(), 1), Err(JwstCodecError::IndexOutOfBound(xi.len())));

            // Fresh ASCII XMLText tail remove loop (>70 chars to cross 64
            // threshold).
            let imp2 = DocOptions::new().with_client_id(20).auto_gc(auto_gc).build();
            let exp2 = DocOptions::new().with_client_id(20).auto_gc(auto_gc).build();
            let mut xi2 = imp2.get_or_create_xml_text("x").unwrap();
            let xe2 = exp2.get_or_create_xml_text("x").unwrap();
            xi2.insert(0, "z".repeat(80)).unwrap();
            exp2.transact_mut(None, |tx| tx.xml_text(&xe2)?.insert(0, "z".repeat(80)))
                .unwrap();
            for _ in 0..72 {
                let idx = xi2.len() - 1;
                xi2.remove(idx, 1).unwrap();
                exp2.transact_mut(None, |tx| tx.xml_text(&xe2)?.remove(idx, 1)).unwrap();
            }
            assert_eq!(xi2.len(), 8);
            assert_docs_parity(&imp2, &exp2, "x", true, true);
        }
    }
}

#[test]
fn fast_text_guard_subscribers_and_undo_manager() {
    // 1. Active subscriber must receive events for both fast-eligible append
    // and fast-eligible tail remove.
    let imp = Doc::with_client(1);
    let exp = Doc::with_client(1);
    let (_s1, ev_imp) = record_events(&imp);
    let (_s2, ev_exp) = record_events(&exp);

    let mut ti = imp.get_or_create_text("t").unwrap();
    let te = exp.get_or_create_text("t").unwrap();

    ti.insert(0, "abcd").unwrap();
    ti.insert(4, "ef").unwrap();
    ti.remove(5, 1).unwrap();
    ti.remove(4, 1).unwrap();

    exp.transact_mut(None, |tx| tx.text(&te)?.insert(0, "abcd")).unwrap();
    exp.transact_mut(None, |tx| tx.text(&te)?.insert(4, "ef")).unwrap();
    exp.transact_mut(None, |tx| tx.text(&te)?.remove(5, 1)).unwrap();
    exp.transact_mut(None, |tx| tx.text(&te)?.remove(4, 1)).unwrap();

    let a = ev_imp.lock().unwrap();
    let b = ev_exp.lock().unwrap();
    assert_eq!(a.len(), 4);
    assert_eq!(b.len(), 4);
    for (ei, ee) in a.iter().zip(b.iter()) {
        assert_eq!(ei.seq, ee.seq);
        assert_eq!(ei.before_state, ee.before_state);
        assert_eq!(ei.after_state, ee.after_state);
        assert_eq!(ei.update, ee.update);
        assert_eq!(ei.deleted, ee.deleted);
        assert_eq!(ei.changed, ee.changed);
    }
    assert_docs_parity(&imp, &exp, "t", false, true);

    // 2. UndoManager tracking: append + tail remove + undo/redo parity.
    let imp_u = Doc::with_client(2);
    let exp_u = Doc::with_client(2);
    let mut ti_u = imp_u.get_or_create_text("t").unwrap();
    let te_u = exp_u.get_or_create_text("t").unwrap();
    let um_i = UndoManager::<()>::new(&imp_u, [UndoScope::from(&ti_u)], UndoOptions::default()).unwrap();
    let um_e = UndoManager::<()>::new(&exp_u, [UndoScope::from(&te_u)], UndoOptions::default()).unwrap();

    ti_u.insert(0, "hello").unwrap();
    um_i.stop_capturing().unwrap();
    ti_u.insert(5, " world").unwrap();
    um_i.stop_capturing().unwrap();
    ti_u.remove(10, 1).unwrap();
    ti_u.remove(9, 1).unwrap();

    exp_u
        .transact_mut(None, |tx| tx.text(&te_u)?.insert(0, "hello"))
        .unwrap();
    um_e.stop_capturing().unwrap();
    exp_u
        .transact_mut(None, |tx| tx.text(&te_u)?.insert(5, " world"))
        .unwrap();
    um_e.stop_capturing().unwrap();
    exp_u.transact_mut(None, |tx| tx.text(&te_u)?.remove(10, 1)).unwrap();
    exp_u.transact_mut(None, |tx| tx.text(&te_u)?.remove(9, 1)).unwrap();

    assert_eq!(ti_u.to_string(), "hello wor");
    assert_eq!(te_u.to_string(), "hello wor");
    let mut undo_steps = 0;
    loop {
        let a = um_i.undo().unwrap().is_some();
        let b = um_e.undo().unwrap().is_some();
        assert_eq!(a, b);
        assert_eq!(ti_u.to_string(), te_u.to_string());
        if !a {
            break;
        }
        undo_steps += 1;
    }
    assert!(undo_steps >= 3);
    assert_eq!(ti_u.to_string(), "");
    for _ in 0..undo_steps {
        assert!(um_i.redo().unwrap().is_some());
        assert!(um_e.redo().unwrap().is_some());
        assert_eq!(ti_u.to_string(), te_u.to_string());
    }
    assert_eq!(ti_u.to_string(), "hello wor");
    assert_doc_self_check(&imp_u);

    // 3. Direct `keep = true` on tail item (even without UndoManager) must
    // force bailout on both append and tail remove.
    let keep_doc = Doc::with_client(3);
    let mut kt = keep_doc.get_or_create_text("t").unwrap();
    kt.insert(0, "abcd").unwrap();
    {
        let mut store = keep_doc.store.write().unwrap();
        let item_idx = store.get_node((3, 0)).unwrap().as_item().unwrap();
        store.type_arena.items.get_mut(item_idx).unwrap().flags.set_keep();
    }
    kt.insert(4, "e").unwrap();
    kt.remove(4, 1).unwrap();
    kt.remove(3, 1).unwrap();
    assert_eq!(kt.to_string(), "abc");
    // The kept item must still exist with keep flag set.
    {
        let store = keep_doc.store.read().unwrap();
        let item_idx = store.get_node((3, 0)).unwrap().as_item().unwrap();
        assert!(store.type_arena.items.get(item_idx).unwrap().keep());
    }
    assert_doc_self_check(&keep_doc);
}

#[test]
fn fast_text_guard_formatted_text_and_retention() {
    // 1. Formatted text (`has_formatting == true`): open bold attribute at end
    // of Text and XMLText -> append and tail remove must preserve exact delta.
    let bold: TextAttributes = BTreeMap::from([("bold".into(), Any::True)]);
    for is_xml in [false, true] {
        let imp = Doc::with_client(1);
        let exp = Doc::with_client(1);
        if is_xml {
            let mut xi = imp.get_or_create_xml_text("x").unwrap();
            let xe = exp.get_or_create_xml_text("x").unwrap();
            xi.insert(0, "hello").unwrap();
            xi.format(0, 5, bold.clone()).unwrap();
            xi.insert(5, "!").unwrap();
            xi.remove(5, 1).unwrap();
            xi.remove(4, 1).unwrap();

            exp.transact_mut(None, |tx| tx.xml_text(&xe)?.insert(0, "hello"))
                .unwrap();
            exp.transact_mut(None, |tx| tx.xml_text(&xe)?.format(0, 5, bold.clone()))
                .unwrap();
            exp.transact_mut(None, |tx| tx.xml_text(&xe)?.insert(5, "!")).unwrap();
            exp.transact_mut(None, |tx| tx.xml_text(&xe)?.remove(5, 1)).unwrap();
            exp.transact_mut(None, |tx| tx.xml_text(&xe)?.remove(4, 1)).unwrap();
            assert_docs_parity(&imp, &exp, "x", true, true);
        } else {
            let mut ti = imp.get_or_create_text("t").unwrap();
            let te = exp.get_or_create_text("t").unwrap();
            ti.insert(0, "hello").unwrap();
            ti.format(0, 5, bold.clone()).unwrap();
            ti.insert(5, "!").unwrap();
            ti.remove(5, 1).unwrap();
            ti.remove(4, 1).unwrap();

            exp.transact_mut(None, |tx| tx.text(&te)?.insert(0, "hello")).unwrap();
            exp.transact_mut(None, |tx| tx.text(&te)?.format(0, 5, bold.clone()))
                .unwrap();
            exp.transact_mut(None, |tx| tx.text(&te)?.insert(5, "!")).unwrap();
            exp.transact_mut(None, |tx| tx.text(&te)?.remove(5, 1)).unwrap();
            exp.transact_mut(None, |tx| tx.text(&te)?.remove(4, 1)).unwrap();
            assert_docs_parity(&imp, &exp, "t", false, true);
        }
    }

    // 2. Non-empty `retained` set: `try_fast_text_tail_remove` must bail out
    // and preserve retained tombstones (must NOT turn retained deleted string
    // into Content::Deleted or merge past retention).
    let imp = DocOptions::new().with_client_id(5).auto_gc(true).build();
    let exp = DocOptions::new().with_client_id(5).auto_gc(true).build();
    let mut ti = imp.get_or_create_text("t").unwrap();
    let te = exp.get_or_create_text("t").unwrap();
    ti.insert(0, "abcdef").unwrap();
    exp.transact_mut(None, |tx| tx.text(&te)?.insert(0, "abcdef")).unwrap();

    // First remove creates the tail tombstone at clock 5 (GC'd before
    // retention).
    ti.remove(5, 1).unwrap();
    exp.transact_mut(None, |tx| tx.text(&te)?.remove(5, 1)).unwrap();

    // Retain clocks 3..6 on both docs before removing clock 4 and clock 3.
    let mut retained = DeleteSet::default();
    retained.add_range(5, 3..6);
    for doc in [&imp, &exp] {
        let r = retained.clone();
        doc.transact_mut(None, |tx| {
            tx.store_mut().set_retained(r);
            Ok(())
        })
        .unwrap();
    }

    ti.remove(4, 1).unwrap();
    ti.remove(3, 1).unwrap();
    exp.transact_mut(None, |tx| tx.text(&te)?.remove(4, 1)).unwrap();
    exp.transact_mut(None, |tx| tx.text(&te)?.remove(3, 1)).unwrap();

    assert_eq!(ti.to_string(), "abc");
    assert_docs_parity(&imp, &exp, "t", false, true);
    // Retained deleted clocks 3..5 must keep their Content::String payload
    // rather than being collapsed into Content::Deleted by the fast path.
    {
        let store = imp.store.read().unwrap();
        let node = store.get_node((5, 3)).unwrap();
        assert!(node.deleted());
        assert_eq!(
            node.item(&store.type_arena).content,
            Content::String("de".into()),
            "retained tail-removed content must survive GC"
        );
    }
}

#[test]
fn fast_text_capacity_limit_failure_atomicity() {
    // --- ItemSpace::set_limit ---
    for auto_gc in [true, false] {
        // 1. Append at ItemSpace capacity limit fails atomically.
        let doc = DocOptions::new().with_client_id(1).auto_gc(auto_gc).build();
        let mut text = doc.get_or_create_text("t").unwrap();
        text.insert(0, "hello").unwrap();

        let occ = doc.store.read().unwrap().type_arena.items.occupied();
        doc.store.write().unwrap().type_arena.items.set_limit(occ);

        let before_bin = doc.encode_update_v1().unwrap();
        let before_seq = commit_seq(&doc);
        let before_sv = doc.get_state_vector();

        assert!(matches!(
            text.insert(5, " world"),
            Err(JwstCodecError::IncompleteDocument(_))
        ));
        assert_eq!(text.to_string(), "hello");
        assert_eq!(text.len(), 5);
        assert_eq!(doc.get_state_vector(), before_sv);
        assert_eq!(commit_seq(&doc), before_seq);
        assert_eq!(doc.encode_update_v1().unwrap(), before_bin);
        assert_doc_self_check(&doc);

        // 2. Tail remove at ItemSpace capacity limit fails atomically.
        doc.store.write().unwrap().type_arena.items.set_limit(occ + 10);
        text.remove(4, 1).unwrap(); // creates `[item0("hell"), tomb]`
        let occ2 = doc.store.read().unwrap().type_arena.items.occupied();
        doc.store.write().unwrap().type_arena.items.set_limit(occ2);

        let before_bin = doc.encode_update_v1().unwrap();
        let before_seq = commit_seq(&doc);
        let before_sv = doc.get_state_vector();

        assert!(matches!(text.remove(3, 1), Err(JwstCodecError::IncompleteDocument(_))));
        assert_eq!(text.to_string(), "hell");
        assert_eq!(text.len(), 4);
        assert_eq!(doc.get_state_vector(), before_sv);
        assert_eq!(commit_seq(&doc), before_seq);
        assert_eq!(doc.encode_update_v1().unwrap(), before_bin);
        assert_doc_self_check(&doc);
    }

    // --- ClientBlocks::set_limit ---
    for auto_gc in [true, false] {
        // 1. Append at ClientBlocks limit (1 block) fails atomically.
        let doc = DocOptions::new().with_client_id(1).auto_gc(auto_gc).build();
        let mut text = doc.get_or_create_text("t").unwrap();
        text.insert(0, "hello").unwrap();
        assert_eq!(doc.store.read().unwrap().items[&1].len(), 1);

        let before_bin = doc.encode_update_v1().unwrap();
        let before_seq = commit_seq(&doc);
        let before_sv = doc.get_state_vector();
        {
            let _limit = ClientBlocks::set_limit(1);
            assert!(matches!(
                text.insert(5, " world"),
                Err(JwstCodecError::IncompleteDocument(_))
            ));
        }
        assert_eq!(text.to_string(), "hello");
        assert_eq!(text.len(), 5);
        assert_eq!(doc.get_state_vector(), before_sv);
        assert_eq!(commit_seq(&doc), before_seq);
        assert_eq!(doc.encode_update_v1().unwrap(), before_bin);
        assert_doc_self_check(&doc);

        // 2. Tail remove at ClientBlocks limit (2 blocks: `[item0, tomb]`)
        //    fails
        // atomically.
        text.remove(4, 1).unwrap();
        assert_eq!(doc.store.read().unwrap().items[&1].len(), 2);

        let before_bin = doc.encode_update_v1().unwrap();
        let before_seq = commit_seq(&doc);
        let before_sv = doc.get_state_vector();
        {
            let _limit = ClientBlocks::set_limit(2);
            assert!(matches!(text.remove(3, 1), Err(JwstCodecError::IncompleteDocument(_))));
        }
        assert_eq!(text.to_string(), "hell");
        assert_eq!(text.len(), 4);
        assert_eq!(doc.get_state_vector(), before_sv);
        assert_eq!(commit_seq(&doc), before_seq);
        assert_eq!(doc.encode_update_v1().unwrap(), before_bin);
        assert_doc_self_check(&doc);
    }
}

#[test]
fn fast_text_non_ascii_tail_remove_and_client_required() {
    // 1. Non-ASCII tail remove: `"a😀bc"` -> remove `"c"` (sets up `[item0,
    //    tomb]`),
    // then remove `"b"` (item0.len != s.len() MUST bail out safely!), then
    // remove `"😀"` (UTF-16 len = 2) -> `"a"`.
    for auto_gc in [true, false] {
        let imp = DocOptions::new().with_client_id(1).auto_gc(auto_gc).build();
        let exp = DocOptions::new().with_client_id(1).auto_gc(auto_gc).build();
        let mut ti = imp.get_or_create_text("t").unwrap();
        let te = exp.get_or_create_text("t").unwrap();

        ti.insert(0, "a😀bc").unwrap();
        exp.transact_mut(None, |tx| tx.text(&te)?.insert(0, "a😀bc")).unwrap();
        assert_eq!(ti.len(), 5); // a(1) + 😀(2) + b(1) + c(1)

        // Remove "c" (creates trailing tombstone).
        ti.remove(4, 1).unwrap();
        exp.transact_mut(None, |tx| tx.text(&te)?.remove(4, 1)).unwrap();
        assert_eq!(ti.to_string(), "a😀b");
        assert_docs_parity(&imp, &exp, "t", false, true);

        // Remove "b" with trailing tombstone present: item0 has "a😀b"
        // (item0.len == 4 != byte len 6), so fast path MUST bail out.
        ti.remove(3, 1).unwrap();
        exp.transact_mut(None, |tx| tx.text(&te)?.remove(3, 1)).unwrap();
        assert_eq!(ti.to_string(), "a😀");
        assert_eq!(ti.len(), 3);
        assert_docs_parity(&imp, &exp, "t", false, true);

        // Remove "😀" (UTF-16 len = 2).
        ti.remove(1, 2).unwrap();
        exp.transact_mut(None, |tx| tx.text(&te)?.remove(1, 2)).unwrap();
        assert_eq!(ti.to_string(), "a");
        assert_eq!(ti.len(), 1);
        assert_docs_parity(&imp, &exp, "t", false, true);
    }

    // 2. `client_required == true`: both Text and XMLText insert/remove must
    // return `Err(ClientIdRequired)` without changing state or commit_seq.
    let mut doc = DocOptions::from_identity(1, "req".into()).build();
    let mut text = doc.get_or_create_text("t").unwrap();
    let mut xml = doc.get_or_create_xml_text("x").unwrap();
    text.insert(0, "ab").unwrap();
    xml.insert(0, "ab").unwrap();
    let seq_before = commit_seq(&doc);

    doc.store.write().unwrap().client_required = true;
    assert_eq!(text.insert(2, "c"), Err(JwstCodecError::ClientIdRequired));
    assert_eq!(text.remove(1, 1), Err(JwstCodecError::ClientIdRequired));
    assert_eq!(xml.insert(2, "c"), Err(JwstCodecError::ClientIdRequired));
    assert_eq!(xml.remove(1, 1), Err(JwstCodecError::ClientIdRequired));
    assert_eq!(commit_seq(&doc), seq_before);
    assert_eq!(text.to_string(), "ab");
    assert_eq!(xml.to_string(), "ab");

    // Once host sets a client ID, fast paths work again.
    doc.set_client(2);
    text.insert(2, "c").unwrap();
    text.remove(2, 1).unwrap();
    xml.insert(2, "c").unwrap();
    xml.remove(2, 1).unwrap();
    assert_eq!(text.to_string(), "ab");
    assert_eq!(xml.to_string(), "ab");
    assert_doc_self_check(&doc);
}

#[test]
fn fast_text_mid_document_consecutive_typing_parity() {
    let assert_markers_linear_scan = |doc: &Doc, root: &str| {
        let store = doc.store.read().unwrap();
        let ty_idx = store.types[root];
        let ty = &store.type_arena[ty_idx];
        let items = &store.type_arena.items;
        let Some(markers) = ty.markers.as_ref() else {
            return;
        };
        for marker in markers.iter() {
            assert!(marker.index > 0, "marker index must be > 0");
            let target = marker.ptr.expect("marker ptr must be Some");
            let mut cur = ty.start;
            let mut seen = 0u64;
            let mut found = false;
            while let Some(idx) = cur {
                if idx == target {
                    assert_eq!(seen, marker.index, "marker index diverged from linear scan");
                    found = true;
                    break;
                }
                let item = items.get(idx).expect("live list item");
                if item.indexable() {
                    seen += item.len();
                }
                cur = item.right;
            }
            assert!(found, "marker target {target:?} not found in list");
        }
    };

    for auto_gc in [true, false] {
        // 1. Text: multi-block doc with markers + tombstones + consecutive
        // typing at index 0, mid-doc, after a mid-doc delete, and UTF-16 astral
        // characters.
        {
            let imp = DocOptions::new().with_client_id(1).auto_gc(auto_gc).build();
            let exp = DocOptions::new().with_client_id(1).auto_gc(auto_gc).build();
            let mut ti = imp.get_or_create_text("t").unwrap();
            let te = exp.get_or_create_text("t").unwrap();

            // Build multiple distinct blocks and populate search markers across
            // the document.
            ti.insert(0, "0123456789".repeat(30)).unwrap();
            exp.transact_mut(None, |tx| tx.text(&te)?.insert(0, "0123456789".repeat(30)))
                .unwrap();
            for pos in [50u64, 150, 250] {
                ti.insert(pos, "|").unwrap();
                exp.transact_mut(None, |tx| tx.text(&te)?.insert(pos, "|")).unwrap();
            }
            // Create a deleted marker / tombstone in the middle so marker
            // repair is also exercised on the subsequent mid-doc fast path.
            ti.remove(150, 1).unwrap();
            exp.transact_mut(None, |tx| tx.text(&te)?.remove(150, 1)).unwrap();

            // Consecutive typing at index 0 (non-empty doc).
            let mut cursor = 0u64;
            for chunk in ["H", "e", "l", "l", "o", "😀", " "] {
                ti.insert(cursor, chunk).unwrap();
                exp.transact_mut(None, |tx| tx.text(&te)?.insert(cursor, chunk))
                    .unwrap();
                cursor += chunk.encode_utf16().count() as u64;
            }
            assert_docs_parity(&imp, &exp, "t", false, true);
            assert_markers_linear_scan(&imp, "t");

            // Consecutive typing in the middle (before live item, with empty
            // insert interspersed).
            let mut mid = 120u64;
            for chunk in ["a", "b", "c", "", "🚀", "d", "e", "f"] {
                ti.insert(mid, chunk).unwrap();
                exp.transact_mut(None, |tx| tx.text(&te)?.insert(mid, chunk)).unwrap();
                mid += chunk.encode_utf16().count() as u64;
            }
            assert_docs_parity(&imp, &exp, "t", false, true);
            assert_markers_linear_scan(&imp, "t");

            // Consecutive typing right after a mid-document deletion
            // (tombstone at cursor -> skip_tombstones parity).
            ti.remove(160, 3).unwrap();
            exp.transact_mut(None, |tx| tx.text(&te)?.remove(160, 3)).unwrap();
            for (after_del, chunk) in (160u64..).zip(["X", "Y", "Z"]) {
                ti.insert(after_del, chunk).unwrap();
                exp.transact_mut(None, |tx| tx.text(&te)?.insert(after_del, chunk))
                    .unwrap();
            }
            assert_docs_parity(&imp, &exp, "t", false, true);
            assert_markers_linear_scan(&imp, "t");
        }

        // 2. XMLText: mid-document consecutive typing parity.
        {
            let imp = DocOptions::new().with_client_id(2).auto_gc(auto_gc).build();
            let exp = DocOptions::new().with_client_id(2).auto_gc(auto_gc).build();
            let mut xi = imp.get_or_create_xml_text("x").unwrap();
            let xe = exp.get_or_create_xml_text("x").unwrap();

            xi.insert(0, "hello world").unwrap();
            exp.transact_mut(None, |tx| tx.xml_text(&xe)?.insert(0, "hello world"))
                .unwrap();
            let mut pos = 5u64;
            for chunk in [" ", "b", "i", "g", "😀"] {
                xi.insert(pos, chunk).unwrap();
                exp.transact_mut(None, |tx| tx.xml_text(&xe)?.insert(pos, chunk))
                    .unwrap();
                pos += chunk.encode_utf16().count() as u64;
            }
            assert_docs_parity(&imp, &exp, "x", true, true);
            assert_markers_linear_scan(&imp, "x");
        }

        // 3. EOF-after-remote counterexample: local client's latest block sits
        // in the middle of the text with `origin_right == Some(remote.id)`,
        // then another op advances commit_seq and local inserts at EOF. Must
        // NOT mistakenly merge into the mid-doc local block.
        {
            let remote = DocOptions::new().with_client_id(99).auto_gc(auto_gc).build();
            remote.get_or_create_text("t").unwrap().insert(0, "TAIL").unwrap();
            let seed = remote.encode_update_v1().unwrap();

            let mut imp = DocOptions::new().with_client_id(3).auto_gc(auto_gc).build();
            let mut exp = DocOptions::new().with_client_id(3).auto_gc(auto_gc).build();
            imp.apply_update_from_binary_v1(&seed).unwrap();
            exp.apply_update_from_binary_v1(&seed).unwrap();

            let mut ti = imp.get_or_create_text("t").unwrap();
            let te = exp.get_or_create_text("t").unwrap();
            // Insert before remote "TAIL": local block has right = Some(remote)
            // and origin_right = Some(remote.id).
            ti.insert(0, "A").unwrap();
            ti.insert(1, "B").unwrap();
            exp.transact_mut(None, |tx| tx.text(&te)?.insert(0, "A")).unwrap();
            exp.transact_mut(None, |tx| tx.text(&te)?.insert(1, "B")).unwrap();

            // Now `last_text_cursor` is at char_index 2 (so `cursor_hit` is
            // `None` for `eof == 6`), while `is_eof` is `true` and client 3's
            // latest block `"AB"` has `right = Some(remote)` and
            // `origin_right = Some(remote.id)`. The EOF branch must bail out
            // rather than appending into `"AB"`.
            let eof = ti.len();
            ti.insert(eof, "!").unwrap();
            exp.transact_mut(None, |tx| tx.text(&te)?.insert(eof, "!")).unwrap();
            assert_eq!(ti.to_string(), "ABTAIL!");
            assert_docs_parity(&imp, &exp, "t", false, true);
        }

        // 4. Mid-document fast path failure atomicity under ItemSpace and
        // ClientBlocks limits, plus safe invalidation on set_client and
        // optimize_all.
        {
            let mut doc = DocOptions::new().with_client_id(4).auto_gc(auto_gc).build();
            let mut text = doc.get_or_create_text("t").unwrap();
            text.insert(0, "abcdef").unwrap();
            text.insert(3, "X").unwrap(); // splits into 3 blocks and records cursor at 4

            // ClientBlocks limit failure atomicity on mid-doc cursor hit.
            let b_len = doc.store.read().unwrap().items[&4].len();
            let before_bin = doc.encode_update_v1().unwrap();
            let before_seq = commit_seq(&doc);
            {
                let _limit = ClientBlocks::set_limit(b_len);
                assert!(matches!(
                    text.insert(4, "Y"),
                    Err(JwstCodecError::IncompleteDocument(_))
                ));
            }
            assert_eq!(text.to_string(), "abcXdef");
            assert_eq!(commit_seq(&doc), before_seq);
            assert_eq!(doc.encode_update_v1().unwrap(), before_bin);
            assert_doc_self_check(&doc);

            // ItemSpace limit failure atomicity on mid-doc cursor hit.
            let occ = doc.store.read().unwrap().type_arena.items.occupied();
            doc.store.write().unwrap().type_arena.items.set_limit(occ);
            assert!(matches!(
                text.insert(4, "Y"),
                Err(JwstCodecError::IncompleteDocument(_))
            ));
            assert_eq!(text.to_string(), "abcXdef");
            assert_eq!(commit_seq(&doc), before_seq);
            assert_eq!(doc.encode_update_v1().unwrap(), before_bin);
            doc.store.write().unwrap().type_arena.items.set_limit(occ + 32);

            // Succeeds on fast path once capacity is restored.
            text.insert(4, "Y").unwrap();
            assert_eq!(text.to_string(), "abcXYdef");

            // Intervening optimize_all + set_client must not leave a stale
            // cursor.
            doc.store.write().unwrap().optimize_all();
            text.insert(5, "Z").unwrap();
            assert_eq!(text.to_string(), "abcXYZdef");
            doc.set_client(5);
            text.insert(6, "W").unwrap();
            assert_eq!(text.to_string(), "abcXYZWdef");
            assert_doc_self_check(&doc);
        }
    }
}

// ===========================================================================
// 3. `Update::decode_batch_v1` & `apply_update_from_binary_v1` fast paths
// ===========================================================================

#[test]
fn apply_binary_v1_empty_update_with_and_without_pending() {
    // 1. Empty update `[0, 0]` with `pending.is_none()`.
    let mut doc = Doc::with_client(1);
    doc.apply_update_from_binary_v1([0, 0]).unwrap();
    assert_eq!(commit_seq(&doc), 0);
    assert!(!doc.has_pending_updates());
    assert_doc_self_check(&doc);

    // 2. Empty update `[0, 0]` with `pending.is_some()`: matches
    //    `apply_update(Update::default())`.
    let src = Doc::with_client(10);
    let mut st = src.get_or_create_text("t").unwrap();
    st.insert(0, "abc").unwrap();
    let u1 = src.encode_update_v1().unwrap();
    let sv1 = src.get_state_vector();
    st.insert(3, "def").unwrap();
    let u2 = src.encode_state_as_update_v1(&sv1).unwrap();

    let mut doc_fast = Doc::with_client(2);
    let mut doc_ref = Doc::with_client(2);
    doc_fast.apply_update_from_binary_v1(&u2).unwrap();
    doc_ref.apply_update(Update::decode_v1(&u2).unwrap()).unwrap();
    assert!(doc_fast.has_pending_updates());
    assert!(doc_ref.has_pending_updates());

    doc_fast.apply_update_from_binary_v1([0, 0]).unwrap();
    doc_ref.apply_update(Update::default()).unwrap();
    assert!(doc_fast.has_pending_updates());
    assert!(doc_ref.has_pending_updates());
    assert_eq!(commit_seq(&doc_fast), commit_seq(&doc_ref));

    // Applying the missing prefix resolves pending on both identically.
    doc_fast.apply_update_from_binary_v1(&u1).unwrap();
    doc_ref.apply_update(Update::decode_v1(&u1).unwrap()).unwrap();
    assert!(!doc_fast.has_pending_updates());
    assert_eq!(doc_fast.get_or_create_text("t").unwrap().to_string(), "abcdef");
    assert_docs_parity(&doc_fast, &doc_ref, "t", false, true);

    // 3. Open transaction frame guard on `[0, 0]` and non-empty binary update.
    doc.store.write().unwrap().collector.deleted.add(1, 0, 1);
    assert_eq!(
        doc.apply_update_from_binary_v1([0, 0]),
        Err(JwstCodecError::OpenTransactionFrame)
    );
    assert_eq!(
        doc.apply_update_from_binary_v1(&u1),
        Err(JwstCodecError::OpenTransactionFrame)
    );
    doc.store.write().unwrap().collector.deleted.clear();
}

#[test]
fn apply_binary_v1_single_client_gc_skip_item_overlap_and_pending() {
    // 1. Single-client with Gc + Item + Skip, plus partial overlaps (Gc & Item)
    // and full duplicate idempotency.
    let bin_gc_item_skip = encode_custom_v1(
        &[(5, 0, vec![wire_gc(2), wire_root_string("t", "hi"), wire_skip(3)])],
        &[],
    );
    let mut fast = Doc::with_client(1);
    let mut slow = Doc::with_client(1);
    fast.apply_update_from_binary_v1(&bin_gc_item_skip).unwrap();
    slow.apply_update(Update::decode_v1(&bin_gc_item_skip).unwrap())
        .unwrap();
    assert!(!fast.has_pending_updates());
    assert_eq!(fast.get_state_vector(), StateVector::from([(5, 4)]));
    assert_eq!(fast.get_or_create_text("t").unwrap().to_string(), "hi");
    assert_docs_parity(&fast, &slow, "t", false, true);

    // Duplicate application: idempotent and does not bump commit_seq.
    let seq_before = commit_seq(&fast);
    fast.apply_update_from_binary_v1(&bin_gc_item_skip).unwrap();
    slow.apply_update(Update::decode_v1(&bin_gc_item_skip).unwrap())
        .unwrap();
    assert_eq!(commit_seq(&fast), seq_before);
    assert_eq!(commit_seq(&slow), seq_before);

    // Partial overlap on Gc (`offset > 0`): doc already has Gc 0..2, receives
    // Gc 0..5.
    let mut gc_fast = Doc::with_client(1);
    let mut gc_slow = Doc::with_client(1);
    let gc2 = encode_custom_v1(&[(9, 0, vec![wire_gc(2)])], &[]);
    let gc5 = encode_custom_v1(&[(9, 0, vec![wire_gc(5)])], &[]);
    gc_fast.apply_update_from_binary_v1(&gc2).unwrap();
    gc_slow.apply_update(Update::decode_v1(&gc2).unwrap()).unwrap();
    gc_fast.apply_update_from_binary_v1(&gc5).unwrap();
    gc_slow.apply_update(Update::decode_v1(&gc5).unwrap()).unwrap();
    assert_eq!(gc_fast.get_state_vector(), StateVector::from([(9, 5)]));
    assert!(gc_fast.store_compare(&gc_slow));
    assert_doc_self_check(&gc_fast);

    // Partial overlap on Item (`offset > 0`).
    let author = Doc::with_client(7);
    let mut at = author.get_or_create_text("t").unwrap();
    at.insert(0, "abc").unwrap();
    let u_abc = author.encode_update_v1().unwrap();
    at.insert(3, "def").unwrap();
    let u_abcdef = author.encode_update_v1().unwrap();
    let mut ov_fast = Doc::with_client(1);
    let mut ov_slow = Doc::with_client(1);
    ov_fast.apply_update_from_binary_v1(&u_abc).unwrap();
    ov_slow.apply_update(Update::decode_v1(&u_abc).unwrap()).unwrap();
    ov_fast.apply_update_from_binary_v1(&u_abcdef).unwrap();
    ov_slow.apply_update(Update::decode_v1(&u_abcdef).unwrap()).unwrap();
    assert_eq!(ov_fast.get_or_create_text("t").unwrap().to_string(), "abcdef");
    assert_docs_parity(&ov_fast, &ov_slow, "t", false, true);

    // 2. Single-client with ready struct 0 + Skip gap + MissingLocal struct 2
    // + deletes in the same update -> triggers `fallback_at` with
    // `batch.deletes.drain(..)`, then resolves when missing gap arrives.
    let gap_update = encode_custom_v1(
        &[(
            11,
            0,
            vec![
                wire_root_string("t", "ab"),
                wire_skip(2),
                wire_after_string(Id::new(11, 3), "ef"),
            ],
        )],
        &[(11, vec![(0, 1), (4, 1)])],
    );
    let fill_gap = encode_custom_v1(&[(11, 2, vec![wire_after_string(Id::new(11, 1), "cd")])], &[]);
    let mut gap_fast = Doc::with_client(1);
    let mut gap_slow = Doc::with_client(1);
    gap_fast.apply_update_from_binary_v1(&gap_update).unwrap();
    gap_slow.apply_update(Update::decode_v1(&gap_update).unwrap()).unwrap();
    assert!(gap_fast.has_pending_updates());
    assert_eq!(gap_fast.get_or_create_text("t").unwrap().to_string(), "b");
    assert_eq!(gap_slow.get_or_create_text("t").unwrap().to_string(), "b");
    gap_fast.apply_update_from_binary_v1(&fill_gap).unwrap();
    gap_slow.apply_update(Update::decode_v1(&fill_gap).unwrap()).unwrap();
    assert!(!gap_fast.has_pending_updates());
    assert_eq!(gap_fast.get_or_create_text("t").unwrap().to_string(), "bcdf");
    assert_docs_parity(&gap_fast, &gap_slow, "t", false, true);

    // 3. Single-client with MissingDep:
    // (a) missing origin_left
    let c1 = Doc::with_client(21);
    c1.get_or_create_text("t").unwrap().insert(0, "A").unwrap();
    let u_c1 = c1.encode_update_v1().unwrap();
    let mut c2 = Doc::with_client(22);
    c2.apply_update_from_binary_v1(&u_c1).unwrap();
    let sv_c1 = c2.get_state_vector();
    c2.get_or_create_text("t").unwrap().insert(1, "B").unwrap();
    let u_c2_left = c2.encode_state_as_update_v1(&sv_c1).unwrap();

    // (b) missing origin_right
    let mut c3 = Doc::with_client(23);
    c3.apply_update_from_binary_v1(&u_c1).unwrap();
    c3.get_or_create_text("t").unwrap().insert(0, "Z").unwrap();
    let u_c3_right = c3.encode_state_as_update_v1(&sv_c1).unwrap();

    for dep_update in [&u_c2_left, &u_c3_right] {
        let mut d_fast = Doc::with_client(1);
        let mut d_slow = Doc::with_client(1);
        d_fast.apply_update_from_binary_v1(dep_update).unwrap();
        d_slow.apply_update(Update::decode_v1(dep_update).unwrap()).unwrap();
        assert!(d_fast.has_pending_updates());
        assert!(d_slow.has_pending_updates());
        d_fast.apply_update_from_binary_v1(&u_c1).unwrap();
        d_slow.apply_update(Update::decode_v1(&u_c1).unwrap()).unwrap();
        assert!(!d_fast.has_pending_updates());
        assert_docs_parity(&d_fast, &d_slow, "t", false, true);
    }

    // (c) missing parent (nested text edited by client 32 before client 31's
    // map entry arrives)
    let mut src_p = Doc::with_client(31);
    let mut m = src_p.get_or_create_map("m").unwrap();
    let mut nested = src_p.create_text().unwrap();
    m.insert("child".into(), nested.clone()).unwrap();
    let u_parent = src_p.encode_update_v1().unwrap();
    let sv_parent = src_p.get_state_vector();
    src_p.set_client(32);
    nested.insert(0, "nested-val").unwrap();
    let u_child = src_p.encode_state_as_update_v1(&sv_parent).unwrap();

    let mut p_fast = Doc::with_client(1);
    let mut p_slow = Doc::with_client(1);
    p_fast.apply_update_from_binary_v1(&u_child).unwrap();
    p_slow.apply_update(Update::decode_v1(&u_child).unwrap()).unwrap();
    assert!(p_fast.has_pending_updates());
    p_fast.apply_update_from_binary_v1(&u_parent).unwrap();
    p_slow.apply_update(Update::decode_v1(&u_parent).unwrap()).unwrap();
    assert!(!p_fast.has_pending_updates());
    assert!(p_fast.store_compare(&p_slow));
    assert_eq!(
        p_fast
            .get_or_create_map("m")
            .unwrap()
            .get("child")
            .unwrap()
            .to_text()
            .unwrap()
            .to_string(),
        "nested-val"
    );
    assert_doc_self_check(&p_fast);

    // 4. Single-client introducing `Content::Format` (flips
    //    `has_formatted_text`
    // from `false -> true` mid-batch so formatting cleanup must run).
    let bold: TextAttributes = BTreeMap::from([("bold".into(), Any::True)]);
    let fmt_src = Doc::with_client(41);
    let mut ft = fmt_src.get_or_create_text("t").unwrap();
    ft.insert(0, "hello world").unwrap();
    ft.format(0, 5, bold.clone()).unwrap();
    ft.format(5, 6, bold).unwrap();
    let u_fmt_single = fmt_src.encode_update_v1().unwrap();

    let mut fmt_fast = Doc::with_client(1);
    let mut fmt_slow = Doc::with_client(1);
    assert!(!fmt_fast.store.read().unwrap().has_formatted_text);
    fmt_fast.apply_update_from_binary_v1(&u_fmt_single).unwrap();
    fmt_slow
        .apply_update(Update::decode_v1(&u_fmt_single).unwrap())
        .unwrap();
    assert!(fmt_fast.store.read().unwrap().has_formatted_text);
    assert_docs_parity(&fmt_fast, &fmt_slow, "t", false, true);

    // Same `has_formatted_text` flip on multi-client update
    // (`apply_update_with_origin_locked`).
    let mut fmt_multi = Doc::with_client(42);
    fmt_multi.apply_update_from_binary_v1(&u_fmt_single).unwrap();
    fmt_multi.get_or_create_text("t").unwrap().insert(11, "!").unwrap();
    let u_fmt_multi = fmt_multi.encode_update_v1().unwrap();

    let mut mf_fast = Doc::with_client(1);
    let mut mf_slow = Doc::with_client(1);
    mf_fast.apply_update_from_binary_v1(&u_fmt_multi).unwrap();
    mf_slow.apply_update(Update::decode_v1(&u_fmt_multi).unwrap()).unwrap();
    assert!(mf_fast.store.read().unwrap().has_formatted_text);
    assert_docs_parity(&mf_fast, &mf_slow, "t", false, true);
}

#[test]
fn decode_batch_v1_multi_client_overflow_and_duplicate_client_rejection() {
    // 1. >4 clients (6 clients) exercises `Adapter::record_client_overflow`.
    let mut blocks = Vec::new();
    for c in 1..=6u64 {
        blocks.push((c, 0, vec![wire_root_string("t", &format!("c{c}"))]));
    }
    let multi_bin = encode_custom_v1(&blocks, &[]);
    let batch = Update::decode_batch_v1(&multi_bin).unwrap();
    assert_eq!(batch.clients.len(), 6);

    let mut fast = Doc::with_client(100);
    let mut slow = Doc::with_client(100);
    fast.apply_update_from_binary_v1(&multi_bin).unwrap();
    slow.apply_update(Update::decode_v1(&multi_bin).unwrap()).unwrap();
    assert_docs_parity(&fast, &slow, "t", false, true);
    assert_eq!(fast.get_state_vector().len(), 6);

    // 2. Duplicate struct block within <=4 inline (`[1, 2, 1]`).
    let dup_inline = encode_custom_v1(
        &[
            (1, 0, vec![wire_root_string("t", "a")]),
            (2, 0, vec![wire_root_string("t", "b")]),
            (1, 1, vec![wire_root_string("t", "c")]),
        ],
        &[],
    );
    assert!(matches!(
        Update::decode_batch_v1(&dup_inline),
        Err(JwstCodecError::IncompleteDocument(_))
    ));
    assert!(matches!(
        Update::decode_v1(&dup_inline),
        Err(JwstCodecError::IncompleteDocument(_))
    ));
    assert!(matches!(
        Doc::with_client(99).apply_update_from_binary_v1(&dup_inline),
        Err(JwstCodecError::IncompleteDocument(_))
    ));

    // 3. Duplicate struct block in >4 overflow:
    // (a) duplicating one of the first 4 inline clients after overflow
    // (`[1,2,3,4,5,3]`)
    let dup_overflow_early = encode_custom_v1(
        &[
            (1, 0, vec![wire_root_string("t", "a")]),
            (2, 0, vec![wire_root_string("t", "b")]),
            (3, 0, vec![wire_root_string("t", "c")]),
            (4, 0, vec![wire_root_string("t", "d")]),
            (5, 0, vec![wire_root_string("t", "e")]),
            (3, 1, vec![wire_root_string("t", "f")]),
        ],
        &[],
    );
    assert!(matches!(
        Update::decode_batch_v1(&dup_overflow_early),
        Err(JwstCodecError::IncompleteDocument(_))
    ));
    assert!(matches!(
        Update::decode_v1(&dup_overflow_early),
        Err(JwstCodecError::IncompleteDocument(_))
    ));

    // (b) duplicating an overflow client (`[1,2,3,4,5,5]`)
    let dup_overflow_late = encode_custom_v1(
        &[
            (1, 0, vec![wire_root_string("t", "a")]),
            (2, 0, vec![wire_root_string("t", "b")]),
            (3, 0, vec![wire_root_string("t", "c")]),
            (4, 0, vec![wire_root_string("t", "d")]),
            (5, 0, vec![wire_root_string("t", "e")]),
            (5, 1, vec![wire_root_string("t", "f")]),
        ],
        &[],
    );
    assert!(matches!(
        Update::decode_batch_v1(&dup_overflow_late),
        Err(JwstCodecError::IncompleteDocument(_))
    ));
    assert!(matches!(
        Update::decode_v1(&dup_overflow_late),
        Err(JwstCodecError::IncompleteDocument(_))
    ));
}

#[test]
fn decode_batch_v1_unsorted_and_overlapping_delete_sets() {
    // Seed a base document with 3 clients so deletions actually target real
    // items.
    let base_bin = encode_custom_v1(
        &[
            (1, 0, vec![wire_root_string("t", "0123456789abcdef")]),
            (2, 0, vec![wire_root_string("t", "0123456789abcdef")]),
            (3, 0, vec![wire_root_string("t", "0123456789abcdef")]),
        ],
        &[],
    );

    type RawDeleteCase = (&'static str, Vec<(u64, Vec<(u64, u64)>)>);
    let cases: [RawDeleteCase; 5] = [
        // Non-monotonic client IDs (3 -> 1 -> 2): flips direction -1 -> +1 ->
        // spills BatchSink and triggers DeleteSet::from_flat_ranges_into sort.
        (
            "non_monotonic_clients",
            vec![(3, vec![(1, 2), (5, 2)]), (1, vec![(0, 3)]), (2, vec![(2, 4)])],
        ),
        // Consecutive duplicate delete client (2, 2): spills BatchSink.
        (
            "duplicate_delete_client",
            vec![(2, vec![(6, 3)]), (2, vec![(1, 4), (4, 3)])],
        ),
        // Out-of-order and overlapping ranges within one client: spills both
        // BatchSink and DeleteSet::from_flat_ranges_into.
        (
            "out_of_order_overlapping_ranges",
            vec![(1, vec![(10, 5), (2, 4), (4, 8), (0, 1)])],
        ),
        // Canonical ascending clients with adjacent/overlapping ranges (fast
        // path).
        (
            "ascending_overlapping",
            vec![
                (1, vec![(0, 3), (3, 2), (4, 4), (10, 2)]),
                (2, vec![(1, 1), (1, 3)]),
                (3, vec![(0, 2), (5, 3)]),
            ],
        ),
        // Canonical descending clients with empty range mixed in (fast path).
        (
            "descending_with_empty",
            vec![
                (3, vec![(0, 0), (2, 3), (4, 2)]),
                (2, vec![(0, 1), (3, 2)]),
                (1, vec![(7, 3)]),
            ],
        ),
    ];

    for (label, raw_deletes) in cases {
        let del_bin = encode_custom_v1(&[], &raw_deletes);

        // Compare DecodedBatch::into_update().delete_set against
        // Update::decode_v1().delete_set.
        let batch_ds = Update::decode_batch_v1(&del_bin).unwrap().into_update().delete_set;
        let owned_ds = Update::decode_v1(&del_bin).unwrap().delete_set;
        assert_eq!(batch_ds, owned_ds, "DeleteSet mismatch for {label}");

        // Compare applying via fast binary path vs Update::decode_v1 +
        // apply_update.
        let mut fast = Doc::with_client(99);
        let mut slow = Doc::with_client(99);
        fast.apply_update_from_binary_v1(&base_bin).unwrap();
        slow.apply_update(Update::decode_v1(&base_bin).unwrap()).unwrap();

        fast.apply_update_from_binary_v1(&del_bin).unwrap();
        slow.apply_update(Update::decode_v1(&del_bin).unwrap()).unwrap();
        assert_docs_parity(&fast, &slow, "t", false, true);
    }
}

#[test]
fn apply_binary_v1_own_client_collision_and_pre_pending_update() {
    // 1. Remote own-client ID collision on single-client fast path
    // (`apply_single_client_batch_fast`). Client 0 is an ordinary client ID and
    // `random_client_id()` is strictly >= 1, so rotation is guaranteed != 0.
    let author = DocOptions::from_identity(0, "id".into()).build();
    author.get_or_create_text("t").unwrap().insert(0, "hello").unwrap();
    let u_single = author.encode_update_v1().unwrap();

    let mut single_target = DocOptions::from_identity(0, "id".into()).build();
    single_target.apply_update_from_binary_v1(&u_single).unwrap();
    assert_eq!(single_target.get_or_create_text("t").unwrap().to_string(), "hello");
    #[cfg(feature = "random")]
    {
        assert_ne!(single_target.client(), 0, "own client must rotate on fast path");
        assert!(!single_target.client_required());
    }
    #[cfg(not(feature = "random"))]
    {
        assert_eq!(single_target.client(), 0);
        assert!(single_target.client_required());
    }
    assert_doc_self_check(&single_target);

    // 2. Remote own-client ID collision on multi-client fast path
    // (`apply_update_with_origin_locked`).
    let mut multi_author = DocOptions::from_identity(50, "id".into()).build();
    multi_author.apply_update_from_binary_v1(&u_single).unwrap();
    multi_author.get_or_create_text("t").unwrap().insert(5, "!").unwrap();
    let u_multi = multi_author.encode_update_v1().unwrap();

    let mut multi_target = DocOptions::from_identity(0, "id".into()).build();
    multi_target.apply_update_from_binary_v1(&u_multi).unwrap();
    assert_eq!(multi_target.get_or_create_text("t").unwrap().to_string(), "hello!");
    #[cfg(feature = "random")]
    {
        assert_ne!(
            multi_target.client(),
            0,
            "own client must rotate on multi-client fast path"
        );
        assert!(!multi_target.client_required());
    }
    #[cfg(not(feature = "random"))]
    {
        assert_eq!(multi_target.client(), 0);
        assert!(multi_target.client_required());
    }
    assert_doc_self_check(&multi_target);

    // 3. `apply_update_with_origin` with an `Update` that ALREADY carries
    // `pending` structs (exercises the `update.pending.is_none()` guard).
    let src = Doc::with_client(61);
    let mut st = src.get_or_create_text("t").unwrap();
    st.insert(0, "ab").unwrap();
    let u_first = src.encode_update().unwrap();
    let sv1 = src.get_state_vector();
    st.insert(2, "cd").unwrap();
    let u_tail = src.encode_state_as_update(&sv1).unwrap();

    // Build an Update whose `structs` holds an unrelated ready client (62) and
    // whose `pending` already carries client 61's tail structs (clock 2..4).
    let other = Doc::with_client(62);
    other.get_or_create_text("other").unwrap().insert(0, "ok").unwrap();
    let mut pre_pending = other.encode_update().unwrap();
    let pending_box = PendingUpdate {
        structs: u_tail.structs,
        missing_state: StateVector::from([(61, 0)]),
        delete_set: DeleteSet::default(),
    };
    pre_pending.pending = Some(Box::new(pending_box));

    let doc_fast = Doc::with_client(1);
    let doc_sub = Doc::with_client(1);
    let (_sub, _events) = record_events(&doc_sub);

    doc_fast.apply_update_with_origin(pre_pending.clone(), None).unwrap();
    doc_sub.apply_update_with_origin(pre_pending, None).unwrap();
    assert!(doc_fast.has_pending_updates());
    assert!(doc_sub.has_pending_updates());
    assert_eq!(doc_fast.get_or_create_text("other").unwrap().to_string(), "ok");

    // Supply client 61's first update; pending structs must now resolve.
    doc_fast.apply_update_with_origin(u_first.clone(), None).unwrap();
    doc_sub.apply_update_with_origin(u_first, None).unwrap();
    assert!(!doc_fast.has_pending_updates());
    assert!(!doc_sub.has_pending_updates());
    assert_eq!(doc_fast.get_or_create_text("t").unwrap().to_string(), "abcd");
    assert_docs_parity(&doc_fast, &doc_sub, "t", false, true);
}

// ===========================================================================
// 5. `ChangedTypes`
// ===========================================================================

#[test]
fn changed_types_inline_spill_iter_and_reset() {
    let doc = Doc::with_client(1);
    let t1 = doc.get_or_create_text("t1").unwrap().0.id.unwrap();
    let t2 = doc.get_or_create_text("t2").unwrap().0.id.unwrap();
    let t3 = doc.get_or_create_map("m1").unwrap().0.id.unwrap();

    // Empty state.
    let mut ct = ChangedTypes::default();
    assert!(ct.is_empty());
    assert_eq!(ct.len(), 0);
    assert_eq!(ct.total_keys(), 0);
    assert_eq!(ct.capacity(), 0);
    assert_eq!(ct.iter_types().count(), 0);
    assert_eq!(ct.iter().count(), 0);

    // Single keyless type stays inline with zero HashMap allocation.
    ct.insert(t1, None);
    assert!(!ct.is_empty());
    assert_eq!(ct.len(), 1);
    assert_eq!(ct.total_keys(), 0);
    assert_eq!(ct.capacity(), 0);
    assert_eq!(ct.iter_types().collect::<Vec<_>>(), [t1]);
    assert_eq!(ct.iter().collect::<Vec<_>>(), [(&t1, [].as_slice())]);

    // Duplicate keyless inserts of same type stay inline.
    ct.insert(t1, None);
    ct.insert(t1, None);
    assert_eq!(ct.len(), 1);
    assert_eq!(ct.total_keys(), 0);
    assert_eq!(ct.capacity(), 0);

    // `into_map()` from inline state preserves the single keyless entry.
    let mut inline_only = ChangedTypes::default();
    inline_only.insert(t1, None);
    let map = inline_only.into_map();
    assert_eq!(map.len(), 1);
    assert_eq!(map.get(&t1).map(Vec::as_slice), Some([].as_slice()));

    // Transition to 2nd distinct type spills to map.
    ct.insert(t2, None);
    assert_eq!(ct.len(), 2);
    assert_eq!(ct.total_keys(), 0);
    assert!(ct.capacity() > 0);
    let mut types: Vec<u32> = ct.iter_types().map(TypeIdx::raw).collect();
    types.sort_unstable();
    let mut expected = [t1.raw(), t2.raw()];
    expected.sort_unstable();
    assert_eq!(types, expected);

    // `clear_or_reset` with high cap retains backing capacity; with cap 0 drops
    // it.
    let cap_before = ct.capacity();
    ct.clear_or_reset(cap_before);
    assert!(ct.is_empty());
    assert_eq!(ct.len(), 0);
    assert_eq!(ct.total_keys(), 0);
    assert_eq!(ct.capacity(), cap_before);

    ct.insert(t1, None);
    ct.insert(t2, None);
    ct.clear_or_reset(0);
    assert!(ct.is_empty());
    assert_eq!(ct.capacity(), 0);

    // After reset, single keyless insert uses inline fast path again.
    ct.insert(t3, None);
    assert_eq!(ct.len(), 1);
    assert_eq!(ct.capacity(), 0);

    // Transition from inline via keyed `Some(sub)` insert on the SAME type.
    ct.insert(t3, Some("alpha".into()));
    ct.insert(t3, Some("beta".into()));
    assert_eq!(ct.len(), 1);
    assert_eq!(ct.total_keys(), 2);
    let entries: Vec<_> = ct.iter().collect();
    assert_eq!(entries.len(), 1);
    assert_eq!(entries[0].0, &t3);
    assert_eq!(entries[0].1, &[SmolStr::new("alpha"), SmolStr::new("beta")]);

    // `into_map()` from spilled state returns all keys.
    let spilled_map = ct.into_map();
    assert_eq!(spilled_map.len(), 1);
    assert_eq!(
        spilled_map.get(&t3).unwrap().as_slice(),
        &[SmolStr::new("alpha"), SmolStr::new("beta")]
    );

    // Direct keyed insert from empty.
    let mut direct_keyed = ChangedTypes::default();
    direct_keyed.insert(t3, Some("only".into()));
    assert_eq!(direct_keyed.len(), 1);
    assert_eq!(direct_keyed.total_keys(), 1);
    assert_eq!(direct_keyed.iter_types().collect::<Vec<_>>(), [t3]);
}

#[test]
fn fast_text_mid_document_consecutive_backspace_parity() {
    for auto_gc in [true, false] {
        let mut imp = DocOptions::new().with_client_id(1).auto_gc(auto_gc).build();
        let mut exp = DocOptions::new().with_client_id(1).auto_gc(auto_gc).build();
        let mut ti = imp.get_or_create_text("t").unwrap();
        let te = exp.get_or_create_text("t").unwrap();

        // Seed a long multi-block document with markers and a remote client's
        // block.
        let seed = "abcdefghijklmnopqrstuvwxyz0123456789".repeat(12);
        ti.insert(0, &seed).unwrap();
        exp.transact_mut(None, |tx| tx.text(&te)?.insert(0, &seed)).unwrap();

        // Sync a remote client's edit into the middle of both docs so we test
        // consecutive backspaces across both local and remote items.
        let mut remote = DocOptions::new().with_client_id(2).auto_gc(auto_gc).build();
        remote
            .apply_update_from_binary_v1(imp.encode_state_as_update_v1(&StateVector::default()).unwrap())
            .unwrap();
        let mut tr = remote.get_or_create_text("t").unwrap();
        let mid_pos = 180u64;
        tr.insert(mid_pos, "REMOTE_INSERTED_PAYLOAD_1234567890_ABCDEFGHIJ")
            .unwrap();
        let update = remote.encode_state_as_update_v1(&imp.get_state_vector()).unwrap();
        imp.apply_update_from_binary_v1(&update).unwrap();
        exp.apply_update_from_binary_v1(&update).unwrap();
        assert_docs_parity(&imp, &exp, "t", false, true);

        // Type mid-document, then backspace 80 chars consecutively across the
        // local block, the remote block, and into the seed prefix (crossing
        // the 32-char buddy threshold when auto_gc == false).
        let mut cursor = mid_pos + 45;
        for ch in "hello_world_typing_mid_doc_1234567890".chars() {
            let s = ch.to_string();
            ti.insert(cursor, &s).unwrap();
            exp.transact_mut(None, |tx| tx.text(&te)?.insert(cursor, &s)).unwrap();
            cursor += 1;
        }
        assert_docs_parity(&imp, &exp, "t", false, true);

        for step in 0..85u64 {
            cursor -= 1;
            ti.remove(cursor, 1).unwrap();
            exp.transact_mut(None, |tx| tx.text(&te)?.remove(cursor, 1)).unwrap();
            if step % 17 == 0 || step == 84 {
                assert_docs_parity(&imp, &exp, "t", false, true);
            }
        }

        // Resume typing right after mid-document backspaces (must safely fall
        // back past the tombstone and resume fast append).
        for ch in "RECOVERED_AFTER_BACKSPACE".chars() {
            let s = ch.to_string();
            ti.insert(cursor, &s).unwrap();
            exp.transact_mut(None, |tx| tx.text(&te)?.insert(cursor, &s)).unwrap();
            cursor += 1;
        }
        assert_docs_parity(&imp, &exp, "t", false, true);

        // Explicitly force `may_have_unindexed == true` by removing a char at
        // a marked offset, then backspacing consecutively while an unindexed
        // marker is present, and finally inserting to exercise marker repair.
        let mark_pos = 120u64;
        ti.remove(mark_pos, 1).unwrap();
        exp.transact_mut(None, |tx| tx.text(&te)?.remove(mark_pos, 1)).unwrap();
        for k in 1..=25u64 {
            let p = mark_pos - k;
            ti.remove(p, 1).unwrap();
            exp.transact_mut(None, |tx| tx.text(&te)?.remove(p, 1)).unwrap();
        }
        ti.insert(mark_pos - 25, "REPAIRED").unwrap();
        exp.transact_mut(None, |tx| tx.text(&te)?.insert(mark_pos - 25, "REPAIRED"))
            .unwrap();
        assert_docs_parity(&imp, &exp, "t", false, true);
    }
}
