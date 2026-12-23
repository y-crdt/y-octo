use super::{lazy_markers::marker_count, *};
use crate::doc::codec::RawEncoder;

type Session = DocSession<()>;

const CLIENT: u64 = 7;

/// The content of one hand-written V1 item.
enum Wire<'a> {
    /// `Content::Any` holding strings.
    Any(&'a [&'a str]),
    /// `Content::Json` holding raw JSON texts; `undefined` decodes to `None`.
    Json(&'a [&'a str]),
    /// `Content::String`, which only a malformed update puts in an array.
    String(&'a str),
}

/// Encodes a V1 update holding the root list "arr" made of `items`, each with
/// whether it is deleted.
fn list_update(items: &[(Wire, bool)]) -> Vec<u8> {
    let mut enc = RawEncoder::default();
    let mut deleted = Vec::new();
    let mut clock = 0u64;
    enc.write_var_u64(1).unwrap();
    enc.write_var_u64(items.len() as u64).unwrap();
    enc.write_var_u64(CLIENT).unwrap();
    enc.write_var_u64(0).unwrap();
    for (content, is_deleted) in items {
        let (tag, len) = match content {
            Wire::Json(values) => (2, values.len() as u64),
            Wire::String(value) => (4, value.encode_utf16().count() as u64),
            Wire::Any(values) => (8, values.len() as u64),
        };
        if clock == 0 {
            enc.write_u8(tag).unwrap();
            enc.write_u8(1).unwrap();
            enc.write_var_string("arr").unwrap();
        } else {
            // The left origin is the last clock of the item before.
            enc.write_u8(0x80 | tag).unwrap();
            enc.write_var_u64(CLIENT).unwrap();
            enc.write_var_u64(clock - 1).unwrap();
        }
        match content {
            Wire::Any(values) => {
                enc.write_var_u64(len).unwrap();
                for value in *values {
                    enc.write_u8(119).unwrap();
                    enc.write_var_string(value).unwrap();
                }
            }
            Wire::Json(values) => {
                enc.write_var_u64(len).unwrap();
                for value in *values {
                    enc.write_var_string(value).unwrap();
                }
            }
            Wire::String(value) => enc.write_var_string(value).unwrap(),
        }
        if *is_deleted {
            deleted.push((clock, len));
        }
        clock += len;
    }
    if deleted.is_empty() {
        enc.write_var_u64(0).unwrap();
    } else {
        enc.write_var_u64(1).unwrap();
        enc.write_var_u64(CLIENT).unwrap();
        enc.write_var_u64(deleted.len() as u64).unwrap();
        for (clock, len) in deleted {
            enc.write_var_u64(clock).unwrap();
            enc.write_var_u64(len).unwrap();
        }
    }
    enc.into_inner()
}

/// Loads `update` as a client that wrote none of it.
fn load(update: &[u8]) -> Session {
    Session::from_update_v1(
        update,
        DocOptions::from_identity(2, "slice".into()),
        SessionConfig::default(),
    )
    .unwrap()
}

fn arr() -> TypeTarget {
    TypeIdentity::Root("arr".into()).into()
}

fn local() -> (Session, TypeTarget) {
    let mut session = Session::new(DocOptions::from_identity(1, "slice".into()), 500);
    let target = session.ensure_root("arr", YTypeKind::Array).unwrap().into();
    (session, target)
}

fn strings<S: AsRef<str>>(values: &[S]) -> Vec<SessionValue> {
    values.iter().map(|v| SessionValue::Any(v.as_ref().into())).collect()
}

/// Checks every slice of an array holding exactly the strings `all`, and each
/// slice with one element replaced.
fn check_every_slice(session: &Session, target: &TypeTarget, all: &[&str]) {
    let len = all.len() as u64;
    let verify = |start, expected: &[&str]| session.verify_array_str_slice(target, len, start, expected).unwrap();
    assert_eq!(
        session.read_array(target).unwrap(),
        all.iter()
            .map(|v| SessionReadValue::Any((*v).into()))
            .collect::<Vec<_>>()
    );
    assert_eq!(session.read_array_len(target).unwrap(), len);
    for start in 0..=all.len() {
        for end in start..=all.len() {
            let slice = &all[start..end];
            let start = start as u64;
            assert!(verify(start, slice), "{start}: {slice:?}");
            for total in [len + 1, len.wrapping_sub(1), 0, u64::MAX] {
                if total != len {
                    assert!(!session.verify_array_str_slice(target, total, start, slice).unwrap());
                }
            }
            for changed in 0..slice.len() {
                let mut wrong = slice.to_vec();
                wrong[changed] = "wrong";
                assert!(!verify(start, &wrong), "{start}: {wrong:?}");
            }
        }
        // One element past the end.
        let mut long = all[start..].to_vec();
        long.push("past");
        assert!(!verify(start as u64, &long));
    }
}

#[test]
fn array_len_counts_live_elements() {
    let (mut session, target) = local();
    assert_eq!(session.read_array_len(&target).unwrap(), 0);
    session
        .array_push(&target, strings(&["a", "b", "c", "d", "e"]))
        .unwrap();
    assert_eq!(session.read_array_len(&target).unwrap(), 5);
    session.array_remove(&target, 1, 2).unwrap();
    assert_eq!(session.read_array_len(&target).unwrap(), 3);

    let mut loaded = load(&session.encode_update_v1().unwrap());
    assert_eq!(marker_count(&loaded, &target), None);
    assert_eq!(loaded.read_array_len(&target).unwrap(), 3);
    loaded.array_remove(&target, 0, 3).unwrap();
    assert_eq!(loaded.read_array_len(&target).unwrap(), 0);

    // Uncommitted writes of an open transaction are visible.
    session.begin_tx(SessionTxOrigin::Tracked).unwrap();
    session.array_push(&target, strings(&["f"])).unwrap();
    assert_eq!(session.read_array_len(&target).unwrap(), 4);
    assert!(session.verify_array_str_slice(&target, 4, 2, &["e", "f"]).unwrap());
    session.commit_tx().unwrap();
}

#[test]
fn array_len_and_slice_reject_other_targets() {
    let (mut session, target) = local();
    let map: TypeTarget = session.ensure_root("map", YTypeKind::Map).unwrap().into();
    let text = session.ensure_root("text", YTypeKind::Text).unwrap().into();
    session
        .map_set(&map, "list".into(), SessionValue::Array(vec![]))
        .unwrap();
    let nested = session.resolve_path(&TypePath::root("map").key("list")).unwrap().into();
    assert_eq!(session.read_array_len(&nested).unwrap(), 0);
    session.map_remove(&map, "list").unwrap();

    let missing = TypeIdentity::Root("missing".into()).into();
    for target in [&map, &text, &nested, &missing] {
        assert!(session.read_array_len(target).is_err(), "{target:?}");
        // The kind is checked before the length and the bounds.
        for (total, start) in [(0, 0), (9, 9)] {
            assert!(
                session
                    .verify_array_str_slice::<&str>(target, total, start, &[])
                    .is_err(),
                "{target:?}"
            );
        }
    }
    assert_eq!(session.read_array_len(&target).unwrap(), 0);
}

#[test]
fn slice_bounds_do_not_overflow() {
    let (mut session, target) = local();
    let empty: &[&str] = &[];
    assert!(session.verify_array_str_slice(&target, 0, 0, empty).unwrap());
    assert!(!session.verify_array_str_slice(&target, 0, 1, empty).unwrap());
    assert!(!session.verify_array_str_slice(&target, 0, 0, &["a"]).unwrap());

    session.array_push(&target, strings(&["a", "b", "c"])).unwrap();
    let loaded = load(&session.encode_update_v1().unwrap());
    for session in [&session, &loaded] {
        let verify =
            |total, start, expected: &[&str]| session.verify_array_str_slice(&target, total, start, expected).unwrap();
        assert!(verify(3, 3, empty));
        assert!(!verify(3, 4, empty));
        assert!(!verify(3, u64::MAX, empty));
        assert!(!verify(2, 0, empty));
        assert!(!verify(3, 2, &["c", "d"]));
        assert!(!verify(3, 3, &["d"]));
        assert!(!verify(3, u64::MAX, &["a"]));
        assert!(!verify(3, u64::MAX - 1, &["a", "b", "c"]));
    }
}

#[test]
fn slice_accepts_every_session_str_type() {
    fn check<S: SessionStr>(session: &Session, target: &TypeTarget, make: impl Fn(&'static str) -> S) {
        let verify = |expected: &[S]| session.verify_array_str_slice(target, 2, 0, expected).unwrap();
        assert!(verify(&[make("a"), make("é😀")]));
        assert!(!verify(&[make("a"), make("é")]));
    }

    let (mut session, target) = local();
    session.array_push(&target, strings(&["a", "é😀"])).unwrap();
    check(&session, &target, |v| v);
    check(&session, &target, String::from);
    check(&session, &target, Box::<str>::from);
    check(&session, &target, StdArc::<str>::from);
    check(&session, &target, std::borrow::Cow::Borrowed);
    check(&session, &target, |v| std::borrow::Cow::<str>::Owned(v.into()));
    check(&session, &target, SmolStr::new);
    let owned = ["a".to_string(), "é😀".to_string()];
    assert!(
        session
            .verify_array_str_slice(&target, 2, 0, &owned.each_ref())
            .unwrap()
    );
}

#[test]
fn slice_crosses_packed_items_and_tombstones() {
    let update = list_update(&[
        (Wire::Any(&["gone"]), true),
        (Wire::Any(&["a", "b", "c"]), false),
        (Wire::Any(&["x", "y"]), true),
        (Wire::Any(&["d", ""]), false),
        (Wire::Json(&["\"z\""]), true),
        // A JSON string, its escapes, and texts that are not JSON.
        (Wire::Json(&["\"f\"", "\"\\u00e9\\n\"", "raw text", "\"open"]), false),
        (Wire::Any(&["é😀"]), false),
        (Wire::Any(&["tail"]), true),
    ]);
    let session = load(&update);
    assert_eq!(marker_count(&session, &arr()), None);
    {
        let store = read_store(&session.doc_ref().store).unwrap();
        let ty = &store.type_arena[resolve_target(&store, &arr()).unwrap()];
        // The elements are packed, so index 2 is inside an item.
        assert_eq!(item_at(&store.type_arena.items, ty, 2).unwrap().1, 2);
        assert_eq!(item_at(&store.type_arena.items, ty, 7).unwrap().1, 2);
    }
    check_every_slice(
        &session,
        &arr(),
        &["a", "b", "c", "d", "", "f", "é\n", "raw text", "\"open", "é😀"],
    );
}

#[test]
fn slice_rejects_json_values_that_are_not_strings() {
    let values = ["1", "true", "null", "undefined", "[\"a\"]", "{\"a\":\"b\"}"];
    let session = load(&list_update(&[(Wire::Json(&values), false)]));
    let len = values.len() as u64;
    assert_eq!(session.read_array_len(&arr()).unwrap(), len);
    for (index, raw) in values.iter().enumerate() {
        for expected in [*raw, "", "a"] {
            assert!(
                !session
                    .verify_array_str_slice(&arr(), len, index as u64, &[expected])
                    .unwrap(),
                "{raw} as {expected:?}"
            );
        }
    }

    // The JSON text of a string is not its value.
    let session = load(&list_update(&[(Wire::Json(&["\"a\""]), false)]));
    assert!(session.verify_array_str_slice(&arr(), 1, 0, &["a"]).unwrap());
    assert!(!session.verify_array_str_slice(&arr(), 1, 0, &["\"a\""]).unwrap());
}

#[test]
fn slice_rejects_values_that_are_not_strings() {
    let (mut session, target) = local();
    let values = vec![
        SessionValue::Any(1.into()),
        SessionValue::Any(Any::True),
        SessionValue::Any(Any::Null),
        SessionValue::Any(Any::Undefined),
        SessionValue::Any(Any::Binary(b"a".to_vec())),
        SessionValue::Any(Any::Array(vec!["a".into()])),
        SessionValue::Array(strings(&["a"])),
        SessionValue::Text(vec![TextDeltaOp::Insert {
            insert: TextInsert::Text("a".into()),
            format: None,
        }]),
        SessionValue::Doc {
            guid: "a".into(),
            gc: true,
        },
    ];
    let len = values.len() as u64;
    session.array_push(&target, values).unwrap();
    session.array_push(&target, strings(&["a"])).unwrap();
    let loaded = load(&session.encode_update_v1().unwrap());
    for session in [&session, &loaded] {
        for index in 0..len {
            for expected in ["a", "", "1", "true", "null", "undefined"] {
                assert!(
                    !session
                        .verify_array_str_slice(&target, len + 1, index, &[expected])
                        .unwrap(),
                    "{index} as {expected:?}"
                );
            }
        }
        assert!(session.verify_array_str_slice(&target, len + 1, len, &["a"]).unwrap());
    }
}

#[test]
fn slice_rejects_a_text_run_injected_into_an_array() {
    // The text run takes three indexes but reads as one value.
    let session = load(&list_update(&[(Wire::String("abc"), false)]));
    assert_eq!(session.read_array_len(&arr()).unwrap(), 3);
    assert_eq!(session.read_array(&arr()).unwrap().len(), 1);
    let expected: [&[&str]; 5] = [
        &["abc"],
        &["a"],
        &["a", "b", "c"],
        &["abc", "abc", "abc"],
        &["", "", ""],
    ];
    for expected in expected {
        assert!(!session.verify_array_str_slice(&arr(), 3, 0, expected).unwrap());
    }
    assert!(!session.verify_array_str_slice(&arr(), 1, 0, &["abc"]).unwrap());
    assert!(!session.verify_array_str_slice(&arr(), 3, 1, &["b"]).unwrap());
    assert!(!session.verify_array_str_slice(&arr(), 3, 2, &["c"]).unwrap());

    // A run of one index does not match even if it equals the string.
    let session = load(&list_update(&[(Wire::String("x"), false)]));
    assert_eq!(session.read_array_len(&arr()).unwrap(), 1);
    assert!(!session.verify_array_str_slice(&arr(), 1, 0, &["x"]).unwrap());

    // One character of two UTF-16 units takes two indexes.
    let session = load(&list_update(&[(Wire::String("😀"), false)]));
    assert_eq!(session.read_array_len(&arr()).unwrap(), 2);
    for start in 0..2 {
        for expected in ["😀", "", "\u{fffd}"] {
            assert!(!session.verify_array_str_slice(&arr(), 2, start, &[expected]).unwrap());
        }
    }
    assert!(!session.verify_array_str_slice(&arr(), 2, 0, &["😀", "😀"]).unwrap());
    assert!(!session.verify_array_str_slice(&arr(), 2, 0, &["😀", ""]).unwrap());

    // The same after a declared kind, and when only part of the slice is text.
    let (mut session, target) = local();
    let update = list_update(&[
        (Wire::Any(&["x"]), false),
        (Wire::String("abc"), false),
        (Wire::Any(&["y"]), false),
    ]);
    session.apply_update_v1(&update).unwrap();
    assert_eq!(session.read_array_len(&target).unwrap(), 5);
    let verify = |start, expected: &[&str]| session.verify_array_str_slice(&target, 5, start, expected).unwrap();
    assert!(verify(0, &["x"]));
    assert!(!verify(0, &["x", "abc"]));
    assert!(!verify(0, &["x", "a", "b", "c", "y"]));
    assert!(!verify(3, &["c", "y"]));
}

#[test]
fn slice_agrees_with_and_without_search_markers() {
    let (mut session, target) = local();
    session.array_push(&target, strings(&["a", "b", "c", "d"])).unwrap();
    session.array_insert(&target, 2, strings(&["m", "n"])).unwrap();
    session.array_insert(&target, 0, strings(&["first"])).unwrap();
    session.array_remove(&target, 2, 2).unwrap();
    let loaded = load(&session.encode_update_v1().unwrap());
    assert!(marker_count(&session, &target).is_some());
    assert_eq!(marker_count(&loaded, &target), None);
    for session in [&session, &loaded] {
        check_every_slice(session, &target, &["first", "a", "n", "c", "d"]);
    }
}

#[test]
fn slices_cover_a_large_fragmented_array() {
    let count = if cfg!(miri) { 40 } else { 2_000 };
    let (mut session, target) = local();
    session.begin_tx(SessionTxOrigin::Untracked).unwrap();
    // Prepending keeps every pair in an item of its own.
    for i in (0..count).rev() {
        let pair = [format!("{i}-0"), format!("{i}-1"), "gone".into()];
        session.array_insert(&target, 0, strings(&pair)).unwrap();
        session.array_remove(&target, 2, 1).unwrap();
    }
    session.commit_tx().unwrap();
    let all: Vec<String> = (0..count).flat_map(|i| [format!("{i}-0"), format!("{i}-1")]).collect();
    let len = all.len() as u64;

    let loaded = load(&session.encode_update_v1().unwrap());
    assert!(marker_count(&session, &target).is_some());
    assert_eq!(marker_count(&loaded, &target), None);
    for session in [&session, &loaded] {
        assert_eq!(session.read_array_len(&target).unwrap(), len);
        assert!(session.verify_array_str_slice(&target, len, 0, &all).unwrap());
        // An odd step starts slices on both elements of a pair.
        for start in (0..all.len()).step_by(37) {
            let end = (start + 9).min(all.len());
            let mut slice = all[start..end].to_vec();
            let start = start as u64;
            assert!(session.verify_array_str_slice(&target, len, start, &slice).unwrap());
            slice.last_mut().unwrap().push('!');
            assert!(!session.verify_array_str_slice(&target, len, start, &slice).unwrap());
        }
    }
}
