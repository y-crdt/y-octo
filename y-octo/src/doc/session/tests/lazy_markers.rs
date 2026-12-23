use super::*;
use crate::doc::types::list_insert;

type Session = DocSession<()>;

fn xml_child(tag: &str) -> SessionValue {
    SessionValue::XmlElement {
        tag: tag.into(),
        attrs: vec![],
        children: vec![],
    }
}

fn assert_same_contents(left: &Session, right: &Session, target: &TypeTarget, kind: YTypeKind) {
    match kind {
        YTypeKind::Text | YTypeKind::XMLText => {
            assert_eq!(
                left.read_text_len(target).unwrap(),
                right.read_text_len(target).unwrap()
            );
            assert_eq!(
                left.read_text_string(target).unwrap(),
                right.read_text_string(target).unwrap()
            );
            assert_eq!(
                left.read_text_delta(target).unwrap(),
                right.read_text_delta(target).unwrap()
            );
        }
        _ => {
            let expected = right.read_array(target).unwrap();
            assert_eq!(left.read_array(target).unwrap(), expected);
            for (index, value) in expected.into_iter().enumerate() {
                assert_eq!(left.read_array_at(target, index as u64).unwrap(), Some(value));
            }
        }
    }
    if matches!(
        kind,
        YTypeKind::XMLElement | YTypeKind::XMLFragment | YTypeKind::XMLText
    ) {
        assert_eq!(
            left.xml_to_string(target).unwrap(),
            right.xml_to_string(target).unwrap()
        );
    }
}

pub(super) fn marker_count(session: &Session, target: &TypeTarget) -> Option<usize> {
    let store = read_store(&session.doc_ref().store).unwrap();
    let ty = &store.type_arena[resolve_target(&store, target).unwrap()];
    ty.markers.as_ref().map(|markers| markers.len())
}

// Exercise the same transaction and storage code with the search cache
// disabled.
fn edit_without_markers(
    session: &mut Session,
    target: &TypeTarget,
    edit: impl FnOnce(&mut DocStore, TypeIdx) -> JwstCodecResult,
) {
    session
        .mutate_in_tx(|store| {
            let ty = resolve_target(store, target)?;
            assert!(store.type_arena[ty].markers.is_none());
            store.edit_type(ty, edit)
        })
        .unwrap();
}

fn exercise_decoded_markers(kind: YTypeKind) {
    let options = |client| DocOptions::from_identity(client, "markers".into());
    let is_text = matches!(kind, YTypeKind::Text | YTypeKind::XMLText);
    let is_xml_list = matches!(kind, YTypeKind::XMLElement | YTypeKind::XMLFragment);
    let text_seed = || {
        vec![TextDeltaOp::Insert {
            insert: TextInsert::Text("a😀".into()),
            format: None,
        }]
    };
    let xml_seed = || ["a", "b", "c"].map(xml_child).to_vec();
    let value = match kind {
        YTypeKind::Array => SessionValue::Array((1..=3).map(|i| SessionValue::Any(i.into())).collect()),
        YTypeKind::Text => SessionValue::Text(text_seed()),
        YTypeKind::XMLText => SessionValue::XmlText(text_seed()),
        YTypeKind::XMLFragment => SessionValue::XmlFragment(xml_seed()),
        YTypeKind::XMLElement => SessionValue::XmlElement {
            tag: "parent".into(),
            attrs: vec![],
            children: xml_seed(),
        },
        _ => unreachable!(),
    };
    let mut fresh = Session::with_config(
        options(1),
        SessionConfig {
            undo: SessionUndoConfig::Disabled,
        },
    );
    let root = fresh.ensure_root("root", YTypeKind::Map).unwrap().into();
    fresh.map_set(&root, "content".into(), value).unwrap();
    let target = fresh
        .resolve_path(&TypePath::root("root").key("content"))
        .unwrap()
        .into();
    // Prepend to leave an independent item before the original range.
    if is_text {
        fresh.text_insert(&target, 0, "s").unwrap();
    } else {
        let first = if is_xml_list {
            xml_child("first")
        } else {
            SessionValue::Any(0.into())
        };
        fresh.array_insert(&target, 0, vec![first]).unwrap();
    }
    let seed = fresh.encode_update_v1().unwrap();
    let config = SessionConfig::default();
    let mut fresh = Session::from_fresh_doc(fresh.into_doc().unwrap(), config);
    fresh.set_client(2);
    let mut loaded = Session::from_update_v1(&seed, options(2), config).unwrap();
    let mut uncached = Session::from_update_v1(&seed, options(2), config).unwrap();
    let mut peer = Session::from_update_v1(&seed, options(3), config).unwrap();

    assert_same_contents(&loaded, &fresh, &target, kind);
    assert_eq!(marker_count(&loaded, &target), None, "{kind:?} after reads");
    assert!(
        marker_count(&fresh, &target).is_some(),
        "{kind:?} in the fresh document"
    );

    let concurrent = if is_text {
        peer.text_insert(&target, 2, "P").unwrap().unwrap().update
    } else {
        let value = if is_xml_list {
            xml_child("peer")
        } else {
            SessionValue::Any(9.into())
        };
        peer.array_insert(&target, 2, vec![value]).unwrap().unwrap().update
    };

    let check = |loaded: &Session, fresh: &Session, uncached: &Session| {
        assert_same_contents(loaded, fresh, &target, kind);
        assert_same_contents(loaded, uncached, &target, kind);
        let bytes = loaded.encode_update_v1().unwrap();
        assert_eq!(bytes, fresh.encode_update_v1().unwrap(), "{kind:?} vs. fresh");
        assert_eq!(bytes, uncached.encode_update_v1().unwrap(), "{kind:?} vs. uncached");
        assert!(marker_count(loaded, &target).is_some(), "{kind:?} after a write");
        assert_eq!(marker_count(uncached, &target), None);
    };

    if kind == YTypeKind::XMLElement {
        for session in [&mut loaded, &mut fresh] {
            session.xml_set_attr(&target, "role".into(), "test".into()).unwrap();
        }
        edit_without_markers(&mut uncached, &target, |store, ty| {
            map::map_insert(store, ty, "role".into(), Content::from(Any::from("test")))
        });
        check(&loaded, &fresh, &uncached);
    }

    if is_text {
        // The emoji starts at offset 2 before inserting the leading "!". Its
        // two UTF-16 units are removed together after the middle insertion.
        for (index, value) in [(4, "é"), (0, "!"), (3, "中")] {
            for session in [&mut loaded, &mut fresh] {
                session.text_insert(&target, index, value).unwrap();
            }
            edit_without_markers(&mut uncached, &target, |store, ty| {
                text::text_insert(store, ty, index, value.into())
            });
            check(&loaded, &fresh, &uncached);
        }
        for (index, len) in [(4, 2), (0, 1), (3, 1)] {
            for session in [&mut loaded, &mut fresh] {
                session.text_remove(&target, index, len).unwrap();
            }
            edit_without_markers(&mut uncached, &target, |store, ty| {
                text::text_remove(store, ty, index, len)
            });
            check(&loaded, &fresh, &uncached);
        }
        let delta = [
            TextDeltaOp::Retain {
                retain: 2,
                format: None,
            },
            TextDeltaOp::Insert {
                insert: TextInsert::Text("🙂".into()),
                format: Some(TextAttributes::from([("bold".into(), true.into())])),
            },
            TextDeltaOp::Delete { delete: 1 },
        ];
        for session in [&mut loaded, &mut fresh] {
            session.text_apply_delta(&target, &delta).unwrap();
        }
        edit_without_markers(&mut uncached, &target, |store, ty| {
            text::apply_text_delta(store, ty, &delta)
        });
        check(&loaded, &fresh, &uncached);
        assert_eq!(loaded.read_text_string(&target).unwrap(), "sa🙂");
        assert_eq!(loaded.read_text_len(&target).unwrap(), 4);
    } else {
        for (index, remove) in [(4, 3), (0, 1), (2, 1)] {
            let value = if is_xml_list {
                xml_child("added")
            } else {
                SessionValue::Any(8.into())
            };
            for session in [&mut loaded, &mut fresh] {
                session.array_insert(&target, index, vec![value.clone()]).unwrap();
            }
            edit_without_markers(&mut uncached, &target, |store, ty| {
                let content = if is_xml_list {
                    Content::Type(
                        store
                            .type_arena
                            .alloc(YType::new(YTypeKind::XMLElement, Some("added".into())))?,
                    )
                } else {
                    Content::from(Any::Integer(8))
                };
                list_insert(store, ty, index, content)
            });
            check(&loaded, &fresh, &uncached);
            for session in [&mut loaded, &mut fresh] {
                session.array_remove(&target, remove, 1).unwrap();
            }
            edit_without_markers(&mut uncached, &target, |store, ty| list_remove(store, ty, remove, 1));
            check(&loaded, &fresh, &uncached);
        }
    }

    let state = loaded.encode_update_v1().unwrap();
    for session in [&mut loaded, &mut fresh, &mut uncached] {
        assert!(session.undo().unwrap().is_some());
    }
    check(&loaded, &fresh, &uncached);
    assert_ne!(loaded.encode_update_v1().unwrap(), state);
    for session in [&mut loaded, &mut fresh, &mut uncached] {
        assert!(session.redo().unwrap().is_some());
    }
    check(&loaded, &fresh, &uncached);

    for session in [&mut loaded, &mut fresh, &mut uncached] {
        session.apply_update_v1(&concurrent).unwrap();
    }
    check(&loaded, &fresh, &uncached);
    let local = loaded.encode_diff_v1(&peer.encode_state_vector_v1().unwrap()).unwrap();
    peer.apply_update_v1(&local).unwrap();
    assert_same_contents(&loaded, &peer, &target, kind);
    assert_eq!(
        loaded.encode_state_vector_v1().unwrap(),
        peer.encode_state_vector_v1().unwrap()
    );
    // Locally retained undo items and remotely collected items can differ on
    // the wire even when they describe the same deleted ranges.
    assert_eq!(
        ds(&loaded.encode_update_v1().unwrap()),
        ds(&peer.encode_update_v1().unwrap())
    );
}

#[test]
fn decoded_lists_activate_search_markers_on_first_write() {
    for kind in [YTypeKind::Array, YTypeKind::XMLElement, YTypeKind::XMLFragment] {
        exercise_decoded_markers(kind);
    }
}

#[test]
fn decoded_text_activates_search_markers_on_first_write() {
    for kind in [YTypeKind::Text, YTypeKind::XMLText] {
        exercise_decoded_markers(kind);
    }
}
