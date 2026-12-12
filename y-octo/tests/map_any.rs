//! Replays `oracle/map-any.json`: a plain value written into a map entry, an
//! XML attribute or a single array element is one entry, as in Yjs. An
//! `Any::Array` keeps its array in a map entry and in an XML attribute; the
//! public `Array` and XML child insertion APIs still take an `Any::Array` as a
//! batch of elements.

use serde_json::Value as Json;
use y_octo::{
    Any, Array, DocOptions, DocSession, Map, SessionReadValue, SessionValue, TypeTarget, Value, XMLElement,
    XMLFragment, YTypeKind,
};

type Writer = fn(&Any) -> Vec<u8>;

fn doc() -> y_octo::Doc {
    DocOptions::from_identity(1, "map-any".into()).build()
}

fn session() -> DocSession<()> {
    DocSession::new(DocOptions::from_identity(1, "map-any".into()), 0)
}

fn root(session: &mut DocSession<()>, name: &str, kind: YTypeKind) -> TypeTarget {
    session.ensure_root(name, kind).unwrap().into()
}

fn element(session: &mut DocSession<()>, attrs: Vec<(String, Any)>) -> TypeTarget {
    let fragment = root(session, "x", YTypeKind::XMLFragment);
    let element = SessionValue::XmlElement {
        tag: "p".into(),
        attrs,
        children: Vec::new(),
    };
    session.array_push(&fragment, vec![element]).unwrap();
    match session.read_array(&fragment).unwrap().remove(0) {
        SessionReadValue::XmlElement { identity, .. } => identity.into(),
        other => panic!("not an element: {other:?}"),
    }
}

fn fragment_element(doc: &y_octo::Doc) -> (XMLFragment, XMLElement) {
    (
        doc.get_or_create_xml_fragment("x").unwrap(),
        doc.create_xml_element("p").unwrap(),
    )
}

/// The writers of each slot of the fixture, by name.
fn writers(slot: &str) -> Vec<(&'static str, Writer)> {
    match slot {
        "map" => vec![
            ("Map::insert", |v| {
                let doc = doc();
                doc.get_or_create_map("m")
                    .unwrap()
                    .insert("v".into(), v.clone())
                    .unwrap();
                doc.encode_update_v1().unwrap()
            }),
            ("MapWrite::insert", |v| {
                let doc = doc();
                let map = doc.get_or_create_map("m").unwrap();
                doc.transact_mut(None, |tx| tx.map(&map)?.insert("v".into(), v.clone()))
                    .unwrap();
                doc.encode_update_v1().unwrap()
            }),
            ("DocSession::map_set", |v| {
                let mut s = session();
                let map = root(&mut s, "m", YTypeKind::Map);
                s.map_set(&map, "v".into(), SessionValue::Any(v.clone())).unwrap();
                s.encode_update_v1().unwrap()
            }),
        ],
        "nested_map" => vec![
            ("Map::insert into a new Map", |v| {
                let doc = doc();
                let mut child: Map = doc.create_map().unwrap();
                child.insert("v".into(), v.clone()).unwrap();
                doc.get_or_create_map("m").unwrap().insert("n".into(), child).unwrap();
                doc.encode_update_v1().unwrap()
            }),
            ("DocSession::map_set(SessionValue::Map)", |v| {
                let mut s = session();
                let map = root(&mut s, "m", YTypeKind::Map);
                let child = SessionValue::Map(vec![("v".into(), SessionValue::Any(v.clone()))]);
                s.map_set(&map, "n".into(), child).unwrap();
                s.encode_update_v1().unwrap()
            }),
        ],
        "xml_attribute" => vec![
            ("XMLElement::set_attribute", |v| {
                let doc = doc();
                let (mut fragment, mut element) = fragment_element(&doc);
                fragment.push(element.clone()).unwrap();
                element.set_attribute("a", v.clone()).unwrap();
                doc.encode_update_v1().unwrap()
            }),
            ("XMLElementWrite::set_attribute", |v| {
                let doc = doc();
                let (mut fragment, element) = fragment_element(&doc);
                fragment.push(element.clone()).unwrap();
                doc.transact_mut(None, |tx| tx.xml_element(&element)?.set_attribute("a", v.clone()))
                    .unwrap();
                doc.encode_update_v1().unwrap()
            }),
            ("DocSession::xml_set_attr", |v| {
                let mut s = session();
                let element = element(&mut s, Vec::new());
                s.xml_set_attr(&element, "a".into(), v.clone()).unwrap();
                s.encode_update_v1().unwrap()
            }),
        ],
        "new_xml_attribute" => vec![
            ("XMLElement::set_attribute before the push", |v| {
                let doc = doc();
                let (mut fragment, mut element) = fragment_element(&doc);
                element.set_attribute("a", v.clone()).unwrap();
                fragment.push(element).unwrap();
                doc.encode_update_v1().unwrap()
            }),
            ("SessionValue::XmlElement attrs", |v| {
                let mut s = session();
                element(&mut s, vec![("a".into(), v.clone())]);
                s.encode_update_v1().unwrap()
            }),
        ],
        "array_element" => vec![
            ("DocSession::array_push", |v| {
                let mut s = session();
                let array = root(&mut s, "a", YTypeKind::Array);
                s.array_push(&array, vec![SessionValue::Any(v.clone())]).unwrap();
                s.encode_update_v1().unwrap()
            }),
            ("DocSession::array_insert", |v| {
                let mut s = session();
                let array = root(&mut s, "a", YTypeKind::Array);
                s.array_insert(&array, 0, vec![SessionValue::Any(v.clone())]).unwrap();
                s.encode_update_v1().unwrap()
            }),
            // `Any::Array` is the batch spelling of `Array::push`
            ("Array::push of a batch of one", |v| {
                let doc = doc();
                let mut array: Array = doc.get_or_create_array("a").unwrap();
                array.push(Value::from_vec(vec![v.clone()])).unwrap();
                doc.encode_update_v1().unwrap()
            }),
            ("ArrayWrite::push of a batch of one", |v| {
                let doc = doc();
                let array = doc.get_or_create_array("a").unwrap();
                doc.transact_mut(None, |tx| tx.array(&array)?.push(Value::from_vec(vec![v.clone()])))
                    .unwrap();
                doc.encode_update_v1().unwrap()
            }),
        ],
        _ => panic!("unknown slot {slot}"),
    }
}

/// The value of `slot` in `update`, read with the document API.
fn read(slot: &str, update: &[u8]) -> Any {
    let doc = y_octo::Doc::try_from_binary_v1(update).unwrap();
    let value = match slot {
        "map" => doc.get_or_create_map("m").unwrap().get("v"),
        "nested_map" => doc
            .get_or_create_map("m")
            .unwrap()
            .get("n")
            .and_then(|n| n.to_map())
            .and_then(|n| n.get("v")),
        "xml_attribute" | "new_xml_attribute" => doc
            .get_or_create_xml_fragment("x")
            .unwrap()
            .get(0)
            .and_then(|e| e.to_xml_element())
            .and_then(|e| e.get_attribute("a")),
        "array_element" => {
            let array = doc.get_or_create_array("a").unwrap();
            return Any::Array(array.iter().map(|v| v.to_any().unwrap()).collect());
        }
        _ => panic!("unknown slot {slot}"),
    };
    value.and_then(|v| v.to_any()).unwrap_or(Any::Undefined)
}

fn expected(slot: &str, value: &Any) -> Any {
    if slot == "array_element" {
        Any::Array(vec![value.clone()])
    } else {
        value.clone()
    }
}

fn corpus() -> Json {
    serde_json::from_str(include_str!("oracle/map-any.json")).unwrap()
}

/// The fixture shapes hold integers, strings, arrays and objects.
fn any(value: &Json) -> Any {
    match value {
        Json::Number(n) => Any::Integer(n.as_i64().unwrap().try_into().unwrap()),
        Json::String(s) => Any::String(s.clone()),
        Json::Array(values) => Any::Array(values.iter().map(any).collect()),
        Json::Object(fields) => Any::Object(Box::new(fields.iter().map(|(k, v)| (k.clone(), any(v))).collect())),
        other => panic!("unexpected shape value {other}"),
    }
}

fn shape(corpus: &Json, name: &str) -> Any {
    any(&corpus["shapes"][name])
}

fn decode_hex(hex: &str) -> Vec<u8> {
    (0..hex.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap())
        .collect()
}

fn encode_hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

#[test]
fn writes_match_yjs_bytes() {
    let corpus = corpus();
    let mut mismatches = Vec::new();
    for case in corpus["cases"].as_array().unwrap() {
        let (slot, name) = (case["slot"].as_str().unwrap(), case["shape"].as_str().unwrap());
        let yjs = decode_hex(case["hex"].as_str().unwrap());
        let value = shape(&corpus, name);
        for (writer, write) in writers(slot) {
            let Ok(native) = std::panic::catch_unwind(|| write(&value)) else {
                mismatches.push(format!("{slot} {name} {writer}: the write failed"));
                continue;
            };
            if native != yjs {
                mismatches.push(format!(
                    "{slot} {name} {writer}: reads back {:?}, Yjs {:?}",
                    read(slot, &native),
                    expected(slot, &value)
                ));
            }
        }
    }
    assert!(mismatches.is_empty(), "{}", mismatches.join("\n"));
}

#[test]
fn reads_yjs_values() {
    let corpus = corpus();
    for case in corpus["cases"].as_array().unwrap() {
        let (slot, name) = (case["slot"].as_str().unwrap(), case["shape"].as_str().unwrap());
        let yjs = decode_hex(case["hex"].as_str().unwrap());
        assert_eq!(read(slot, &yjs), expected(slot, &shape(&corpus, name)), "{slot} {name}");
    }
}

/// Earlier releases stored the elements of an `Any::Array` map value as
/// separate `ContentAny` values of one entry. Such an entry still reads as
/// the array.
#[test]
fn reads_map_entries_with_several_values() {
    // root map `m`, key `v`: ContentAny [1, "two"], written by y-octo 708b599
    let update = decode_hex("010101002801016d0176027d01770374776f00");
    let doc = y_octo::Doc::try_from_binary_v1(&update).unwrap();
    let value = doc.get_or_create_map("m").unwrap().get("v").unwrap().to_any();
    assert_eq!(
        value,
        Some(Any::Array(vec![Any::Integer(1), Any::String("two".into())]))
    );
}

/// Yjs 13.6.33 reads what each writer encodes.
#[test]
#[ignore = "requires Node.js and the pinned oracle packages"]
fn online_yjs_reads_native_writes() {
    use std::{
        io::Write,
        process::{Command, Stdio},
    };
    let corpus = corpus();
    let mut input = String::new();
    for case in corpus["cases"].as_array().unwrap() {
        let (slot, name) = (case["slot"].as_str().unwrap(), case["shape"].as_str().unwrap());
        for (_, write) in writers(slot) {
            let line = serde_json::json!({
                "slot": slot,
                "shape": name,
                "hex": encode_hex(&write(&shape(&corpus, name))),
            });
            input.push_str(&format!("{line}\n"));
        }
    }
    let script = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/oracle/map-any.mjs");
    let mut child = Command::new("node")
        .args([script, "--verify"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(input.as_bytes()).unwrap();
    let output = child.wait_with_output().unwrap();
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    let count = input.lines().count();
    assert_eq!(
        String::from_utf8(output.stdout).unwrap().trim(),
        format!(r#"{{"verified":{count}}}"#)
    );
}
