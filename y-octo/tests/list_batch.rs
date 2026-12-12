//! Replays `oracle/list-batch.json`: an `Any::Array` inserted into an array is
//! a batch of elements, written like Yjs `array.push(values)`. An empty batch
//! writes nothing, and a binary element is its own `ContentBinary` between
//! runs of plain values.

use serde_json::Value as Json;
use y_octo::{Any, Array, DocOptions, DocSession, SessionValue, TypeTarget, YTypeKind};

type Writer = fn(&str, Vec<Any>) -> Vec<u8>;

fn doc() -> y_octo::Doc {
    DocOptions::from_identity(1, "list-batch".into()).build()
}

/// Calls `write(index, batch)` as the fixture's `op` does.
fn op_args(op: &str, batch: Vec<Any>) -> (Option<Vec<Any>>, u64, Vec<Any>) {
    let start = (op == "insert_middle").then(|| vec![Any::String("a".into()), Any::String("b".into())]);
    let index = match op {
        "push" | "insert_start" => 0,
        "insert_middle" => 1,
        _ => panic!("unknown op {op}"),
    };
    (start, index, batch)
}

fn writers() -> Vec<(&'static str, Writer)> {
    vec![
        ("Array", |op, batch| {
            let doc = doc();
            let mut array: Array = doc.get_or_create_array("a").unwrap();
            let (start, index, batch) = op_args(op, batch);
            if let Some(start) = start {
                array.push(Any::Array(start)).unwrap();
            }
            if op == "push" {
                array.push(Any::Array(batch)).unwrap();
            } else {
                array.insert(index, Any::Array(batch)).unwrap();
            }
            doc.encode_update_v1().unwrap()
        }),
        ("ArrayWrite", |op, batch| {
            let doc = doc();
            let array = doc.get_or_create_array("a").unwrap();
            let (start, index, batch) = op_args(op, batch);
            if let Some(start) = start {
                doc.transact_mut(None, |tx| tx.array(&array)?.push(Any::Array(start)))
                    .unwrap();
            }
            doc.transact_mut(None, |tx| {
                let mut array = tx.array(&array)?;
                if op == "push" {
                    array.push(Any::Array(batch))
                } else {
                    array.insert(index, Any::Array(batch))
                }
            })
            .unwrap();
            doc.encode_update_v1().unwrap()
        }),
        ("DocSession", |op, batch| {
            let mut s = DocSession::<()>::new(DocOptions::from_identity(1, "list-batch".into()), 0);
            let array: TypeTarget = s.ensure_root("a", YTypeKind::Array).unwrap().into();
            let values = |batch: Vec<Any>| batch.into_iter().map(SessionValue::Any).collect::<Vec<_>>();
            let (start, index, batch) = op_args(op, batch);
            if let Some(start) = start {
                s.array_push(&array, values(start)).unwrap();
            }
            if op == "push" {
                s.array_push(&array, values(batch)).unwrap();
            } else {
                s.array_insert(&array, index, values(batch)).unwrap();
            }
            s.encode_update_v1().unwrap()
        }),
    ]
}

/// The fixture batches hold integers, strings, arrays, objects and
/// `{"$binary": hex}` values.
fn any(value: &Json) -> Any {
    match value {
        Json::Number(n) => Any::Integer(n.as_i64().unwrap().try_into().unwrap()),
        Json::String(s) => Any::String(s.clone()),
        Json::Array(values) => Any::Array(values.iter().map(any).collect()),
        Json::Object(fields) => match fields.get("$binary") {
            Some(Json::String(hex)) => Any::Binary(decode_hex(hex)),
            _ => Any::Object(Box::new(fields.iter().map(|(k, v)| (k.clone(), any(v))).collect())),
        },
        other => panic!("unexpected batch value {other}"),
    }
}

fn batch(corpus: &Json, name: &str) -> Vec<Any> {
    corpus["batches"][name].as_array().unwrap().iter().map(any).collect()
}

fn expected(op: &str, batch: Vec<Any>) -> Vec<Any> {
    if op == "insert_middle" {
        let mut values = vec![Any::String("a".into())];
        values.extend(batch);
        values.push(Any::String("b".into()));
        values
    } else {
        batch
    }
}

fn read(update: &[u8]) -> Vec<Any> {
    let doc = y_octo::Doc::try_from_binary_v1(update).unwrap();
    let array = doc.get_or_create_array("a").unwrap();
    array.iter().map(|v| v.to_any().unwrap()).collect()
}

fn corpus() -> Json {
    serde_json::from_str(include_str!("oracle/list-batch.json")).unwrap()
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

fn cases(corpus: &Json) -> impl Iterator<Item = (&str, &str, Vec<u8>)> {
    corpus["cases"].as_array().unwrap().iter().map(|case| {
        (
            case["op"].as_str().unwrap(),
            case["batch"].as_str().unwrap(),
            decode_hex(case["hex"].as_str().unwrap()),
        )
    })
}

#[test]
fn writes_match_yjs_bytes() {
    let corpus = corpus();
    let mut mismatches = Vec::new();
    for (op, name, yjs) in cases(&corpus) {
        for (writer, write) in writers() {
            let values = batch(&corpus, name);
            let Ok(native) = std::panic::catch_unwind(|| write(op, values)) else {
                mismatches.push(format!("{op} {name} {writer}: the write failed"));
                continue;
            };
            if native != yjs {
                mismatches.push(format!(
                    "{op} {name} {writer}: {} reads {:?}, Yjs {}",
                    encode_hex(&native),
                    read(&native),
                    encode_hex(&yjs)
                ));
            }
        }
    }
    assert!(mismatches.is_empty(), "{}", mismatches.join("\n"));
}

#[test]
fn reads_yjs_batches() {
    let corpus = corpus();
    for (op, name, yjs) in cases(&corpus) {
        assert_eq!(read(&yjs), expected(op, batch(&corpus, name)), "{op} {name}");
    }
}

/// Earlier releases wrote a binary batch element inside the `ContentAny` of
/// its run. Such an item still reads as the same elements.
#[test]
fn reads_binary_inside_content_any() {
    // root array `a`: ContentAny [1, Binary [0x41]], written by y-octo 708b599
    let update = decode_hex("0101010008010161027d0174014100");
    assert_eq!(read(&update), vec![Any::Integer(1), Any::Binary(vec![0x41])]);
}

/// Yjs 13.6.33 reads what each writer encodes.
#[test]
#[ignore = "requires Node.js and the pinned oracle packages"]
fn online_yjs_reads_native_batches() {
    use std::{
        io::Write,
        process::{Command, Stdio},
    };
    let corpus = corpus();
    let mut input = String::new();
    for (op, name, _) in cases(&corpus) {
        for (_, write) in writers() {
            let line = serde_json::json!({
                "op": op,
                "batch": name,
                "hex": encode_hex(&write(op, batch(&corpus, name))),
            });
            input.push_str(&format!("{line}\n"));
        }
    }
    let script = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/oracle/list-batch.mjs");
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
