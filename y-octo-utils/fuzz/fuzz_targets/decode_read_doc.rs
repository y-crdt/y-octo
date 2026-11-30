#![no_main]

use libfuzzer_sys::fuzz_target;
use y_octo::{Doc, ReadDoc, ReadLimits, ReadValue, merge_updates_v1_with_limits};

/// Values visited per document, so deep or wide documents cannot time out.
const MAX_VISITS: usize = 4_096;

/// Reads every value reachable from the roots; the read API must never panic
/// on whatever a decoded snapshot contains.
fn project(doc: &ReadDoc) {
    let mut pending = Vec::new();
    for name in doc.root_names() {
        if let Some(map) = doc.map(name) {
            pending.push(ReadValue::Map(map));
        }
        if let Some(array) = doc.array(name) {
            pending.push(ReadValue::Array(array));
        }
        if let Some(text) = doc.text(name) {
            pending.push(ReadValue::Text(text));
        }
    }

    let mut visits = 0;
    while let Some(value) = pending.pop() {
        visits += 1;
        if visits > MAX_VISITS {
            return;
        }
        match value {
            ReadValue::Any(any) => {
                let _ = any.to_owned();
            }
            ReadValue::Map(map) => {
                let _ = map.len();
                for (key, value) in map.iter() {
                    let _ = map.get(key);
                    pending.push(value);
                }
            }
            ReadValue::Array(array) => {
                let _ = array.len();
                pending.extend(array.iter());
            }
            ReadValue::Text(text) => {
                let _ = text.to_string();
                let _ = text.runs().count();
            }
            ReadValue::Xml { map, array, .. } => {
                pending.push(ReadValue::Map(map));
                pending.push(ReadValue::Array(array));
            }
            ReadValue::Doc { options, .. } => {
                let _ = options.to_owned();
            }
        }
    }
}

fuzz_target!(|data: &[u8]| {
    let limits = ReadLimits {
        max_input_bytes: 1 << 20,
        max_structs: 10_000,
        max_clients: 1_000,
        max_collection_entries: 50_000,
        max_any_depth: 32,
        max_content_bytes: 1 << 20,
    };
    if data.len() > limits.max_input_bytes {
        return;
    }
    let full = ReadDoc::from_full_update_v1_with_limits(data, limits.clone());
    if let Ok(doc) = &full {
        assert!(!doc.is_incomplete());
        project(doc);
    }
    let partial = ReadDoc::from_update_v1_with_limits(data, limits.clone());
    assert!(!matches!(partial, Err(y_octo::ReadError::IncompleteSnapshot(_))));
    if let Ok(doc) = &partial {
        project(doc);
        if full.is_ok() {
            assert!(!doc.is_incomplete());
        }
        if doc.is_incomplete() {
            assert!(full.is_err());
        }
    }
    let _ = merge_updates_v1_with_limits([data], &limits);
    if data.len() >= 4 {
        let split1 = 1 + (usize::from(data[0]) % (data.len() - 2));
        let rest = &data[split1..];
        let split2 = usize::from(data[0] >> 4) % (rest.len() + 1);
        if split2 > 0 && split2 < rest.len() {
            let _ = merge_updates_v1_with_limits([&data[..split1], &rest[..split2], &rest[split2..]], &limits);
        } else {
            let _ = merge_updates_v1_with_limits([&data[..split1], rest], &limits);
        }
    }
    let _ = Doc::try_from_binary_v1_with_limits(data, &limits);
});
