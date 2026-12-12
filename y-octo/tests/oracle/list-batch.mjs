// Batches of plain values inserted into a Y.Array by Yjs 13.6.33.
//   node list-batch.mjs --generate  writes list-batch.json
//   node list-batch.mjs --check     compares list-batch.json with a fresh build
//   node list-batch.mjs --verify    reads JSON lines {op, batch, hex} from
//                                   stdin and checks the array Yjs reads
// A value {"$binary": "<hex>"} in a batch is a Uint8Array.
import assert from "node:assert/strict";
import fs from "node:fs";
import { fileURLToPath } from "node:url";
import * as Y from "yjs-13-6-33";

const binary = (hex) => ({ $binary: hex });

export const BATCHES = {
  empty: [],
  empty_array: [[]],
  binary: [binary("41")],
  value_binary: [1, binary("41")],
  value_binary_value: [1, binary("41"), "x"],
  binaries: [binary("41"), binary("4243")],
  values: [1, "two", [3], { o: 1 }],
};

const value = (v) =>
  v !== null && typeof v === "object" && "$binary" in v
    ? Uint8Array.from(Buffer.from(v.$binary, "hex"))
    : v;

// Each op writes the batch into the root array `a` of a fresh document.
const OPS = {
  push: (a, batch) => a.push(batch),
  insert_start: (a, batch) => a.insert(0, batch),
  insert_middle: (a, batch) => {
    a.push(["a", "b"]);
    a.insert(1, batch);
  },
};

const expected = (op, batch) =>
  op === "insert_middle" ? ["a", ...batch, "b"] : batch;

function build() {
  const cases = [];
  for (const op of Object.keys(OPS)) {
    for (const [name, batch] of Object.entries(BATCHES)) {
      const d = new Y.Doc();
      d.clientID = 1;
      OPS[op](d.getArray("a"), batch.map(value));
      assert.deepEqual(
        d.getArray("a").toArray(),
        expected(op, batch.map(value)),
        `${op} ${name}`,
      );
      cases.push({
        op,
        batch: name,
        hex: Buffer.from(Y.encodeStateAsUpdate(d)).toString("hex"),
      });
    }
  }
  return { yjs_version: "13.6.33", batches: BATCHES, cases };
}

const target = fileURLToPath(new URL("./list-batch.json", import.meta.url));
const args = process.argv.slice(2);
if (args.includes("--generate")) {
  fs.writeFileSync(target, JSON.stringify(build(), null, 2) + "\n");
} else if (args.includes("--check")) {
  assert.deepEqual(JSON.parse(fs.readFileSync(target, "utf8")), build());
} else if (args.includes("--verify")) {
  let count = 0;
  for (const line of fs.readFileSync(0, "utf8").trim().split("\n")) {
    const { op, batch, hex } = JSON.parse(line);
    const d = new Y.Doc();
    Y.applyUpdate(d, Buffer.from(hex, "hex"));
    assert.deepEqual(
      d.getArray("a").toArray(),
      expected(op, BATCHES[batch].map(value)),
      `${op} ${batch}`,
    );
    count++;
  }
  console.log(JSON.stringify({ verified: count }));
} else {
  throw new Error("Expected --generate, --check or --verify");
}
