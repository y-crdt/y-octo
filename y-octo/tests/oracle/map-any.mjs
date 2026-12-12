// Plain values that Yjs 13.6.33 stores as one entry: map values, XML
// attributes and single array elements.
//   node map-any.mjs --generate  writes map-any.json
//   node map-any.mjs --check     compares map-any.json with a fresh build
//   node map-any.mjs --verify    reads JSON lines {slot, shape, hex} from
//                                stdin and checks the value Yjs reads
import assert from "node:assert/strict";
import fs from "node:fs";
import { fileURLToPath } from "node:url";
import * as Y from "yjs-13-6-33";

// Objects have a single key: Yjs writes keys in insertion order.
export const SHAPES = {
  scalar: 1,
  empty: [],
  single: [1],
  pair: [1, "two"],
  nested: [[1], [2]],
  object: { o: [1] },
  records: [{ id: "c1" }],
};

const doc = () => {
  const doc = new Y.Doc();
  doc.clientID = 1;
  return doc;
};

// Each slot writes `value` once into a fresh document.
const SLOTS = {
  map: (d, value) => d.getMap("m").set("v", value),
  nested_map: (d, value) => {
    const child = new Y.Map();
    child.set("v", value);
    d.getMap("m").set("n", child);
  },
  xml_attribute: (d, value) => {
    const element = new Y.XmlElement("p");
    d.getXmlFragment("x").push([element]);
    element.setAttribute("a", value);
  },
  new_xml_attribute: (d, value) => {
    const element = new Y.XmlElement("p");
    element.setAttribute("a", value);
    d.getXmlFragment("x").push([element]);
  },
  array_element: (d, value) => d.getArray("a").push([value]),
};

const READ = {
  map: (d) => d.getMap("m").get("v"),
  nested_map: (d) => d.getMap("m").get("n").get("v"),
  xml_attribute: (d) => d.getXmlFragment("x").get(0).getAttribute("a"),
  new_xml_attribute: (d) => d.getXmlFragment("x").get(0).getAttribute("a"),
  array_element: (d) => d.getArray("a").toJSON(),
};

const expected = (slot, value) => (slot === "array_element" ? [value] : value);

function build() {
  const cases = [];
  for (const [slot, write] of Object.entries(SLOTS)) {
    for (const [shape, value] of Object.entries(SHAPES)) {
      const d = doc();
      write(d, value);
      assert.deepEqual(
        READ[slot](d),
        expected(slot, value),
        `${slot} ${shape}`,
      );
      cases.push({
        slot,
        shape,
        hex: Buffer.from(Y.encodeStateAsUpdate(d)).toString("hex"),
      });
    }
  }
  return { yjs_version: "13.6.33", shapes: SHAPES, cases };
}

const target = fileURLToPath(new URL("./map-any.json", import.meta.url));
const args = process.argv.slice(2);
if (args.includes("--generate")) {
  fs.writeFileSync(target, JSON.stringify(build(), null, 2) + "\n");
} else if (args.includes("--check")) {
  assert.deepEqual(JSON.parse(fs.readFileSync(target, "utf8")), build());
} else if (args.includes("--verify")) {
  let count = 0;
  for (const line of fs.readFileSync(0, "utf8").trim().split("\n")) {
    const { slot, shape, hex } = JSON.parse(line);
    const d = new Y.Doc();
    Y.applyUpdate(d, Buffer.from(hex, "hex"));
    assert.deepEqual(
      READ[slot](d),
      expected(slot, SHAPES[shape]),
      `${slot} ${shape}`,
    );
    count++;
  }
  console.log(JSON.stringify({ verified: count }));
} else {
  throw new Error("Expected --generate, --check or --verify");
}
