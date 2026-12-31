'use strict';

/**
 * Stateful model-based refinement testing (`fast-check` `fc.commands` + `fc.modelRun`)
 * driving arbitrary interleaved mutation sequences against both:
 *   - Model: verified Dafny `E4XHeap` / `E4XHeapOps` / `E4XHeapMut` / `E4XHeapSetName`
 *   - Real SUT: handwritten DOM `@e5x/runtime` (`XML`, `XMLList`, `edit.js`, `nsops.js`)
 *
 * Covers multi-depth trees (depth 0..3+), moving already-attached nodes,
 * multi-item XMLList payloads (including attribute-to-text conversion),
 * attribute-targeted setName/setNamespace with parent [[AddInScopeNamespace]],
 * multi-hop ancestor cycle guards, namespace() lookups, and chained
 * multi-level targeted XMLList write-through (ListResolve/ListPut/ListDelete).
 *
 * After EVERY command in EVERY generated sequence, the harness asserts full
 * canonical tree isomorphism (kinds, names, URIs, text, attributes, children,
 * local in-scope namespaces, and bidirectional parent links) between the
 * Dafny heap store and the live DOM + WeakMaps.
 *
 * Run with deeper sequences locally via:
 *   PBT_RUNS=250 npm run oracle:pbt
 */

const { describe, it, before } = require('node:test');
const assert = require('node:assert/strict');
const fc = require('fast-check');
const { parseHTML, DOMParser } = require('linkedom');

const oracle = require('../e4x-core.js');
const h = require('./helpers');
const abs = require('./abstraction');

const {
  XML, XMLList, QName, Namespace,
  setOwnerDocument, setDOMParser, setDefaultNamespace
} = require('../../packages/runtime/src/node');
const edit = require('../../packages/runtime/src/edit');
const { setNameUri, attributeUri } = require('../../packages/runtime/src/nameuri');

const {
  _dafny, E4XTypes, E4XNames, E4XHeap, E4XHeapMut, E4XHeapSetName
} = oracle;

const Hd = E4XHeap.__default;
const Hm = E4XHeapMut.__default;
const Hsn = E4XHeapSetName.__default;
const H = E4XHeap;

const { ds, bn, num, none, some, uriOpt, pbtOptions } = abs;

let document;

before(() => {
  ({ document } = parseHTML('<!DOCTYPE html><html></html>'));
  setOwnerDocument(document);
  setDOMParser(DOMParser);
});

/**
 * Canonicalise unordered sets per XML 1.0 §3.1 (attributes) and ECMA-357 §9.1.1
 * ([[InScopeNamespaces]]):
 * - attributes sorted by (uri, localName), because linkedom inserts new
 *   attributes in LIFO order via setAttribute.
 * - inScopeNamespaces deduplicated by prefix (keeping the last/active binding,
 *   since Dafny's seq-encoded AddInScopeNamespace appends duplicate identical
 *   (prefix, uri) entries) and sorted by prefix.
 * Child order, URIs, kinds, values, and parent links remain strictly ordered.
 */
function canonicalNsSet(nss) {
  const byPrefix = new Map();
  for (const ns of nss) {
    byPrefix.set(ns.prefix ?? '', { uri: ns.uri, prefix: ns.prefix });
  }
  return [...byPrefix.values()].sort((a, b) =>
    `${a.prefix ?? ''}\0${a.uri}`.localeCompare(`${b.prefix ?? ''}\0${b.uri}`)
  );
}

function canonicalForHeapCompare(node) {
  return {
    ...node,
    attributes: [...node.attributes]
      .map(canonicalForHeapCompare)
      .sort((a, b) =>
        `${a.name?.uri ?? ''}\0${a.name?.localName ?? ''}`.localeCompare(
          `${b.name?.uri ?? ''}\0${b.name?.localName ?? ''}`
        )
      ),
    inScopeNamespaces: canonicalNsSet(node.inScopeNamespaces),
    children: node.children.map(canonicalForHeapCompare)
  };
}

function assertHeapIsomorphic(model, real, label) {
  const dTree = canonicalForHeapCompare(abs.abstractDafnyHeapTree(model.store, model.rootId));
  const rTree = canonicalForHeapCompare(abs.abstractRuntimeHeapTree(real.rootXml));
  assert.deepStrictEqual(rTree, dTree, `Heap divergence after ${label}`);
}

function makeFreshElement(localName, uri) {
  const el = document.createElement(localName);
  setNameUri(el, uri);
  return new XML(el);
}

function makeDetachedAttr(localName, uri, value) {
  const a = document.createAttribute(localName);
  a.value = value;
  setNameUri(a, uri);
  return new XML(a);
}

/**
 * Recursively collect all live element targets (at any depth) in matched
 * pre-order traversal as `{ id, xml, depth, parentId, parentXml, isRoot }`.
 */
function liveElementTargets(model, real) {
  const out = [];
  function walk(id, xml, depth, parentId, parentXml) {
    out.push({ id, xml, depth, parentId, parentXml, isRoot: parentId === null });
    const dKids = model.store[num(id)].childIds;
    const rKids = xml.children().toArray();
    assert.strictEqual(rKids.length, dKids.length, 'Child count desync before command');
    for (let i = 0; i < dKids.length; i++) {
      const cid = dKids[i];
      if (model.store[num(cid)].kind.is_Element) {
        walk(cid, rKids[i], depth + 1, id, xml);
      }
    }
  }
  walk(model.rootId, real.rootXml, 0, null, null);
  return out;
}

/**
 * Recursively collect all live non-root child nodes (elements AND text nodes)
 * at any depth for move/copy commands.
 */
function liveChildNodeTargets(model, real) {
  const out = [];
  function walk(id, xml, depth) {
    const dKids = model.store[num(id)].childIds;
    const rKids = xml.children().toArray();
    assert.strictEqual(rKids.length, dKids.length, 'Child count desync before command');
    for (let i = 0; i < dKids.length; i++) {
      const cid = dKids[i];
      const slot = model.store[num(cid)];
      out.push({ id: cid, xml: rKids[i], depth: depth + 1, kind: slot.kind });
      if (slot.kind.is_Element) {
        walk(cid, rKids[i], depth + 1);
      }
    }
  }
  walk(model.rootId, real.rootXml, 0);
  return out;
}

/**
 * Collect all live attribute nodes across all elements in the tree, matching
 * each Dafny attribute slot to its runtime Attr XML wrapper by (localName, uri)
 * since linkedom stores attributes in LIFO order.
 */
function liveAttributeTargets(model, real) {
  const out = [];
  for (const el of liveElementTargets(model, real)) {
    const dAttrIds = model.store[num(el.id)].attributeIds;
    const rAttrs = el.xml.attributes().toArray();
    for (const aid of dAttrIds) {
      const aSlot = model.store[num(aid)];
      const ln = h.dafnyStr(aSlot.name.value.localName);
      const u = h.dafnyStringOption(aSlot.name.value.uri);
      const match = rAttrs.find(
        ra => (ra.domNode.localName || ra.domNode.name) === ln && attributeUri(ra.domNode) === u
      );
      if (match) {
        out.push({ parentId: el.id, parentXml: el.xml, attrId: aid, attrXml: match });
      }
    }
  }
  return out;
}

// ── Mutation Commands ────────────────────────────────────────────────────────

class AppendChildElementCmd {
  constructor(targetSelector, localName, uri) {
    this.targetSelector = targetSelector;
    this.localName = localName;
    this.uri = uri;
  }
  check(m) {
    return m.store.length < 48;
  }
  run(m, r) {
    const targets = liveElementTargets(m, r);
    const target = targets[this.targetSelector % targets.length];
    if (target.depth >= 3) return;

    const [s1, newId] = Hd.AddElement(m.store, uriOpt(this.uri), ds(this.localName));
    const out = Hm.AppendChild(s1, target.id, H.HValue.create_VXml(newId));
    assert.strictEqual(out.is_CallStore, true);
    m.store = out.store;

    target.xml.appendChild(makeFreshElement(this.localName, this.uri));
    assertHeapIsomorphic(m, r, this.toString());
  }
  toString() {
    return `AppendChildElement(${this.targetSelector}, <${this.localName} uri=${JSON.stringify(this.uri)}>)`;
  }
}

class AppendChildTextCmd {
  constructor(targetSelector, text) {
    this.targetSelector = targetSelector;
    this.text = text;
  }
  check(m) {
    return m.store.length < 48;
  }
  run(m, r) {
    const targets = liveElementTargets(m, r);
    const target = targets[this.targetSelector % targets.length];

    const out = Hm.AppendChild(m.store, target.id, H.HValue.create_VString(ds(this.text)));
    assert.strictEqual(out.is_CallStore, true);
    m.store = out.store;

    target.xml.appendChild(this.text);
    assertHeapIsomorphic(m, r, this.toString());
  }
  toString() {
    return `AppendChildText(${this.targetSelector}, ${JSON.stringify(this.text)})`;
  }
}

class PrependChildElementCmd {
  constructor(targetSelector, localName, uri) {
    this.targetSelector = targetSelector;
    this.localName = localName;
    this.uri = uri;
  }
  check(m) {
    return m.store.length < 48;
  }
  run(m, r) {
    const targets = liveElementTargets(m, r);
    const target = targets[this.targetSelector % targets.length];
    if (target.depth >= 3) return;

    const [s1, newId] = Hd.AddElement(m.store, uriOpt(this.uri), ds(this.localName));
    const out = Hm.PrependChild(s1, target.id, H.HValue.create_VXml(newId));
    assert.strictEqual(out.is_CallStore, true);
    m.store = out.store;

    target.xml.prependChild(makeFreshElement(this.localName, this.uri));
    assertHeapIsomorphic(m, r, this.toString());
  }
  toString() {
    return `PrependChildElement(${this.targetSelector}, <${this.localName}>)`;
  }
}

class InsertChildBeforeCmd {
  constructor(targetSelector, refSelector, useNull, localName, uri) {
    this.targetSelector = targetSelector;
    this.refSelector = refSelector;
    this.useNull = useNull;
    this.localName = localName;
    this.uri = uri;
  }
  check(m) {
    return m.store.length < 48;
  }
  run(m, r) {
    const targets = liveElementTargets(m, r);
    const target = targets[this.targetSelector % targets.length];
    if (target.depth >= 3) return;

    const dKids = m.store[num(target.id)].childIds;
    const rKids = target.xml.children().toArray();
    const [s1, newId] = Hd.AddElement(m.store, uriOpt(this.uri), ds(this.localName));

    let dRef = none();
    let rRef = null;
    if (!this.useNull && dKids.length > 0) {
      const idx = this.refSelector % dKids.length;
      dRef = some(dKids[idx]);
      rRef = rKids[idx];
    }

    const out = Hm.InsertChildBefore(s1, target.id, dRef, H.HValue.create_VXml(newId));
    assert.strictEqual(out.is_CallStore, true);
    m.store = out.store;

    target.xml.insertChildBefore(rRef, makeFreshElement(this.localName, this.uri));
    assertHeapIsomorphic(m, r, this.toString());
  }
  toString() {
    return `InsertChildBefore(t=${this.targetSelector}, null=${this.useNull}, ref=${this.refSelector}, <${this.localName}>)`;
  }
}

class InsertChildAfterCmd {
  constructor(targetSelector, refSelector, useNull, localName, uri) {
    this.targetSelector = targetSelector;
    this.refSelector = refSelector;
    this.useNull = useNull;
    this.localName = localName;
    this.uri = uri;
  }
  check(m) {
    return m.store.length < 48;
  }
  run(m, r) {
    const targets = liveElementTargets(m, r);
    const target = targets[this.targetSelector % targets.length];
    if (target.depth >= 3) return;

    const dKids = m.store[num(target.id)].childIds;
    const rKids = target.xml.children().toArray();
    const [s1, newId] = Hd.AddElement(m.store, uriOpt(this.uri), ds(this.localName));

    let dRef = none();
    let rRef = null;
    if (!this.useNull && dKids.length > 0) {
      const idx = this.refSelector % dKids.length;
      dRef = some(dKids[idx]);
      rRef = rKids[idx];
    }

    const out = Hm.InsertChildAfter(s1, target.id, dRef, H.HValue.create_VXml(newId));
    assert.strictEqual(out.is_CallStore, true);
    m.store = out.store;

    target.xml.insertChildAfter(rRef, makeFreshElement(this.localName, this.uri));
    assertHeapIsomorphic(m, r, this.toString());
  }
  toString() {
    return `InsertChildAfter(t=${this.targetSelector}, null=${this.useNull}, ref=${this.refSelector}, <${this.localName}>)`;
  }
}

/**
 * Move (append/prepend/insertBefore) or deep-copy (putXml) an already-attached
 * node from anywhere in the tree into another non-descendant element.
 */
class MoveOrCopyAttachedNodeCmd {
  constructor(srcSelector, dstSelector, op, propName) {
    this.srcSelector = srcSelector;
    this.dstSelector = dstSelector;
    this.op = op;
    this.propName = propName;
  }
  check(m) {
    return m.store.length < 48 && m.store[num(m.rootId)].childIds.length > 0;
  }
  run(m, r) {
    const srcs = liveChildNodeTargets(m, r);
    if (srcs.length === 0) return;
    const src = srcs[this.srcSelector % srcs.length];
    const dsts = liveElementTargets(m, r).filter(
      d => num(d.id) !== num(src.id) && !Hd.IsSelfOrAncestor(m.store, src.id, d.id)
    );
    if (dsts.length === 0) return;
    const dst = dsts[this.dstSelector % dsts.length];

    if (this.op === 'append') {
      const out = Hm.AppendChild(m.store, dst.id, H.HValue.create_VXml(src.id));
      assert.strictEqual(out.is_CallStore, true);
      m.store = out.store;
      dst.xml.appendChild(src.xml);
    } else if (this.op === 'prepend') {
      const out = Hm.PrependChild(m.store, dst.id, H.HValue.create_VXml(src.id));
      assert.strictEqual(out.is_CallStore, true);
      m.store = out.store;
      dst.xml.prependChild(src.xml);
    } else if (this.op === 'put') {
      // [[Put]] deep-copies an XML value (preserving src at its original parent)
      setDefaultNamespace(m.defaultNs);
      try {
        const key = E4XTypes.XMLPropertyKey.create_ChildQuery(ds(this.propName), some(ds(m.defaultNs)));
        const out = Hm.XmlPut(m.store, dst.id, key, H.HValue.create_VXml(src.id), ds(m.defaultNs));
        assert.strictEqual(out.is_PutStore, true);
        m.store = out.store;
        edit.putXml(dst.xml, new QName(m.defaultNs, this.propName), src.xml);
      } finally {
        setDefaultNamespace('');
      }
    }
    assertHeapIsomorphic(m, r, this.toString());
  }
  toString() {
    return `MoveOrCopyAttachedNode(src=${this.srcSelector}, dst=${this.dstSelector}, op=${this.op})`;
  }
}

/**
 * Pass a multi-item XMLList containing an attribute (which converts to text per
 * §9.1.1.11 / §9.1.1.12 step 6), a text node, and an element into mutators.
 */
class XmlListPayloadCmd {
  constructor(targetSelector, op, attrVal, elemName, elemUri) {
    this.targetSelector = targetSelector;
    this.op = op;
    this.attrVal = attrVal;
    this.elemName = elemName;
    this.elemUri = elemUri;
  }
  check(m) {
    return m.store.length < 44;
  }
  run(m, r) {
    const targets = liveElementTargets(m, r);
    const target = targets[this.targetSelector % targets.length];
    if (target.depth >= 3) return;

    let s = m.store;
    let aId, eId;
    [s, aId] = Hd.AddAttribute(s, some(ds('')), ds('k'), ds(this.attrVal));
    [s, eId] = Hd.AddElement(s, uriOpt(this.elemUri), ds(this.elemName));
    const dList = H.HList.create_HList(
      _dafny.Seq.of(aId, eId),
      H.HTarget.create_TargetNone(),
      H.HProp.create_PropNone()
    );
    const dVal = H.HValue.create_VList(dList);
    const rList = new XMLList([
      makeDetachedAttr('k', '', this.attrVal),
      makeFreshElement(this.elemName, this.elemUri)
    ]);

    if (this.op === 'append') {
      const out = Hm.AppendChild(s, target.id, dVal);
      assert.strictEqual(out.is_CallStore, true);
      m.store = out.store;
      target.xml.appendChild(rList);
    } else if (this.op === 'prepend') {
      const out = Hm.PrependChild(s, target.id, dVal);
      assert.strictEqual(out.is_CallStore, true);
      m.store = out.store;
      target.xml.prependChild(rList);
    } else if (this.op === 'setChildren') {
      const out = Hm.SetChildren(s, target.id, dVal, ds(m.defaultNs));
      assert.strictEqual(out.is_CallStore, true);
      m.store = out.store;
      target.xml.setChildren(rList);
    } else if (this.op === 'replace0' && s[num(target.id)].childIds.length > 0) {
      const out = Hm.ReplaceCall(s, target.id, E4XTypes.XMLPropertyKey.create_NumericKey(bn(0)), dVal);
      assert.strictEqual(out.is_CallStore, true);
      m.store = out.store;
      target.xml.replace(0, rList);
    } else {
      return;
    }
    assertHeapIsomorphic(m, r, this.toString());
  }
  toString() {
    return `XmlListPayload(t=${this.targetSelector}, op=${this.op}, attr=${JSON.stringify(this.attrVal)}, <${this.elemName}>)`;
  }
}

class RemoveChildAtCmd {
  constructor(targetSelector, indexSelector) {
    this.targetSelector = targetSelector;
    this.indexSelector = indexSelector;
  }
  check(m) {
    return m.store[num(m.rootId)].childIds.length > 0;
  }
  run(m, r) {
    const withKids = liveElementTargets(m, r).filter(t => m.store[num(t.id)].childIds.length > 0);
    if (withKids.length === 0) return;
    const target = withKids[this.targetSelector % withKids.length];
    const len = m.store[num(target.id)].childIds.length;
    const idx = this.indexSelector % len;
    const removedId = m.store[num(target.id)].childIds[idx];

    const out = Hm.XmlDeleteByIndex(m.store, target.id, bn(idx));
    assert.strictEqual(out.is_DeleteStore, true);
    m.store = out.store;
    assert.strictEqual(m.store[num(removedId)].parent.$tag, 0);

    const removed = target.xml.removeChildAt(idx);
    assert.strictEqual(removed.domNode.parentNode, null);
    assertHeapIsomorphic(m, r, this.toString());
  }
  toString() {
    return `RemoveChildAt(t=${this.targetSelector}, i=${this.indexSelector})`;
  }
}

class ReplaceByIndexCmd {
  constructor(targetSelector, indexSelector, text) {
    this.targetSelector = targetSelector;
    this.indexSelector = indexSelector;
    this.text = text;
  }
  check(m) {
    return m.store[num(m.rootId)].childIds.length > 0 && m.store.length < 48;
  }
  run(m, r) {
    const withKids = liveElementTargets(m, r).filter(t => m.store[num(t.id)].childIds.length > 0);
    if (withKids.length === 0) return;
    const target = withKids[this.targetSelector % withKids.length];
    const len = m.store[num(target.id)].childIds.length;
    const idx = this.indexSelector % len;

    const out = Hm.ReplaceCall(
      m.store,
      target.id,
      E4XTypes.XMLPropertyKey.create_NumericKey(bn(idx)),
      H.HValue.create_VString(ds(this.text))
    );
    assert.strictEqual(out.is_CallStore, true);
    m.store = out.store;

    target.xml.replace(idx, this.text);
    assertHeapIsomorphic(m, r, this.toString());
  }
  toString() {
    return `ReplaceByIndex(t=${this.targetSelector}, i=${this.indexSelector}, ${JSON.stringify(this.text)})`;
  }
}

class ReplaceByNameCmd {
  constructor(targetSelector, localName, text) {
    this.targetSelector = targetSelector;
    this.localName = localName;
    this.text = text;
  }
  check(m) {
    return m.store.length < 48;
  }
  run(m, r) {
    const targets = liveElementTargets(m, r);
    const target = targets[this.targetSelector % targets.length];
    setDefaultNamespace(m.defaultNs);
    try {
      const out = Hm.ReplaceByString(
        m.store,
        target.id,
        ds(this.localName),
        H.HValue.create_VString(ds(this.text)),
        ds(m.defaultNs)
      );
      assert.strictEqual(out.is_CallStore, true);
      m.store = out.store;

      target.xml.replace(this.localName, this.text);
      assertHeapIsomorphic(m, r, this.toString());
    } finally {
      setDefaultNamespace('');
    }
  }
  toString() {
    return `ReplaceByName(t=${this.targetSelector}, ${JSON.stringify(this.localName)}, ${JSON.stringify(this.text)})`;
  }
}

class PutChildTextCmd {
  constructor(targetSelector, localName, text) {
    this.targetSelector = targetSelector;
    this.localName = localName;
    this.text = text;
  }
  check(m) {
    return m.store.length < 48;
  }
  run(m, r) {
    const targets = liveElementTargets(m, r);
    const target = targets[this.targetSelector % targets.length];
    if (target.depth >= 3) return;
    setDefaultNamespace(m.defaultNs);
    try {
      const key = E4XTypes.XMLPropertyKey.create_ChildQuery(ds(this.localName), some(ds(m.defaultNs)));
      const out = Hm.XmlPut(
        m.store,
        target.id,
        key,
        H.HValue.create_VString(ds(this.text)),
        ds(m.defaultNs)
      );
      assert.strictEqual(out.is_PutStore, true);
      m.store = out.store;

      edit.putXml(target.xml, new QName(m.defaultNs, this.localName), this.text);
      assertHeapIsomorphic(m, r, this.toString());
    } finally {
      setDefaultNamespace('');
    }
  }
  toString() {
    return `PutChildText(t=${this.targetSelector}, ${this.localName}, ${JSON.stringify(this.text)})`;
  }
}

class PutAttrCmd {
  constructor(targetSelector, attrName, val) {
    this.targetSelector = targetSelector;
    this.attrName = attrName;
    this.val = val;
  }
  check(m) {
    return m.store.length < 48;
  }
  run(m, r) {
    const targets = liveElementTargets(m, r);
    const target = targets[this.targetSelector % targets.length];
    const key = E4XTypes.XMLPropertyKey.create_AttrQuery(ds(this.attrName), some(ds('')));
    const out = Hm.XmlPut(m.store, target.id, key, H.HValue.create_VString(ds(this.val)), ds(m.defaultNs));
    assert.strictEqual(out.is_PutStore, true);
    m.store = out.store;

    edit.putXml(target.xml, '@' + this.attrName, this.val);
    assertHeapIsomorphic(m, r, this.toString());
  }
  toString() {
    return `PutAttr(t=${this.targetSelector}, @${this.attrName}, ${JSON.stringify(this.val)})`;
  }
}

class DeleteChildCmd {
  constructor(targetSelector, localName) {
    this.targetSelector = targetSelector;
    this.localName = localName;
  }
  check() {
    return true;
  }
  run(m, r) {
    const targets = liveElementTargets(m, r);
    const target = targets[this.targetSelector % targets.length];
    const key = E4XTypes.XMLPropertyKey.create_ChildQuery(ds(this.localName), some(ds(m.defaultNs)));
    const out = Hm.XmlDelete(m.store, target.id, key);
    assert.strictEqual(out.is_DeleteStore, true);
    m.store = out.store;

    edit.deleteXml(target.xml, new QName(m.defaultNs, this.localName));
    assertHeapIsomorphic(m, r, this.toString());
  }
  toString() {
    return `DeleteChild(t=${this.targetSelector}, ${this.localName})`;
  }
}

class DeleteAttrCmd {
  constructor(targetSelector, attrName) {
    this.targetSelector = targetSelector;
    this.attrName = attrName;
  }
  check() {
    return true;
  }
  run(m, r) {
    const targets = liveElementTargets(m, r);
    const target = targets[this.targetSelector % targets.length];
    const key = E4XTypes.XMLPropertyKey.create_AttrQuery(ds(this.attrName), some(ds('')));
    const out = Hm.XmlDelete(m.store, target.id, key);
    assert.strictEqual(out.is_DeleteStore, true);
    m.store = out.store;

    edit.deleteXml(target.xml, '@' + this.attrName);
    assertHeapIsomorphic(m, r, this.toString());
  }
  toString() {
    return `DeleteAttr(t=${this.targetSelector}, @${this.attrName})`;
  }
}

class SetChildrenCmd {
  constructor(targetSelector, text) {
    this.targetSelector = targetSelector;
    this.text = text;
  }
  check(m) {
    return m.store.length < 48;
  }
  run(m, r) {
    const targets = liveElementTargets(m, r);
    const target = targets[this.targetSelector % targets.length];
    const out = Hm.SetChildren(m.store, target.id, H.HValue.create_VString(ds(this.text)), ds(m.defaultNs));
    assert.strictEqual(out.is_CallStore, true);
    m.store = out.store;

    target.xml.setChildren(this.text);
    assertHeapIsomorphic(m, r, this.toString());
  }
  toString() {
    return `SetChildren(t=${this.targetSelector}, ${JSON.stringify(this.text)})`;
  }
}

class AddNamespaceCmd {
  constructor(targetSelector, prefix, uri) {
    this.targetSelector = targetSelector;
    this.prefix = prefix;
    this.uri = uri;
  }
  check() {
    return true;
  }
  run(m, r) {
    const targets = liveElementTargets(m, r);
    const target = targets[this.targetSelector % targets.length];

    const dNs = E4XTypes.Namespace.create_Namespace(ds(this.uri), some(ds(this.prefix)));
    m.store = Hm.HeapAddInScope(m.store, target.id, dNs);
    target.xml.addNamespace(new Namespace(this.prefix, this.uri));
    assertHeapIsomorphic(m, r, this.toString());
  }
  toString() {
    return `AddNamespace(${this.targetSelector}, ${this.prefix}=${this.uri})`;
  }
}

class SetNamespaceCmd {
  constructor(targetSelector, prefix, uri) {
    this.targetSelector = targetSelector;
    this.prefix = prefix;
    this.uri = uri;
  }
  check() {
    return true;
  }
  run(m, r) {
    const targets = liveElementTargets(m, r);
    const target = targets[this.targetSelector % targets.length];

    const dNs = E4XTypes.Namespace.create_Namespace(ds(this.uri), some(ds(this.prefix)));
    m.store = Hsn.HeapSetNamespace(m.store, target.id, dNs);
    target.xml.setNamespace(new Namespace(this.prefix, this.uri));
    assertHeapIsomorphic(m, r, this.toString());
  }
  toString() {
    return `SetNamespace(${this.targetSelector}, ${this.prefix}=${this.uri})`;
  }
}

class SetNameCmd {
  constructor(targetSelector, localName, uri) {
    this.targetSelector = targetSelector;
    this.localName = localName;
    this.uri = uri;
  }
  check() {
    return true;
  }
  run(m, r) {
    const targets = liveElementTargets(m, r);
    const target = targets[this.targetSelector % targets.length];

    const dQn = E4XTypes.QName.create_QName(some(ds(this.uri)), ds(this.localName));
    const dSrc = E4XNames.SetNameSource.create_SetNameOfQName(dQn);
    m.store = Hsn.HeapSetName(m.store, target.id, dSrc, _dafny.Seq.of());
    target.xml.setName(new QName(this.uri, this.localName));
    assertHeapIsomorphic(m, r, this.toString());
  }
  toString() {
    return `SetName(${this.targetSelector}, {${this.uri}}${this.localName})`;
  }
}

/**
 * Attribute-targeted setNamespace (§13.4.4.36 step 4.b):
 * updates the attribute's URI and calls [[AddInScopeNamespace]] on its parent.
 */
class SetNamespaceOnAttrCmd {
  constructor(attrSelector, prefix, uri) {
    this.attrSelector = attrSelector;
    this.prefix = prefix;
    this.uri = uri;
  }
  check() {
    return true;
  }
  run(m, r) {
    const attrs = liveAttributeTargets(m, r);
    if (attrs.length === 0) return;
    const target = attrs[this.attrSelector % attrs.length];

    const dNs = E4XTypes.Namespace.create_Namespace(ds(this.uri), some(ds(this.prefix)));
    m.store = Hsn.HeapSetNamespace(m.store, target.attrId, dNs);
    target.attrXml.setNamespace(new Namespace(this.prefix, this.uri));
    assertHeapIsomorphic(m, r, this.toString());
  }
  toString() {
    return `SetNamespaceOnAttr(${this.attrSelector}, ${this.prefix}=${this.uri})`;
  }
}

/**
 * Attribute-targeted setName (§13.4.4.35 step 7.b):
 * updates the attribute's QName (keeping localName distinct from sibling attrs
 * on the same DOM element) and calls [[AddInScopeNamespace]] on its parent.
 */
class SetNameOnAttrCmd {
  constructor(attrSelector, localName, uri) {
    this.attrSelector = attrSelector;
    this.localName = localName;
    this.uri = uri;
  }
  check() {
    return true;
  }
  run(m, r) {
    const attrs = liveAttributeTargets(m, r);
    if (attrs.length === 0) return;
    const target = attrs[this.attrSelector % attrs.length];

    // Avoid colliding with a distinct sibling attribute sharing the same localName
    const curLocal = h.dafnyStr(m.store[num(target.attrId)].name.value.localName);
    const siblings = m.store[num(target.parentId)].attributeIds.map(aid =>
      h.dafnyStr(m.store[num(aid)].name.value.localName)
    );
    if (this.localName !== curLocal && siblings.includes(this.localName)) return;

    const dQn = E4XTypes.QName.create_QName(some(ds(this.uri)), ds(this.localName));
    const dSrc = E4XNames.SetNameSource.create_SetNameOfQName(dQn);
    m.store = Hsn.HeapSetName(m.store, target.attrId, dSrc, _dafny.Seq.of());
    target.attrXml.setName(new QName(this.uri, this.localName));
    assertHeapIsomorphic(m, r, this.toString());
  }
  toString() {
    return `SetNameOnAttr(${this.attrSelector}, {${this.uri}}${this.localName})`;
  }
}

/**
 * Multi-hop ancestor cycle guard across appendChild, prependChild,
 * insertChildBefore, and replace on any descendant element (depth >= 1).
 */
class CycleGuardCmd {
  constructor(descSelector, useDirectParent, op) {
    this.descSelector = descSelector;
    this.useDirectParent = useDirectParent;
    this.op = op;
  }
  check(m) {
    return m.store[num(m.rootId)].childIds.some(cid => m.store[num(cid)].kind.is_Element);
  }
  run(m, r) {
    const descs = liveElementTargets(m, r).filter(t => !t.isRoot);
    if (descs.length === 0) return;
    const desc = descs[this.descSelector % descs.length];
    const ancId = this.useDirectParent ? desc.parentId : m.rootId;
    const ancXml = this.useDirectParent ? desc.parentXml : r.rootXml;

    if (this.op === 'append') {
      assert.strictEqual(Hm.AppendChild(m.store, desc.id, H.HValue.create_VXml(ancId)).is_CallAncestorError, true);
      assert.throws(
        () => desc.xml.appendChild(ancXml),
        err => err instanceof DOMException && err.name === 'HierarchyRequestError'
      );
    } else if (this.op === 'prepend') {
      assert.strictEqual(Hm.PrependChild(m.store, desc.id, H.HValue.create_VXml(ancId)).is_CallAncestorError, true);
      assert.throws(
        () => desc.xml.prependChild(ancXml),
        err => err instanceof DOMException && err.name === 'HierarchyRequestError'
      );
    } else if (this.op === 'insertBefore') {
      assert.strictEqual(
        Hm.InsertChildBefore(m.store, desc.id, none(), H.HValue.create_VXml(ancId)).is_CallAncestorError,
        true
      );
      assert.throws(
        () => desc.xml.insertChildBefore(null, ancXml),
        err => err instanceof DOMException && err.name === 'HierarchyRequestError'
      );
    } else if (this.op === 'replace0' && m.store[num(desc.id)].childIds.length > 0) {
      assert.strictEqual(
        Hm.XmlReplace(m.store, desc.id, bn(0), H.HValue.create_VXml(m.rootId), bn(2)).is_ReplaceAncestorError,
        true
      );
      assert.throws(
        () => desc.xml.replaceChildAt(0, r.rootXml),
        err => err instanceof DOMException && err.name === 'HierarchyRequestError'
      );
    }
    assertHeapIsomorphic(m, r, this.toString());
  }
  toString() {
    return `CycleGuard(desc=${this.descSelector}, parent=${this.useDirectParent}, op=${this.op})`;
  }
}

class InspectParentAndNsCmd {
  constructor(targetSelector, queryPrefix) {
    this.targetSelector = targetSelector;
    this.queryPrefix = queryPrefix;
  }
  check() {
    return true;
  }
  run(m, r) {
    const targets = liveElementTargets(m, r);
    const target = targets[this.targetSelector % targets.length];

    // childIndex()
    assert.strictEqual(target.xml.childIndex(), num(Hd.ChildIndex(m.store, target.id)));

    // parent()
    const dParent = Hd.ParentOf(m.store, target.id);
    const rParent = target.xml.parent();
    if (dParent.is_ParentIsNull) {
      assert.strictEqual(rParent, null);
    } else {
      assert.strictEqual(dParent.is_ParentNode, true);
      assert.strictEqual(rParent.localName(), h.dafnyStr(m.store[num(dParent.id)].name.value.localName));
    }

    // inScopeNamespaces() and namespaceDeclarations() — canonical sets per ECMA-357 §9.1.1
    assert.deepStrictEqual(
      canonicalNsSet(target.xml.inScopeNamespaces().map(abs.abstractRuntimeNs)),
      canonicalNsSet(Array.from(Hd.InScopeNamespacesOf(m.store, target.id), abs.abstractDafnyNs))
    );
    assert.deepStrictEqual(
      canonicalNsSet(target.xml.namespaceDeclarations().map(abs.abstractRuntimeNs)),
      canonicalNsSet(Array.from(Hd.NamespaceDeclarationsOf(m.store, target.id), abs.abstractDafnyNs))
    );

    // namespace() omitted & namespace(prefix) against Heap.dfy#NamespaceOfOmitted / NamespaceOfPrefix
    const dNsOmitted = Hd.NamespaceOfOmitted(m.store, target.id);
    if (dNsOmitted.is_NsFound) {
      const rNs = target.xml.namespace();
      assert.strictEqual(rNs.uri, h.dafnyStr(dNsOmitted.ns.uri));
    }
    const dNsPref = Hd.NamespaceOfPrefix(m.store, target.id, ds(this.queryPrefix));
    const rNsPref = target.xml.namespace(this.queryPrefix);
    if (dNsPref.is_NsMissing) {
      assert.strictEqual(rNsPref, undefined);
    } else if (dNsPref.is_NsFound) {
      assert.deepStrictEqual(abs.abstractRuntimeNs(rNsPref), abs.abstractDafnyNs(dNsPref.ns));
    }
  }
  toString() {
    return `InspectParentAndNs(${this.targetSelector}, prefix=${this.queryPrefix})`;
  }
}

// ── Tests ────────────────────────────────────────────────────────────────────

describe('Stateful model-based refinement: interleaved HeapMut / HeapSetName sequences', () => {
  const arbSmallIdx = fc.integer({ min: 0, max: 16 });
  const arbName = fc.constantFrom('a', 'b', 'item', 'title', 'note');
  const arbAttr = fc.constantFrom('id', 'code', 'kind');
  const arbUri = fc.constantFrom('', 'urn:x', 'urn:y');
  const arbNonEmptyUri = fc.constantFrom('urn:x', 'urn:y', 'urn:z');
  const arbPrefix = fc.constantFrom('p', 'q', 'r');
  const arbText = fc.constantFrom('', 'hi', '42', 'a & b', 'world');

  const allCommands = [
    fc.tuple(arbSmallIdx, arbName, arbUri).map(([t, n, u]) => new AppendChildElementCmd(t, n, u)),
    fc.tuple(arbSmallIdx, arbText).map(([t, s]) => new AppendChildTextCmd(t, s)),
    fc.tuple(arbSmallIdx, arbName, arbUri).map(([t, n, u]) => new PrependChildElementCmd(t, n, u)),
    fc.tuple(arbSmallIdx, arbSmallIdx, fc.boolean(), arbName, arbUri)
      .map(([t, i, nul, n, u]) => new InsertChildBeforeCmd(t, i, nul, n, u)),
    fc.tuple(arbSmallIdx, arbSmallIdx, fc.boolean(), arbName, arbUri)
      .map(([t, i, nul, n, u]) => new InsertChildAfterCmd(t, i, nul, n, u)),
    fc.tuple(arbSmallIdx, arbSmallIdx, fc.constantFrom('append', 'prepend', 'put'), arbName)
      .map(([s, d, op, p]) => new MoveOrCopyAttachedNodeCmd(s, d, op, p)),
    fc.tuple(arbSmallIdx, fc.constantFrom('append', 'prepend', 'setChildren', 'replace0'), arbText, arbName, arbUri)
      .map(([t, op, av, en, eu]) => new XmlListPayloadCmd(t, op, av, en, eu)),
    fc.tuple(arbSmallIdx, arbSmallIdx).map(([t, i]) => new RemoveChildAtCmd(t, i)),
    fc.tuple(arbSmallIdx, arbSmallIdx, arbText).map(([t, i, s]) => new ReplaceByIndexCmd(t, i, s)),
    fc.tuple(arbSmallIdx, arbName, arbText).map(([t, n, s]) => new ReplaceByNameCmd(t, n, s)),
    fc.tuple(arbSmallIdx, arbName, arbText).map(([t, n, s]) => new PutChildTextCmd(t, n, s)),
    fc.tuple(arbSmallIdx, arbAttr, arbText).map(([t, a, v]) => new PutAttrCmd(t, a, v)),
    fc.tuple(arbSmallIdx, arbName).map(([t, n]) => new DeleteChildCmd(t, n)),
    fc.tuple(arbSmallIdx, arbAttr).map(([t, a]) => new DeleteAttrCmd(t, a)),
    fc.tuple(arbSmallIdx, arbText).map(([t, s]) => new SetChildrenCmd(t, s)),
    fc.tuple(arbSmallIdx, arbPrefix, arbNonEmptyUri).map(([t, p, u]) => new AddNamespaceCmd(t, p, u)),
    fc.tuple(arbSmallIdx, arbPrefix, arbNonEmptyUri).map(([t, p, u]) => new SetNamespaceCmd(t, p, u)),
    fc.tuple(arbSmallIdx, arbName, arbUri).map(([t, n, u]) => new SetNameCmd(t, n, u)),
    fc.tuple(arbSmallIdx, arbPrefix, arbNonEmptyUri).map(([a, p, u]) => new SetNamespaceOnAttrCmd(a, p, u)),
    fc.tuple(arbSmallIdx, arbAttr, arbUri).map(([a, n, u]) => new SetNameOnAttrCmd(a, n, u)),
    fc.tuple(arbSmallIdx, fc.boolean(), fc.constantFrom('append', 'prepend', 'insertBefore', 'replace0'))
      .map(([i, p, op]) => new CycleGuardCmd(i, p, op)),
    fc.tuple(arbSmallIdx, arbPrefix).map(([i, p]) => new InspectParentAndNsCmd(i, p))
  ];

  it('arbitrary interleaved multi-depth, move/copy, XMLList, and attr mutation sequences keep DOM isomorphic to HeapMut / HeapSetName', async () => {
    await fc.assert(
      fc.property(
        fc.constantFrom('', 'urn:x'),
        fc.commands(allCommands, { maxCommands: 18 }),
        (defaultNs, cmds) => {
          const initSpec = {
            kind: 'element',
            localName: 'root',
            uri: defaultNs,
            attributes: [],
            inScopeNamespaces: [],
            children: []
          };
          const setup = () => {
            const { store, rootId, rXml } = abs.buildHeapPair(initSpec, document);
            return {
              model: { store, rootId, defaultNs },
              real: { rootXml: rXml }
            };
          };
          fc.modelRun(setup, cmds);
        }
      ),
      pbtOptions(60)
    );
  });

  it('targeted XMLList write-through sequences (single-hop, 2-hop chained auto-vivification, and @attr) match HeapMut.dfy', async () => {
    const arbListSeq = fc.array(
      fc.oneof(
        fc.record({
          kind: fc.constant('oneHop'),
          prop: arbName,
          subProp: fc.oneof(fc.constant('0'), arbName, arbAttr.map(a => '@' + a)),
          val: arbText,
          delAfter: fc.boolean()
        }),
        fc.record({
          kind: fc.constant('twoHop'),
          p1: arbName,
          p2: arbName,
          subProp: fc.oneof(fc.constant('0'), arbName),
          val: arbText
        })
      ),
      { minLength: 1, maxLength: 5 }
    );

    await fc.assert(
      fc.property(arbListSeq, steps => {
        const initSpec = {
          kind: 'element',
          localName: 'root',
          uri: '',
          attributes: [],
          inScopeNamespaces: [],
          children: []
        };
        let { store, rootId, rXml } = abs.buildHeapPair(initSpec, document);
        setDefaultNamespace('');

        for (const step of steps) {
          if (step.kind === 'oneHop') {
            const propKey = E4XTypes.XMLPropertyKey.create_ChildQuery(ds(step.prop), some(ds('')));
            const dList = Hd.HeapGet(store, rootId, propKey);
            const rList = rXml._get(step.prop);

            let putKey;
            if (step.subProp === '0') {
              putKey = E4XTypes.XMLPropertyKey.create_NumericKey(bn(0));
            } else if (step.subProp.startsWith('@')) {
              putKey = E4XTypes.XMLPropertyKey.create_AttrQuery(ds(step.subProp.slice(1)), some(ds('')));
            } else {
              putKey = E4XTypes.XMLPropertyKey.create_ChildQuery(ds(step.subProp), some(ds('')));
            }

            const dPut = Hm.ListPut(store, dList, putKey, H.HValue.create_VString(ds(step.val)), ds(''), bn(4));
            assert.strictEqual(dPut.is_ListPutStore, true);
            store = dPut.store;
            const dLiveList = dPut.list;

            edit.putList(rList, step.subProp, step.val);
            assertHeapIsomorphic({ store, rootId }, { rootXml: rXml }, `ListPut(${step.prop}[${step.subProp}])`);

            if (step.delAfter) {
              const delKey = E4XTypes.XMLPropertyKey.create_NumericKey(bn(0));
              const [sDel] = Hm.ListDelete(store, dLiveList, delKey);
              store = sDel;
              edit.deleteList(rList, '0');
              assertHeapIsomorphic({ store, rootId }, { rootXml: rXml }, `ListDelete(${step.prop}[0])`);
            }
          } else {
            // Two-hop chained targeted list: root.p1.p2[subProp] = val
            const k1 = E4XTypes.XMLPropertyKey.create_ChildQuery(ds(step.p1), some(ds('')));
            const k2 = E4XTypes.XMLPropertyKey.create_ChildQuery(ds(step.p2), some(ds('')));
            const dList1 = Hd.HeapGet(store, rootId, k1);
            const dList2 = Hd.ListGet(store, dList1, k2);
            const rList2 = rXml._get(step.p1)._get(step.p2);

            const putKey = step.subProp === '0'
              ? E4XTypes.XMLPropertyKey.create_NumericKey(bn(0))
              : E4XTypes.XMLPropertyKey.create_ChildQuery(ds(step.subProp), some(ds('')));
            const dPut = Hm.ListPut(store, dList2, putKey, H.HValue.create_VString(ds(step.val)), ds(''), bn(6));
            if (dPut.is_ListPutTypeError) {
              assert.throws(() => edit.putList(rList2, step.subProp, step.val), TypeError);
            } else {
              assert.strictEqual(dPut.is_ListPutStore, true);
              store = dPut.store;
              edit.putList(rList2, step.subProp, step.val);
              assertHeapIsomorphic({ store, rootId }, { rootXml: rXml }, `2-hop ListPut(${step.p1}.${step.p2}[${step.subProp}])`);
            }
          }
        }
      }),
      pbtOptions(50)
    );
  });
});
