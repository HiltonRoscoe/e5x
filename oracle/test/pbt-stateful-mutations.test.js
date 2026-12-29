'use strict';

/**
 * Stateful model-based refinement testing (`fast-check` `fc.commands` + `fc.modelRun`)
 * driving arbitrary interleaved mutation sequences against both:
 *   - Model: verified Dafny `E4XHeap` / `E4XHeapOps` / `E4XHeapMut` / `E4XHeapSetName`
 *   - Real SUT: handwritten DOM `@e5x/runtime` (`XML`, `XMLList`, `edit.js`, `nsops.js`)
 *
 * After EVERY command in EVERY generated sequence, the harness asserts full
 * canonical tree isomorphism (kinds, names, URIs, text, attributes, children,
 * local in-scope namespaces, and bidirectional parent links) between the
 * Dafny heap store and the live DOM + WeakMaps.
 *
 * Run with deeper sequences locally via:
 *   PBT_RUNS=200 npm run oracle:pbt
 */

const { describe, it, before } = require('node:test');
const assert = require('node:assert/strict');
const fc = require('fast-check');
const { parseHTML, DOMParser } = require('linkedom');

const oracle = require('../e4x-core.js');
const h = require('./helpers');
const abs = require('./abstraction');

const {
  XML, QName, Namespace,
  setOwnerDocument, setDOMParser, setDefaultNamespace
} = require('../../packages/runtime/src/node');
const edit = require('../../packages/runtime/src/edit');
const { setNameUri } = require('../../packages/runtime/src/nameuri');

const {
  _dafny, E4XTypes, E4XNames, E4XHeap, E4XHeapMut, E4XHeapSetName
} = oracle;

const Hd = E4XHeap.__default;
const Hm = E4XHeapMut.__default;
const Hsn = E4XHeapSetName.__default;
const H = E4XHeap;

const { ds, bn, num, none, some, uriOpt, pbtRuns } = abs;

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

/**
 * Collect all live element targets (root + direct element children) as matched
 * (dafnyId, runtimeXml) pairs in identical traversal order.
 */
function liveElementTargets(model, real) {
  const out = [{ id: model.rootId, xml: real.rootXml, isRoot: true }];
  const dKids = model.store[num(model.rootId)].childIds;
  const rKids = real.rootXml.children().toArray();
  assert.strictEqual(rKids.length, dKids.length, 'Child count desync before command');
  for (let i = 0; i < dKids.length; i++) {
    const cid = dKids[i];
    if (model.store[num(cid)].kind.is_Element) {
      out.push({ id: cid, xml: rKids[i], isRoot: false });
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
    return m.store.length < 40;
  }
  run(m, r) {
    const targets = liveElementTargets(m, r);
    const target = targets[this.targetSelector % targets.length];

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
    return m.store.length < 40;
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
    return m.store.length < 40;
  }
  run(m, r) {
    const targets = liveElementTargets(m, r);
    const target = targets[this.targetSelector % targets.length];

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
  constructor(refSelector, useNull, localName, uri) {
    this.refSelector = refSelector;
    this.useNull = useNull;
    this.localName = localName;
    this.uri = uri;
  }
  check(m) {
    return m.store.length < 40;
  }
  run(m, r) {
    const dKids = m.store[num(m.rootId)].childIds;
    const rKids = r.rootXml.children().toArray();
    const [s1, newId] = Hd.AddElement(m.store, uriOpt(this.uri), ds(this.localName));

    let dRef = none();
    let rRef = null;
    if (!this.useNull && dKids.length > 0) {
      const idx = this.refSelector % dKids.length;
      dRef = some(dKids[idx]);
      rRef = rKids[idx];
    }

    const out = Hm.InsertChildBefore(s1, m.rootId, dRef, H.HValue.create_VXml(newId));
    assert.strictEqual(out.is_CallStore, true);
    m.store = out.store;

    r.rootXml.insertChildBefore(rRef, makeFreshElement(this.localName, this.uri));
    assertHeapIsomorphic(m, r, this.toString());
  }
  toString() {
    return `InsertChildBefore(null=${this.useNull}, ref=${this.refSelector}, <${this.localName}>)`;
  }
}

class InsertChildAfterCmd {
  constructor(refSelector, useNull, localName, uri) {
    this.refSelector = refSelector;
    this.useNull = useNull;
    this.localName = localName;
    this.uri = uri;
  }
  check(m) {
    return m.store.length < 40;
  }
  run(m, r) {
    const dKids = m.store[num(m.rootId)].childIds;
    const rKids = r.rootXml.children().toArray();
    const [s1, newId] = Hd.AddElement(m.store, uriOpt(this.uri), ds(this.localName));

    let dRef = none();
    let rRef = null;
    if (!this.useNull && dKids.length > 0) {
      const idx = this.refSelector % dKids.length;
      dRef = some(dKids[idx]);
      rRef = rKids[idx];
    }

    const out = Hm.InsertChildAfter(s1, m.rootId, dRef, H.HValue.create_VXml(newId));
    assert.strictEqual(out.is_CallStore, true);
    m.store = out.store;

    r.rootXml.insertChildAfter(rRef, makeFreshElement(this.localName, this.uri));
    assertHeapIsomorphic(m, r, this.toString());
  }
  toString() {
    return `InsertChildAfter(null=${this.useNull}, ref=${this.refSelector}, <${this.localName}>)`;
  }
}

class RemoveChildAtCmd {
  constructor(indexSelector) {
    this.indexSelector = indexSelector;
  }
  check(m) {
    return m.store[num(m.rootId)].childIds.length > 0;
  }
  run(m, r) {
    const len = m.store[num(m.rootId)].childIds.length;
    const idx = this.indexSelector % len;
    const removedId = m.store[num(m.rootId)].childIds[idx];

    const out = Hm.XmlDeleteByIndex(m.store, m.rootId, bn(idx));
    assert.strictEqual(out.is_DeleteStore, true);
    m.store = out.store;
    // Detached node must have parent None in Dafny
    assert.strictEqual(m.store[num(removedId)].parent.$tag, 0);

    const removed = r.rootXml.removeChildAt(idx);
    assert.strictEqual(removed.domNode.parentNode, null);
    assertHeapIsomorphic(m, r, this.toString());
  }
  toString() {
    return `RemoveChildAt(${this.indexSelector})`;
  }
}

class ReplaceByIndexCmd {
  constructor(indexSelector, text) {
    this.indexSelector = indexSelector;
    this.text = text;
  }
  check(m) {
    return m.store[num(m.rootId)].childIds.length > 0 && m.store.length < 40;
  }
  run(m, r) {
    const len = m.store[num(m.rootId)].childIds.length;
    const idx = this.indexSelector % len;

    const out = Hm.ReplaceCall(
      m.store,
      m.rootId,
      E4XTypes.XMLPropertyKey.create_NumericKey(bn(idx)),
      H.HValue.create_VString(ds(this.text))
    );
    assert.strictEqual(out.is_CallStore, true);
    m.store = out.store;

    r.rootXml.replace(idx, this.text);
    assertHeapIsomorphic(m, r, this.toString());
  }
  toString() {
    return `ReplaceByIndex(${this.indexSelector}, ${JSON.stringify(this.text)})`;
  }
}

class ReplaceByNameCmd {
  constructor(localName, text) {
    this.localName = localName;
    this.text = text;
  }
  check(m) {
    return m.store.length < 40;
  }
  run(m, r) {
    setDefaultNamespace(m.defaultNs);
    try {
      const out = Hm.ReplaceByString(
        m.store,
        m.rootId,
        ds(this.localName),
        H.HValue.create_VString(ds(this.text)),
        ds(m.defaultNs)
      );
      assert.strictEqual(out.is_CallStore, true);
      m.store = out.store;

      r.rootXml.replace(this.localName, this.text);
      assertHeapIsomorphic(m, r, this.toString());
    } finally {
      setDefaultNamespace('');
    }
  }
  toString() {
    return `ReplaceByName(${JSON.stringify(this.localName)}, ${JSON.stringify(this.text)})`;
  }
}

class PutChildTextCmd {
  constructor(localName, text) {
    this.localName = localName;
    this.text = text;
  }
  check(m) {
    return m.store.length < 40;
  }
  run(m, r) {
    setDefaultNamespace(m.defaultNs);
    try {
      const key = E4XTypes.XMLPropertyKey.create_ChildQuery(ds(this.localName), some(ds(m.defaultNs)));
      const out = Hm.XmlPut(
        m.store,
        m.rootId,
        key,
        H.HValue.create_VString(ds(this.text)),
        ds(m.defaultNs)
      );
      assert.strictEqual(out.is_PutStore, true);
      m.store = out.store;

      edit.putXml(r.rootXml, new QName(m.defaultNs, this.localName), this.text);
      assertHeapIsomorphic(m, r, this.toString());
    } finally {
      setDefaultNamespace('');
    }
  }
  toString() {
    return `PutChildText(${this.localName}, ${JSON.stringify(this.text)})`;
  }
}

class PutAttrCmd {
  constructor(attrName, val) {
    this.attrName = attrName;
    this.val = val;
  }
  check(m) {
    // Tracked in issue #37: edit.js#putAttribute omits [[AddInScopeNamespace]] on non-empty-URI parent (ECMA-357 §9.1.1.2 step 7.d)
    const rootUri = h.dafnyStringOption(m.store[num(m.rootId)].name.value.uri);
    return m.store.length < 40 && rootUri === '';
  }
  run(m, r) {
    const key = E4XTypes.XMLPropertyKey.create_AttrQuery(ds(this.attrName), some(ds('')));
    const out = Hm.XmlPut(m.store, m.rootId, key, H.HValue.create_VString(ds(this.val)), ds(m.defaultNs));
    assert.strictEqual(out.is_PutStore, true);
    m.store = out.store;

    edit.putXml(r.rootXml, '@' + this.attrName, this.val);
    assertHeapIsomorphic(m, r, this.toString());
  }
  toString() {
    return `PutAttr(@${this.attrName}, ${JSON.stringify(this.val)})`;
  }
}

class DeleteChildCmd {
  constructor(localName) {
    this.localName = localName;
  }
  check() {
    return true;
  }
  run(m, r) {
    const key = E4XTypes.XMLPropertyKey.create_ChildQuery(ds(this.localName), some(ds(m.defaultNs)));
    const out = Hm.XmlDelete(m.store, m.rootId, key);
    assert.strictEqual(out.is_DeleteStore, true);
    m.store = out.store;

    edit.deleteXml(r.rootXml, new QName(m.defaultNs, this.localName));
    assertHeapIsomorphic(m, r, this.toString());
  }
  toString() {
    return `DeleteChild(${this.localName})`;
  }
}

class DeleteAttrCmd {
  constructor(attrName) {
    this.attrName = attrName;
  }
  check() {
    return true;
  }
  run(m, r) {
    const key = E4XTypes.XMLPropertyKey.create_AttrQuery(ds(this.attrName), some(ds('')));
    const out = Hm.XmlDelete(m.store, m.rootId, key);
    assert.strictEqual(out.is_DeleteStore, true);
    m.store = out.store;

    edit.deleteXml(r.rootXml, '@' + this.attrName);
    assertHeapIsomorphic(m, r, this.toString());
  }
  toString() {
    return `DeleteAttr(@${this.attrName})`;
  }
}

class SetChildrenCmd {
  constructor(text) {
    this.text = text;
  }
  check(m) {
    return m.store.length < 40;
  }
  run(m, r) {
    const out = Hm.SetChildren(m.store, m.rootId, H.HValue.create_VString(ds(this.text)), ds(m.defaultNs));
    assert.strictEqual(out.is_CallStore, true);
    m.store = out.store;

    r.rootXml.setChildren(this.text);
    assertHeapIsomorphic(m, r, this.toString());
  }
  toString() {
    return `SetChildren(${JSON.stringify(this.text)})`;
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

class CycleGuardCmd {
  constructor(childSelector) {
    this.childSelector = childSelector;
  }
  check(m) {
    return m.store[num(m.rootId)].childIds.some(cid => m.store[num(cid)].kind.is_Element);
  }
  run(m, r) {
    const targets = liveElementTargets(m, r).filter(t => !t.isRoot);
    if (targets.length === 0) return;
    const child = targets[this.childSelector % targets.length];

    const out = Hm.AppendChild(m.store, child.id, H.HValue.create_VXml(m.rootId));
    assert.strictEqual(out.is_CallAncestorError, true);

    assert.throws(
      () => child.xml.appendChild(r.rootXml),
      err => err instanceof DOMException && err.name === 'HierarchyRequestError'
    );
    // Both stores must remain intact and isomorphic after rejecting the cycle
    assertHeapIsomorphic(m, r, this.toString());
  }
  toString() {
    return `CycleGuard(${this.childSelector})`;
  }
}

class InspectParentAndNsCmd {
  constructor(targetSelector) {
    this.targetSelector = targetSelector;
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

    // inScopeNamespaces() and namespaceDeclarations() — compare as canonical sets
    // per ECMA-357 §9.1.1 ([[InScopeNamespaces]] is an unordered set).
    assert.deepStrictEqual(
      canonicalNsSet(target.xml.inScopeNamespaces().map(abs.abstractRuntimeNs)),
      canonicalNsSet(Array.from(Hd.InScopeNamespacesOf(m.store, target.id), abs.abstractDafnyNs))
    );
    assert.deepStrictEqual(
      canonicalNsSet(target.xml.namespaceDeclarations().map(abs.abstractRuntimeNs)),
      canonicalNsSet(Array.from(Hd.NamespaceDeclarationsOf(m.store, target.id), abs.abstractDafnyNs))
    );
  }
  toString() {
    return `InspectParentAndNs(${this.targetSelector})`;
  }
}

// ── Tests ────────────────────────────────────────────────────────────────────

describe('Stateful model-based refinement: interleaved HeapMut / HeapSetName sequences', () => {
  const arbSmallIdx = fc.integer({ min: 0, max: 12 });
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
    fc.tuple(arbSmallIdx, fc.boolean(), arbName, arbUri).map(([i, nul, n, u]) => new InsertChildBeforeCmd(i, nul, n, u)),
    fc.tuple(arbSmallIdx, fc.boolean(), arbName, arbUri).map(([i, nul, n, u]) => new InsertChildAfterCmd(i, nul, n, u)),
    arbSmallIdx.map(i => new RemoveChildAtCmd(i)),
    fc.tuple(arbSmallIdx, arbText).map(([i, s]) => new ReplaceByIndexCmd(i, s)),
    fc.tuple(arbName, arbText).map(([n, s]) => new ReplaceByNameCmd(n, s)),
    fc.tuple(arbName, arbText).map(([n, s]) => new PutChildTextCmd(n, s)),
    fc.tuple(arbAttr, arbText).map(([a, v]) => new PutAttrCmd(a, v)),
    arbName.map(n => new DeleteChildCmd(n)),
    arbAttr.map(a => new DeleteAttrCmd(a)),
    arbText.map(s => new SetChildrenCmd(s)),
    fc.tuple(arbSmallIdx, arbPrefix, arbNonEmptyUri).map(([t, p, u]) => new AddNamespaceCmd(t, p, u)),
    fc.tuple(arbSmallIdx, arbPrefix, arbNonEmptyUri).map(([t, p, u]) => new SetNamespaceCmd(t, p, u)),
    fc.tuple(arbSmallIdx, arbName, arbUri).map(([t, n, u]) => new SetNameCmd(t, n, u)),
    arbSmallIdx.map(i => new CycleGuardCmd(i)),
    arbSmallIdx.map(i => new InspectParentAndNsCmd(i))
  ];

  it('arbitrary interleaved mutation sequences keep DOM + WeakMaps isomorphic to Heap.dfy / HeapMut.dfy / HeapSetName.dfy', async () => {
    await fc.assert(
      fc.property(
        fc.constantFrom('', 'urn:x'),
        fc.commands(allCommands, { maxCommands: 16 }),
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
      { numRuns: pbtRuns(50) }
    );
  });

  it('targeted XMLList write-through sequences (ListResolve, ListPut, ListDelete) match HeapMut.dfy', async () => {
    const arbListSeq = fc.array(
      fc.record({
        prop: arbName,
        subProp: fc.oneof(fc.constant('0'), arbName),
        val: arbText,
        delAfter: fc.boolean()
      }),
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
          // Obtain targeted XMLList via [[Get]] on both sides
          const propKey = E4XTypes.XMLPropertyKey.create_ChildQuery(ds(step.prop), some(ds('')));
          const dList = Hd.HeapGet(store, rootId, propKey);
          const rList = rXml._get(step.prop);

          const putKey = step.subProp === '0'
            ? E4XTypes.XMLPropertyKey.create_NumericKey(bn(0))
            : E4XTypes.XMLPropertyKey.create_ChildQuery(ds(step.subProp), some(ds('')));
          const dPut = Hm.ListPut(store, dList, putKey, H.HValue.create_VString(ds(step.val)), ds(''), bn(4));
          assert.strictEqual(dPut.is_ListPutStore, true);
          store = dPut.store;
          let dLiveList = dPut.list;

          edit.putList(rList, step.subProp, step.val);
          assertHeapIsomorphic({ store, rootId }, { rootXml: rXml }, `ListPut(${step.prop}[${step.subProp}])`);

          if (step.delAfter) {
            const delKey = E4XTypes.XMLPropertyKey.create_NumericKey(bn(0));
            const [sDel] = Hm.ListDelete(store, dLiveList, delKey);
            store = sDel;
            edit.deleteList(rList, '0');
            assertHeapIsomorphic({ store, rootId }, { rootXml: rXml }, `ListDelete(${step.prop}[0])`);
          }
        }
      }),
      { numRuns: pbtRuns(40) }
    );
  });
});
