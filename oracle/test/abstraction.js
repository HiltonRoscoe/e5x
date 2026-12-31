'use strict';

/**
 * Canonical abstraction layer and fast-check generators for differential
 * property-based and stateful model-based refinement testing.
 *
 * Unlike ad-hoc fixture projections that check only `.length` or a subset of
 * fields, the abstraction functions here project the FULL state of both a
 * runtime DOM/WeakMap tree and a Dafny XMLNode or E4XHeap.Store into one
 * canonical JSON shape:
 *
 *   AbstractNode = {
 *     kind: 'element' | 'attribute' | 'text' | 'comment' | 'processing-instruction',
 *     name: { uri: string | null, localName: string } | null,
 *     value: string,
 *     attributes: AbstractNode[],
 *     children: AbstractNode[],
 *     inScopeNamespaces: { uri: string, prefix: string | null }[]
 *   }
 *
 * For heap-backed trees, `abstractDafnyHeapTree` and `abstractRuntimeHeapTree`
 * additionally assert bidirectional parent-child pointer integrity on every
 * slot/node in the tree.
 */

const assert = require('node:assert/strict');
const BigNumber = require('bignumber.js');
const fc = require('fast-check');

const oracle = require('../e4x-core.js');
const h = require('./helpers');
const { XML, XMLList, QName } = require('../../packages/runtime/src/node');
const { elementUri, attributeUri, setNameUri } = require('../../packages/runtime/src/nameuri');
const { getBindings, addBinding } = require('../../packages/runtime/src/nsbind');

const {
  _dafny, E4XTypes, E4XHeap, E4XHeapOps, E4XAccessors
} = oracle;

const Hd = E4XHeap.__default;
const Ho = E4XHeapOps.__default;

const KINDS = ['element', 'attribute', 'text', 'comment', 'processing-instruction'];

const ds = s => _dafny.Seq.UnicodeFromString(s);
const bn = n => new BigNumber(n);
const num = x => (typeof x === 'number' ? x : x.toNumber());
const none = () => E4XTypes.Option.create_None();
const some = v => E4XTypes.Option.create_Some(v);
const uriOpt = u => (u === null ? none() : some(ds(u)));

/**
 * Resolve fast-check numRuns from PBT_RUNS env var or a per-property default.
 * @param {number} defaultRuns
 * @returns {number}
 */
function pbtRuns(defaultRuns) {
  const raw = process.env.PBT_RUNS;
  if (!raw) return defaultRuns;
  const parsed = Number.parseInt(raw, 10);
  return Number.isFinite(parsed) && parsed > 0 ? parsed : defaultRuns;
}

/**
 * Build fast-check assert options honoring PBT_RUNS and optional PBT_SEED.
 * @param {number} defaultRuns
 * @returns {{ numRuns: number, seed?: number }}
 */
function pbtOptions(defaultRuns) {
  const opts = { numRuns: pbtRuns(defaultRuns) };
  if (process.env.PBT_SEED !== undefined && process.env.PBT_SEED !== '') {
    const seed = Number.parseInt(process.env.PBT_SEED, 10);
    if (Number.isFinite(seed)) opts.seed = seed;
  }
  return opts;
}

// ── Canonical Abstraction Functions (α) ──────────────────────────────────────

function abstractDafnyNs(dNs) {
  return {
    uri: h.dafnyStr(dNs.uri),
    prefix: h.dafnyStringOption(dNs.prefix)
  };
}

function abstractRuntimeNs(rNs) {
  return {
    uri: rNs.uri,
    prefix: rNs.prefix === undefined ? null : rNs.prefix
  };
}

function abstractDafnyQName(dQn) {
  if (!dQn) return null;
  return {
    uri: h.dafnyStringOption(dQn.uri),
    localName: h.dafnyStr(dQn.localName)
  };
}

function abstractRuntimeQName(rQn) {
  if (!rQn) return null;
  return {
    uri: rQn.uri === undefined ? null : rQn.uri,
    localName: rQn.localName
  };
}

/**
 * Project an immutable Dafny `XMLNode` into a full canonical `AbstractNode`.
 * @param {object} dNode
 * @returns {object}
 */
function abstractDafnyNode(dNode) {
  const kind = KINDS[dNode.kind.$tag];
  const name = dNode.name.$tag === 0 ? null : abstractDafnyQName(dNode.name.value);
  const value = h.dafnyStr(dNode.value);
  const attributes = Array.from(dNode.attributes, abstractDafnyNode);
  const children = Array.from(dNode.children, abstractDafnyNode);
  const inScopeNamespaces = Array.from(dNode.inScopeNamespaces, abstractDafnyNs);
  return { kind, name, value, attributes, children, inScopeNamespaces };
}

function abstractDafnyList(dSeq) {
  return Array.from(dSeq, abstractDafnyNode);
}

/**
 * Unwrap an `XML` wrapper or raw DOM `Node` into its underlying DOM node.
 * @param {object} domOrXml
 * @returns {object}
 */
function unwrapDom(domOrXml) {
  return domOrXml instanceof XML ? domOrXml.domNode : domOrXml;
}

/**
 * Project a runtime DOM `Node` (or `XML` wrapper) + WeakMaps into a full
 * canonical `AbstractNode`.
 * @param {object} domOrXml
 * @returns {object}
 */
function abstractRuntimeNode(domOrXml) {
  const node = unwrapDom(domOrXml);
  switch (node.nodeType) {
    case 1: {
      const attrs = node.attributes ? Array.from(node.attributes, abstractRuntimeNode) : [];
      const kids = node.childNodes ? Array.from(node.childNodes, abstractRuntimeNode) : [];
      const nss = getBindings(node).map(b => ({ uri: b.uri, prefix: b.prefix }));
      return {
        kind: 'element',
        name: { uri: elementUri(node), localName: node.localName },
        value: '',
        attributes: attrs,
        children: kids,
        inScopeNamespaces: nss
      };
    }
    case 2:
      return {
        kind: 'attribute',
        name: { uri: attributeUri(node), localName: node.localName || node.name },
        value: node.value || '',
        attributes: [],
        children: [],
        inScopeNamespaces: []
      };
    case 3:
    case 4:
      return {
        kind: 'text',
        name: null,
        value: node.nodeValue ?? node.data ?? '',
        attributes: [],
        children: [],
        inScopeNamespaces: []
      };
    case 8:
      return {
        kind: 'comment',
        name: null,
        value: node.data ?? node.nodeValue ?? '',
        attributes: [],
        children: [],
        inScopeNamespaces: []
      };
    case 7:
      return {
        kind: 'processing-instruction',
        name: { uri: null, localName: node.target },
        value: node.data ?? '',
        attributes: [],
        children: [],
        inScopeNamespaces: []
      };
    default:
      throw new Error(`Unsupported DOM nodeType in abstraction: ${node.nodeType}`);
  }
}

function abstractRuntimeList(listOrArray) {
  if (listOrArray instanceof XMLList) {
    return listOrArray.toArray().map(abstractRuntimeNode);
  }
  return Array.from(listOrArray, abstractRuntimeNode);
}

/**
 * Project a Dafny `E4XHeap.Store` rooted at `id` into `AbstractNode`, while
 * asserting bidirectional parent-child and attribute-parent integrity at every
 * reachable slot.
 * @param {object[]} store
 * @param {object|number} id
 * @param {number|null} [expectedParentId]
 * @param {Set<number>} [visited]
 * @returns {object}
 */
function abstractDafnyHeapTree(store, id, expectedParentId = null, visited = new Set()) {
  const idx = num(id);
  assert.strictEqual(visited.has(idx), false, `Cycle detected in Dafny store at id ${idx}`);
  visited.add(idx);

  const slot = store[idx];
  assert.ok(slot, `Missing Dafny slot at id ${idx}`);
  if (expectedParentId === null) {
    assert.strictEqual(slot.parent.$tag, 0, `Expected root id ${idx} to have parent None`);
  } else {
    assert.strictEqual(slot.parent.$tag, 1, `Expected child id ${idx} to have parent Some(${expectedParentId})`);
    assert.strictEqual(num(slot.parent.value), expectedParentId, `Parent mismatch at id ${idx}`);
  }

  const kind = KINDS[slot.kind.$tag];
  const name = slot.name.$tag === 0 ? null : abstractDafnyQName(slot.name.value);
  const value = h.dafnyStr(slot.value);
  const attributes = Array.from(slot.attributeIds, aid => abstractDafnyHeapTree(store, aid, idx, visited));
  const children = Array.from(slot.childIds, cid => abstractDafnyHeapTree(store, cid, idx, visited));
  const inScopeNamespaces = Array.from(slot.inScopeNamespaces, abstractDafnyNs);
  return { kind, name, value, attributes, children, inScopeNamespaces };
}

/**
 * Project a runtime DOM tree rooted at `domOrXml` into `AbstractNode`, while
 * asserting DOM parent-pointer integrity at every reachable node.
 * @param {object} domOrXml
 * @param {object|null} [expectedParent]
 * @param {Set<object>} [visited]
 * @returns {object}
 */
function abstractRuntimeHeapTree(domOrXml, expectedParent = null, visited = new Set()) {
  const node = unwrapDom(domOrXml);
  assert.strictEqual(visited.has(node), false, 'Cycle detected in DOM tree');
  visited.add(node);

  if (node.nodeType === 2) {
    // linkedom Attr nodes track ownerElement rather than parentNode
    const owner = node.ownerElement ?? node.parentNode ?? null;
    if (expectedParent === null) {
      assert.strictEqual(owner, null, 'Expected detached Attr to have no ownerElement');
    } else {
      assert.strictEqual(owner, expectedParent, 'Attr ownerElement mismatch');
    }
  } else if (expectedParent === null) {
    assert.strictEqual(node.parentNode ?? null, null, 'Expected root DOM node to have parentNode === null');
  } else {
    assert.strictEqual(node.parentNode, expectedParent, 'DOM child parentNode mismatch');
  }

  const abs = abstractRuntimeNode(node);
  if (node.nodeType === 1) {
    if (node.attributes) {
      for (const attr of Array.from(node.attributes)) {
        abstractRuntimeHeapTree(attr, node, visited);
      }
    }
    if (node.childNodes) {
      for (const child of Array.from(node.childNodes)) {
        abstractRuntimeHeapTree(child, node, visited);
      }
    }
  }
  return abs;
}

// ── Paired Materializers (TreeSpec -> Dafny + DOM) ───────────────────────────

function buildDafnyImmutable(spec) {
  switch (spec.kind) {
    case 'text':
      return h.makeText(oracle, spec.value);
    case 'comment':
      return h.makeComment(oracle, spec.value);
    case 'processing-instruction':
      return h.makePI(oracle, spec.localName, spec.value);
    case 'attribute':
      return E4XTypes.XMLNode.create_XMLNode(
        E4XTypes.NodeKind.create_Attribute(),
        some(E4XTypes.QName.create_QName(uriOpt(spec.uri), ds(spec.localName))),
        ds(spec.value),
        _dafny.Seq.of(),
        _dafny.Seq.of(),
        _dafny.Seq.of()
      );
    case 'element': {
      const attrs = (spec.attributes || []).map(buildDafnyImmutable);
      const kids = (spec.children || []).map(buildDafnyImmutable);
      const nss = (spec.inScopeNamespaces || []).map(ns =>
        E4XTypes.Namespace.create_Namespace(ds(ns.uri), uriOpt(ns.prefix))
      );
      return E4XTypes.XMLNode.create_XMLNode(
        E4XTypes.NodeKind.create_Element(),
        some(E4XTypes.QName.create_QName(uriOpt(spec.uri), ds(spec.localName))),
        ds(''),
        _dafny.Seq.of(...kids),
        _dafny.Seq.of(...attrs),
        _dafny.Seq.of(...nss)
      );
    }
    default:
      throw new Error(`Unknown spec kind: ${spec.kind}`);
  }
}

let cachedLifoAttrs = null;
function domAttrsAreLifo(document) {
  if (cachedLifoAttrs !== null) return cachedLifoAttrs;
  const probe = document.createElement('probe');
  probe.setAttribute('a', '1');
  probe.setAttribute('b', '2');
  const names = Array.from(probe.attributes, attr => attr.localName || attr.name);
  cachedLifoAttrs = names[0] === 'b';
  return cachedLifoAttrs;
}

function buildRuntimeDom(spec, document) {
  switch (spec.kind) {
    case 'text':
      return document.createTextNode(spec.value);
    case 'comment':
      return document.createComment(spec.value);
    case 'processing-instruction':
      if (typeof document.createProcessingInstruction === 'function') {
        return document.createProcessingInstruction(spec.localName, spec.value);
      }
      return h.mockPI(spec.localName, spec.value);
    case 'attribute': {
      const a = document.createAttribute(spec.localName);
      a.value = spec.value;
      setNameUri(a, spec.uri);
      return a;
    }
    case 'element': {
      const el = document.createElement(spec.localName);
      setNameUri(el, spec.uri);
      const attrSpecs = spec.attributes || [];
      const ordered = domAttrsAreLifo(document) ? [...attrSpecs].reverse() : attrSpecs;
      for (const attrSpec of ordered) {
        el.setAttribute(attrSpec.localName, attrSpec.value);
        const stored = el.getAttributeNode(attrSpec.localName);
        if (stored) setNameUri(stored, attrSpec.uri);
      }
      for (const ns of spec.inScopeNamespaces || []) {
        if (ns.prefix !== null) addBinding(el, ns.prefix, ns.uri);
      }
      for (const childSpec of spec.children || []) {
        el.appendChild(buildRuntimeDom(childSpec, document));
      }
      return el;
    }
    default:
      throw new Error(`Unknown spec kind: ${spec.kind}`);
  }
}

/**
 * Build a paired immutable Dafny `XMLNode` and runtime `XML` from one `TreeSpec`,
 * asserting exact canonical abstraction equality before returning.
 */
function buildImmutablePair(spec, document) {
  const dNode = buildDafnyImmutable(spec);
  const domNode = buildRuntimeDom(spec, document);
  const rXml = new XML(domNode);
  assert.deepStrictEqual(abstractRuntimeNode(rXml), abstractDafnyNode(dNode));
  return { dNode, rXml, domNode };
}

function allocateHeapSubtree(store, spec) {
  switch (spec.kind) {
    case 'text':
      return Hd.AddText(store, ds(spec.value));
    case 'comment':
      return Hd.AddComment(store, ds(spec.value));
    case 'processing-instruction':
      return Hd.AddPI(store, ds(spec.localName), ds(spec.value));
    case 'attribute':
      return Hd.AddAttribute(store, uriOpt(spec.uri), ds(spec.localName), ds(spec.value));
    case 'element': {
      const nss = (spec.inScopeNamespaces || []).map(ns =>
        E4XTypes.Namespace.create_Namespace(ds(ns.uri), uriOpt(ns.prefix))
      );
      const qn = E4XTypes.QName.create_QName(uriOpt(spec.uri), ds(spec.localName));
      let [s, id] = Hd.AddElementSlot(store, qn, _dafny.Seq.of(...nss));
      for (let i = 0; i < (spec.attributes || []).length; i++) {
        let aid;
        [s, aid] = allocateHeapSubtree(s, spec.attributes[i]);
        s = Ho.Attach(s, id, bn(i), aid, true);
      }
      for (let i = 0; i < (spec.children || []).length; i++) {
        let cid;
        [s, cid] = allocateHeapSubtree(s, spec.children[i]);
        s = Ho.Attach(s, id, bn(i), cid, false);
      }
      return [s, id];
    }
    default:
      throw new Error(`Unknown spec kind: ${spec.kind}`);
  }
}

/**
 * Build a paired Dafny `E4XHeap.Store` (rooted at `rootId`) and runtime `XML`,
 * asserting full canonical heap isomorphism (including parent links).
 */
function buildHeapPair(spec, document) {
  const [store, rootId] = allocateHeapSubtree(Hd.EmptyStore(), spec);
  const domNode = buildRuntimeDom(spec, document);
  const rXml = new XML(domNode);
  assert.deepStrictEqual(abstractRuntimeHeapTree(rXml), abstractDafnyHeapTree(store, rootId));
  return { store, rootId, rXml, domNode };
}

// ── Shared fast-check Arbitraries ────────────────────────────────────────────

const SAMPLE_LOCAL_NAMES = ['a', 'b', 'c', 'item', 'price', 'name', 'tag', 'meta', 'id', 'active'];
const SAMPLE_ATTR_NAMES = ['id', 'code', 'active', 'kind', 'lang'];
const SAMPLE_PREFIXES = ['p', 'q', 'm', 'ns1'];
const SAMPLE_URIS = ['', 'urn:a', 'urn:b', 'http://example.com/ns'];

const arbLocalName = fc.constantFrom(...SAMPLE_LOCAL_NAMES);
const arbAttrName = fc.constantFrom(...SAMPLE_ATTR_NAMES);
const arbPrefix = fc.constantFrom(...SAMPLE_PREFIXES);
const arbConcreteUri = fc.constantFrom(...SAMPLE_URIS);
const arbNullableUri = fc.constantFrom(null, ...SAMPLE_URIS);

// Safe text values avoiding DOM/XML control characters (e.g. NUL, raw '-->', '?>')
const arbSafeText = fc.oneof(
  fc.constantFrom('', ' ', '  hi  ', '0', '15', '-7', ' 42 ', 'true', 'false', 'a & b', '<x>', '"q"'),
  fc.string({
    unit: fc.constantFrom(...'abcxyz0123456789 _-.,!?'.split('')),
    minLength: 0,
    maxLength: 16
  })
);

const arbCommentText = fc.string({
  unit: fc.constantFrom(...'abcxyz012345 '.split('')),
  minLength: 0,
  maxLength: 12
});

const arbPiTarget = fc.constantFrom('target', 'style', 'app');

// Tricky integer-like and non-integer strings for ParseSignedInt (§7.1.4.1.1) testing
const arbTrickyIntText = fc.constantFrom(
  '', '   ', '\t\r\n', '0', '-0', '+0', '15', '-7', '+42', '\t -42 \r\n',
  '2147483647', '2147483648', '-2147483648', '-2147483649',
  '12px', '1.5', '0x10', '1e2', '--1', '++1', '-', '+', 'true', 'false', 'hi'
);

const arbUniqueAttrs = (arbUri = arbConcreteUri, maxLen = 3, arbValue = arbSafeText) =>
  fc.uniqueArray(
    fc.record({
      kind: fc.constant('attribute'),
      localName: arbAttrName,
      uri: arbUri,
      value: arbValue
    }),
    { maxLength: maxLen, selector: a => a.localName }
  );

const arbUniqueBindings = (maxLen = 2) =>
  fc.uniqueArray(
    fc.record({
      prefix: fc.constantFrom('', ...SAMPLE_PREFIXES),
      uri: fc.constantFrom('urn:a', 'urn:b', 'http://example.com/ns')
    }),
    { maxLength: maxLen, selector: b => b.prefix }
  );

/**
 * Generate a bounded well-formed XML element tree specification.
 * Kept small by default (depth <= 2, <= 4 children per node) so compiled Dafny
 * executes in milliseconds per property run.
 */
function arbElementSpec({
  maxDepth = 2,
  maxChildren = 4,
  maxAttrs = 3,
  allowNullUri = false,
  allowNamespaces = true,
  allowComments = true,
  allowPIs = false,
  arbText = arbSafeText
} = {}) {
  const arbUri = allowNullUri ? arbNullableUri : arbConcreteUri;
  const leafChildArbs = [
    fc.record({ kind: fc.constant('text'), value: arbText })
  ];
  if (allowComments) {
    leafChildArbs.push(
      fc.record({ kind: fc.constant('comment'), value: arbCommentText })
    );
  }
  if (allowPIs) {
    leafChildArbs.push(
      fc.record({
        kind: fc.constant('processing-instruction'),
        localName: arbPiTarget,
        value: arbCommentText
      })
    );
  }
  const arbLeafChild = fc.oneof(...leafChildArbs);

  function go(depth) {
    const childArb = depth <= 0
      ? arbLeafChild
      : fc.oneof(
          { weight: 3, arbitrary: arbLeafChild },
          { weight: 4, arbitrary: go(depth - 1) }
        );
    return fc.record({
      kind: fc.constant('element'),
      localName: arbLocalName,
      uri: arbUri,
      attributes: arbUniqueAttrs(arbUri, maxAttrs, arbText),
      inScopeNamespaces: allowNamespaces ? arbUniqueBindings(2) : fc.constant([]),
      children: fc.array(childArb, { minLength: 0, maxLength: maxChildren })
    });
  }

  return go(maxDepth);
}

/**
 * Generate a compositional FilterExpr usable by both runtime `.filter(spec)`
 * and Dafny `E4XAccessors.FilterAccessorExpr`, including qualified QName steps,
 * wildcard steps, non-empty default namespace `hasOwn`, and int32 boundaries.
 */
function arbFilterExprPair(maxDepth = 2, defaultUri = '') {
  const FE = E4XAccessors.FilterExpr;
  const FS = E4XAccessors.FilterStep;
  const RO = E4XAccessors.RelOp;

  const relOps = [
    ['==', RO.create_RelEq()],
    ['!=', RO.create_RelNe()],
    ['<', RO.create_RelLt()],
    ['<=', RO.create_RelLe()],
    ['>', RO.create_RelGt()],
    ['>=', RO.create_RelGe()]
  ];

  const arbStep = fc.oneof(
    // Plain child step (wildcard URI in FilterStep)
    arbLocalName.map(name => ({
      r: { child: name },
      d: FS.create_StepChild(ds(name), none())
    })),
    // Wildcard child step '*'
    fc.constant({
      r: { child: '*' },
      d: FS.create_StepChild(ds('*'), none())
    }),
    // Qualified child step via QName (concrete URI or null wildcard URI, concrete or '*' localName)
    fc.tuple(arbNullableUri, fc.oneof(fc.constant('*'), arbLocalName)).map(([u, ln]) => ({
      r: { child: new QName(u, ln) },
      d: FS.create_StepChild(ds(ln), uriOpt(u))
    })),
    // Plain attribute step (empty URI)
    fc.oneof(fc.constant('*'), arbAttrName).map(name => ({
      r: { attr: name },
      d: FS.create_StepAttr(ds(name), some(ds('')))
    })),
    // Qualified attribute step via QName
    fc.tuple(arbNullableUri, fc.oneof(fc.constant('*'), arbAttrName)).map(([u, ln]) => ({
      r: { attr: new QName(u, ln) },
      d: FS.create_StepAttr(ds(ln), uriOpt(u))
    }))
  );

  const arbPath = fc.array(arbStep, { minLength: 1, maxLength: 2 }).map(steps => ({
    rSteps: steps.map(s => s.r),
    dSteps: _dafny.Seq.of(...steps.map(s => s.d))
  }));

  const arbCmpInt = fc.oneof(
    fc.constantFrom(-2147483649, -2147483648, -42, -7, -1, 0, 1, 15, 42, 2147483647, 2147483648),
    fc.integer({ min: -50, max: 50 })
  );

  const arbLeaf = fc.oneof(
    fc.constant({ r: { true: true }, d: FE.create_FTrue() }),
    fc.constant({ r: { false: true }, d: FE.create_FFalse() }),
    fc.constantFrom(
      ['element', E4XTypes.NodeKind.create_Element()],
      ['attribute', E4XTypes.NodeKind.create_Attribute()],
      ['text', E4XTypes.NodeKind.create_Text()],
      ['comment', E4XTypes.NodeKind.create_Comment()],
      ['processing-instruction', E4XTypes.NodeKind.create_ProcessingInstruction()]
    ).map(([k, dKind]) => ({
      r: { kind: k },
      d: FE.create_FKind(dKind)
    })),
    arbLocalName.map(ln => ({
      r: { localName: ln },
      d: FE.create_FLocalName(ds(ln))
    })),
    fc.tuple(arbPath, fc.constantFrom('==', '!='), fc.constantFrom('0', '-0', '15', '-42', 'true', 'false', 'hi', '')).map(([p, op, val]) => ({
      r: { path: p.rSteps, op, value: val },
      d: op === '=='
        ? FE.create_FPathEqString(p.dSteps, ds(val))
        : FE.create_FNot(FE.create_FPathEqString(p.dSteps, ds(val)))
    })),
    fc.tuple(arbPath, fc.constantFrom(...relOps), arbCmpInt).map(([p, [op, dOp], n]) => ({
      r: { path: p.rSteps, op, value: n },
      d: FE.create_FPathCmpInt(p.dSteps, dOp, bn(n))
    })),
    fc.tuple(arbPath, fc.constantFrom(...relOps), fc.integer({ min: 0, max: 4 })).map(([p, [op, dOp], n]) => ({
      r: { path: p.rSteps, lengthOp: op, value: n },
      d: FE.create_FPathLengthCmp(p.dSteps, dOp, bn(n))
    })),
    fc.oneof(
      arbLocalName.map(ln => ({
        r: { hasOwn: ln },
        d: FE.create_FHasOwn(E4XTypes.XMLPropertyKey.create_ChildQuery(ds(ln), some(ds(defaultUri))))
      })),
      fc.constant({
        r: { hasOwn: '*' },
        d: FE.create_FHasOwn(E4XTypes.XMLPropertyKey.create_ChildQuery(ds('*'), none()))
      }),
      fc.tuple(arbNullableUri, fc.oneof(fc.constant('*'), arbLocalName)).map(([u, ln]) => ({
        r: { hasOwn: new QName(u, ln) },
        d: FE.create_FHasOwn(E4XTypes.XMLPropertyKey.create_ChildQuery(ds(ln), uriOpt(u)))
      })),
      fc.oneof(fc.constant('*'), arbAttrName).map(a => ({
        r: { hasOwn: '@' + a },
        d: FE.create_FHasOwn(E4XTypes.XMLPropertyKey.create_AttrQuery(ds(a), some(ds(''))))
      }))
    )
  );

  function go(depth) {
    if (depth <= 0) return arbLeaf;
    const sub = go(depth - 1);
    return fc.oneof(
      { weight: 4, arbitrary: arbLeaf },
      { weight: 1, arbitrary: sub.map(e => ({ r: { not: e.r }, d: FE.create_FNot(e.d) })) },
      { weight: 2, arbitrary: fc.tuple(sub, sub).map(([a, b]) => ({ r: { and: [a.r, b.r] }, d: FE.create_FAnd(a.d, b.d) })) },
      { weight: 2, arbitrary: fc.tuple(sub, sub).map(([a, b]) => ({ r: { or: [a.r, b.r] }, d: FE.create_FOr(a.d, b.d) })) }
    );
  }

  return go(maxDepth);
}

module.exports = {
  ds,
  bn,
  num,
  none,
  some,
  uriOpt,
  pbtRuns,
  pbtOptions,
  abstractDafnyNs,
  abstractRuntimeNs,
  abstractDafnyQName,
  abstractRuntimeQName,
  abstractDafnyNode,
  abstractDafnyList,
  abstractRuntimeNode,
  abstractRuntimeList,
  abstractDafnyHeapTree,
  abstractRuntimeHeapTree,
  buildDafnyImmutable,
  buildRuntimeDom,
  buildImmutablePair,
  allocateHeapSubtree,
  buildHeapPair,
  arbLocalName,
  arbAttrName,
  arbPrefix,
  arbConcreteUri,
  arbNullableUri,
  arbSafeText,
  arbTrickyIntText,
  arbCommentText,
  arbPiTarget,
  arbElementSpec,
  arbFilterExprPair
};
