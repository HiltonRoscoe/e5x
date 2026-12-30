'use strict';

/**
 * Phase 3 differential property-based tests covering:
 *   1. Arbitrary XMLList read-path, aggregation, iteration, and Heap.ListParent
 *   2. XML / XMLList toString() (ToStringFull / ToStringListFull) and contains() / [[Equals]]
 *   3. addXml (+=) across all 4 operand combinations and length-1 XMLList forwarding
 *   4. setLocalName() and removeNamespace() across arbitrary trees and node kinds
 *
 * Run deeper locally via:
 *   PBT_RUNS=250 node --test --test-reporter=spec oracle/test/pbt-xmllist-and-operators.test.js
 */

const { describe, it, before } = require('node:test');
const assert = require('node:assert/strict');
const fc = require('fast-check');
const { parseHTML, DOMParser } = require('linkedom');

const oracle = require('../e4x-core.js');
const h = require('./helpers');
const abs = require('./abstraction');

const {
  XML, XMLList, QName, Namespace, addXml, forEachValues,
  setOwnerDocument, setDOMParser, setDefaultNamespace
} = require('../../packages/runtime/src/node');

const {
  _dafny, E4XTypes, E4XSettings, E4XNames, E4XListPrototype, E4XInternal,
  E4XSerialise, E4XConvert, E4XAccessors, E4XScope, E4XStatements, E4XHeap
} = oracle;

const { ds, bn, none, some, uriOpt, pbtOptions } = abs;

let document;

before(() => {
  ({ document } = parseHTML('<!DOCTYPE html><html></html>'));
  setOwnerDocument(document);
  setDOMParser(DOMParser);
});

const arbMixedNodeSpec = (opts = {}) =>
  fc.oneof(
    { weight: 5, arbitrary: abs.arbElementSpec({ maxDepth: 2, maxChildren: 3, maxAttrs: 2, allowNullUri: false, ...opts }) },
    { weight: 2, arbitrary: fc.record({ kind: fc.constant('text'), value: abs.arbSafeText }) },
    { weight: 1, arbitrary: fc.record({ kind: fc.constant('comment'), value: abs.arbCommentText }) },
    {
      weight: 2,
      arbitrary: fc.record({
        kind: fc.constant('attribute'),
        localName: abs.arbAttrName,
        uri: abs.arbConcreteUri,
        value: abs.arbSafeText
      })
    }
  );

function makeScopeChain(defaultUri) {
  return _dafny.Seq.of(
    E4XScope.ScopeFrame.create_CarriesDefault(
      E4XTypes.Namespace.create_Namespace(ds(defaultUri), some(ds('')))
    )
  );
}

// ── 1. Arbitrary XMLList Read-Path, Aggregation, Enumeration & Parent ────────

describe('Differential PBT: XMLList read-path, aggregation, enumeration, and parent()', () => {
  const LP = E4XListPrototype.__default;
  const I = E4XInternal.__default;
  const T = E4XTypes.__default;
  const A = E4XAccessors.__default;
  const NI = E4XConvert.NameInput;
  const Stmt = E4XStatements.__default;
  const EB = E4XStatements.EnumBase;
  const Hd = E4XHeap.__default;

  it('XMLList read-path & aggregation methods match E4XListPrototype + Accessors + Internal + Statements', async () => {
    const arbKey = fc.oneof(
      fc.constantFrom('0', '1', '2', '5', '*', '@*'),
      abs.arbLocalName,
      abs.arbAttrName.map(a => '@' + a)
    );

    const arbNameQuery = fc.oneof(
      fc.constantFrom('0', '1', '4', '*', '@*').map(s => ({
        r: s,
        d: NI.create_StringName(ds(s))
      })),
      fc.integer({ min: 0, max: 4 }).map(n => ({
        r: n,
        d: NI.create_StringName(ds(String(n)))
      })),
      abs.arbLocalName.map(ln => ({
        r: ln,
        d: NI.create_StringName(ds(ln))
      })),
      abs.arbAttrName.map(a => ({
        r: '@' + a,
        d: NI.create_StringName(ds('@' + a))
      })),
      fc.tuple(abs.arbNullableUri, fc.oneof(fc.constant('*'), abs.arbLocalName)).map(([u, ln]) => ({
        r: new QName(u, ln),
        d: NI.create_QNameName(E4XTypes.QName.create_QName(uriOpt(u), ds(ln)))
      }))
    );

    const arbAttrQuery = fc.oneof(
      fc.constantFrom('*', 'id', 'code', 'active').map(s => ({
        r: s,
        d: NI.create_StringName(ds(s))
      })),
      fc.tuple(abs.arbNullableUri, fc.oneof(fc.constant('*'), abs.arbAttrName)).map(([u, ln]) => ({
        r: new QName(u, ln),
        d: NI.create_QNameName(E4XTypes.QName.create_QName(uriOpt(u), ds(ln)))
      }))
    );

    const arbElemQuery = fc.oneof(
      fc.constant({ r: undefined, d: NI.create_StringName(ds('*')) }),
      fc.constant({ r: '*', d: NI.create_StringName(ds('*')) }),
      abs.arbLocalName.map(ln => ({ r: ln, d: NI.create_StringName(ds(ln)) })),
      fc.tuple(abs.arbNullableUri, fc.oneof(fc.constant('*'), abs.arbLocalName)).map(([u, ln]) => ({
        r: new QName(u, ln),
        d: NI.create_QNameName(E4XTypes.QName.create_QName(uriOpt(u), ds(ln)))
      }))
    );

    const arbDescQuery = fc.oneof(
      fc.constant({ r: '*', d: E4XTypes.XMLPropertyKey.create_ChildQuery(ds('*'), none()) }),
      abs.arbLocalName.map(ln => ({
        r: new QName(null, ln),
        d: E4XTypes.XMLPropertyKey.create_ChildQuery(ds(ln), none())
      })),
      fc.tuple(abs.arbLocalName, abs.arbConcreteUri).map(([ln, u]) => ({
        r: new QName(u, ln),
        d: E4XTypes.XMLPropertyKey.create_ChildQuery(ds(ln), some(ds(u)))
      })),
      abs.arbAttrName.map(a => ({
        r: '@' + a,
        d: E4XTypes.XMLPropertyKey.create_AttrQuery(ds(a), some(ds('')))
      }))
    );

    await fc.assert(
      fc.property(
        fc.array(arbMixedNodeSpec(), { minLength: 0, maxLength: 5 }),
        abs.arbConcreteUri,
        arbKey,
        arbNameQuery,
        arbAttrQuery,
        arbElemQuery,
        arbDescQuery,
        (specs, defUri, keyStr, childQ, attrQ, elemQ, descQ) => {
          const pairs = specs.map(s => abs.buildImmutablePair(s, document));
          const rList = new XMLList(pairs.map(p => p.rXml));
          const dItems = _dafny.Seq.of(...pairs.map(p => p.dNode));
          const dChain = makeScopeChain(defUri);

          setDefaultNamespace(defUri);
          try {
            // Length, content predicates, valueOf
            assert.strictEqual(rList.length(), abs.num(LP.length(dItems)));
            assert.strictEqual(rList.hasSimpleContent(), LP.hasSimpleContent(dItems));
            assert.strictEqual(rList.hasComplexContent(), LP.hasComplexContent(dItems));
            assert.strictEqual(rList.valueOf(), rList);
            assert.deepStrictEqual(abs.abstractRuntimeList(rList.valueOf()), abs.abstractDafnyList(LP.valueOf(dItems)));

            // [[Get]], [[HasProperty]], propertyIsEnumerable
            const dKey = T.ParsePropertyKey(ds(keyStr));
            assert.deepStrictEqual(abs.abstractRuntimeList(rList._get(keyStr)), abs.abstractDafnyList(LP.Get(dItems, dKey)));
            assert.strictEqual(rList._hasProperty(keyStr), LP.HasProperty(dItems, dKey));
            assert.strictEqual(rList.propertyIsEnumerable(keyStr), I.PropertyIsEnumerableList(dItems, dKey));

            // Aggregation accessors
            assert.deepStrictEqual(abs.abstractRuntimeList(rList.children()), abs.abstractDafnyList(LP.children(dItems)));
            assert.deepStrictEqual(abs.abstractRuntimeList(rList.attributes()), abs.abstractDafnyList(LP.attributes(dItems)));
            assert.deepStrictEqual(abs.abstractRuntimeList(rList.text()), abs.abstractDafnyList(LP.text(dItems)));
            assert.deepStrictEqual(abs.abstractRuntimeList(rList.comments()), abs.abstractDafnyList(LP.comments(dItems)));

            // child(name)
            const dChild = A.ChildListByName(dItems, childQ.d, dChain);
            assert.strictEqual(dChild.is_ChildNodes, true);
            assert.deepStrictEqual(abs.abstractRuntimeList(rList.child(childQ.r)), abs.abstractDafnyList(dChild.items));

            // attribute(name)
            const dAttr = A.ListAttributeByName(dItems, attrQ.d);
            assert.strictEqual(dAttr.is_AttrLookupNodes, true);
            assert.deepStrictEqual(abs.abstractRuntimeList(rList.attribute(attrQ.r)), abs.abstractDafnyList(dAttr.items));

            // elements([name])
            const dElems = A.ListElementsByName(dItems, elemQ.d, dChain);
            assert.strictEqual(dElems.is_ChildNodes, true);
            assert.deepStrictEqual(
              abs.abstractRuntimeList(elemQ.r === undefined ? rList.elements() : rList.elements(elemQ.r)),
              abs.abstractDafnyList(dElems.items)
            );

            // descendants(name)
            assert.deepStrictEqual(
              abs.abstractRuntimeList(rList.descendants(descQ.r)),
              abs.abstractDafnyList(I.ListDescendants(dItems, descQ.d))
            );

            // hasOwnProperty(name)
            const dHasOwn = A.HasOwnPropertyListByName(dItems, childQ.d, dChain);
            assert.strictEqual(dHasOwn.is_HasOwnResult, true);
            assert.strictEqual(rList.hasOwnProperty(childQ.r), dHasOwn.ok);

            // ForIn (propertyNames) and ForEach (forEachValues)
            const dForIn = Stmt.ForIn(EB.create_EnumList(dItems));
            assert.strictEqual(dForIn.is_EnumNames, true);
            assert.deepStrictEqual(rList.propertyNames(), Array.from(dForIn.names, h.dafnyStr));

            const dForEach = Stmt.ForEach(EB.create_EnumList(dItems));
            assert.strictEqual(dForEach.is_EnumValues, true);
            assert.deepStrictEqual(
              forEachValues(rList).map(abs.abstractRuntimeNode),
              abs.abstractDafnyList(dForEach.items)
            );

            // copy()
            const rCopy = rList.copy();
            assert.deepStrictEqual(abs.abstractRuntimeList(rCopy), abs.abstractDafnyList(I.CopyList(dItems)));
            for (let i = 0; i < pairs.length; i += 1) {
              assert.notStrictEqual(rCopy.item(i).domNode, pairs[i].rXml.domNode);
            }
          } finally {
            setDefaultNamespace('');
          }
        }
      ),
      pbtOptions(100)
    );
  });

  it('XMLList.parent() matches Heap.dfy#ListParent across empty, null-parent, shared-parent, and mixed-parent lists', async () => {
    const arbTree = abs.arbElementSpec({ maxDepth: 2, maxChildren: 4, maxAttrs: 2, allowNullUri: false });

    function collectHeapNodes(store, id, domNode, out) {
      out.push({ id, xml: new XML(domNode) });
      const slot = store[abs.num(id)];
      if (domNode.nodeType === 1) {
        const rAttrs = Array.from(domNode.attributes || []);
        for (let i = 0; i < slot.attributeIds.length; i += 1) {
          collectHeapNodes(store, slot.attributeIds[i], rAttrs[i], out);
        }
        const rKids = Array.from(domNode.childNodes || []);
        for (let i = 0; i < slot.childIds.length; i += 1) {
          collectHeapNodes(store, slot.childIds[i], rKids[i], out);
        }
      }
    }

    await fc.assert(
      fc.property(
        arbTree,
        fc.array(fc.integer({ min: 0, max: 64 }), { minLength: 0, maxLength: 5 }),
        (spec, rawIndices) => {
          const { store, rootId, domNode } = abs.buildHeapPair(spec, document);
          const all = [];
          collectHeapNodes(store, rootId, domNode, all);

          const picked = rawIndices.map(i => all[i % all.length]);
          const rList = new XMLList(picked.map(p => p.xml));
          const dIds = _dafny.Seq.of(...picked.map(p => p.id));

          const rParent = rList.parent();
          const dParent = Hd.ListParent(store, dIds);

          if (dParent.is_ParentMissing) {
            assert.strictEqual(rParent, undefined);
          } else if (dParent.is_ParentIsNull) {
            assert.strictEqual(rParent, null);
          } else {
            assert.strictEqual(dParent.is_ParentNode, true);
            assert.ok(rParent instanceof XML);
            const expectedNode = all.find(n => abs.num(n.id) === abs.num(dParent.id));
            assert.strictEqual(rParent.domNode, expectedNode.xml.domNode);
            assert.deepStrictEqual(
              abs.abstractRuntimeNode(rParent),
              abs.abstractDafnyNode(Hd.Materialize(store, dParent.id))
            );
          }
        }
      ),
      pbtOptions(100)
    );
  });
});

// ── 2. toString() and contains() / [[Equals]] ────────────────────────────────

describe('Differential PBT: toString() and contains() / [[Equals]]', () => {
  const S = E4XSerialise.__default;
  const I = E4XInternal.__default;
  const CA = E4XInternal.ContainsArg;

  it('XML.toString() and XMLList.toString() match ToStringFull / ToStringListFull across settings', async () => {
    const arbSettings = fc.record({
      ignoreComments: fc.boolean(),
      ignoreProcessingInstructions: fc.boolean(),
      ignoreWhitespace: fc.boolean(),
      prettyPrinting: fc.boolean(),
      prettyIndent: fc.integer({ min: 0, max: 3 })
    });

    await fc.assert(
      fc.property(
        fc.array(arbMixedNodeSpec({ allowNamespaces: true }), { minLength: 0, maxLength: 4 }),
        arbSettings,
        (specs, opts) => {
          const saved = XML.settings();
          XML.setSettings(opts);
          try {
            const dOpts = E4XSettings.XMLSettings.create_XMLSettings(
              opts.ignoreComments,
              opts.ignoreProcessingInstructions,
              opts.ignoreWhitespace,
              opts.prettyPrinting,
              bn(opts.prettyIndent)
            );
            const pairs = specs.map(s => abs.buildImmutablePair(s, document));

            for (const { dNode, rXml } of pairs) {
              const fuel = I.ElemDepth(dNode);
              const dStr = h.dafnyStr(S.ToStringFull(dNode, fuel, dOpts));
              assert.strictEqual(rXml.toString(), dStr);
            }

            const rList = new XMLList(pairs.map(p => p.rXml));
            const dItems = _dafny.Seq.of(...pairs.map(p => p.dNode));
            assert.strictEqual(rList.toString(), h.dafnyStr(I.ToStringListFull(dItems, dOpts)));
          } finally {
            XML.setSettings(saved);
          }
        }
      ),
      pbtOptions(90)
    );
  });

  it('XML.contains() and XMLList.contains() match Internal.dfy#Contains / ListContains across XML, XMLList, and string args', async () => {
    await fc.assert(
      fc.property(
        fc.array(arbMixedNodeSpec({ maxDepth: 1, maxChildren: 3, maxAttrs: 2 }), { minLength: 0, maxLength: 4 }),
        arbMixedNodeSpec({ maxDepth: 1, maxChildren: 3, maxAttrs: 2 }),
        abs.arbSafeText,
        fc.integer({ min: 0, max: 5 }),
        (listSpecs, extraSpec, textProbe, pickIdx) => {
          const listPairs = listSpecs.map(s => abs.buildImmutablePair(s, document));
          const extraPair = abs.buildImmutablePair(extraSpec, document);
          const rList = new XMLList(listPairs.map(p => p.rXml));
          const dItems = _dafny.Seq.of(...listPairs.map(p => p.dNode));

          // Build a rich pool of probes: an independent node, a copy of an item in the list,
          // 0/1/2-item lists, and both matching & unrelated strings
          const targetIdx = listPairs.length > 0 ? pickIdx % listPairs.length : -1;
          const copiedItem = targetIdx >= 0
            ? { r: listPairs[targetIdx].rXml.copy(), d: I.Copy(listPairs[targetIdx].dNode) }
            : { r: extraPair.rXml.copy(), d: I.Copy(extraPair.dNode) };

          const probes = [
            { r: extraPair.rXml, d: CA.create_ArgXml(extraPair.dNode) },
            { r: copiedItem.r, d: CA.create_ArgXml(copiedItem.d) },
            { r: new XMLList([]), d: CA.create_ArgList(_dafny.Seq.of()) },
            { r: new XMLList([copiedItem.r]), d: CA.create_ArgList(_dafny.Seq.of(copiedItem.d)) },
            { r: new XMLList([copiedItem.r, extraPair.rXml]), d: CA.create_ArgList(_dafny.Seq.of(copiedItem.d, extraPair.dNode)) },
            { r: textProbe, d: CA.create_ArgString(ds(textProbe)) },
            { r: extraPair.rXml.toString(), d: CA.create_ArgString(ds(extraPair.rXml.toString())) }
          ];
          if (targetIdx >= 0) {
            const s = listPairs[targetIdx].rXml.toString();
            probes.push({ r: s, d: CA.create_ArgString(ds(s)) });
          }

          for (const probe of probes) {
            assert.strictEqual(
              extraPair.rXml.contains(probe.r),
              I.Contains(extraPair.dNode, probe.d)
            );
            assert.strictEqual(
              rList.contains(probe.r),
              I.ListContains(dItems, probe.d)
            );
          }
        }
      ),
      pbtOptions(100)
    );
  });
});

// ── 3. addXml (+=) and Length-1 XMLList Forwarding ───────────────────────────

describe('Differential PBT: addXml (+=) and length-1 XMLList forwarding', () => {
  const I = E4XInternal.__default;
  const XA = E4XInternal.XmlAddend;
  const A = E4XAccessors.__default;

  it('addXml(lhs, rhs) matches Internal.dfy#XmlAddition across all 4 XML/XMLList operand combos', async () => {
    const arbOperand = fc.oneof(
      arbMixedNodeSpec({ maxDepth: 1, maxChildren: 2, maxAttrs: 1 }).map(s => ({ isList: false, spec: s })),
      fc.array(arbMixedNodeSpec({ maxDepth: 1, maxChildren: 2, maxAttrs: 1 }), { minLength: 0, maxLength: 3 })
        .map(specs => ({ isList: true, specs }))
    );

    await fc.assert(
      fc.property(arbOperand, arbOperand, (leftSpec, rightSpec) => {
        const buildOp = op => {
          if (!op.isList) {
            const p = abs.buildImmutablePair(op.spec, document);
            return { r: p.rXml, d: XA.create_AddXml(p.dNode) };
          }
          const ps = op.specs.map(s => abs.buildImmutablePair(s, document));
          return {
            r: new XMLList(ps.map(p => p.rXml)),
            d: XA.create_AddList(_dafny.Seq.of(...ps.map(p => p.dNode)))
          };
        };

        const lhs = buildOp(leftSpec);
        const rhs = buildOp(rightSpec);
        const rOut = addXml(lhs.r, rhs.r);
        const dOut = I.XmlAddition(lhs.d, rhs.d);

        assert.ok(rOut instanceof XMLList);
        assert.deepStrictEqual(abs.abstractRuntimeList(rOut), abs.abstractDafnyList(dOut));
      }),
      pbtOptions(100)
    );
  });

  it('XMLList length-1 forwarding delegates on length 1 and throws TypeError on length != 1', async () => {
    await fc.assert(
      fc.property(
        fc.array(arbMixedNodeSpec({ maxDepth: 1, maxChildren: 2, maxAttrs: 2, allowNamespaces: true }), { minLength: 0, maxLength: 3 }),
        abs.arbPrefix,
        abs.arbLocalName,
        (specs, prefix, newLocal) => {
          const pairs = specs.map(s => abs.buildImmutablePair(s, document));
          const rList = new XMLList(pairs.map(p => p.rXml));
          const dItems = _dafny.Seq.of(...pairs.map(p => p.dNode));

          const dLocal = A.SingleLocalName(dItems);
          const dName = A.SingleName(dItems);
          const dKind = A.SingleNodeKind(dItems);
          const dSingle = A.SingleXmlItem(dItems);

          if (dSingle.is_SingleTypeError) {
            assert.strictEqual(dLocal.is_SingleTypeError, true);
            assert.strictEqual(dName.is_SingleTypeError, true);
            assert.strictEqual(dKind.is_SingleTypeError, true);
            for (const method of [
              () => XMLList.prototype.localName.call(rList),
              () => XMLList.prototype.name.call(rList),
              () => XMLList.prototype.nodeKind.call(rList),
              () => XMLList.prototype.childIndex.call(rList),
              () => XMLList.prototype.inScopeNamespaces.call(rList),
              () => XMLList.prototype.namespaceDeclarations.call(rList),
              () => XMLList.prototype.namespace.call(rList),
              () => XMLList.prototype.namespace.call(rList, prefix),
              () => XMLList.prototype.prependChild.call(rList, 'x'),
              () => XMLList.prototype.setChildren.call(rList, 'x'),
              () => XMLList.prototype.setLocalName.call(rList, newLocal),
              () => XMLList.prototype.setName.call(rList, newLocal),
              () => XMLList.prototype.setNamespace.call(rList, 'urn:a'),
              () => rList.localName(),
              () => rList.name(),
              () => rList.nodeKind()
            ]) {
              assert.throws(method, TypeError);
            }
          } else {
            const item = pairs[0].rXml;
            assert.strictEqual(XMLList.prototype.localName.call(rList), h.dafnyStringOption(dLocal.value));
            assert.deepStrictEqual(
              abs.abstractRuntimeQName(XMLList.prototype.name.call(rList)),
              h.dafnyQNameOption(dName.value)
            );
            assert.strictEqual(XMLList.prototype.nodeKind.call(rList), h.dafnyStr(dKind.value));
            assert.strictEqual(rList.localName(), h.dafnyStringOption(dLocal.value));
            assert.strictEqual(rList.nodeKind(), h.dafnyStr(dKind.value));
            // Child-first proxy dispatch: <name> child takes precedence over forwarded .name()
            if (rList._hasProperty('name')) {
              assert.deepStrictEqual(
                abs.abstractRuntimeList(rList.name),
                abs.abstractRuntimeList(rList._get('name'))
              );
            } else {
              assert.deepStrictEqual(abs.abstractRuntimeQName(rList.name()), h.dafnyQNameOption(dName.value));
            }
            assert.strictEqual(rList.childIndex(), item.childIndex());
            assert.deepStrictEqual(
              rList.inScopeNamespaces().map(abs.abstractRuntimeNs),
              item.inScopeNamespaces().map(abs.abstractRuntimeNs)
            );
            assert.deepStrictEqual(
              rList.namespaceDeclarations().map(abs.abstractRuntimeNs),
              item.namespaceDeclarations().map(abs.abstractRuntimeNs)
            );
            const rNs0 = rList.namespace();
            const iNs0 = item.namespace();
            assert.deepStrictEqual(
              rNs0 ? abs.abstractRuntimeNs(rNs0) : rNs0,
              iNs0 ? abs.abstractRuntimeNs(iNs0) : iNs0
            );
            const rNsP = rList.namespace(prefix);
            const iNsP = item.namespace(prefix);
            assert.deepStrictEqual(
              rNsP ? abs.abstractRuntimeNs(rNsP) : rNsP,
              iNsP ? abs.abstractRuntimeNs(iNsP) : iNsP
            );

            // Mutator forwarding on a fresh copy preserves exact equivalence with direct XML call
            const listCopy = new XMLList([item.copy()]);
            const directCopy = item.copy();
            listCopy.prependChild('hi');
            directCopy.prependChild('hi');
            assert.deepStrictEqual(abs.abstractRuntimeNode(listCopy.item(0)), abs.abstractRuntimeNode(directCopy));
          }
        }
      ),
      pbtOptions(100)
    );
  });
});

// ── 4. setLocalName() and removeNamespace() ──────────────────────────────────

describe('Differential PBT: setLocalName() and removeNamespace()', () => {
  const N = E4XNames.__default;
  const LNS = E4XNames.LocalNameSource;

  function sortAttrsCanonically(node) {
    return {
      ...node,
      attributes: [...node.attributes]
        .map(sortAttrsCanonically)
        .sort((a, b) => `${a.name.uri}\0${a.name.localName}`.localeCompare(`${b.name.uri}\0${b.name.localName}`)),
      children: node.children.map(sortAttrsCanonically)
    };
  }

  it('setLocalName() matches Names.dfy#SetLocalName across elements, attributes, text, and comments', async () => {
    const arbSrc = fc.oneof(
      abs.arbLocalName.map(s => ({ r: s, d: LNS.create_LocalNameString(ds(s)) })),
      fc.tuple(abs.arbNullableUri, abs.arbLocalName).map(([u, ln]) => ({
        r: new QName(u, ln),
        d: LNS.create_LocalNameOfQName(E4XTypes.QName.create_QName(uriOpt(u), ds(ln)))
      }))
    );

    await fc.assert(
      fc.property(arbMixedNodeSpec({ allowNamespaces: true }), arbSrc, (spec, src) => {
        const { dNode, rXml } = abs.buildImmutablePair(spec, document);
        rXml.setLocalName(src.r);
        const dAfter = N.SetLocalName(dNode, src.d);
        assert.deepStrictEqual(
          sortAttrsCanonically(abs.abstractRuntimeNode(rXml)),
          sortAttrsCanonically(abs.abstractDafnyNode(dAfter))
        );
      }),
      pbtOptions(100)
    );
  });

  it('removeNamespace() matches Names.dfy#RemoveNamespace across arbitrary nested trees', async () => {
    const arbTree = abs.arbElementSpec({
      maxDepth: 2,
      maxChildren: 3,
      maxAttrs: 2,
      allowNullUri: false,
      allowNamespaces: true
    });

    const { makeNamespace } = require('../../packages/runtime/src/Namespace');
    const arbNsArg = fc.oneof(
      abs.arbConcreteUri.map(u => ({
        r: new Namespace(u),
        d: N.NamespaceFromUriString(ds(u))
      })),
      fc.tuple(fc.constantFrom('', 'p', 'q', 'm', 'ns1'), fc.constantFrom('urn:a', 'urn:b', 'http://example.com/ns')).map(([p, u]) => ({
        r: new Namespace(p, u),
        d: N.NamespaceTwo(some(ds(p)), ds(u))
      })),
      fc.constantFrom('urn:a', 'urn:b', 'http://example.com/ns').map(u => ({
        r: makeNamespace(u, ''),
        d: E4XTypes.Namespace.create_Namespace(ds(u), some(ds('')))
      })),
      abs.arbConcreteUri.map(u => ({
        r: u,
        d: N.NamespaceFromUriString(ds(u))
      })),
      fc.tuple(abs.arbConcreteUri, abs.arbLocalName).map(([u, ln]) => ({
        r: new QName(u, ln),
        d: E4XTypes.Namespace.create_Namespace(ds(u), none())
      }))
    );

    await fc.assert(
      fc.property(arbTree, arbNsArg, (spec, nsArg) => {
        const { dNode, rXml } = abs.buildImmutablePair(spec, document);
        rXml.removeNamespace(nsArg.r);
        const dAfter = N.RemoveNamespace(dNode, nsArg.d);
        assert.deepStrictEqual(
          abs.abstractRuntimeNode(rXml),
          abs.abstractDafnyNode(dAfter)
        );
      }),
      pbtOptions(100)
    );
  });
});
