'use strict';

/**
 * Exhaustive domain checks and fast-check differential property-based tests
 * verifying `@e5x/runtime` against the compiled Dafny oracle (`oracle/e4x-core.js`)
 * using the full canonical abstraction function in `oracle/test/abstraction.js`.
 *
 * Run with higher iteration counts locally via:
 *   PBT_RUNS=300 npm run oracle:pbt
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
  setOwnerDocument, setDOMParser,
  setDefaultNamespace, getDefaultNamespace,
  enterFunctionContainingDefault, popScopeFrame
} = require('../../packages/runtime/src/node');
const { setNameUri } = require('../../packages/runtime/src/nameuri');
const { isNCName, isXMLName } = require('../../packages/runtime/src/xmlname');
const {
  escapeElementValue, escapeAttributeValue, toXMLStringSpec, toXMLStringList
} = require('../../packages/runtime/src/specstring');
const { xmlNodeFromString, listNodesFromString } = require('../../packages/runtime/src/fromString');
const { inScopeNamespaces } = require('../../packages/runtime/src/nsops');

const {
  _dafny, E4XTypes, E4XSettings, E4XXmlNames, E4XNames, E4XCore,
  E4XPrototype, E4XInternal, E4XConvert, E4XSerialise, E4XToXml,
  E4XAccessors, E4XScope, E4XStatements, E4XIdentifiers
} = oracle;

const { ds, bn, none, some, uriOpt, pbtOptions } = abs;

let document;

before(() => {
  ({ document } = parseHTML('<!DOCTYPE html><html></html>'));
  setOwnerDocument(document);
  setDOMParser(DOMParser);
});

// ── 1. Exhaustive Domain Checks ──────────────────────────────────────────────

describe('Exhaustive domain refinement against Dafny oracle', () => {
  it('isNCName matches XmlNames.dfy#NCName across all 63,488 BMP scalar values + astral boundaries', () => {
    const XN = E4XXmlNames.__default;
    // Exhaustively test every non-surrogate BMP code point as both NameStart and continuation
    for (let cp = 0; cp <= 0xFFFF; cp++) {
      if (cp >= 0xD800 && cp <= 0xDFFF) continue;
      const ch = String.fromCodePoint(cp);
      const startOk = isNCName(ch);
      const dStartOk = XN.NCNameStart(new _dafny.CodePoint(cp));
      if (startOk !== dStartOk) {
        assert.fail(`NCNameStart mismatch at U+${cp.toString(16).toUpperCase()}: runtime=${startOk} dafny=${dStartOk}`);
      }
      const contOk = isNCName('a' + ch);
      const dContOk = XN.NCNameChar(new _dafny.CodePoint(cp));
      if (contOk !== dContOk) {
        assert.fail(`NCNameChar mismatch at U+${cp.toString(16).toUpperCase()}: runtime=${contOk} dafny=${dContOk}`);
      }
    }
    // Astral plane boundary code points (XML 1.0 5th Ed.: [#x10000-#xEFFFF])
    for (const cp of [0x10000, 0x10001, 0x1F600, 0xEFFFE, 0xEFFFF, 0xF0000, 0x10FFFD, 0x10FFFF]) {
      const ch = String.fromCodePoint(cp);
      assert.strictEqual(isNCName(ch), XN.NCName(ds(ch)), `astral start U+${cp.toString(16)}`);
      assert.strictEqual(isNCName('a' + ch), XN.NCName(ds('a' + ch)), `astral cont U+${cp.toString(16)}`);
      assert.strictEqual(isXMLName(ch), E4XNames.__default.IsXmlName(ds(ch)), `isXMLName U+${cp.toString(16)}`);
    }
  });

  it('escapeElementValue and escapeAttributeValue match Serialise.dfy across all 128 ASCII chars + random strings', async () => {
    const S = E4XSerialise.__default;
    for (let cp = 0; cp < 128; cp++) {
      const ch = String.fromCharCode(cp);
      assert.strictEqual(escapeElementValue(ch), h.dafnyStr(S.EscapeElementValue(ds(ch))), `elem ASCII ${cp}`);
      assert.strictEqual(escapeAttributeValue(ch), h.dafnyStr(S.EscapeAttributeValue(ds(ch))), `attr ASCII ${cp}`);
    }
    await fc.assert(
      fc.property(
        fc.string({
          unit: fc.constantFrom(...'aZ09 <&>"\'\t\n\r/=:;éΩ'.split('')),
          minLength: 0,
          maxLength: 32
        }),
        s => {
          assert.strictEqual(escapeElementValue(s), h.dafnyStr(S.EscapeElementValue(ds(s))));
          assert.strictEqual(escapeAttributeValue(s), h.dafnyStr(S.EscapeAttributeValue(ds(s))));
        }
      ),
      pbtOptions()
    );
  });

  it('ToXMLNameString canonical uint32 & @attr boundaries match Convert.dfy#ToXMLNameString', async () => {
    const Cv = E4XConvert.__default;
    const Frame = E4XScope.ScopeFrame;
    const boundaryStrings = [
      '', '0', '1', '9', '10', '42', '2147483647', '4294967294', '4294967295',
      '4294967296', '9999999999', '00', '01', '-0', '-1', '1.0', '1.5',
      '0x10', '1e2', ' 1', '1 ', '*', '@', '@*', '@0', '@1', '@id', 'item', 'foo:bar'
    ];
    const arbNameStr = fc.oneof(
      fc.constantFrom(...boundaryStrings),
      fc.integer({ min: 0, max: 4294967295 }).map(n => String(n)),
      fc.integer({ min: 0, max: 500 }).map(n => '@' + n),
      fc.string({ unit: fc.constantFrom(...'0123456789@*.-+eExXabc '.split('')), minLength: 0, maxLength: 10 })
    );

    await fc.assert(
      fc.property(arbNameStr, abs.arbConcreteUri, (s, defUri) => {
        const dChain = _dafny.Seq.of(
          Frame.create_CarriesDefault(E4XTypes.Namespace.create_Namespace(ds(defUri), some(ds(''))))
        );
        const dRes = Cv.ToXMLNameString(ds(s), dChain);

        setDefaultNamespace(defUri);
        try {
          const el = document.createElement('root');
          setNameUri(el, '');
          const xml = new XML(el);

          if (dRes.is_XmlNameTypeError) {
            assert.throws(() => xml.descendants(s), TypeError, `expected TypeError for ${JSON.stringify(s)}`);
          } else {
            assert.doesNotThrow(() => xml.descendants(s), `unexpected throw for ${JSON.stringify(s)}`);
            if (dRes.is_XmlNameQName) {
              const rQn = new QName(s);
              assert.deepStrictEqual(abs.abstractRuntimeQName(rQn), abs.abstractDafnyQName(dRes.q));
            }
          }
        } finally {
          setDefaultNamespace('');
        }
      }),
      pbtOptions()
    );
  });
});

// ── 2. Differential PBT: Namespace, QName, and Scope Chain ───────────────────

describe('Differential PBT: Namespace, QName, and default xml namespace scope chain', () => {
  const N = E4XNames.__default;
  const QnArg = E4XNames.QNameNsArg;
  const Stmt = E4XStatements.__default;
  const Scope = E4XScope.__default;

  it('Namespace constructors and toString() match Names.dfy across arbitrary inputs', async () => {
    const arbPrefixArg = fc.oneof(
      fc.constantFrom('', 'p', 'ns1', 'bad:p', '1bad', 'a b', '_ok'),
      abs.arbPrefix
    );
    const arbUriArg = fc.oneof(fc.constant(''), abs.arbConcreteUri, fc.constant('http://x.test/ns'));

    await fc.assert(
      fc.property(arbPrefixArg, arbUriArg, (p, u) => {
        // 1-arg URI string
        const d1 = N.NamespaceFromUriString(ds(u));
        const r1 = new Namespace(u);
        assert.deepStrictEqual(abs.abstractRuntimeNs(r1), abs.abstractDafnyNs(d1));
        assert.strictEqual(r1.toString(), h.dafnyStr(N.NamespacePrototypeToString(d1)));

        // 2-arg (prefix, uri) — Names.dfy#NamespaceTwo requires NamespaceTwoDefined
        const defined = N.NamespaceTwoDefined(some(ds(p)), ds(u));
        if (!defined) {
          assert.throws(() => new Namespace(p, u), TypeError);
        } else {
          const d2 = N.NamespaceTwo(some(ds(p)), ds(u));
          const r2 = new Namespace(p, u);
          assert.deepStrictEqual(abs.abstractRuntimeNs(r2), abs.abstractDafnyNs(d2));
          assert.strictEqual(r2.toString(), h.dafnyStr(N.NamespacePrototypeToString(d2)));
        }
      }),
      pbtOptions()
    );
  });

  it('QName construction and scope-chain default xml namespace push/set/pop match Names.dfy + Scope.dfy', async () => {
    const arbScopeOp = fc.oneof(
      abs.arbConcreteUri.map(u => ({ op: 'set', uri: u })),
      fc.constant({ op: 'enter' }),
      fc.constant({ op: 'pop' })
    );

    await fc.assert(
      fc.property(
        fc.array(arbScopeOp, { minLength: 1, maxLength: 12 }),
        fc.oneof(fc.constant('*'), abs.arbLocalName),
        (ops, local) => {
          let dChain = Stmt.InitialScopeChain();
          let depth = 0;
          setDefaultNamespace('');
          try {
            for (const step of ops) {
              if (step.op === 'set') {
                dChain = Stmt.DefaultXmlNamespace(dChain, ds(step.uri));
                setDefaultNamespace(step.uri);
              } else if (step.op === 'enter') {
                dChain = Stmt.EnterFunctionContainingDefault(dChain);
                enterFunctionContainingDefault();
                depth += 1;
              } else if (step.op === 'pop' && depth > 0) {
                dChain = Scope.PopScopeFrame(dChain);
                popScopeFrame();
                depth -= 1;
              }

              const dDef = Scope.GetDefaultNamespace(dChain);
              assert.strictEqual(dDef.is_GotDefault, true);
              assert.deepStrictEqual(
                abs.abstractRuntimeNs(getDefaultNamespace()),
                abs.abstractDafnyNs(dDef.ns)
              );

              // Omitted namespace QName constructor walks the scope chain
              const dQn = N.QNameConstruct(ds(local), QnArg.create_QnAbsent(), dChain);
              const rQn = new QName(local);
              assert.deepStrictEqual(abs.abstractRuntimeQName(rQn), abs.abstractDafnyQName(dQn));
              // Runtime QName.prototype.toString uses brace encoding (Types.dfy#QNameToString)
              assert.strictEqual(rQn.toString(), h.dafnyStr(E4XTypes.__default.QNameToString(dQn)));
            }
          } finally {
            while (depth > 0) {
              popScopeFrame();
              depth -= 1;
            }
            setDefaultNamespace('');
          }
        }
      ),
      pbtOptions()
    );
  });
});

// ── 3. Differential PBT: Read Path, Prototype Methods, Normalize, Descendants ─

describe('Differential PBT: XML read path, prototype methods, descendants, and normalize', () => {
  const C = E4XCore.__default;
  const P = E4XPrototype.__default;
  const I = E4XInternal.__default;
  const T = E4XTypes.__default;

  it('[[Get]], [[HasProperty]], children, elements, attributes, text, comments, content predicates agree with full α', async () => {
    const arbTree = abs.arbElementSpec({ maxDepth: 2, maxChildren: 4, maxAttrs: 3, allowNullUri: true });
    const arbKey = fc.oneof(
      fc.constantFrom('0', '1', '*', '@*'),
      abs.arbLocalName,
      abs.arbAttrName.map(a => '@' + a)
    );

    await fc.assert(
      fc.property(arbTree, arbKey, abs.arbLocalName, (spec, keyStr, elemName) => {
        const { dNode, rXml } = abs.buildImmutablePair(spec, document);

        // Basic properties
        assert.strictEqual(rXml.length(), abs.num(P.length(dNode)));
        assert.strictEqual(rXml.nodeKind(), h.dafnyStr(P.nodeKind(dNode)));
        assert.strictEqual(rXml.localName(), h.dafnyStringOption(P.localName(dNode)));
        assert.deepStrictEqual(abs.abstractRuntimeQName(rXml.name()), h.dafnyQNameOption(P.name(dNode)));
        assert.strictEqual(rXml.hasSimpleContent(), P.hasSimpleContent(dNode));
        assert.strictEqual(rXml.hasComplexContent(), P.hasComplexContent(dNode));

        // Prototype accessors — full canonical node list equality (not just counts!)
        assert.deepStrictEqual(abs.abstractRuntimeList(rXml.children()), abs.abstractDafnyList(P.children(dNode)));
        assert.deepStrictEqual(abs.abstractRuntimeList(rXml.attributes()), abs.abstractDafnyList(P.attributes(dNode)));
        assert.deepStrictEqual(abs.abstractRuntimeList(rXml.text()), abs.abstractDafnyList(P.text(dNode)));
        assert.deepStrictEqual(abs.abstractRuntimeList(rXml.comments()), abs.abstractDafnyList(P.comments(dNode)));
        assert.deepStrictEqual(abs.abstractRuntimeList(rXml.elements()), abs.abstractDafnyList(P.elements(dNode, ds('*'))));
        assert.deepStrictEqual(
          abs.abstractRuntimeList(rXml.elements(new QName(null, elemName))),
          abs.abstractDafnyList(P.elements(dNode, ds(elemName)))
        );

        // [[Get]] and [[HasProperty]]
        const dKey = T.ParsePropertyKey(ds(keyStr));
        assert.deepStrictEqual(abs.abstractRuntimeList(rXml._get(keyStr)), abs.abstractDafnyList(C.Get(dNode, dKey)));
        assert.strictEqual(rXml._hasProperty(keyStr), C.HasProperty(dNode, dKey));
      }),
      pbtOptions()
    );
  });

  it('processingInstructions() and PI serialisation match Prototype.dfy + Serialise.dfy across arbitrary PI lists', async () => {
    const arbPiList = fc.array(
      fc.record({ target: abs.arbPiTarget, data: abs.arbCommentText }),
      { minLength: 0, maxLength: 5 }
    );
    const S = E4XSerialise.__default;

    await fc.assert(
      fc.property(arbPiList, abs.arbPiTarget, (pis, queryTarget) => {
        const dKids = pis.map(p => h.makePI(oracle, p.target, p.data));
        const dEl = E4XTypes.XMLNode.create_XMLNode(
          E4XTypes.NodeKind.create_Element(),
          some(E4XTypes.QName.create_QName(some(ds('')), ds('root'))),
          ds(''),
          _dafny.Seq.of(...dKids),
          _dafny.Seq.of(),
          _dafny.Seq.of()
        );
        const rDom = h.mockElement(pis.map(p => h.mockPI(p.target, p.data)), [], 'root', '');
        const rXml = new XML(rDom);

        assert.deepStrictEqual(
          abs.abstractRuntimeList(rXml.processingInstructions()),
          abs.abstractDafnyList(P.processingInstructions(dEl, ds('*')))
        );
        assert.deepStrictEqual(
          abs.abstractRuntimeList(rXml.processingInstructions(new QName(null, queryTarget))),
          abs.abstractDafnyList(P.processingInstructions(dEl, ds(queryTarget)))
        );
        const dOpts = E4XSettings.XMLSettings.create_XMLSettings(true, false, true, false, bn(2));
        const rStr = toXMLStringSpec(rDom, [], 0, {
          ignoreComments: true, ignoreProcessingInstructions: false, ignoreWhitespace: true,
          prettyPrinting: false, prettyIndent: 2
        });
        assert.strictEqual(rStr, h.dafnyStr(S.ToXMLStringSpec(dEl, _dafny.Seq.of(), bn(0), dOpts)));
      }),
      pbtOptions()
    );
  });

  it('descendants() matches Internal.dfy#Descendants across arbitrary nested trees', async () => {
    const arbTree = abs.arbElementSpec({ maxDepth: 3, maxChildren: 3, maxAttrs: 2, allowNullUri: false });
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
      fc.property(arbTree, arbDescQuery, (spec, query) => {
        const { dNode, rXml } = abs.buildImmutablePair(spec, document);
        const rOut = rXml.descendants(query.r);
        const dOut = I.Descendants(dNode, query.d);
        assert.deepStrictEqual(abs.abstractRuntimeList(rOut), abs.abstractDafnyList(dOut));
      }),
      pbtOptions()
    );
  });

  it('normalize() and copy() match Internal.dfy#Normalize / Copy on arbitrary trees with adjacent & empty text nodes', async () => {
    const arbTextHeavyTree = abs.arbElementSpec({
      maxDepth: 2,
      maxChildren: 5,
      maxAttrs: 2,
      allowNullUri: false
    });

    await fc.assert(
      fc.property(arbTextHeavyTree, spec => {
        const { dNode, rXml } = abs.buildImmutablePair(spec, document);

        // copy() preserves exact canonical tree while creating a fresh DOM node
        const rCopy = rXml.copy();
        assert.notStrictEqual(rCopy.domNode, rXml.domNode);
        assert.deepStrictEqual(abs.abstractRuntimeNode(rCopy), abs.abstractDafnyNode(I.Copy(dNode)));

        // normalize() merges adjacent text nodes and drops empty text nodes recursively
        rCopy.normalize();
        const dNorm = I.Normalize(dNode);
        assert.deepStrictEqual(abs.abstractRuntimeNode(rCopy), abs.abstractDafnyNode(dNorm));
      }),
      pbtOptions()
    );
  });

  it('XMLList.normalize() matches Internal.dfy#NormalizeList on arbitrary mixed XMLLists', async () => {
    const arbItem = fc.oneof(
      fc.record({ kind: fc.constant('text'), value: abs.arbSafeText }),
      abs.arbElementSpec({ maxDepth: 1, maxChildren: 3, maxAttrs: 1, allowNullUri: false })
    );

    await fc.assert(
      fc.property(fc.array(arbItem, { minLength: 0, maxLength: 6 }), specs => {
        const pairs = specs.map(s => abs.buildImmutablePair(s, document));
        const rList = new XMLList(pairs.map(p => p.rXml));
        const dItems = _dafny.Seq.of(...pairs.map(p => p.dNode));

        rList.normalize();
        const dNorm = I.NormalizeList(dItems);
        assert.deepStrictEqual(abs.abstractRuntimeList(rList), abs.abstractDafnyList(dNorm));
      }),
      pbtOptions()
    );
  });
});

// ── 4. Differential PBT: Compositional FilterExpr DSL (§11.2.4) ──────────────

describe('Differential PBT: FilterAccessorExpr (§11.2.4)', () => {
  const A = E4XAccessors.__default;
  const FB = E4XAccessors.FilterBase;
  const Frame = E4XScope.ScopeFrame;

  it('XML.filter() and XMLList.filter() match Accessors.dfy#FilterAccessorExpr on qualified, wildcard, and int-boundary FilterExpr ASTs', async () => {
    const arbItemSpec = abs.arbElementSpec({
      maxDepth: 2,
      maxChildren: 3,
      maxAttrs: 3,
      allowNullUri: false,
      allowNamespaces: true,
      arbText: fc.oneof(abs.arbTrickyIntText, abs.arbSafeText)
    });

    await fc.assert(
      fc.property(
        abs.arbConcreteUri.chain(defUri =>
          fc.tuple(
            fc.constant(defUri),
            fc.array(arbItemSpec, { minLength: 0, maxLength: 5 }),
            arbItemSpec,
            abs.arbFilterExprPair(2, defUri)
          )
        ),
        ([defUri, itemSpecs, singleSpec, exprPair]) => {
          const dChain = _dafny.Seq.of(
            Frame.create_CarriesDefault(E4XTypes.Namespace.create_Namespace(ds(defUri), some(ds(''))))
          );

          setDefaultNamespace(defUri);
          try {
            // XMLList.prototype.filter (FilterList base)
            const pairs = itemSpecs.map(s => abs.buildImmutablePair(s, document));
            const rList = new XMLList(pairs.map(p => p.rXml));
            const dListBase = FB.create_FilterList(_dafny.Seq.of(...pairs.map(p => p.dNode)));

            const rListOut = rList.filter(exprPair.r);
            const dListOut = A.FilterAccessorExpr(dChain, dListBase, exprPair.d);
            assert.strictEqual(dListOut.is_FilterNodes, true);
            assert.deepStrictEqual(abs.abstractRuntimeList(rListOut), abs.abstractDafnyList(dListOut.items));

            // XML.prototype.filter (FilterXml base)
            const singlePair = abs.buildImmutablePair(singleSpec, document);
            const dXmlBase = FB.create_FilterXml(singlePair.dNode);
            const rXmlOut = singlePair.rXml.filter(exprPair.r);
            const dXmlOut = A.FilterAccessorExpr(dChain, dXmlBase, exprPair.d);
            assert.strictEqual(dXmlOut.is_FilterNodes, true);
            assert.deepStrictEqual(abs.abstractRuntimeList(rXmlOut), abs.abstractDafnyList(dXmlOut.items));
          } finally {
            setDefaultNamespace('');
          }
        }
      ),
      pbtOptions(120)
    );
  });
});

// ── 5. Differential PBT: Serialisation (§10.2) ───────────────────────────────

describe('Differential PBT: ToXMLStringSpec and ToXMLStringList (§10.2)', () => {
  const S = E4XSerialise.__default;

  it('toXMLStringSpec matches Serialise.dfy#ToXMLStringSpec across arbitrary trees, namespaces, and settings', async () => {
    const arbTree = abs.arbElementSpec({
      maxDepth: 2,
      maxChildren: 3,
      maxAttrs: 2,
      allowNullUri: false,
      allowNamespaces: true
    });
    const arbSettings = fc.record({
      prettyPrinting: fc.boolean(),
      prettyIndent: fc.integer({ min: 0, max: 4 })
    });

    await fc.assert(
      fc.property(arbTree, arbSettings, (spec, opts) => {
        const { dNode, rXml } = abs.buildImmutablePair(spec, document);
        const dOpts = E4XSettings.XMLSettings.create_XMLSettings(true, true, true, opts.prettyPrinting, bn(opts.prettyIndent));
        const rOpts = {
          ignoreComments: true,
          ignoreProcessingInstructions: true,
          ignoreWhitespace: true,
          prettyPrinting: opts.prettyPrinting,
          prettyIndent: opts.prettyIndent
        };

        const rStr = toXMLStringSpec(rXml.domNode, [], 0, rOpts);
        const dStr = h.dafnyStr(S.ToXMLStringSpec(dNode, _dafny.Seq.of(), bn(0), dOpts));
        assert.strictEqual(rStr, dStr);
      }),
      pbtOptions()
    );
  });

  it('toXMLStringList matches Serialise.dfy#ToXMLStringList across arbitrary XMLLists', async () => {
    const arbTree = abs.arbElementSpec({
      maxDepth: 1,
      maxChildren: 2,
      maxAttrs: 2,
      allowNullUri: false,
      allowNamespaces: true
    });

    await fc.assert(
      fc.property(
        fc.array(arbTree, { minLength: 0, maxLength: 4 }),
        fc.boolean(),
        fc.integer({ min: 0, max: 3 }),
        (specs, prettyPrinting, prettyIndent) => {
          const pairs = specs.map(s => abs.buildImmutablePair(s, document));
          const dOpts = E4XSettings.XMLSettings.create_XMLSettings(true, true, true, prettyPrinting, bn(prettyIndent));
          const rOpts = {
            ignoreComments: true,
            ignoreProcessingInstructions: true,
            ignoreWhitespace: true,
            prettyPrinting,
            prettyIndent
          };

          const rStr = toXMLStringList(pairs.map(p => p.rXml.domNode), [], rOpts);
          const dStr = h.dafnyStr(
            S.ToXMLStringList(_dafny.Seq.of(...pairs.map(p => p.dNode)), _dafny.Seq.of(), dOpts)
          );
          assert.strictEqual(rStr, dStr);
        }
      ),
      pbtOptions()
    );
  });
});

// ── 6. Differential PBT: String Parsing (§10.3.1 / §10.4.1) ──────────────────

describe('Differential PBT: ToXMLFromString and ToXMLListFromString (§10.3.1 / §10.4.1)', () => {
  const X = E4XToXml.__default;

  // Generate well-formed XML strings including entity references (#35) and
  // prefixed/default namespaces (#36) — omitting PIs because linkedom's XML
  // DOMParser drops processing instructions.
  const arbPlainText = fc.oneof(
    fc.constantFrom('a &amp; b', '  &lt;x&gt;  ', 'x &amp; y &gt; z', '&quot;hi&quot;'),
    fc.string({
      unit: fc.constantFrom(...'abc012 _-'.split('')),
      minLength: 1,
      maxLength: 8
    })
  );

  const arbXmlFragment = fc.letrec(tie => ({
    leaf: fc.oneof(
      arbPlainText,
      fc.constant('   '),
      fc.constant('<!-- note -->')
    ),
    elem: fc.record({
      tag: fc.constantFrom('a', 'b', 'item', 'box'),
      defaultNs: fc.option(fc.constantFrom('', 'urn:d1', 'urn:d2'), { nil: null }),
      prefNs: fc.option(fc.constantFrom(['m', 'urn:m1'], ['m', 'urn:m2'], ['p', 'urn:p1']), { nil: null }),
      attrs: fc.uniqueArray(
        fc.record({
          name: fc.constantFrom('id', 'k', 'v'),
          val: fc.constantFrom('', '1', 'ok', 'a &amp; b')
        }),
        { maxLength: 2, selector: a => a.name }
      ),
      kids: fc.array(fc.oneof(tie('leaf'), tie('elem')), { minLength: 0, maxLength: 3 })
    }).map(({ tag, defaultNs, prefNs, attrs, kids }) => {
      const nsAttr = (defaultNs !== null ? ` xmlns="${defaultNs}"` : '') +
        (prefNs ? ` xmlns:${prefNs[0]}="${prefNs[1]}"` : '');
      const attrStr = attrs.map(a => ` ${a.name}="${a.val}"`).join('');
      if (kids.length === 0) return `<${tag}${nsAttr}${attrStr}/>`;
      return `<${tag}${nsAttr}${attrStr}>${kids.join('')}</${tag}>`;
    })
  }));

  // Compare structural XML tree (kinds, QNames, text, attributes, children);
  // namespace equivalence is verified via inScopeNamespaces() and full
  // toXMLStringSpec() on both root and child elements below.
  function withoutLocalNs(node) {
    return {
      kind: node.kind,
      name: node.name,
      value: node.value,
      attributes: node.attributes.map(withoutLocalNs),
      children: node.children.map(withoutLocalNs)
    };
  }

  it('xmlNodeFromString matches ToXml.dfy#ToXMLFromString across generated XML, entity refs, and child toXMLString', async () => {
    const S = E4XSerialise.__default;
    const arbParseOpts = fc.record({
      ignoreComments: fc.boolean(),
      ignoreProcessingInstructions: fc.boolean(),
      ignoreWhitespace: fc.boolean(),
      prettyPrinting: fc.boolean(),
      defaultUri: fc.constantFrom('', 'urn:default')
    });

    await fc.assert(
      fc.property(arbXmlFragment.elem, arbParseOpts, (xmlStr, opts) => {
        const saved = XML.settings();
        XML.setSettings({
          ignoreComments: opts.ignoreComments,
          ignoreProcessingInstructions: opts.ignoreProcessingInstructions,
          ignoreWhitespace: opts.ignoreWhitespace,
          prettyPrinting: opts.prettyPrinting,
          prettyIndent: 2
        });
        setDefaultNamespace(opts.defaultUri);
        try {
          const dOpts = E4XSettings.XMLSettings.create_XMLSettings(
            opts.ignoreComments,
            opts.ignoreProcessingInstructions,
            opts.ignoreWhitespace,
            opts.prettyPrinting,
            bn(2)
          );
          const dOut = X.ToXMLFromString(ds(xmlStr), ds(opts.defaultUri), dOpts);
          assert.strictEqual(dOut.is_ToXmlNode, true, `Dafny rejected generated XML: ${xmlStr}`);

          const rDom = xmlNodeFromString(xmlStr);
          assert.deepStrictEqual(
            withoutLocalNs(abs.abstractRuntimeNode(rDom)),
            withoutLocalNs(abs.abstractDafnyNode(dOut.node))
          );

          // Compare resolved in-scope namespaces on root element
          const rNs = inScopeNamespaces(rDom).map(abs.abstractRuntimeNs);
          const dNs = Array.from(dOut.node.inScopeNamespaces, abs.abstractDafnyNs);
          assert.deepStrictEqual(rNs, dNs);

          // Compare toXMLStringSpec on root AND on every direct element child (#35 & #36)
          const rOpts = XML.settings();
          assert.strictEqual(
            toXMLStringSpec(rDom, [], 0, rOpts),
            h.dafnyStr(S.ToXMLStringSpec(dOut.node, _dafny.Seq.of(), bn(0), dOpts))
          );
          const rKids = Array.from(rDom.childNodes);
          for (let i = 0; i < rKids.length; i += 1) {
            if (rKids[i].nodeType === 1) {
              assert.strictEqual(
                toXMLStringSpec(rKids[i], [], 0, rOpts),
                h.dafnyStr(S.ToXMLStringSpec(dOut.node.children[i], _dafny.Seq.of(), bn(0), dOpts))
              );
            }
          }
        } finally {
          XML.setSettings(saved);
          setDefaultNamespace('');
        }
      }),
      pbtOptions()
    );
  });

  it('listNodesFromString matches ToXml.dfy#ToXMLListFromString across generated XML fragments', async () => {
    await fc.assert(
      fc.property(
        fc.array(arbXmlFragment.elem, { minLength: 0, maxLength: 3 }),
        fc.constantFrom('', 'urn:list'),
        (frags, defaultUri) => {
          const xmlStr = frags.join('');
          const saved = XML.settings();
          XML.setSettings({ ignoreComments: true, ignoreProcessingInstructions: true, ignoreWhitespace: true });
          setDefaultNamespace(defaultUri);
          try {
            const dOpts = E4XSettings.XMLSettings.create_XMLSettings(true, true, true, true, bn(2));
            const dOut = X.ToXMLListFromString(ds(xmlStr), ds(defaultUri), dOpts);
            assert.strictEqual(dOut.is_ToXmlList, true);

            const rNodes = listNodesFromString(xmlStr);
            assert.deepStrictEqual(
              rNodes.map(n => withoutLocalNs(abs.abstractRuntimeNode(n))),
              Array.from(dOut.nodes, n => withoutLocalNs(abs.abstractDafnyNode(n)))
            );
          } finally {
            XML.setSettings(saved);
            setDefaultNamespace('');
          }
        }
      ),
      pbtOptions(50)
    );
  });
});

// ── 7. Differential PBT: Qualified Identifiers & Convert Dispatch ────────────

describe('Differential PBT: QualifiedIdentifier (§11.1.2 / §13.3.2) and Convert Dispatch (§10.3–§10.5)', () => {
  const Ident = E4XIdentifiers.__default;
  const QN = E4XIdentifiers.QualNs;
  const Cv = E4XConvert.__default;
  const Tx = E4XConvert.ToXmlArg;
  const Tl = E4XConvert.ToXmlListArg;
  const NI = E4XConvert.NameInput;

  it('2-arg new QName(ns, local) matches Identifiers.dfy#QualifiedIdentifier across null, Namespace, QName, string, and residue', async () => {
    const arbQualNs = fc.oneof(
      fc.constant({ r: null, d: QN.create_QualNull(), valid: true }),
      abs.arbConcreteUri.map(u => ({
        r: new Namespace(u),
        d: QN.create_QualNamespace(E4XNames.__default.NamespaceFromUriString(ds(u))),
        valid: true
      })),
      fc.tuple(abs.arbPrefix, fc.constantFrom('urn:a', 'urn:b', 'http://example.com/ns')).map(([p, u]) => ({
        r: new Namespace(p, u),
        d: QN.create_QualNamespace(E4XNames.__default.NamespaceTwo(some(ds(p)), ds(u))),
        valid: true
      })),
      fc.tuple(abs.arbNullableUri, fc.oneof(fc.constant('*'), abs.arbLocalName)).map(([u, ln]) => ({
        r: new QName(u, ln),
        d: QN.create_QualQName(E4XTypes.QName.create_QName(uriOpt(u), ds(ln))),
        valid: true
      })),
      abs.arbConcreteUri.map(u => ({
        r: u,
        d: QN.create_QualString(ds(u)),
        valid: true
      })),
      fc.constantFrom(42, true, false, {}, []).map(bad => ({
        r: bad,
        d: QN.create_QualResidue(),
        valid: false
      }))
    );

    const arbLocalArg = fc.oneof(
      fc.oneof(fc.constant('*'), abs.arbLocalName).map(s => ({ r: s, local: s })),
      fc.tuple(abs.arbNullableUri, fc.oneof(fc.constant('*'), abs.arbLocalName)).map(([u, ln]) => ({
        r: new QName(u, ln),
        local: ln
      }))
    );

    await fc.assert(
      fc.property(arbQualNs, arbLocalArg, (nsArg, localArg) => {
        const dRes = Ident.QualifiedIdentifier(nsArg.d, ds(localArg.local));
        if (!nsArg.valid) {
          assert.strictEqual(dRes.is_QualUnresolved, true);
          assert.throws(() => new QName(nsArg.r, localArg.r), TypeError);
        } else {
          assert.strictEqual(dRes.is_QualValue, true);
          const rQn = new QName(nsArg.r, localArg.r);
          assert.deepStrictEqual(abs.abstractRuntimeQName(rQn), abs.abstractDafnyQName(dRes.q));
          assert.strictEqual(rQn.toString(), h.dafnyStr(E4XTypes.__default.QNameToString(dRes.q)));
        }
      }),
      pbtOptions(120)
    );
  });

  it('ToXMLDispatch, ToXMLListDispatch, and ToAttributeNameDispatch match runtime XML/XMLList/attribute()', async () => {
    const arbItem = fc.oneof(
      abs.arbElementSpec({ maxDepth: 1, maxChildren: 2, maxAttrs: 2, allowNullUri: false }),
      fc.record({ kind: fc.constant('text'), value: abs.arbSafeText })
    );

    const arbAttrArg = fc.oneof(
      fc.constantFrom('*', 'id', 'code', 'active').map(s => ({
        r: s,
        d: NI.create_StringName(ds(s)),
        valid: true
      })),
      fc.tuple(abs.arbNullableUri, fc.oneof(fc.constant('*'), abs.arbAttrName)).map(([u, ln]) => ({
        r: new QName(u, ln),
        d: NI.create_QNameName(E4XTypes.QName.create_QName(uriOpt(u), ds(ln))),
        valid: true
      })),
      fc.constantFrom(
        { r: undefined, d: NI.create_UndefinedName(), valid: false },
        { r: null, d: NI.create_NullName(), valid: false },
        { r: true, d: NI.create_BooleanName(true), valid: false },
        { r: 7, d: NI.create_NumberName(), valid: false }
      )
    );

    await fc.assert(
      fc.property(
        abs.arbElementSpec({ maxDepth: 1, maxChildren: 2, maxAttrs: 3, allowNullUri: false }),
        fc.array(arbItem, { minLength: 0, maxLength: 3 }),
        arbAttrArg,
        fc.constantFrom({}, 123, true, false),
        (hostSpec, listSpecs, attrArg, badObj) => {
          const host = abs.buildImmutablePair(hostSpec, document);
          const listPairs = listSpecs.map(s => abs.buildImmutablePair(s, document));
          const rList = new XMLList(listPairs.map(p => p.rXml));
          const dItems = _dafny.Seq.of(...listPairs.map(p => p.dNode));

          // ToXMLDispatch on single XML, 0/1/2+ XMLList, and invalid objects
          const dToXmlNode = Cv.ToXMLDispatch(Tx.create_ToXmlNode(host.dNode));
          assert.strictEqual(dToXmlNode.is_ToXmlValue, true);
          assert.deepStrictEqual(abs.abstractRuntimeNode(host.rXml), abs.abstractDafnyNode(dToXmlNode.node));

          const dToXmlList = Cv.ToXMLDispatch(Tx.create_ToXmlItems(dItems));
          if (listPairs.length === 1) {
            assert.strictEqual(dToXmlList.is_ToXmlValue, true);
            assert.deepStrictEqual(
              abs.abstractRuntimeNode(rList.item(0)),
              abs.abstractDafnyNode(dToXmlList.node)
            );
          } else {
            assert.strictEqual(dToXmlList.is_ToXmlTypeError, true);
            assert.throws(() => XMLList.prototype.nodeKind.call(rList), TypeError);
          }

          assert.strictEqual(Cv.ToXMLDispatch(Tx.create_ToXmlOtherObject()).is_ToXmlTypeError, true);
          assert.throws(() => new XML(badObj), TypeError);

          // ToXMLListDispatch on XML, XMLList, and invalid objects
          const dToListXml = Cv.ToXMLListDispatch(Tl.create_ToXmlListXml(host.dNode));
          assert.strictEqual(dToListXml.is_ToXmlListValue, true);
          assert.deepStrictEqual(
            abs.abstractRuntimeList(new XMLList([host.rXml])),
            abs.abstractDafnyList(dToListXml.items)
          );

          const dToListItems = Cv.ToXMLListDispatch(Tl.create_ToXmlListItems(dItems));
          assert.strictEqual(dToListItems.is_ToXmlListValue, true);
          assert.deepStrictEqual(abs.abstractRuntimeList(rList), abs.abstractDafnyList(dToListItems.items));

          assert.strictEqual(Cv.ToXMLListDispatch(Tl.create_ToXmlListOtherObject()).is_ToXmlListTypeError, true);
          assert.throws(() => new XMLList(badObj), TypeError);

          // ToAttributeNameDispatch against XML.attribute() and XMLList.attribute()
          const dAttrName = Cv.ToAttributeNameDispatch(attrArg.d);
          if (!attrArg.valid) {
            assert.strictEqual(dAttrName.is_AttrTypeError, true);
            assert.throws(() => host.rXml.attribute(attrArg.r), TypeError);
            assert.throws(() => rList.attribute(attrArg.r), TypeError);
          } else {
            assert.strictEqual(dAttrName.is_AttrValue, true);
            const dAttrKey = E4XTypes.XMLPropertyKey.create_AttrQuery(
              dAttrName.name.localName,
              dAttrName.name.uri
            );
            assert.deepStrictEqual(
              abs.abstractRuntimeList(host.rXml.attribute(attrArg.r)),
              abs.abstractDafnyList(E4XCore.__default.Get(host.dNode, dAttrKey))
            );
            assert.deepStrictEqual(
              abs.abstractRuntimeList(rList.attribute(attrArg.r)),
              abs.abstractDafnyList(E4XAccessors.__default.ListAttributeByName(dItems, attrArg.d).items)
            );
          }
        }
      ),
      pbtOptions(100)
    );
  });
});
