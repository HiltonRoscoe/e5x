'use strict';

/**
 * Phase 2 PBT suite:
 *   1. Adversarial / malformed XML negative parity fuzzing against XmlParse.dfy
 *   2. Rich valid XML parsing (prefixed tags & attrs, CDATA, numeric char refs,
 *      xmlns shadowing & undeclaration) with root + child toXMLStringSpec checks
 *   3. Tagged template & initialiser differential PBT (assembleXml, assembleXmlList,
 *      xml``, xmlList`` with content, attribute-value, and tag-name holes)
 */

const { describe, it, before } = require('node:test');
const assert = require('node:assert/strict');
const fc = require('fast-check');
const { parseHTML, DOMParser } = require('linkedom');

const oracle = require('../e4x-core.js');
const h = require('./helpers');
const abs = require('./abstraction');

const {
  XML, XMLList, xml, xmlList,
  setOwnerDocument, setDOMParser, setDefaultNamespace
} = require('../../packages/runtime/src/node');
const { xmlNodeFromString } = require('../../packages/runtime/src/fromString');
const { assembleXml, assembleXmlList } = require('../../packages/runtime/src/assemble');
const { toXMLStringSpec } = require('../../packages/runtime/src/specstring');

const {
  _dafny, E4XTypes, E4XSettings, E4XToXml, E4XSerialise, E4XInitialiser
} = oracle;

const X = E4XToXml.__default;
const S = E4XSerialise.__default;
const Init = E4XInitialiser.__default;
const Hole = E4XInitialiser.HoleValue;

const { ds, bn, some, pbtOptions } = abs;

let document;

before(() => {
  ({ document } = parseHTML('<!DOCTYPE html><html></html>'));
  setOwnerDocument(document);
  setDOMParser(DOMParser);
});

function withoutLocalNs(node) {
  return {
    kind: node.kind,
    name: node.name,
    value: node.value,
    attributes: [...node.attributes]
      .map(withoutLocalNs)
      .sort((a, b) =>
        `${a.name?.uri ?? ''}\0${a.name?.localName ?? ''}`.localeCompare(
          `${b.name?.uri ?? ''}\0${b.name?.localName ?? ''}`
        )
      ),
    children: node.children.map(withoutLocalNs)
  };
}

// ── 1. Malformed XML Negative Parity Fuzzer ──────────────────────────────────

describe('Differential PBT: malformed XML accept/reject parity against XmlParse.dfy', () => {
  const arbTag = fc.constantFrom('a', 'b', 'item', 'box');
  const arbAttr = fc.constantFrom('id', 'k', 'x');
  const arbPref = fc.constantFrom('p', 'q', 'u');

  const arbMalformedXml = fc.oneof(
    // Mismatched end tag
    fc.tuple(arbTag, arbTag).filter(([a, b]) => a !== b).map(([a, b]) => `<${a}></${b}>`),
    // Unclosed start tag
    arbTag.map(a => `<${a}>`),
    // Extra closing tag
    arbTag.map(a => `<${a}/></${a}>`),
    // Multiple root elements (rejected by ToXMLFromString)
    fc.tuple(arbTag, arbTag).map(([a, b]) => `<${a}/><${b}/>`),
    // Trailing text after root element
    arbTag.map(a => `<${a}/>extra`),
    // Duplicate attribute on same start tag
    fc.tuple(arbTag, arbAttr).map(([a, k]) => `<${a} ${k}="1" ${k}="2"/>`),
    // Duplicate xmlns / xmlns:prefix on same start tag
    arbTag.map(a => `<${a} xmlns="urn:1" xmlns="urn:2"/>`),
    fc.tuple(arbTag, arbPref).map(([a, p]) => `<${a} xmlns:${p}="urn:1" xmlns:${p}="urn:2"/>`),
    // Unbound element prefix
    fc.tuple(arbPref, arbTag).map(([p, a]) => `<${p}:${a}/>`),
    // Unbound attribute prefix
    fc.tuple(arbTag, arbPref, arbAttr).map(([a, p, k]) => `<${a} ${p}:${k}="1"/>`),
    // Reserved / illegal namespace bindings (Namespaces in XML 1.0 §3)
    arbTag.map(a => `<${a} xmlns:xml="urn:wrong"/>`),
    arbTag.map(a => `<${a} xmlns:xmlns="urn:bad"/>`),
    fc.tuple(arbTag, arbPref).map(([a, p]) => `<${a} xmlns:${p}=""/>`),
    // Invalid tag or attribute names
    fc.constantFrom('<1a/>', '<a:b:c/>', '<a 1k="1"/>', '<:a/>', '<a:/>'),
    // Unclosed attribute quote / comment / CDATA
    fc.constantFrom('<a id="1/>', '<a><!-- unclosed</a>', '<a><![CDATA[unclosed</a>'),
    // Raw unescaped '<' or bare '&' in text
    fc.constantFrom('<a>x < y</a>', '<a>a & b</a>', '<a>&unknown;</a>')
  );

  it('xmlNodeFromString and ToXMLFromString agree on accepting vs rejecting malformed XML', async () => {
    const dOpts = E4XSettings.XMLSettings.create_XMLSettings(true, true, true, false, bn(2));
    const saved = XML.settings();
    XML.setSettings({ ignoreComments: true, ignoreProcessingInstructions: true, ignoreWhitespace: true });
    setDefaultNamespace('');
    try {
      await fc.assert(
        fc.property(arbMalformedXml, badXml => {
          const dOut = X.ToXMLFromString(ds(badXml), ds(''), dOpts);
          let rNode = null;
          let rThrew = false;
          try {
            rNode = xmlNodeFromString(badXml);
          } catch {
            rThrew = true;
          }
          assert.strictEqual(
            !rThrew,
            dOut.is_ToXmlNode,
            `Accept/reject mismatch on ${JSON.stringify(badXml)}: runtimeThrew=${rThrew}, dafnyAccepted=${dOut.is_ToXmlNode}`
          );
          if (!rThrew && dOut.is_ToXmlNode) {
            assert.deepStrictEqual(
              withoutLocalNs(abs.abstractRuntimeNode(rNode)),
              withoutLocalNs(abs.abstractDafnyNode(dOut.node))
            );
          }
        }),
        pbtOptions(120)
      );
    } finally {
      XML.setSettings(saved);
      setDefaultNamespace('');
    }
  });
});

// ── 2. Rich Valid XML: Prefixed Elements & Attrs, CDATA, Numeric Char Refs ───

describe('Differential PBT: rich valid XML (prefixed tags/attrs, CDATA, char refs)', () => {
  const arbTextPiece = fc.oneof(
    fc.constantFrom(
      'plain', 'a &amp; b', '  &lt;x&gt;  ', '&#65;&#x42;',
      '<![CDATA[a < b & c]]>', 'pre<![CDATA[&mid]]>post', '   '
    ),
    fc.string({ unit: fc.constantFrom(...'abc012 _-'.split('')), minLength: 1, maxLength: 6 })
  );

  const arbRichXml = fc.record({
    rootDefault: fc.option(fc.constantFrom('', 'urn:r'), { nil: null }),
    rootPref: fc.constantFrom(['m', 'urn:m1'], ['p', 'urn:p1']),
    childPrefixed: fc.boolean(),
    childAttrPrefixed: fc.boolean(),
    childDefault: fc.option(fc.constantFrom('', 'urn:c'), { nil: null }),
    childShadowPref: fc.boolean(),
    text1: arbTextPiece,
    text2: arbTextPiece
  }).map(cfg => {
    const [p, pu] = cfg.rootPref;
    const rootNs = (cfg.rootDefault !== null ? ` xmlns="${cfg.rootDefault}"` : '') + ` xmlns:${p}="${pu}"`;
    const childNs = (cfg.childDefault !== null ? ` xmlns="${cfg.childDefault}"` : '') +
      (cfg.childShadowPref ? ` xmlns:${p}="urn:shadow"` : '');
    const childTag = cfg.childPrefixed ? `${p}:child` : 'child';
    const childAttr = cfg.childAttrPrefixed ? ` ${p}:k="v1"` : ' k="v1"';
    return `<root${rootNs}><${childTag}${childNs}${childAttr}>${cfg.text1}</${childTag}><note>${cfg.text2}</note></root>`;
  });

  it('xmlNodeFromString + toXMLStringSpec (root & child) match Dafny on prefixed tags/attrs, CDATA, and char refs', async () => {
    const arbOpts = fc.record({
      ignoreWhitespace: fc.boolean(),
      prettyPrinting: fc.boolean(),
      defaultUri: fc.constantFrom('', 'urn:def')
    });

    await fc.assert(
      fc.property(arbRichXml, arbOpts, (xmlStr, opts) => {
        const saved = XML.settings();
        XML.setSettings({
          ignoreComments: true,
          ignoreProcessingInstructions: true,
          ignoreWhitespace: opts.ignoreWhitespace,
          prettyPrinting: opts.prettyPrinting,
          prettyIndent: 2
        });
        setDefaultNamespace(opts.defaultUri);
        try {
          const dOpts = E4XSettings.XMLSettings.create_XMLSettings(
            true, true, opts.ignoreWhitespace, opts.prettyPrinting, bn(2)
          );
          const dOut = X.ToXMLFromString(ds(xmlStr), ds(opts.defaultUri), dOpts);
          assert.strictEqual(dOut.is_ToXmlNode, true, `Dafny rejected rich XML: ${xmlStr}`);

          const rDom = xmlNodeFromString(xmlStr);
          assert.deepStrictEqual(
            withoutLocalNs(abs.abstractRuntimeNode(rDom)),
            withoutLocalNs(abs.abstractDafnyNode(dOut.node))
          );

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
      pbtOptions(80)
    );
  });
});

// ── 3. Tagged Templates & Initialiser PBT (§11.1.4 / §11.1.5) ────────────────

describe('Differential PBT: AssembleXml, AssembleXmlList, xml``, and xmlList`` (§11.1.4 / §11.1.5)', () => {
  const compactDafny = E4XSettings.XMLSettings.create_XMLSettings(true, true, true, false, bn(2));

  const arbHoleString = fc.oneof(
    fc.constantFrom('', 'plain', 'a & b', '<tag>', '"quoted"', "it's", 'line1\nline2\t!'),
    fc.string({ unit: fc.constantFrom(...'abc012 <&>"\t\n'.split('')), minLength: 0, maxLength: 10 })
  );

  const arbHolePair = fc.oneof(
    arbHoleString.map(s => ({
      kind: 'str',
      r: s,
      d: Hole.create_HoleString(ds(s))
    })),
    fc.constantFrom(
      '<b/>',
      '<b xmlns="urn:h">hi</b>',
      '<m:x xmlns:m="urn:m" id="1">ok</m:x>'
    ).map(src => ({
      kind: 'xml',
      src
    })),
    fc.constantFrom(
      ['<a/>', '<b/>'],
      ['<x>1</x>', '<y xmlns="urn:y">2</y>']
    ).map(srcs => ({
      kind: 'list',
      srcs
    }))
  );

  function materialiseHole(spec) {
    if (spec.kind === 'str') return { r: spec.r, d: spec.d };
    if (spec.kind === 'xml') {
      const dNode = X.ToXMLFromString(ds(spec.src), ds(''), compactDafny).node;
      const rNode = new XML(xmlNodeFromString(spec.src));
      return { r: rNode, d: Hole.create_HoleXml(dNode) };
    }
    const dNodes = spec.srcs.map(s => X.ToXMLFromString(ds(s), ds(''), compactDafny).node);
    const rNodes = spec.srcs.map(s => new XML(xmlNodeFromString(s)));
    return { r: new XMLList(rNodes), d: Hole.create_HoleList(_dafny.Seq.of(...dNodes)) };
  }

  it('assembleXml and xml`` match Initialiser.dfy across content, attribute-value, and tag-name holes', async () => {
    const arbTagName = fc.constantFrom('item', 'box', 'entry', '1bad');

    await fc.assert(
      fc.property(
        arbTagName,
        arbHoleString,
        arbHolePair,
        fc.constantFrom('', 'urn:init'),
        (tagHole, attrHole, contentSpec, defUri) => {
          const saved = XML.settings();
          XML.setSettings({ ignoreComments: true, ignoreProcessingInstructions: true, ignoreWhitespace: true, prettyPrinting: false });
          setDefaultNamespace('');
          try {
            const content = materialiseHole(contentSpec);
            const rawTpl = '<{} k={}>{}</{}>';
            const dHoles = _dafny.Seq.of(
              Hole.create_HoleString(ds(tagHole)),
              Hole.create_HoleString(ds(attrHole)),
              content.d,
              Hole.create_HoleString(ds(tagHole))
            );
            const rValues = [tagHole, attrHole, content.r, tagHole];

            // 1. AssembleXml parity
            const dAsm = Init.AssembleXml(ds(rawTpl), dHoles);
            const rAsm = assembleXml(rawTpl, rValues);
            if (dAsm.is_AsmOk) {
              assert.strictEqual(rAsm, h.dafnyStr(dAsm.text));
            } else {
              assert.strictEqual(rAsm, null);
            }

            // 2. Full XmlInitialiser parity via xml`` tagged template
            setDefaultNamespace(defUri);
            const dNs = E4XTypes.Namespace.create_Namespace(ds(defUri), some(ds('')));
            const dInit = Init.XmlInitialiser(ds(rawTpl), dHoles, dNs, compactDafny);
            const strings = Object.assign(['<', ' k=', '>', '</', '>'], { raw: ['<', ' k=', '>', '</', '>'] });
            if (dInit.is_InitNode) {
              const rXml = xml(strings, ...rValues);
              assert.deepStrictEqual(
                withoutLocalNs(abs.abstractRuntimeNode(rXml)),
                withoutLocalNs(abs.abstractDafnyNode(dInit.node))
              );
            } else {
              assert.throws(() => xml(strings, ...rValues), TypeError);
            }
          } finally {
            XML.setSettings(saved);
            setDefaultNamespace('');
          }
        }
      ),
      pbtOptions(80)
    );
  });

  it('assembleXmlList and xmlList`` match Initialiser.dfy across arbitrary content holes', async () => {
    await fc.assert(
      fc.property(
        arbHolePair,
        arbHolePair,
        fc.constantFrom('', 'urn:list'),
        (h1Spec, h2Spec, defUri) => {
          const saved = XML.settings();
          XML.setSettings({ ignoreComments: true, ignoreProcessingInstructions: true, ignoreWhitespace: true, prettyPrinting: false });
          setDefaultNamespace('');
          try {
            const h1 = materialiseHole(h1Spec);
            const h2 = materialiseHole(h2Spec);
            const rawTpl = '<><p>{}</p><q>{}</q></>';
            const dHoles = _dafny.Seq.of(h1.d, h2.d);
            const rValues = [h1.r, h2.r];

            const dAsm = Init.AssembleXmlList(ds(rawTpl), dHoles);
            const rAsm = assembleXmlList(rawTpl, rValues);
            assert.strictEqual(dAsm.is_AsmOk, true);
            assert.strictEqual(rAsm, h.dafnyStr(dAsm.text));

            setDefaultNamespace(defUri);
            const dNs = E4XTypes.Namespace.create_Namespace(ds(defUri), some(ds('')));
            const dInit = Init.XmlListInitialiser(ds(rawTpl), dHoles, dNs, compactDafny);
            assert.strictEqual(dInit.is_InitList, true);

            const strings = Object.assign(['<><p>', '</p><q>', '</q></>'], { raw: ['<><p>', '</p><q>', '</q></>'] });
            const rList = xmlList(strings, ...rValues);
            assert.deepStrictEqual(
              rList.toArray().map(n => withoutLocalNs(abs.abstractRuntimeNode(n))),
              Array.from(dInit.nodes, n => withoutLocalNs(abs.abstractDafnyNode(n)))
            );
          } finally {
            XML.setSettings(saved);
            setDefaultNamespace('');
          }
        }
      ),
      pbtOptions(60)
    );
  });
});
