'use strict';

/**
 * Oracle conformance tests: XML.prototype methods  (dafny/Prototype.dfy)
 *
 * For each of the 11 proven prototype functions this file verifies three things:
 *   (a) Oracle result  — E4XPrototype.__default.f(dafnyNode) matches the expected value.
 *   (b) DOM runtime    — new XML(domNode).f() matches the expected value.
 *   (c) Refinement     — oracle result == DOM runtime result (the correctness property).
 *
 * Functions covered (all from dafny/Prototype.dfy):
 *   §13.4.4.20  length()                 L1
 *   §13.4.4.21  localName()
 *   §13.4.4.22  name()
 *   §13.4.4.8   children()               L11, L15
 *   §13.4.4.5   attributes()             L12
 *   §13.4.4.13  elements([name])         L7, L10
 *   §13.4.4.37  text()                   L8
 *   §13.4.4.9   comments()               L9
 *   §13.4.4.28  processingInstructions() L14
 *   §13.4.4.15  hasComplexContent()      L13
 *   §13.4.4.16  hasSimpleContent()       L13
 */

const { describe, it, before } = require('node:test');
const assert = require('node:assert/strict');
const { parseHTML } = require('linkedom');
const h = require('./helpers');

// ── Oracle ───────────────────────────────────────────────────────────────────
const oracle = require('../e4x-core.js');
const { E4XPrototype } = oracle;
const O = E4XPrototype.__default;   // shorthand for prototype functions

// ── DOM runtime ──────────────────────────────────────────────────────────────
const { XML } = require('../../packages/runtime/src/index');

// ── Test fixtures ─────────────────────────────────────────────────────────────
//
// We build one "canonical" fixture that has:
//   - 1 element child (<age/>)
//   - 1 text child ("John")
//   - 1 comment child (<!-- note -->)
//   - 1 attribute (id="1")
//
// localName = "person",  name = QName(null, "person")
// hasComplexContent = true  (has element child)
// hasSimpleContent  = false (has element child → L13 complement)
//
// And a secondary "leaf" element with only text children (hasSimpleContent=true).

let document;
// canonical element: <person id="1">John<!-- note --><age/></person>
let domPerson;
// leaf element: <name>Alice</name> (text only, no child elements)
let domLeaf;
// PI-only element (mock — linkedom HTML does not support createProcessingInstruction)
let domWithPI;
// multi-element fixture for elements(name) tests
let domMulti;  // <root><para/><para/><section/></root>

before(() => {
  ({ document } = parseHTML('<!DOCTYPE html><html></html>'));

  domPerson = document.createElement('person');
  domPerson.setAttribute('id', '1');
  domPerson.appendChild(document.createTextNode('John'));
  domPerson.appendChild(document.createComment(' note '));
  domPerson.appendChild(document.createElement('age'));

  domLeaf = document.createElement('name');
  domLeaf.appendChild(document.createTextNode('Alice'));

  // Mock element with one PI child (linkedom doesn't support PI in HTML).
  domWithPI = h.mockElement([h.mockPI('xml-stylesheet', 'type="text/xsl"')]);

  domMulti = document.createElement('root');
  domMulti.appendChild(document.createElement('para'));
  domMulti.appendChild(document.createElement('para'));
  domMulti.appendChild(document.createElement('section'));
});

// Dafny oracle counterparts of the fixtures.
let dafnyPerson;   // element: children=[text,comment,element], attrs=[attr]
let dafnyLeaf;     // element: children=[text], attrs=[]
let dafnyWithPI;   // element: children=[pi], attrs=[]
let dafnyMulti;    // element: children=[para,para,section], attrs=[]

before(() => {
  const dText    = h.makeText(oracle, 'John');
  const dComment = h.makeComment(oracle, ' note ');
  const dAge     = h.makeElement(oracle, 'age', [], []);
  const dAttr    = h.makeAttr(oracle, 'id', '1');
  dafnyPerson = h.makeElement(oracle, 'person', [dText, dComment, dAge], [dAttr]);

  dafnyLeaf = h.makeElement(oracle, 'name', [h.makeText(oracle, 'Alice')], []);

  dafnyWithPI = h.makeElement(oracle, 'root',
    [h.makePI(oracle, 'xml-stylesheet', 'type="text/xsl"')], []);

  dafnyMulti = h.makeElement(oracle, 'root', [
    h.makeElement(oracle, 'para',    [], []),
    h.makeElement(oracle, 'para',    [], []),
    h.makeElement(oracle, 'section', [], [])
  ], []);
});

// ═════════════════════════════════════════════════════════════════════════════
// §13.4.4.20 — length()  (L1: always returns 1)
// ═════════════════════════════════════════════════════════════════════════════
describe('length() — Prototype.dfy#length / L1', () => {

  it('Oracle: length(person) === 1', () => {
    assert.strictEqual(h.dafnyNat(O.length(dafnyPerson)), 1);
  });

  it('DOM runtime: person.length() === 1', () => {
    assert.strictEqual(new XML(domPerson).length(), 1);
  });

  it('L1 universality: length() === 1 for all 5 node kinds', () => {
    const textNode = document.createTextNode('x');
    const attrNode = document.createAttribute('a');
    const commentNode = document.createComment('c');
    const piNode = h.mockPI('t', 'd');

    for (const node of [domPerson, textNode, attrNode, commentNode, piNode]) {
      assert.strictEqual(new XML(node).length(), 1);
    }
  });

});

// ═════════════════════════════════════════════════════════════════════════════
// §13.4.4.21 — localName()
// ═════════════════════════════════════════════════════════════════════════════
describe('localName() — Prototype.dfy#localName', () => {

  const CASES = [
    { label: 'element',    oracleNode: () => dafnyPerson, domNode: () => domPerson, expected: 'person' },
    { label: 'attribute',  oracleNode: () => h.makeAttr(oracle, 'href', 'x'),
                           domNode:    () => { const a = document.createAttribute('href'); return a; },
                           expected: 'href' },
    { label: 'text (None)',    oracleNode: () => h.makeText(oracle, 'hi'),
                               domNode:    () => document.createTextNode('hi'), expected: null },
    { label: 'comment (None)', oracleNode: () => h.makeComment(oracle, 'c'),
                               domNode:    () => document.createComment('c'),   expected: null },
    { label: 'PI (target)',    oracleNode: () => h.makePI(oracle, 'xml-stylesheet', ''),
                               domNode:    () => h.mockPI('xml-stylesheet', ''),
                               expected: 'xml-stylesheet' }
  ];

  for (const c of CASES) {
    it(`Oracle: localName(${c.label}) === ${JSON.stringify(c.expected)}`, () => {
      const result = h.dafnyStringOption(O.localName(c.oracleNode()));
      assert.strictEqual(result, c.expected);
    });

    it(`DOM runtime: ${c.label}.localName() === ${JSON.stringify(c.expected)}`, () => {
      assert.strictEqual(new XML(c.domNode()).localName(), c.expected);
    });

    it(`Refinement: oracle === DOM runtime (${c.label})`, () => {
      const oracleResult  = h.dafnyStringOption(O.localName(c.oracleNode()));
      const runtimeResult = new XML(c.domNode()).localName();
      assert.strictEqual(oracleResult, runtimeResult);
    });
  }

});

// ═════════════════════════════════════════════════════════════════════════════
// §13.4.4.22 — name()
// ═════════════════════════════════════════════════════════════════════════════
describe('name() — Prototype.dfy#name', () => {

  // Note: linkedom HTML document elements carry the XHTML namespace, while
  // the oracle's MakeElement uses QName(None, name) (no namespace).
  // For this name() test we use a mock no-namespace element to match the oracle.
  const domNoNsPerson = h.mockElement([], [], 'person', null);

  it('Oracle: name(element) → Some(QName(None, "person"))', () => {
    const r = h.dafnyQNameOption(O.name(dafnyPerson));
    assert.deepStrictEqual(r, { uri: null, localName: 'person' });
  });

  it('DOM runtime: no-namespace element.name() → QName(null, "person")', () => {
    const q = new XML(domNoNsPerson).name();
    assert.notStrictEqual(q, null);
    assert.strictEqual(q.localName, 'person');
    assert.strictEqual(q.uri, null);
  });

  it('Refinement: element name oracle === runtime (no-namespace fixture)', () => {
    const oracleQ  = h.dafnyQNameOption(O.name(dafnyPerson));
    const runtimeQ = new XML(domNoNsPerson).name();
    assert.strictEqual(oracleQ.localName, runtimeQ.localName);
    assert.strictEqual(oracleQ.uri, runtimeQ.uri);
  });

  it('DOM runtime: HTML-document element.name() carries XHTML namespace (expected behaviour)', () => {
    // Elements created via document.createElement() in an HTML document get the
    // XHTML namespace automatically — this is correct DOM behaviour, not a bug.
    const q = new XML(domPerson).name();
    assert.strictEqual(q.localName, 'person');
    assert.strictEqual(q.uri, 'http://www.w3.org/1999/xhtml');
  });

  it('Oracle: name(text) → None', () => {
    assert.strictEqual(h.dafnyQNameOption(O.name(h.makeText(oracle, 'hi'))), null);
  });

  it('DOM runtime: text.name() → null', () => {
    assert.strictEqual(new XML(document.createTextNode('hi')).name(), null);
  });

  it('Oracle: name(PI) → Some(QName(None, target))', () => {
    const r = h.dafnyQNameOption(O.name(h.makePI(oracle, 'xml-stylesheet', '')));
    assert.deepStrictEqual(r, { uri: null, localName: 'xml-stylesheet' });
  });

  it('DOM runtime: PI.name() → QName(null, target)', () => {
    const q = new XML(h.mockPI('xml-stylesheet', '')).name();
    assert.notStrictEqual(q, null);
    assert.strictEqual(q.localName, 'xml-stylesheet');
    assert.strictEqual(q.uri, null);
  });

});

// ═════════════════════════════════════════════════════════════════════════════
// §13.4.4.8 — children()  (L11: no Attributes; L15: == [[Get]]("*"))
// ═════════════════════════════════════════════════════════════════════════════
describe('children() — Prototype.dfy#children / L11, L15', () => {

  it('Oracle: children(person) has 3 items (text + comment + element)', () => {
    assert.strictEqual(O.children(dafnyPerson).length, 3);
  });

  it('DOM runtime: person.children() has 3 items', () => {
    assert.strictEqual(new XML(domPerson).children().length(), 3);
  });

  it('Refinement: oracle count === DOM runtime count', () => {
    assert.strictEqual(O.children(dafnyPerson).length,
                       new XML(domPerson).children().length());
  });

  it('L11: DOM runtime children() contains no Attribute nodes', () => {
    for (const child of new XML(domPerson).children()) {
      assert.notStrictEqual(child.nodeKind(), 'attribute');
    }
  });

  it('Non-element nodes return empty children()', () => {
    assert.strictEqual(new XML(document.createTextNode('x')).children().length(), 0);
    assert.strictEqual(new XML(document.createComment('x')).children().length(), 0);
    assert.strictEqual(new XML(document.createAttribute('x')).children().length(), 0);
  });

});

// ═════════════════════════════════════════════════════════════════════════════
// §13.4.4.5 — attributes()  (L12: all results are Attribute nodes)
// ═════════════════════════════════════════════════════════════════════════════
describe('attributes() — Prototype.dfy#attributes / L12', () => {

  it('Oracle: attributes(person) has 1 item', () => {
    assert.strictEqual(O.attributes(dafnyPerson).length, 1);
  });

  it('DOM runtime: person.attributes() has 1 item', () => {
    assert.strictEqual(new XML(domPerson).attributes().length(), 1);
  });

  it('Refinement: oracle count === DOM runtime count', () => {
    assert.strictEqual(O.attributes(dafnyPerson).length,
                       new XML(domPerson).attributes().length());
  });

  it('L12: DOM runtime attributes() — all results are Attribute nodes', () => {
    for (const a of new XML(domPerson).attributes()) {
      assert.strictEqual(a.nodeKind(), 'attribute');
    }
  });

  it('Non-element nodes return empty attributes()', () => {
    assert.strictEqual(new XML(document.createTextNode('x')).attributes().length(), 0);
    assert.strictEqual(new XML(document.createComment('x')).attributes().length(), 0);
  });

});

// ═════════════════════════════════════════════════════════════════════════════
// §13.4.4.13 — elements([name])  (L7: results are Elements; L10: count ≤ |children|)
// ═════════════════════════════════════════════════════════════════════════════
describe('elements([name]) — Prototype.dfy#elements / L7, L10', () => {

  it('Oracle: elements(multi, "*") === 3', () => {
    assert.strictEqual(
      O.elements(dafnyMulti, oracle._dafny.Seq.UnicodeFromString('*')).length,
      3
    );
  });

  it('DOM runtime: elements("*") === 3', () => {
    assert.strictEqual(new XML(domMulti).elements('*').length(), 3);
  });

  it('Oracle: elements(multi, "para") === 2', () => {
    assert.strictEqual(
      O.elements(dafnyMulti, oracle._dafny.Seq.UnicodeFromString('para')).length,
      2
    );
  });

  it('DOM runtime: elements("para") === 2', () => {
    assert.strictEqual(new XML(domMulti).elements('para').length(), 2);
  });

  it('DOM runtime: elements("section") === 1', () => {
    assert.strictEqual(new XML(domMulti).elements('section').length(), 1);
  });

  it('DOM runtime: elements("missing") === 0', () => {
    assert.strictEqual(new XML(domMulti).elements('missing').length(), 0);
  });

  it('L7: all results of elements("*") are Element nodes', () => {
    for (const e of new XML(domMulti).elements('*')) {
      assert.strictEqual(e.nodeKind(), 'element');
    }
  });

  it('L10: |elements("*")| ≤ |children()|', () => {
    const xml = new XML(domPerson);
    assert.ok(xml.elements('*').length() <= xml.children().length());
  });

  it('elements("*") ≠ children() when non-element children exist (person fixture)', () => {
    const xml = new XML(domPerson);
    assert.strictEqual(xml.elements('*').length(), 1);     // only <age>
    assert.strictEqual(xml.children().length(), 3);        // text + comment + <age>
    assert.ok(xml.elements('*').length() < xml.children().length());
  });

  it('Refinement "*": oracle count === DOM runtime count', () => {
    assert.strictEqual(
      O.elements(dafnyMulti, oracle._dafny.Seq.UnicodeFromString('*')).length,
      new XML(domMulti).elements('*').length()
    );
  });

  it('Refinement "para": oracle count === DOM runtime count', () => {
    assert.strictEqual(
      O.elements(dafnyMulti, oracle._dafny.Seq.UnicodeFromString('para')).length,
      new XML(domMulti).elements('para').length()
    );
  });

});

// ═════════════════════════════════════════════════════════════════════════════
// §13.4.4.37 — text()  (L8: results are Text; count ≤ |children|)
// ═════════════════════════════════════════════════════════════════════════════
describe('text() — Prototype.dfy#text / L8', () => {

  it('Oracle: text(person) has 1 text child', () => {
    assert.strictEqual(O.text(dafnyPerson).length, 1);
  });

  it('DOM runtime: person.text() has 1 text child', () => {
    assert.strictEqual(new XML(domPerson).text().length(), 1);
  });

  it('Refinement: oracle count === DOM runtime count', () => {
    assert.strictEqual(O.text(dafnyPerson).length,
                       new XML(domPerson).text().length());
  });

  it('L8: all results are Text nodes', () => {
    for (const t of new XML(domPerson).text()) {
      assert.strictEqual(t.nodeKind(), 'text');
    }
  });

  it('L8: |text()| ≤ |children()|', () => {
    const xml = new XML(domPerson);
    assert.ok(xml.text().length() <= xml.children().length());
  });

});

// ═════════════════════════════════════════════════════════════════════════════
// §13.4.4.9 — comments()  (L9)
// ═════════════════════════════════════════════════════════════════════════════
describe('comments() — Prototype.dfy#comments / L9', () => {

  it('Oracle: comments(person) has 1 comment', () => {
    assert.strictEqual(O.comments(dafnyPerson).length, 1);
  });

  it('DOM runtime: person.comments() has 1 comment', () => {
    assert.strictEqual(new XML(domPerson).comments().length(), 1);
  });

  it('Refinement: oracle count === DOM runtime count', () => {
    assert.strictEqual(O.comments(dafnyPerson).length,
                       new XML(domPerson).comments().length());
  });

  it('L9: all results are Comment nodes', () => {
    for (const c of new XML(domPerson).comments()) {
      assert.strictEqual(c.nodeKind(), 'comment');
    }
  });

  it('L9: |comments()| ≤ |children()|', () => {
    const xml = new XML(domPerson);
    assert.ok(xml.comments().length() <= xml.children().length());
  });

});

// ═════════════════════════════════════════════════════════════════════════════
// §13.4.4.28 — processingInstructions([name])  (L14)
// ═════════════════════════════════════════════════════════════════════════════
describe('processingInstructions([name]) — Prototype.dfy#processingInstructions / L14', () => {

  it('Oracle: processingInstructions(withPI, "*") has 1 PI', () => {
    assert.strictEqual(
      O.processingInstructions(dafnyWithPI, oracle._dafny.Seq.UnicodeFromString('*')).length,
      1
    );
  });

  it('DOM runtime: processingInstructions("*") has 1 PI (mock element)', () => {
    assert.strictEqual(new XML(domWithPI).processingInstructions('*').length(), 1);
  });

  it('Refinement "*": oracle count === DOM runtime count', () => {
    assert.strictEqual(
      O.processingInstructions(dafnyWithPI, oracle._dafny.Seq.UnicodeFromString('*')).length,
      new XML(domWithPI).processingInstructions('*').length()
    );
  });

  it('Refinement named: oracle count === DOM runtime count (target match)', () => {
    const target = 'xml-stylesheet';
    assert.strictEqual(
      O.processingInstructions(dafnyWithPI, oracle._dafny.Seq.UnicodeFromString(target)).length,
      new XML(domWithPI).processingInstructions(target).length()
    );
  });

  it('Refinement named: oracle count === DOM runtime count (target miss)', () => {
    const target = 'other';
    assert.strictEqual(
      O.processingInstructions(dafnyWithPI, oracle._dafny.Seq.UnicodeFromString(target)).length,
      new XML(domWithPI).processingInstructions(target).length()
    );
  });

  it('All results are ProcessingInstruction nodes', () => {
    for (const pi of new XML(domWithPI).processingInstructions('*')) {
      assert.strictEqual(pi.nodeKind(), 'processing-instruction');
    }
  });

  it('L14 partition: |elements|+|text|+|comments|+|PIs| === |children| (person fixture)', () => {
    const xml = new XML(domPerson);
    const total = xml.elements('*').length()
                + xml.text().length()
                + xml.comments().length()
                + xml.processingInstructions('*').length();
    assert.strictEqual(total, xml.children().length());
  });

});

// ═════════════════════════════════════════════════════════════════════════════
// §13.4.4.15/16 — hasComplexContent() / hasSimpleContent()  (L13)
// ═════════════════════════════════════════════════════════════════════════════
describe('hasComplexContent() / hasSimpleContent() — Prototype.dfy / L13', () => {

  const CASES = [
    {
      label: 'element with element child (person)',
      oracleNode: () => dafnyPerson,
      domNode:    () => domPerson,
      complex: true, simple: false   // L13: complement for elements
    },
    {
      label: 'element with text only (leaf)',
      oracleNode: () => dafnyLeaf,
      domNode:    () => domLeaf,
      complex: false, simple: true
    },
    {
      label: 'empty element',
      oracleNode: () => h.makeElement(oracle, 'empty', [], []),
      domNode:    () => document.createElement('empty'),
      complex: false, simple: true  // empty element → simple (no child elements)
    },
    {
      label: 'text node',
      oracleNode: () => h.makeText(oracle, 'hi'),
      domNode:    () => document.createTextNode('hi'),
      complex: false, simple: true
    },
    {
      label: 'attribute node',
      oracleNode: () => h.makeAttr(oracle, 'id', '1'),
      domNode:    () => { const a = document.createAttribute('id'); a.value = '1'; return a; },
      complex: false, simple: true
    },
    {
      label: 'comment node',
      oracleNode: () => h.makeComment(oracle, 'c'),
      domNode:    () => document.createComment('c'),
      complex: false, simple: false  // comment: neither complex nor simple
    },
    {
      label: 'PI node',
      oracleNode: () => h.makePI(oracle, 't', 'd'),
      domNode:    () => h.mockPI('t', 'd'),
      complex: false, simple: false  // PI: neither
    }
  ];

  for (const c of CASES) {
    it(`Oracle: hasComplexContent(${c.label}) === ${c.complex}`, () => {
      assert.strictEqual(O.hasComplexContent(c.oracleNode()), c.complex);
    });

    it(`DOM runtime: ${c.label}.hasComplexContent() === ${c.complex}`, () => {
      assert.strictEqual(new XML(c.domNode()).hasComplexContent(), c.complex);
    });

    it(`Oracle: hasSimpleContent(${c.label}) === ${c.simple}`, () => {
      assert.strictEqual(O.hasSimpleContent(c.oracleNode()), c.simple);
    });

    it(`DOM runtime: ${c.label}.hasSimpleContent() === ${c.simple}`, () => {
      assert.strictEqual(new XML(c.domNode()).hasSimpleContent(), c.simple);
    });

    it(`Refinement complex: oracle === DOM runtime (${c.label})`, () => {
      assert.strictEqual(O.hasComplexContent(c.oracleNode()),
                         new XML(c.domNode()).hasComplexContent());
    });

    it(`Refinement simple: oracle === DOM runtime (${c.label})`, () => {
      assert.strictEqual(O.hasSimpleContent(c.oracleNode()),
                         new XML(c.domNode()).hasSimpleContent());
    });
  }

  it('L13: for element nodes, hasSimpleContent ⟺ !hasComplexContent (3 element fixtures)', () => {
    for (const [dn, odn] of [[domPerson, dafnyPerson], [domLeaf, dafnyLeaf],
                              [document.createElement('e'), h.makeElement(oracle,'e',[],[])]]) {
      const xml = new XML(dn);
      assert.strictEqual(xml.hasSimpleContent(), !xml.hasComplexContent(),
        'L13 violated for DOM runtime');
      const oSimple  = O.hasSimpleContent(odn);
      const oComplex = O.hasComplexContent(odn);
      assert.strictEqual(oSimple, !oComplex, 'L13 violated for oracle');
    }
  });

});
