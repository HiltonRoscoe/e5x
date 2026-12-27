'use strict';

/**
 * Oracle conformance tests: XMLList.prototype methods  (dafny/E4XListPrototype.dfy)
 *
 * For each method verified in E4XListPrototype.dfy this file checks:
 *   (a) Oracle result  — E4XListPrototype.__default.f(dafnyList) is correct
 *   (b) DOM runtime    — new XMLList(domXMLObjects).f() is correct
 *   (c) Refinement     — oracle count === DOM runtime count (the key property)
 *
 * Methods covered:
 *   §13.5.4.14  length()                 L_XL1
 *   §13.5.4.4   children()               L_XL2
 *   §13.5.4.1   attributes()             L_XL3
 *   §13.5.4.6   elements([name])         L_XL4
 *   §13.5.4.19  text()                   L_XL5
 *   §13.5.4.5   comments()               L_XL6
 *   §13.5.4.17  processingInstructions() L_XL7
 *   §13.5.4.13  hasComplexContent()
 *   §13.5.4.14  hasSimpleContent()
 *   §10.1.2     ToString(list) / §13.5.4.21 toString()
 *   §13.5.4.23  valueOf()
 *   §9.2.1.1    [[Get]](P)
 *   §9.2.1.6    [[HasProperty]](P)
 *
 * Fixture:
 *   list = [person, empty]  where
 *     person = <person id="1">John<!-- note --><age/></person>
 *     empty  = <empty/>
 *   List has 2 items.
 */

const { describe, it, before } = require('node:test');
const assert = require('node:assert/strict');
const { parseHTML } = require('linkedom');
const h = require('./helpers');

// ── Oracle ───────────────────────────────────────────────────────────────────
const oracle = require('../e4x-core.js');
const { E4XTypes, E4XListPrototype, E4XInternal } = oracle;
const L = E4XListPrototype.__default;
const I = E4XInternal.__default;
const ds = oracle._dafny.Seq.UnicodeFromString;
const Seq = oracle._dafny.Seq;

// ── DOM runtime ──────────────────────────────────────────────────────────────
const { XML, XMLList } = require('../../packages/runtime/src/index');

// ── Fixtures ─────────────────────────────────────────────────────────────────

let document;
let domPerson;  // <person id="1">John<!-- note --><age/></person>
let domEmpty;   // <empty/>
let domXMLList; // new XMLList([new XML(domPerson), new XML(domEmpty)])

let dafnyPerson;
let dafnyEmpty;
let dafnyList;  // Seq.of(dafnyPerson, dafnyEmpty)

before(() => {
  ({ document } = parseHTML('<!DOCTYPE html><html></html>'));

  domPerson = document.createElement('person');
  domPerson.setAttribute('id', '1');
  domPerson.appendChild(document.createTextNode('John'));
  domPerson.appendChild(document.createComment(' note '));
  domPerson.appendChild(document.createElement('age'));

  domEmpty = document.createElement('empty');

  domXMLList = new XMLList([new XML(domPerson), new XML(domEmpty)]);

  // Dafny counterparts
  const dText    = h.makeText(oracle, 'John');
  const dComment = h.makeComment(oracle, ' note ');
  const dAge     = h.makeElement(oracle, 'age', [], []);
  const dAttr    = h.makeAttr(oracle, 'id', '1');
  dafnyPerson    = h.makeElement(oracle, 'person', [dText, dComment, dAge], [dAttr]);
  dafnyEmpty     = h.makeElement(oracle, 'empty', [], []);
  dafnyList      = Seq.of(dafnyPerson, dafnyEmpty);
});

// ── Helpers ───────────────────────────────────────────────────────────────────

/** Convert oracle nat (BigNumber) to JS number. */
function oracleLen(bigNum) {
  return typeof bigNum === 'number' ? bigNum : bigNum.toNumber();
}

// ═════════════════════════════════════════════════════════════════════════════
// §13.5.4.14 — length()  (L_XL1: length == |list|)
// ═════════════════════════════════════════════════════════════════════════════
describe('XMLList.length() — E4XListPrototype.dfy#length / L_XL1', () => {

  it('Oracle: length([person, empty]) === 2', () => {
    assert.strictEqual(oracleLen(L.length(dafnyList)), 2);
  });

  it('DOM runtime: new XMLList([...]).length() === 2', () => {
    assert.strictEqual(domXMLList.length(), 2);
  });

  it('Refinement: oracle === DOM runtime', () => {
    assert.strictEqual(oracleLen(L.length(dafnyList)), domXMLList.length());
  });

  it('Empty list: length() === 0', () => {
    const empty = Seq.of();
    assert.strictEqual(oracleLen(L.length(empty)), 0);
    assert.strictEqual(new XMLList([]).length(), 0);
  });

});

// ═════════════════════════════════════════════════════════════════════════════
// §13.5.4.4 — children()  (L_XL2: no Attribute nodes)
// ═════════════════════════════════════════════════════════════════════════════
describe('XMLList.children() — E4XListPrototype.dfy#children / L_XL2', () => {
  // person has 3 children (text, comment, age); empty has 0 → total 3

  it('Oracle: children([person, empty]).length === 3', () => {
    const result = L.children(dafnyList);
    assert.strictEqual(result.length, 3);
  });

  it('DOM runtime: children().length() === 3', () => {
    assert.strictEqual(domXMLList.children().length(), 3);
  });

  it('Refinement: oracle count === DOM runtime count', () => {
    assert.strictEqual(L.children(dafnyList).length, domXMLList.children().length());
  });

  it('L_XL2: DOM runtime children() — no Attribute nodes', () => {
    for (const item of domXMLList.children()) {
      assert.notStrictEqual(item.nodeKind(), 'attribute');
    }
  });

});

// ═════════════════════════════════════════════════════════════════════════════
// §13.5.4.1 — attributes()  (L_XL3: all Attribute)
// ═════════════════════════════════════════════════════════════════════════════
describe('XMLList.attributes() — E4XListPrototype.dfy#attributes / L_XL3', () => {
  // person has 1 attr; empty has 0 → total 1

  it('Oracle: attributes([person, empty]).length === 1', () => {
    assert.strictEqual(L.attributes(dafnyList).length, 1);
  });

  it('DOM runtime: attributes().length() === 1', () => {
    assert.strictEqual(domXMLList.attributes().length(), 1);
  });

  it('Refinement: oracle count === DOM runtime count', () => {
    assert.strictEqual(L.attributes(dafnyList).length, domXMLList.attributes().length());
  });

  it('L_XL3: all results are Attribute nodes', () => {
    for (const item of domXMLList.attributes()) {
      assert.strictEqual(item.nodeKind(), 'attribute');
    }
  });

});

// ═════════════════════════════════════════════════════════════════════════════
// §13.5.4.6 — elements([name])  (L_XL4: all Element)
// ═════════════════════════════════════════════════════════════════════════════
describe('XMLList.elements([name]) — E4XListPrototype.dfy#elements / L_XL4', () => {
  // person's element children: [age]; empty's: [] → elements("*") = 1
  // elements("age") = 1; elements("missing") = 0

  it('Oracle: elements("*") === 1', () => {
    assert.strictEqual(L.elements(dafnyList, ds('*')).length, 1);
  });

  it('DOM runtime: elements("*").length() === 1', () => {
    assert.strictEqual(domXMLList.elements('*').length(), 1);
  });

  it('Refinement "*": oracle === DOM runtime', () => {
    assert.strictEqual(L.elements(dafnyList, ds('*')).length,
                       domXMLList.elements('*').length());
  });

  it('Oracle: elements("age") === 1', () => {
    assert.strictEqual(L.elements(dafnyList, ds('age')).length, 1);
  });

  it('DOM runtime: elements("age").length() === 1', () => {
    assert.strictEqual(domXMLList.elements('age').length(), 1);
  });

  it('DOM runtime: elements("missing").length() === 0', () => {
    assert.strictEqual(domXMLList.elements('missing').length(), 0);
  });

  it('L_XL4: all elements("*") results are Element nodes', () => {
    for (const item of domXMLList.elements('*')) {
      assert.strictEqual(item.nodeKind(), 'element');
    }
  });

});

// ═════════════════════════════════════════════════════════════════════════════
// §13.5.4.19 — text()  (L_XL5: all Text)
// ═════════════════════════════════════════════════════════════════════════════
describe('XMLList.text() — E4XListPrototype.dfy#text / L_XL5', () => {

  it('Oracle: text() === 1 (person has 1 text child)', () => {
    assert.strictEqual(L.text(dafnyList).length, 1);
  });

  it('DOM runtime: text().length() === 1', () => {
    assert.strictEqual(domXMLList.text().length(), 1);
  });

  it('Refinement: oracle === DOM runtime', () => {
    assert.strictEqual(L.text(dafnyList).length, domXMLList.text().length());
  });

  it('L_XL5: all results are Text nodes', () => {
    for (const item of domXMLList.text()) {
      assert.strictEqual(item.nodeKind(), 'text');
    }
  });

});

// ═════════════════════════════════════════════════════════════════════════════
// §13.5.4.5 — comments()  (L_XL6: all Comment)
// ═════════════════════════════════════════════════════════════════════════════
describe('XMLList.comments() — E4XListPrototype.dfy#comments / L_XL6', () => {

  it('Oracle: comments() === 1', () => {
    assert.strictEqual(L.comments(dafnyList).length, 1);
  });

  it('DOM runtime: comments().length() === 1', () => {
    assert.strictEqual(domXMLList.comments().length(), 1);
  });

  it('Refinement: oracle === DOM runtime', () => {
    assert.strictEqual(L.comments(dafnyList).length, domXMLList.comments().length());
  });

  it('L_XL6: all results are Comment nodes', () => {
    for (const item of domXMLList.comments()) {
      assert.strictEqual(item.nodeKind(), 'comment');
    }
  });

});

// ═════════════════════════════════════════════════════════════════════════════
// §13.5.4.17 — processingInstructions([name])  (L_XL7)
// ═════════════════════════════════════════════════════════════════════════════
describe('XMLList.processingInstructions() — L_XL7', () => {
  // person and empty have no PI children → result is 0
  // Test with mock PI for DOM runtime (linkedom HTML docs don't support PI)
  const mockPIElem = { nodeType: 7, target: 'xml-stylesheet', data: 'type="text/xsl"' };
  const domWithPI  = h.mockElement([mockPIElem]);

  it('Oracle: processingInstructions("*") === 0 for person+empty list', () => {
    assert.strictEqual(L.processingInstructions(dafnyList, ds('*')).length, 0);
  });

  it('DOM runtime: processingInstructions("*").length() === 0 (no PIs in fixture)', () => {
    assert.strictEqual(domXMLList.processingInstructions('*').length(), 0);
  });

  it('DOM runtime (mock PI element): processingInstructions("*").length() === 1', () => {
    const listWithPI = new XMLList([new XML(domWithPI)]);
    assert.strictEqual(listWithPI.processingInstructions('*').length(), 1);
  });

  it('L_XL7: DOM results are ProcessingInstruction nodes', () => {
    const listWithPI = new XMLList([new XML(domWithPI)]);
    for (const item of listWithPI.processingInstructions('*')) {
      assert.strictEqual(item.nodeKind(), 'processing-instruction');
    }
  });

  it('L_XL10 partition: |elements|+|text|+|comments|+|PIs| === |children|', () => {
    const xml = domXMLList;
    const total = xml.elements('*').length()
                + xml.text().length()
                + xml.comments().length()
                + xml.processingInstructions('*').length();
    assert.strictEqual(total, xml.children().length());
  });

});

// ═════════════════════════════════════════════════════════════════════════════
// §13.5.4.13/14 — hasComplexContent() / hasSimpleContent()
// ═════════════════════════════════════════════════════════════════════════════
describe('XMLList.hasComplexContent/hasSimpleContent — §13.5.4.13/14', () => {

  it('Oracle: multi-item list hasComplexContent === true', () => {
    assert.strictEqual(L.hasComplexContent(dafnyList), true);
  });

  it('DOM runtime: multi-item list hasComplexContent === true', () => {
    assert.strictEqual(domXMLList.hasComplexContent(), true);
  });

  it('Oracle: multi-item list hasSimpleContent === false', () => {
    assert.strictEqual(L.hasSimpleContent(dafnyList), false);
  });

  it('DOM runtime: multi-item list hasSimpleContent === false', () => {
    assert.strictEqual(domXMLList.hasSimpleContent(), false);
  });

  it('Empty XMLList: hasSimpleContent === true, hasComplexContent === false', () => {
    const empty = Seq.of();
    assert.strictEqual(L.hasSimpleContent(empty), true);
    assert.strictEqual(L.hasComplexContent(empty), false);
    const domEmpty = new XMLList([]);
    assert.strictEqual(domEmpty.hasSimpleContent(), true);
    assert.strictEqual(domEmpty.hasComplexContent(), false);
  });

  it('Single-element list (person): hasComplexContent === true (has <age> child)', () => {
    const single = Seq.of(dafnyPerson);
    assert.strictEqual(L.hasComplexContent(single), true);
    const domSingle = new XMLList([new XML(domPerson)]);
    assert.strictEqual(domSingle.hasComplexContent(), true);
    // Refinement
    assert.strictEqual(L.hasComplexContent(single), domSingle.hasComplexContent());
    assert.strictEqual(L.hasSimpleContent(single), domSingle.hasSimpleContent());
  });

  it('Two text nodes: simple, not complex', () => {
    const texts = Seq.of(h.makeText(oracle, 'ab'), h.makeText(oracle, 'cd'));
    assert.strictEqual(L.hasSimpleContent(texts), true);
    assert.strictEqual(L.hasComplexContent(texts), false);
    const domTexts = new XMLList([
      new XML(document.createTextNode('ab')),
      new XML(document.createTextNode('cd'))
    ]);
    assert.strictEqual(domTexts.hasSimpleContent(), true);
    assert.strictEqual(domTexts.hasComplexContent(), false);
    assert.strictEqual(L.hasSimpleContent(texts), domTexts.hasSimpleContent());
    assert.strictEqual(L.hasComplexContent(texts), domTexts.hasComplexContent());
  });

  it('Text plus a comment: simple, because neither item is an element', () => {
    const mixed = Seq.of(h.makeText(oracle, 'ab'), h.makeComment(oracle, 'no'));
    assert.strictEqual(L.hasSimpleContent(mixed), true);
    assert.strictEqual(L.hasComplexContent(mixed), false);
    const domMixed = new XMLList([
      new XML(document.createTextNode('ab')),
      new XML(document.createComment('no'))
    ]);
    assert.strictEqual(domMixed.hasSimpleContent(), true);
    assert.strictEqual(domMixed.hasComplexContent(), false);
  });

});

// ═════════════════════════════════════════════════════════════════════════════
// §10.1.2 / §13.5.4.21 — ToString(list)    §13.5.4.23 — valueOf()
// ═════════════════════════════════════════════════════════════════════════════
describe('XMLList.toString / valueOf — §10.1.2 / §13.5.4.21 / §13.5.4.23', () => {

  it('Two text nodes concatenate their string values', () => {
    const texts = Seq.of(h.makeText(oracle, 'ab'), h.makeText(oracle, 'cd'));
    const domTexts = new XMLList([
      new XML(document.createTextNode('ab')),
      new XML(document.createTextNode('cd'))
    ]);
    assert.strictEqual(h.dafnyStr(I.ToStringList(texts)), 'abcd');
    assert.strictEqual(domTexts.toString(), 'abcd');
    assert.strictEqual(h.dafnyStr(I.ToStringList(texts)), domTexts.toString());
  });

  it('A comment in a simple list is omitted', () => {
    const mixed = Seq.of(h.makeText(oracle, 'ab'), h.makeComment(oracle, 'no'));
    const domMixed = new XMLList([
      new XML(document.createTextNode('ab')),
      new XML(document.createComment('no'))
    ]);
    assert.strictEqual(h.dafnyStr(I.ToStringList(mixed)), 'ab');
    assert.strictEqual(domMixed.toString(), 'ab');
  });

  it('Two elements use ToXMLStringList (§10.1.2 step 2 / ToStringListFull)', () => {
    const { XML, xml: xmlTag } = require('../../packages/runtime/src/node');
    const BigNumber = require('bignumber.js');
    const St = oracle.E4XSettings.__default;
    const X = oracle.E4XToXml.__default;
    const saved = XML.settings();
    try {
      const dOne = X.ToXMLFromString(ds('<empty/>'), ds(''), St.DefaultSettings()).node;
      const dElems = Seq.of(dOne, dOne);
      const domElems = new XMLList([xmlTag`<empty/>`, xmlTag`<empty/>`]);

      // Legacy subset ToStringList still yields '<empty></empty><empty></empty>'
      assert.strictEqual(h.dafnyStr(I.ToStringList(Seq.of(dafnyEmpty, dafnyEmpty))), '<empty></empty><empty></empty>');

      // Full §10.1.2 step 2: ToStringListFull matches XMLList.prototype.toString()
      XML.setSettings({ prettyPrinting: false, prettyIndent: 2 });
      const compactOpts = oracle.E4XSettings.XMLSettings.create_XMLSettings(true, true, true, false, new BigNumber(2));
      assert.strictEqual(domElems.toString(), '<empty/><empty/>');
      assert.strictEqual(domElems.toString(), h.dafnyStr(I.ToStringListFull(dElems, compactOpts)));

      XML.setSettings({ prettyPrinting: true, prettyIndent: 2 });
      assert.strictEqual(domElems.toString(), '<empty/>\n<empty/>');
      assert.strictEqual(domElems.toString(), h.dafnyStr(I.ToStringListFull(dElems, St.DefaultSettings())));
    } finally {
      XML.setSettings(saved);
    }
  });

  it('valueOf returns the list', () => {
    const got = L.valueOf(dafnyList);
    assert.strictEqual(got.length, dafnyList.length);
    assert.strictEqual(got[0], dafnyList[0]);
    assert.strictEqual(got[1], dafnyList[1]);
    assert.strictEqual(domXMLList.valueOf(), domXMLList);
  });

});

// ═════════════════════════════════════════════════════════════════════════════
// §9.2.1.1 — [[Get]](P)
// ═════════════════════════════════════════════════════════════════════════════
describe('XMLList.[[Get]] — E4XListPrototype.dfy#Get', () => {
  const T = E4XTypes.__default;

  it('Oracle Get("0"): returns first item (singleton list)', () => {
    const key = T.ParsePropertyKey(ds('0'));
    assert.strictEqual(L.Get(dafnyList, key).length, 1);
  });

  it('DOM runtime _get("0"): returns first item', () => {
    const result = domXMLList._get('0');
    assert.strictEqual(result.length(), 1);
  });

  it('Oracle Get("1"): returns second item', () => {
    const key = T.ParsePropertyKey(ds('1'));
    assert.strictEqual(L.Get(dafnyList, key).length, 1);
  });

  it('DOM runtime _get("1"): returns second item', () => {
    assert.strictEqual(domXMLList._get('1').length(), 1);
  });

  it('Oracle Get("99"): out-of-bounds returns []', () => {
    const key = T.ParsePropertyKey(ds('99'));
    assert.strictEqual(L.Get(dafnyList, key).length, 0);
  });

  it('DOM runtime _get("99"): out-of-bounds returns empty list', () => {
    assert.strictEqual(domXMLList._get('99').length(), 0);
  });

  it('Oracle Get("age"): named child query aggregated across items → 1', () => {
    const key = T.ParsePropertyKey(ds('age'));
    assert.strictEqual(L.Get(dafnyList, key).length, 1);
  });

  it('DOM runtime _get("age"): 1 result', () => {
    assert.strictEqual(domXMLList._get('age').length(), 1);
  });

  it('Refinement Get("age"): oracle === DOM runtime', () => {
    const key = T.ParsePropertyKey(ds('age'));
    assert.strictEqual(L.Get(dafnyList, key).length,
                       domXMLList._get('age').length());
  });

  it('DOM runtime _get("@id"): aggregated attr query → 1', () => {
    // person has id="1"; empty has no attrs → total 1
    assert.strictEqual(domXMLList._get('@id').length(), 1);
  });

  it('DOM runtime _get("*"): wildcard returns all children (3 from person, 0 from empty)', () => {
    assert.strictEqual(domXMLList._get('*').length(), 3);
  });

});

// ═════════════════════════════════════════════════════════════════════════════
// §9.2.1.6 — [[HasProperty]](P)  (L_XL9: HasProperty ⟺ |Get| > 0)
// ═════════════════════════════════════════════════════════════════════════════
describe('XMLList.[[HasProperty]] — L_XL9', () => {

  const CASES = [
    { key: '0',       expectedHas: true  },
    { key: '1',       expectedHas: true  },
    { key: '99',      expectedHas: false },
    { key: 'age',     expectedHas: true  },
    { key: 'missing', expectedHas: false },
    { key: '@id',     expectedHas: true  },
    { key: '@none',   expectedHas: false }
  ];

  for (const c of CASES) {
    it(`DOM runtime _hasProperty("${c.key}") === ${c.expectedHas}`, () => {
      assert.strictEqual(domXMLList._hasProperty(c.key), c.expectedHas);
    });

    it(`L_XL9: _hasProperty("${c.key}") ⟺ _get("${c.key}").length() > 0`, () => {
      assert.strictEqual(domXMLList._hasProperty(c.key),
                         domXMLList._get(c.key).length() > 0);
    });
  }

});

// ═════════════════════════════════════════════════════════════════════════════
// §13.5.4 — Length-1 XMLList forwarding to XML.prototype methods
// ═════════════════════════════════════════════════════════════════════════════
describe('XMLList length-1 XML forwarding — Accessors.dfy#SingleXmlItem (§13.5.4)', () => {
  const A = oracle.E4XAccessors.__default;

  it('Refinement: delegates XML-only methods on length-1 XMLList and throws TypeError otherwise', () => {
    const { xml: xmlTag, Namespace } = require('../../packages/runtime/src/node');
    const dSingle = Seq.of(dafnyPerson);
    const dEmpty = Seq.of();
    const dTwo = Seq.of(dafnyPerson, dafnyEmpty);

    const rSingle = new XMLList([xmlTag`<person id="1"><age>30</age></person>`]);
    const rEmpty = new XMLList([]);
    const rTwo = new XMLList([xmlTag`<a/>`, xmlTag`<b/>`]);

    // SingleLocalName / SingleName / SingleNodeKind agreement
    const dLn = A.SingleLocalName(dSingle);
    assert.strictEqual(dLn.is_SingleValue, true);
    assert.strictEqual(rSingle.localName(), h.dafnyStringOption(dLn.value));

    const dName = A.SingleName(dSingle);
    assert.strictEqual(dName.is_SingleValue, true);
    assert.strictEqual(rSingle.name().localName, h.dafnyStr(dName.value.value.localName));

    const dKind = A.SingleNodeKind(dSingle);
    assert.strictEqual(dKind.is_SingleValue, true);
    assert.strictEqual(rSingle.nodeKind(), h.dafnyStr(dKind.value));

    // Additional forwarded metadata and edit methods on length-1 list
    assert.strictEqual(rSingle.childIndex(), -1);
    assert.deepStrictEqual(rSingle.namespaceDeclarations(), []);
    rSingle.addNamespace(new Namespace('p', 'urn:p'));
    assert.ok(rSingle.inScopeNamespaces().some(n => n.prefix === 'p' && n.uri === 'urn:p'));
    assert.strictEqual(rSingle.namespace('p').uri, 'urn:p');
    rSingle.removeNamespace(new Namespace('p', 'urn:p'));
    rSingle.prependChild(xmlTag`<lead/>`);
    assert.strictEqual(rSingle.children().item(0).localName(), 'lead');
    rSingle.replace('lead', xmlTag`<head/>`);
    assert.strictEqual(rSingle.children().item(0).localName(), 'head');
    rSingle.setLocalName('member');
    assert.strictEqual(rSingle.localName(), 'member');

    // Empty and multi-item lists produce SingleTypeError / throw TypeError
    assert.strictEqual(A.SingleXmlItem(dEmpty).is_SingleTypeError, true);
    assert.strictEqual(A.SingleXmlItem(dTwo).is_SingleTypeError, true);
    assert.strictEqual(A.SingleLocalName(dEmpty).is_SingleTypeError, true);
    assert.strictEqual(A.SingleName(dTwo).is_SingleTypeError, true);
    assert.strictEqual(A.SingleNodeKind(dTwo).is_SingleTypeError, true);
    assert.throws(() => rEmpty.localName(), TypeError);
    assert.throws(() => rTwo.localName(), TypeError);
    assert.throws(() => rTwo.name(), TypeError);
    assert.throws(() => rTwo.nodeKind(), TypeError);
    assert.throws(() => rTwo.prependChild('x'), TypeError);
    assert.throws(() => rEmpty.replace(0, 'x'), TypeError);
    assert.throws(() => XMLList.prototype.localName.call(rEmpty), TypeError);
    assert.throws(() => XMLList.prototype.name.call(rTwo), TypeError);

    // Child-first lookup preserves [[Get]] when a child element shares a forwarded method name
    const withNameChild = xmlTag`<employees><employee><name>Ada</name></employee></employees>`;
    assert.strictEqual(withNameChild.employee.name.toString(), 'Ada');
    assert.strictEqual(XMLList.prototype.name.call(withNameChild.employee).localName, 'employee');
  });
});
