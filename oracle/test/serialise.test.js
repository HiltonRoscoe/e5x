'use strict';

/**
 * Oracle conformance tests: Serialise module  (dafny/Serialise.dfy)
 *
 * Tests verified properties from E4XSerialise:
 *   EscapeTextLenGE     — |EscapeText(s)| >= |s|
 *   EscapeAttrLenGE     — |EscapeAttr(s)| >= |s|
 *   SerialiseNonEmpty   — |ToXMLString(x)| > 0 for non-Text nodes
 *   SerialiseComment    — Comment output is "<!--" + value + "-->"
 *   SerialisePI         — PI output is "<?" + target + "?>"
 *   SerialiseElementHasAngleBrackets — element starts "<" ends ">"
 *
 * Also tests valueOf() / toString() from dafny/Prototype.dfy.
 */

const { describe, it, before } = require('node:test');
const assert = require('node:assert/strict');
const { parseHTML } = require('linkedom');
const h = require('./helpers');

// ── Oracle ───────────────────────────────────────────────────────────────────
const oracle = require('../e4x-core.js');
const { E4XSerialise } = oracle;
const S  = E4XSerialise.__default;
const ds = oracle._dafny.Seq.UnicodeFromString;

// ── DOM runtime ──────────────────────────────────────────────────────────────
const { XML, escapeText, escapeAttr, serialiseNode } = require('../../packages/runtime/src/index');

// ── Helpers ───────────────────────────────────────────────────────────────────

/** Convert oracle Seq<char> → JS string. */
function oStr(seq) {
  return h.dafnyStr(seq);
}

let document;
before(() => {
  ({ document } = parseHTML('<!DOCTYPE html><html></html>'));
});

// ═════════════════════════════════════════════════════════════════════════════
// EscapeText
// ═════════════════════════════════════════════════════════════════════════════
describe('EscapeText — Serialise.dfy#EscapeText', () => {

  const CASES = [
    { input: '',         expected: ''           },
    { input: 'hello',    expected: 'hello'       },
    { input: 'a & b',   expected: 'a &amp; b'  },
    { input: 'a < b',   expected: 'a &lt; b'   },
    { input: '<&>',     expected: '&lt;&amp;>'  }, // > not escaped in text
    { input: 'a "b" c', expected: 'a "b" c'    }, // " not escaped in text
  ];

  for (const c of CASES) {
    it(`Oracle: EscapeText(${JSON.stringify(c.input)}) === ${JSON.stringify(c.expected)}`, () => {
      const result = oStr(S.EscapeText(ds(c.input)));
      assert.strictEqual(result, c.expected);
    });

    it(`DOM runtime: escapeText(${JSON.stringify(c.input)}) === ${JSON.stringify(c.expected)}`, () => {
      assert.strictEqual(escapeText(c.input), c.expected);
    });

    it(`Refinement: oracle === DOM runtime for ${JSON.stringify(c.input)}`, () => {
      assert.strictEqual(oStr(S.EscapeText(ds(c.input))), escapeText(c.input));
    });

    it(`EscapeTextLenGE: |EscapeText(${JSON.stringify(c.input)})| >= |input|`, () => {
      assert.ok(escapeText(c.input).length >= c.input.length);
    });
  }

});

// ═════════════════════════════════════════════════════════════════════════════
// EscapeAttr
// ═════════════════════════════════════════════════════════════════════════════
describe('EscapeAttr — Serialise.dfy#EscapeAttr', () => {

  const CASES = [
    { input: '',           expected: ''            },
    { input: 'hello',      expected: 'hello'        },
    { input: 'a & b',     expected: 'a &amp; b'   },
    { input: 'a < b',     expected: 'a &lt; b'    },
    { input: 'a "b"',     expected: 'a &quot;b&quot;' }, // " escaped in attr
    { input: 'x&y<z"w',   expected: 'x&amp;y&lt;z&quot;w' },
  ];

  for (const c of CASES) {
    it(`Oracle: EscapeAttr(${JSON.stringify(c.input)}) === ${JSON.stringify(c.expected)}`, () => {
      const result = oStr(S.EscapeAttr(ds(c.input)));
      assert.strictEqual(result, c.expected);
    });

    it(`DOM runtime: escapeAttr(${JSON.stringify(c.input)}) === ${JSON.stringify(c.expected)}`, () => {
      assert.strictEqual(escapeAttr(c.input), c.expected);
    });

    it(`Refinement: oracle === DOM runtime for attr ${JSON.stringify(c.input)}`, () => {
      assert.strictEqual(oStr(S.EscapeAttr(ds(c.input))), escapeAttr(c.input));
    });

    it(`EscapeAttrLenGE: |EscapeAttr(${JSON.stringify(c.input)})| >= |input|`, () => {
      assert.ok(escapeAttr(c.input).length >= c.input.length);
    });
  }

});

// ═════════════════════════════════════════════════════════════════════════════
// §10.2.1.1 EscapeElementValue and §10.2.1.2 EscapeAttributeValue
// ToXMLString still uses EscapeText / EscapeAttr. These are the spec functions.
// ═════════════════════════════════════════════════════════════════════════════
describe('§10.2.1.1 EscapeElementValue', () => {
  const CASES = [
    { input: '', expected: '' },
    { input: 'a<b>c&d', expected: 'a&lt;b&gt;c&amp;d' },
    { input: 'plain', expected: 'plain' }
  ];

  for (const c of CASES) {
    it(`escapes <, >, and & in ${JSON.stringify(c.input)}`, () => {
      assert.strictEqual(oStr(S.EscapeElementValue(ds(c.input))), c.expected);
    });
  }
});

describe('§10.2.1.2 EscapeAttributeValue', () => {
  it('escapes quotes, <, &, and the three whitespace characters', () => {
    assert.strictEqual(
      oStr(S.EscapeAttributeValue(ds('a<b>c&d"e'))),
      'a&lt;b>c&amp;d&quot;e'
    );
    assert.strictEqual(
      oStr(S.EscapeAttributeValue(ds('\n\r\t'))),
      '&#xA;&#xD;&#x9;'
    );
  });
});

// ═════════════════════════════════════════════════════════════════════════════
// ToXMLString — per node kind
// ═════════════════════════════════════════════════════════════════════════════
describe('ToXMLString — Serialise.dfy#ToXMLString', () => {

  // ── Text ──────────────────────────────────────────────────────────────────
  describe('Text node', () => {
    const dafnyText = h.makeText(oracle, 'hello & <world>');
    let domText;
    before(() => { domText = document.createTextNode('hello & <world>'); });

    it('Oracle: text serialises to EscapeText(value)', () => {
      assert.strictEqual(oStr(S.ToXMLString(dafnyText)), 'hello &amp; &lt;world>');
    });

    it('DOM runtime: toXMLString() === EscapeText(nodeValue)', () => {
      assert.strictEqual(serialiseNode(domText), 'hello &amp; &lt;world>');
    });

    it('Refinement: oracle === DOM runtime', () => {
      assert.strictEqual(oStr(S.ToXMLString(dafnyText)),
                         serialiseNode(domText));
    });
  });

  // ── Comment ───────────────────────────────────────────────────────────────
  describe('Comment node — SerialiseComment: output is "<!--" + value + "-->"', () => {
    const dafnyComment = h.makeComment(oracle, ' a note ');
    let domComment;
    before(() => { domComment = document.createComment(' a note '); });

    it('Oracle: comment serialises to <!-- value -->', () => {
      assert.strictEqual(oStr(S.ToXMLString(dafnyComment)), '<!-- a note -->');
    });

    it('DOM runtime: toXMLString() === <!-- value -->', () => {
      assert.strictEqual(serialiseNode(domComment), '<!-- a note -->');
    });

    it('Refinement: oracle === DOM runtime', () => {
      assert.strictEqual(oStr(S.ToXMLString(dafnyComment)),
                         serialiseNode(domComment));
    });

    it('SerialiseNonEmpty: |ToXMLString(comment)| >= 7 (<!-- + content + -->)', () => {
      assert.ok(serialiseNode(domComment).length >= 7);
    });
  });

  // ── ProcessingInstruction ─────────────────────────────────────────────────
  describe('ProcessingInstruction node — SerialisePI', () => {
    // linkedom HTML docs don't support createProcessingInstruction;
    // use a mock object (nodeType=7) for the DOM runtime side.
    const dafnyPI = h.makePI(oracle, 'xml-stylesheet', 'type="text/xsl"');
    const domPI   = h.mockPI('xml-stylesheet', 'type="text/xsl"');

    it('Oracle: PI serialises starting with <? and ending with ?>', () => {
      const result = oStr(S.ToXMLString(dafnyPI));
      assert.strictEqual(result.startsWith('<?'), true, `Expected start with <?, got: ${result}`);
      assert.strictEqual(result.endsWith('?>'), true,   `Expected end with ?>, got: ${result}`);
    });

    it('Oracle: PI serialises as <?xml-stylesheet type="text/xsl"?>', () => {
      assert.strictEqual(oStr(S.ToXMLString(dafnyPI)),
        '<?xml-stylesheet type="text/xsl"?>');
    });

    it('DOM runtime: toXMLString() starts with <? ends with ?>', () => {
      const result = serialiseNode(domPI);
      assert.strictEqual(result.startsWith('<?'), true);
      assert.strictEqual(result.endsWith('?>'), true);
    });

    it('Refinement: oracle === DOM runtime', () => {
      assert.strictEqual(oStr(S.ToXMLString(dafnyPI)),
                         serialiseNode(domPI));
    });

    it('SerialiseNonEmpty: |ToXMLString(PI)| >= 4', () => {
      assert.ok(serialiseNode(domPI).length >= 4);
    });
  });

  // ── Element ───────────────────────────────────────────────────────────────
  describe('Element node — SerialiseElementHasAngleBrackets', () => {
    // Build: <div id="x">hello<p></p></div>
    // Using no-namespace mock element so oracle (no namespace) and DOM agree.
    const dafnyElem = h.makeElement(oracle, 'div',
      [h.makeText(oracle, 'hello'), h.makeElement(oracle, 'p', [], [])],
      [h.makeAttr(oracle, 'id', 'x')]
    );
    const domElemNoNs = h.mockElement(
      [
        { nodeType: 3, nodeValue: 'hello', data: 'hello' },  // text child
        h.mockElement([], [], 'p')                            // <p> child
      ],
      [{ localName: 'id', value: 'x', nodeType: 2 }],        // attr
      'div'
    );

    it('Oracle: element serialises to <div id="x">hello<p></p></div>', () => {
      assert.strictEqual(oStr(S.ToXMLString(dafnyElem)),
                         '<div id="x">hello<p></p></div>');
    });

    it('DOM runtime: toXMLString() matches same string', () => {
      assert.strictEqual(serialiseNode(domElemNoNs),
                         '<div id="x">hello<p></p></div>');
    });

    it('Refinement: oracle === DOM runtime', () => {
      assert.strictEqual(oStr(S.ToXMLString(dafnyElem)),
                         serialiseNode(domElemNoNs));
    });

    it('SerialiseElementHasAngleBrackets: starts with < ends with >', () => {
      const result = serialiseNode(domElemNoNs);
      assert.strictEqual(result[0], '<');
      assert.strictEqual(result[result.length - 1], '>');
    });

    it('SerialiseNonEmpty: |ToXMLString(element)| >= 5', () => {
      assert.ok(serialiseNode(domElemNoNs).length >= 5);
    });

    it('Empty element: <empty></empty>', () => {
      const domEmpty = h.mockElement([], [], 'empty');
      assert.strictEqual(serialiseNode(domEmpty), '<empty></empty>');
    });
  });

  // ── Attribute (standalone, rarely used) ───────────────────────────────────
  describe('Attribute node', () => {
    it('DOM runtime: attr.toXMLString() === localName="value"', () => {
      const attr = document.createAttribute('href');
      attr.value = 'http://example.com';
      assert.strictEqual(serialiseNode(attr), 'href="http://example.com"');
    });

    it('DOM runtime: attr value is escaped', () => {
      const attr = document.createAttribute('title');
      attr.value = 'a & b';
      assert.strictEqual(serialiseNode(attr), 'title="a &amp; b"');
    });
  });

});

// ═════════════════════════════════════════════════════════════════════════════
// valueOf() — Prototype.dfy#valueOf
// ═════════════════════════════════════════════════════════════════════════════
describe('valueOf() — §13.4.4.40 returns the XML value', () => {

  it('valueOf() returns the same XML object', () => {
    const xml = new XML(document.createTextNode('hello'));
    assert.strictEqual(xml.valueOf(), xml);
  });

  it('simple content toString() is the string-value', () => {
    assert.strictEqual(new XML(document.createTextNode('hello')).toString(), 'hello');
    const a = document.createAttribute('id');
    a.value = 'abc';
    assert.strictEqual(new XML(a).toString(), 'abc');
    const el = document.createElement('div');
    el.appendChild(document.createTextNode('hello'));
    el.appendChild(document.createComment('ignored comment'));
    el.appendChild(document.createTextNode(' world'));
    assert.strictEqual(new XML(el).toString(), 'hello world');
    assert.strictEqual(new XML(document.createElement('div')).toString(), '');
    assert.strictEqual(new XML(document.createComment('a note')).toString(), '<!--a note-->');
    assert.strictEqual(new XML(h.mockPI('xml-stylesheet', 'type="text/css"')).toString(), '<?xml-stylesheet type="text/css"?>');
  });

});

// ═════════════════════════════════════════════════════════════════════════════
// toString() — ECMA-357 §13.4.4.33
// ═════════════════════════════════════════════════════════════════════════════
describe('toString() — ECMA-357 §13.4.4.33', () => {

  it('Simple-content (text node): toString() is the raw string-value', () => {
    const t = document.createTextNode('hello & world');
    const xml = new XML(t);
    assert.strictEqual(xml.toString(), 'hello & world');
  });

  it('Simple-content (attr): toString() is the raw value', () => {
    const a = document.createAttribute('id');
    a.value = 'x';
    const xml = new XML(a);
    assert.strictEqual(xml.toString(), 'x');
  });

  it('Complex-content toString() is the subset serialiser', () => {
    const el = h.mockElement(
      [h.mockElement([], [], 'child')],
      [],
      'parent'
    );
    const xml = new XML(el);
    assert.strictEqual(xml.hasComplexContent(), true);
    assert.strictEqual(xml.toString(), serialiseNode(el));
    assert.strictEqual(xml.toString(), '<parent><child></child></parent>');
  });

  it('Comment toString() is the subset serialiser', () => {
    const c = document.createComment('note');
    const xml = new XML(c);
    assert.strictEqual(xml.hasSimpleContent(), false);
    assert.strictEqual(xml.hasComplexContent(), false);
    assert.strictEqual(xml.toString(), '<!--note-->');
  });

  it('Refinement: complex-content toString() delegates to ToXMLStringSpec (§10.1.1 step 3 / ToStringFull)', () => {
    const { xml: xmlTag } = require('../../packages/runtime/src/node');
    const BigNumber = require('bignumber.js');
    const S = oracle.E4XSerialise.__default;
    const St = oracle.E4XSettings.__default;
    const X = oracle.E4XToXml.__default;
    const ds = s => oracle._dafny.Seq.UnicodeFromString(s);
    const saved = XML.settings();
    try {
      const dRoot = X.ToXMLFromString(ds('<root xmlns="urn:x"><child/></root>'), ds(''), St.DefaultSettings()).node;
      const rRoot = xmlTag`<root xmlns="urn:x"><child/></root>`;

      XML.setSettings({ prettyPrinting: false, prettyIndent: 2 });
      const dCompactOpts = oracle.E4XSettings.XMLSettings.create_XMLSettings(true, true, true, false, new BigNumber(2));
      assert.strictEqual(rRoot.toString(), h.dafnyStr(S.ToStringFull(dRoot, new BigNumber(4), dCompactOpts)));
      assert.strictEqual(rRoot.toString(), '<root xmlns="urn:x"><child/></root>');

      XML.setSettings({ prettyPrinting: true, prettyIndent: 2 });
      assert.strictEqual(rRoot.toString(), h.dafnyStr(S.ToStringFull(dRoot, new BigNumber(4), St.DefaultSettings())));
    } finally {
      XML.setSettings(saved);
    }
  });

});
