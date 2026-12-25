'use strict';

/**
 * Oracle conformance tests: [[Get]] and [[HasProperty]]  (dafny/Core.dfy)
 *
 * Functions covered:
 *   §9.1.1.1   [[Get]](P)         Core.dfy#Get          L3, L4, L5, L6, L7, L15
 *   §9.1.1.6   [[HasProperty]](P) Core.dfy#HasProperty  L5
 *   §10.6      ParsePropertyKey    Types.dfy#ParsePropertyKey
 *
 * Key invariants verified:
 *   L3:  Get(x, NumericKey(0)) == [x]              (numeric 0 returns self)
 *   L4:  Get(x, NumericKey(i≠0)) == []             (numeric non-zero returns empty)
 *   L5:  HasProperty(x, k) ⟺ |Get(x, k)| > 0      (fundamental correspondence)
 *   L6:  Get(@q) results are all Attribute nodes
 *   L7:  Get("foo") results are all Element nodes
 *   L15: Get("*") == children() (ChildQuery("*", None))
 */

const { describe, it, before } = require('node:test');
const assert = require('node:assert/strict');
const { parseHTML } = require('linkedom');
const h = require('./helpers');

// ── Oracle ───────────────────────────────────────────────────────────────────
const oracle = require('../e4x-core.js');
const { E4XTypes, E4XCore } = oracle;
const C = E4XCore.__default;      // Core functions
const T = E4XTypes.__default;     // Types (ParsePropertyKey, Make*)
const ds = oracle._dafny.Seq.UnicodeFromString;

// ── DOM runtime ──────────────────────────────────────────────────────────────
const { XML, parsePropertyKey } = require('../../packages/runtime/src/index');

// ── Fixtures ─────────────────────────────────────────────────────────────────
//
// <book id="isbn123">
//   <title>E4X Spec</title>  ← element child
//   <title>E5X</title>       ← second element with same name
//   <!-- draft -->           ← comment
// </book>
//
// + a Dafny oracle counterpart built with Make* helpers.

let document;
let domBook;      // real DOM element
let dafnyBook;    // Dafny XMLNode counterpart

before(() => {
  ({ document } = parseHTML('<!DOCTYPE html><html></html>'));

  domBook = document.createElement('book');
  domBook.setAttribute('id', 'isbn123');
  const t1 = document.createElement('title');
  t1.appendChild(document.createTextNode('E4X Spec'));
  const t2 = document.createElement('title');
  t2.appendChild(document.createTextNode('E5X'));
  domBook.appendChild(t1);
  domBook.appendChild(t2);
  domBook.appendChild(document.createComment(' draft '));

  // Oracle: book node with 2 element children + 1 comment child + 1 attribute
  const dT1 = h.makeElement(oracle, 'title', [h.makeText(oracle, 'E4X Spec')], []);
  const dT2 = h.makeElement(oracle, 'title', [h.makeText(oracle, 'E5X')], []);
  const dCmt = h.makeComment(oracle, ' draft ');
  const dAttr = h.makeAttr(oracle, 'id', 'isbn123');
  dafnyBook = h.makeElement(oracle, 'book', [dT1, dT2, dCmt], [dAttr]);
});

// ── ParsePropertyKey ─────────────────────────────────────────────────────────
describe('parsePropertyKey() — Types.dfy#ParsePropertyKey', () => {

  // Oracle $tag: 0=NumericKey, 1=ChildQuery, 2=AttrQuery
  const ORACLE_CASES = [
    { key: '0',    tag: 0, label: 'NumericKey(0)'     },
    { key: '1',    tag: 0, label: 'NumericKey(1)'     },
    { key: '10',   tag: 0, label: 'NumericKey(10)'    },
    { key: '*',    tag: 1, label: 'ChildQuery("*")'   },
    { key: 'book', tag: 1, label: 'ChildQuery("book")'},
    { key: '@*',   tag: 2, label: 'AttrQuery("*")'    },
    { key: '@id',  tag: 2, label: 'AttrQuery("id")'   }
  ];

  for (const c of ORACLE_CASES) {
    it(`Oracle: ParsePropertyKey("${c.key}") → ${c.label}`, () => {
      const result = T.ParsePropertyKey(ds(c.key));
      assert.strictEqual(result['$tag'], c.tag,
        `Expected $tag ${c.tag} (${c.label}) but got ${result['$tag']}`);
    });
  }

  // Runtime classification
  const RUNTIME_CASES = [
    { key: '0',    kind: 'numeric', extra: { index: 0 }  },
    { key: '1',    kind: 'numeric', extra: { index: 1 }  },
    { key: '*',    kind: 'child',   extra: { localName: '*'  } },
    { key: 'book', kind: 'child',   extra: { localName: 'book' } },
    { key: '@*',   kind: 'attr',    extra: { localName: '*'  } },
    { key: '@id',  kind: 'attr',    extra: { localName: 'id' } }
  ];

  for (const c of RUNTIME_CASES) {
    it(`DOM runtime: parsePropertyKey("${c.key}") → { kind: "${c.kind}", ... }`, () => {
      const result = parsePropertyKey(c.key);
      assert.strictEqual(result.kind, c.kind);
      for (const [k, v] of Object.entries(c.extra)) {
        assert.strictEqual(result[k], v);
      }
    });
  }

  it('parsePropertyKey rejects empty string', () => {
    assert.throws(() => parsePropertyKey(''), TypeError, 'property key must be a non-empty string');
  });

});

// ── [[Get]] — Lemmas L3, L4, L5, L6, L7, L15 ────────────────────────────────
describe('[[Get]] — Core.dfy#Get', () => {

  // ── L3 & L4: Numeric keys ──────────────────────────────────────────────────

  it('L3 Oracle: Get(book, NumericKey(0)) has 1 element (== [x])', () => {
    assert.strictEqual(C.Get(dafnyBook, T.ParsePropertyKey(ds('0'))).length, 1);
  });

  it('L3 DOM runtime: _get("0") returns [this]', () => {
    const xml = new XML(domBook);
    const result = xml._get('0');
    assert.strictEqual(result.length(), 1);
    assert.strictEqual(result.item(0), xml,
      '_get("0") should return exactly the receiver object');
  });

  it('L3 Refinement: oracle count === DOM runtime count for "0"', () => {
    assert.strictEqual(
      C.Get(dafnyBook, T.ParsePropertyKey(ds('0'))).length,
      new XML(domBook)._get('0').length()
    );
  });

  it('L4 Oracle: Get(book, NumericKey(1)) is empty', () => {
    assert.strictEqual(C.Get(dafnyBook, T.ParsePropertyKey(ds('1'))).length, 0);
  });

  it('L4 DOM runtime: _get("1") returns []', () => {
    assert.strictEqual(new XML(domBook)._get('1').length(), 0);
  });

  it('L4 DOM runtime: _get("99") returns []', () => {
    assert.strictEqual(new XML(domBook)._get('99').length(), 0);
  });

  // ── Wildcard child query ("*") — L15 ──────────────────────────────────────

  it('L15 Oracle: Get(book, "*") === children (3 items)', () => {
    assert.strictEqual(C.Get(dafnyBook, T.ParsePropertyKey(ds('*'))).length, 3);
  });

  it('L15 DOM runtime: _get("*") === children() (3 items)', () => {
    assert.strictEqual(new XML(domBook)._get('*').length(), 3);
  });

  it('L15 Refinement: _get("*") count === children() count', () => {
    const xml = new XML(domBook);
    assert.strictEqual(xml._get('*').length(), xml.children().length());
  });

  it('L15 Refinement: oracle _get("*") count === DOM runtime count', () => {
    assert.strictEqual(
      C.Get(dafnyBook, T.ParsePropertyKey(ds('*'))).length,
      new XML(domBook)._get('*').length()
    );
  });

  // ── Named child query — L7 ────────────────────────────────────────────────

  it('L7 Oracle: Get(book, "title") has 2 elements', () => {
    assert.strictEqual(C.Get(dafnyBook, T.ParsePropertyKey(ds('title'))).length, 2);
  });

  it('L7 DOM runtime: _get("title") has 2 items', () => {
    assert.strictEqual(new XML(domBook)._get('title').length(), 2);
  });

  it('L7 Refinement: oracle "title" count === DOM runtime count', () => {
    assert.strictEqual(
      C.Get(dafnyBook, T.ParsePropertyKey(ds('title'))).length,
      new XML(domBook)._get('title').length()
    );
  });

  it('L7: DOM runtime: all _get("title") results are Element nodes', () => {
    for (const node of new XML(domBook)._get('title')) {
      assert.strictEqual(node.nodeKind(), 'element');
    }
  });

  it('Named query miss: _get("missing") === 0', () => {
    assert.strictEqual(new XML(domBook)._get('missing').length(), 0);
  });

  it('Named query miss oracle: Get("missing") === 0', () => {
    assert.strictEqual(C.Get(dafnyBook, T.ParsePropertyKey(ds('missing'))).length, 0);
  });

  // ── Attribute query ("@id", "@*") — L6 ───────────────────────────────────

  it('L6 Oracle: Get(book, "@id") has 1 attribute', () => {
    assert.strictEqual(C.Get(dafnyBook, T.ParsePropertyKey(ds('@id'))).length, 1);
  });

  it('L6 DOM runtime: _get("@id") has 1 attribute', () => {
    assert.strictEqual(new XML(domBook)._get('@id').length(), 1);
  });

  it('L6 Refinement: oracle "@id" count === DOM runtime count', () => {
    assert.strictEqual(
      C.Get(dafnyBook, T.ParsePropertyKey(ds('@id'))).length,
      new XML(domBook)._get('@id').length()
    );
  });

  it('L6: DOM runtime: _get("@id") result is an Attribute node', () => {
    const result = new XML(domBook)._get('@id');
    assert.strictEqual(result.length(), 1);
    assert.strictEqual(result.item(0).nodeKind(), 'attribute');
  });

  it('L6 Oracle: Get(book, "@*") has 1 attribute', () => {
    assert.strictEqual(C.Get(dafnyBook, T.ParsePropertyKey(ds('@*'))).length, 1);
  });

  it('L6 DOM runtime: _get("@*") has 1 attribute', () => {
    assert.strictEqual(new XML(domBook)._get('@*').length(), 1);
  });

  it('L6 Refinement: oracle "@*" count === DOM runtime count', () => {
    assert.strictEqual(
      C.Get(dafnyBook, T.ParsePropertyKey(ds('@*'))).length,
      new XML(domBook)._get('@*').length()
    );
  });

  it('Attr miss: _get("@missing") === 0', () => {
    assert.strictEqual(new XML(domBook)._get('@missing').length(), 0);
  });

  // ── Non-element nodes ─────────────────────────────────────────────────────

  it('_get("*") on a text node returns []', () => {
    assert.strictEqual(new XML(document.createTextNode('x'))._get('*').length(), 0);
  });

  it('_get("@*") on a text node returns []', () => {
    assert.strictEqual(new XML(document.createTextNode('x'))._get('@*').length(), 0);
  });

});

// ── [[HasProperty]] — Lemma L5 ────────────────────────────────────────────────
describe('[[HasProperty]] — Core.dfy#HasProperty / L5', () => {

  // Test L5: HasProperty(x, k) ⟺ _get(k).length > 0
  const CASES = [
    { key: '0',       expectedHas: true  },  // numeric 0 → always has
    { key: '1',       expectedHas: false },  // numeric non-zero → never has
    { key: '*',       expectedHas: true  },  // has children
    { key: 'title',   expectedHas: true  },  // has <title> children
    { key: 'missing', expectedHas: false },  // no such element
    { key: '@id',     expectedHas: true  },  // has id attribute
    { key: '@*',      expectedHas: true  },  // has at least one attribute
    { key: '@none',   expectedHas: false }   // no such attribute
  ];

  for (const c of CASES) {
    it(`Oracle: HasProperty(book, "${c.key}") === ${c.expectedHas}`, () => {
      const result = C.HasProperty(dafnyBook, T.ParsePropertyKey(ds(c.key)));
      assert.strictEqual(result, c.expectedHas);
    });

    it(`DOM runtime: _hasProperty("${c.key}") === ${c.expectedHas}`, () => {
      assert.strictEqual(new XML(domBook)._hasProperty(c.key), c.expectedHas);
    });

    it(`Refinement: oracle === DOM runtime for "${c.key}"`, () => {
      const oracleResult  = C.HasProperty(dafnyBook, T.ParsePropertyKey(ds(c.key)));
      const runtimeResult = new XML(domBook)._hasProperty(c.key);
      assert.strictEqual(oracleResult, runtimeResult);
    });

    it(`L5: _hasProperty("${c.key}") ⟺ _get("${c.key}").length > 0`, () => {
      const xml = new XML(domBook);
      assert.strictEqual(xml._hasProperty(c.key), xml._get(c.key).length() > 0,
        `L5 violated for key "${c.key}"`);
    });
  }

});
