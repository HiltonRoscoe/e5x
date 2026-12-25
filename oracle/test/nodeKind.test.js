'use strict';

/**
 * Oracle conformance test: XML.nodeKind()
 *
 * Traceability chain verified by this file:
 *   ECMA-357 §13.4.4.25
 *       ↓ formalised in
 *   dafny/Prototype.dfy#nodeKind  (via NodeKindString from Types.dfy)
 *       ↓ proved correct (Lemma L2: NodeKindStringInRange)
 *   oracle/e4x-core.js — Dafny-compiled reference
 *       ↓ must agree with
 *   packages/runtime/src/XML.js#nodeKind  — DOM-backed implementation
 *
 * Test strategy:
 *   For each of the 5 E4X node kinds, assert:
 *     (a) oracle result  = expected string
 *     (b) runtime result = expected string
 *     (c) oracle result  = runtime result  ← the refinement check
 *
 *   Additionally verify Lemma L2 universally:
 *     for every result, result ∈ VALID_NODE_KINDS
 *
 * DOM provided by: linkedom (pure-JS, no browser required)
 * Oracle:          oracle/e4x-core.js (require()-able after dafny:build:js)
 */

const { describe, it, before } = require('node:test');
const assert = require('node:assert/strict');
const { parseHTML } = require('linkedom');

// ── Oracle (Dafny-compiled) ──────────────────────────────────────────────────
// This require() only works after `npm run dafny:build:js` has run.
// In CI the dafny job runs first and uploads the oracle as an artifact.
const oracle = require('../e4x-core.js');
const { E4XTypes } = oracle;

// ── DOM runtime ─────────────────────────────────────────────────────────────
const { XML, VALID_NODE_KINDS, setDOMParser } = require('../../packages/runtime/src/index');
const { DOMParser } = require('linkedom');

// ── Helpers ──────────────────────────────────────────────────────────────────

/**
 * Convert a Dafny `_dafny.Seq.UnicodeFromString(...)` result to a JS string.
 *
 * The Dafny JS compiler represents strings as `Seq` objects whose elements are
 * `CodePoint { value: number }` objects (not plain JS characters).  Convert by
 * mapping each CodePoint to `String.fromCodePoint(cp.value)` and joining.
 */
function dafnyStr(seq) {
  if (typeof seq === 'string') return seq;
  // Each element of a Dafny Seq<char> is a CodePoint { value: <number> }.
  return Array.from(seq).map(cp => String.fromCodePoint(cp.value)).join('');
}

/**
 * Call the Dafny oracle's NodeKindString function.
 * @param {object} nodeKind — a Dafny NodeKind variant (e.g. NodeKind.create_Element())
 * @returns {string}
 */
function oracleNodeKindString(nodeKind) {
  return dafnyStr(E4XTypes.__default.NodeKindString(nodeKind));
}

// ── Test fixture ─────────────────────────────────────────────────────────────

/**
 * Each entry maps:
 *   dafnyVariant  → constructor for the Dafny NodeKind enum value
 *   makeNode      → factory for the corresponding DOM node
 *   expected      → the E4X [[Class]] string both oracle and runtime must return
 *
 * The (dafnyVariant, expected) pair verifies the oracle is consistent with the spec.
 * The (makeNode, expected) pair verifies the DOM runtime is consistent with the spec.
 * Both together verify oracle ⟺ runtime (the refinement check).
 */
const CASES = [
  {
    label: 'Element',
    dafnyVariant: () => E4XTypes.NodeKind.create_Element(),
    makeNode: (doc) => doc.createElement('person'),
    expected: 'element'
  },
  {
    label: 'Attribute',
    dafnyVariant: () => E4XTypes.NodeKind.create_Attribute(),
    makeNode: (doc) => { const a = doc.createAttribute('id'); a.value = 'x'; return a; },
    expected: 'attribute'
  },
  {
    label: 'Text',
    dafnyVariant: () => E4XTypes.NodeKind.create_Text(),
    makeNode: (doc) => doc.createTextNode('hello world'),
    expected: 'text'
  },
  {
    label: 'Comment',
    dafnyVariant: () => E4XTypes.NodeKind.create_Comment(),
    makeNode: (doc) => doc.createComment('a comment'),
    expected: 'comment'
  },
  {
    label: 'ProcessingInstruction',
    dafnyVariant: () => E4XTypes.NodeKind.create_ProcessingInstruction(),
    // linkedom HTML documents do not implement createProcessingInstruction.
    // Use a plain-object stub: the XML constructor only requires nodeType to be a number.
    makeNode: (_doc) => ({ nodeType: 7, target: 'xml-stylesheet', data: 'type="text/xsl"' }),
    expected: 'processing-instruction'
  }
];

// ── Tests ─────────────────────────────────────────────────────────────────────

describe('nodeKind() — oracle conformance', () => {

  let document;
  before(() => {
    ({ document } = parseHTML('<!DOCTYPE html><html></html>'));
    setDOMParser(DOMParser);
  });

  // ── Per-kind tests ──────────────────────────────────────────────────────────

  for (const c of CASES) {
    describe(`NodeKind.${c.label} → "${c.expected}"`, () => {

      it(`Oracle: E4XTypes.NodeKindString(NodeKind.create_${c.label}()) === "${c.expected}"`, () => {
        const result = oracleNodeKindString(c.dafnyVariant());
        assert.strictEqual(result, c.expected,
          `Oracle returned "${result}" but expected "${c.expected}"`);
      });

      it(`DOM runtime: new XML(domNode).nodeKind() === "${c.expected}"`, () => {
        const domNode = c.makeNode(document);
        const result = new XML(domNode).nodeKind();
        assert.strictEqual(result, c.expected,
          `DOM runtime returned "${result}" but expected "${c.expected}"`);
      });

      it(`Refinement check: oracle === DOM runtime (Lemma L2 correspondence)`, () => {
        const oracleResult  = oracleNodeKindString(c.dafnyVariant());
        const runtimeResult = new XML(c.makeNode(document)).nodeKind();
        assert.strictEqual(oracleResult, runtimeResult,
          `Oracle ("${oracleResult}") and DOM runtime ("${runtimeResult}") disagree ` +
          `for NodeKind.${c.label} — this is a correctness bug in the DOM mapping.`);
      });

    });
  }

  // ── Lemma L2 universality check ─────────────────────────────────────────────

  describe('Lemma L2 universality: nodeKind() ∈ VALID_NODE_KINDS for all 5 kinds', () => {

    it('Oracle: all 5 NodeKindString results are in the valid set', () => {
      for (const c of CASES) {
        const result = oracleNodeKindString(c.dafnyVariant());
        assert.strictEqual(VALID_NODE_KINDS.has(result), true,
          `Oracle result "${result}" for ${c.label} is not in VALID_NODE_KINDS`);
      }
    });

    it('DOM runtime: all 5 nodeKind() results are in the valid set', () => {
      for (const c of CASES) {
        const result = new XML(c.makeNode(document)).nodeKind();
        assert.strictEqual(VALID_NODE_KINDS.has(result), true,
          `DOM runtime result "${result}" for ${c.label} is not in VALID_NODE_KINDS`);
      }
    });

  });

  // ── Edge cases ──────────────────────────────────────────────────────────────

  describe('Edge cases', () => {

    it('Throws for DOM nodeType not in E4X data model (e.g. Document, nodeType=9)', () => {
      const fakeDoc = { nodeType: 9 };
      assert.throws(() => new XML(fakeDoc).nodeKind(), TypeError,
        'E5X: DOM nodeType 9 has no E4X [[Class]] mapping');
    });

    it('parses a string and rejects an ordinary object', () => {
      const empty = new XML(null);
      assert.strictEqual(empty.nodeKind(), 'text');
      assert.strictEqual(empty.toString(), '');
      // A string with no markup is one text child of the §10.3.1 wrapper.
      const text = new XML('string');
      assert.strictEqual(text.nodeKind(), 'text');
      assert.strictEqual(text.toString(), 'string');
      assert.throws(() => new XML('<not'), TypeError, 'not well-formed');
      assert.throws(() => new XML({}), TypeError, 'DOM Node or a string');
    });

  });

});
