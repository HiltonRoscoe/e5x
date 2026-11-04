'use strict';

/**
 * oracle/test/helpers.js — shared utilities for all oracle conformance tests.
 *
 * Dafny JS compilation facts (discovered by exploration):
 *
 *   Seq<char>          — _dafny.Seq object; elements are CodePoint{ value: number }
 *                        convert → JS string via dafnyStr()
 *
 *   Option<T>.$tag     — 0 = None, 1 = Some (payload at .value)
 *                        convert → JS null | T via dafnyOption()
 *
 *   NodeKind.$tag      — 0=Element 1=Attribute 2=Text 3=Comment 4=ProcessingInstruction
 *
 *   XMLPropertyKey.$tag — 0=NumericKey 1=ChildQuery 2=AttrQuery
 *
 *   nat                — BigNumber (bignumber.js); convert to JS number via .toNumber()
 *
 *   seq<XMLNode>       — plain JS Array (not a _dafny.Seq)
 *
 *   bool               — plain JS boolean
 */

// ── Dafny value converters ───────────────────────────────────────────────────

/**
 * Convert a Dafny Seq<char> to a JS string.
 * Each element is a CodePoint { value: number }.
 */
function dafnyStr(seq) {
  if (typeof seq === 'string') return seq;
  return Array.from(seq).map(cp => String.fromCodePoint(cp.value)).join('');
}

/**
 * Convert a JS string to a Dafny Seq<char>.
 * @param {object} _dafny — the Dafny runtime from oracle
 * @param {string} s
 */
function dafnyString(_dafny, s) {
  return _dafny.Seq.UnicodeFromString(s);
}

/**
 * Convert a Dafny Option<T> to null | T.
 * Uses $tag: 0=None, 1=Some.
 */
function dafnyOption(opt) {
  return opt['$tag'] === 0 ? null : opt.value;
}

/**
 * Convert a Dafny Option<Seq<char>> to null | string.
 */
function dafnyStringOption(opt) {
  const val = dafnyOption(opt);
  return val === null ? null : dafnyStr(val);
}

/**
 * Convert a Dafny nat (BigNumber) to a JS number.
 */
function dafnyNat(bn) {
  if (typeof bn === 'number') return bn;
  return bn.toNumber();
}

/**
 * Extract an oracle name result (Option<QName>) as a plain JS object
 * { uri: string|null, localName: string } or null.
 */
function dafnyQNameOption(opt) {
  if (opt['$tag'] === 0) return null;  // None
  const qn = opt.value;
  return {
    uri:       dafnyStringOption(qn.uri),
    localName: dafnyStr(qn.localName)
  };
}

// ── NodeKind $tag constants ──────────────────────────────────────────────────

const NODE_KIND_TAG = {
  ELEMENT:                0,
  ATTRIBUTE:              1,
  TEXT:                   2,
  COMMENT:                3,
  PROCESSING_INSTRUCTION: 4
};

// ── Oracle XMLNode builders ──────────────────────────────────────────────────
// Wrap E4XTypes.__default.Make* for convenience.
// seq<XMLNode> MUST be passed as _dafny.Seq.of(...elements), NOT a plain JS Array.
// Dafny string arguments must be passed as _dafny.Seq.UnicodeFromString(str).

function makeElement(oracle, localName, children = [], attributes = []) {
  const { _dafny, E4XTypes } = oracle;
  // seq<XMLNode> must be a _dafny.Seq, NOT a plain JS Array.
  // The compiled oracle functions (FilterByKind, FilterChildrenNamed, etc.) access
  // elements via Dafny Seq iteration; plain arrays cause dtor_kind to resolve as
  // undefined when sequences are non-empty.
  return E4XTypes.__default.MakeElement(
    _dafny.Seq.UnicodeFromString(localName),
    _dafny.Seq.of(...children),
    _dafny.Seq.of(...attributes)
  );
}

function makeText(oracle, content) {
  const { _dafny, E4XTypes } = oracle;
  return E4XTypes.__default.MakeText(_dafny.Seq.UnicodeFromString(content));
}

function makeAttr(oracle, localName, val) {
  const { _dafny, E4XTypes } = oracle;
  const ds = _dafny.Seq.UnicodeFromString;
  return E4XTypes.__default.MakeAttribute(ds(localName), ds(val));
}

function makeComment(oracle, content) {
  const { _dafny, E4XTypes } = oracle;
  return E4XTypes.__default.MakeComment(_dafny.Seq.UnicodeFromString(content));
}

function makePI(oracle, target, data) {
  const { _dafny, E4XTypes } = oracle;
  const ds = _dafny.Seq.UnicodeFromString;
  return E4XTypes.__default.MakePI(ds(target), ds(data));
}

// ── DOM helpers ──────────────────────────────────────────────────────────────

/**
 * Build a mock DOM element-like object for cases where linkedom can't provide
 * the needed node type (e.g. PI nodes in HTML documents, or no-namespace elements).
 *
 * The XML constructor only requires `typeof node.nodeType === 'number'`.
 * The methods that iterate children/attributes use Array.from() on the
 * provided sequences, so plain arrays work here.
 *
 * Note: linkedom HTML documents assign the XHTML namespace to all elements
 * created via createElement/createElementNS(null).  Use mockElement() when
 * the oracle fixture uses no-namespace (QName(None, name)) and the DOM node
 * must match (namespaceURI=null).
 *
 * @param {Node[]} childNodes  — array of real or mock DOM nodes
 * @param {Attr[]} [attributes] — array of attribute objects (default: empty)
 * @param {string} [localName]  — element local name (default: 'mock')
 * @param {string|null} [namespaceURI] — namespace URI (default: null)
 */
function mockElement(childNodes, attributes = [], localName = 'mock', namespaceURI = null) {
  return {
    nodeType:   1,
    localName,
    namespaceURI,
    childNodes,
    attributes: Object.assign(Array.from(attributes), {
      getNamedItem: (name) => attributes.find(a => a.localName === name) || null
    })
  };
}

/**
 * Build a mock PI DOM node.
 */
function mockPI(target, data = '') {
  return { nodeType: 7, target, data };
}

module.exports = {
  dafnyStr,
  dafnyString,
  dafnyOption,
  dafnyStringOption,
  dafnyNat,
  dafnyQNameOption,
  NODE_KIND_TAG,
  makeElement,
  makeText,
  makeAttr,
  makeComment,
  makePI,
  mockElement,
  mockPI
};
