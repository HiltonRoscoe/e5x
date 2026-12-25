'use strict';

const { isCanonicalIndex } = require('./symbols');

/**
 * Classify a raw property string key into a parsed form understood by [[Get]] / [[HasProperty]].
 *
 * @proof dafny/Types.dfy#ParsePropertyKey
 *   Dafny spec (verbatim):
 *     function ParsePropertyKey(p: string): XMLPropertyKey
 *       requires p != ""
 *     { if IsNonNegativeIntString(p) then NumericKey(ParseNat(p))
 *       else if p == "@*"            then AttrQuery("*", None)
 *       else if p[0] == '@'          then AttrQuery(p[1..], None)
 *       else if p == "*"             then ChildQuery("*", None)
 *       else                              ChildQuery(p, None) }
 *
 * @proof-status proven
 * @oracle-test oracle/test/core.test.js
 *   ParsePropertyKey is part of the 71 verified checks in Types.dfy.
 *
 * @param {string} p
 * @returns {{ kind: 'numeric', index: number }
 *          | { kind: 'attr',  localName: string }
 *          | { kind: 'child', localName: string }}
 */
function parsePropertyKey(p) {
  if (typeof p !== 'string' || p === '') {
    throw new TypeError('E5X: property key must be a non-empty string');
  }
  if (isCanonicalIndex(p)) {
    return { kind: 'numeric', index: Number(p) };
  }
  if (p === '@*') {
    return { kind: 'attr', localName: '*' };
  }
  if (p[0] === '@') {
    return { kind: 'attr', localName: p.slice(1) };
  }
  if (p === '*') {
    return { kind: 'child', localName: '*' };
  }
  return { kind: 'child', localName: p };
}

module.exports = { parsePropertyKey };
