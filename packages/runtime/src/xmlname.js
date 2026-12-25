'use strict';

// XML 1.0 Fifth Edition NameStartChar / NameChar, minus ":" (NCName).
// The ranges live in symbols.js and match dafny/XmlNames.dfy.

const { isNameStart, isNameChar, isQName } = require('./symbols');

/**
 * @proof dafny/XmlNames.dfy#NCName
 * @proof-status proven
 * @oracle-test oracle/test/toxml-spec.test.js
 * @param {string} s
 * @returns {boolean}
 */
function isNCName(s) {
  if (typeof s !== 'string' || s.length === 0) return false;
  const chars = Array.from(s);
  if (chars[0] === ':' || !isNameStart(chars[0])) return false;
  for (let i = 1; i < chars.length; i++) {
    if (chars[i] === ':' || !isNameChar(chars[i])) return false;
  }
  return true;
}

/**
 * @ecma357 §13.1.2.1 isXMLName (value)
 * @proof dafny/Names.dfy#IsXmlName
 * @proof-status proven
 * @oracle-test oracle/test/toxml-spec.test.js
 * @param {string|import('./QName').QName} value
 * @returns {boolean}
 */
function isXMLName(value) {
  if (typeof value === 'string') return isNCName(value);
  if (isQName(value)) return isNCName(value.localName);
  throw new TypeError('E5X: isXMLName expects a string or a QName.');
}

module.exports = { isNCName, isXMLName };
