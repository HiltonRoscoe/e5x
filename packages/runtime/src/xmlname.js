'use strict';

// XML 1.0 Fifth Edition NameStartChar / NameChar, minus ":" (NCName).
// The ranges match dafny/XmlNames.dfy.

function codePoint(cp) {
  return cp.codePointAt(0);
}

function isNameStart(cp) {
  const n = codePoint(cp);
  return cp === ':' || (cp >= 'A' && cp <= 'Z') || cp === '_' || (cp >= 'a' && cp <= 'z') ||
    (n >= 0xC0 && n <= 0xD6) || (n >= 0xD8 && n <= 0xF6) || (n >= 0xF8 && n <= 0x2FF) ||
    (n >= 0x370 && n <= 0x37D) || (n >= 0x37F && n <= 0x1FFF) ||
    (n >= 0x200C && n <= 0x200D) || (n >= 0x2070 && n <= 0x218F) ||
    (n >= 0x2C00 && n <= 0x2FEF) || (n >= 0x3001 && n <= 0xD7FF) ||
    (n >= 0xF900 && n <= 0xFDCF) || (n >= 0xFDF0 && n <= 0xFFFD) ||
    (n >= 0x10000 && n <= 0xEFFFF);
}

function isNameChar(cp) {
  const n = codePoint(cp);
  return isNameStart(cp) || cp === '-' || cp === '.' || (cp >= '0' && cp <= '9') ||
    n === 0xB7 || (n >= 0x0300 && n <= 0x036F) || (n >= 0x203F && n <= 0x2040);
}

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
  const { QName } = require('./QName');
  if (typeof value === 'string') return isNCName(value);
  if (value instanceof QName) return isNCName(value.localName);
  throw new TypeError('E5X: isXMLName expects a string or a QName.');
}

module.exports = { isNCName, isXMLName };
