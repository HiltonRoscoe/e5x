'use strict';

/**
 * Serialise.js — XML serialisation helpers
 *
 * DOM-backed reification of dafny/Serialise.dfy (E4XSerialise module).
 * Every function here has a corresponding proved Dafny function.
 *
 * @proof dafny/Serialise.dfy#E4XSerialise
 * @proof-status proven  (206 checks, 0 errors — see dafny:verify)
 */

// =============================================================================
// §10.1 — Escaping helpers
// =============================================================================

/**
 * Escape text node content for embedding in XML.
 * Replaces: & → &amp;,  < → &lt;
 *
 * @proof dafny/Serialise.dfy#EscapeText
 * @proof-status proven
 * @oracle-test oracle/test/serialise.test.js
 * @lemmas EscapeTextLenGE (|EscapeText(s)| >= |s|)
 *
 * @param {string} s
 * @returns {string}
 */
function escapeText(s) {
  return s.replace(/&/g, '&amp;').replace(/</g, '&lt;');
}

/**
 * Escape attribute value for embedding inside double-quoted attribute syntax.
 * Replaces: & → &amp;,  < → &lt;,  " → &quot;
 *
 * @proof dafny/Serialise.dfy#EscapeAttr
 * @proof-status proven
 * @oracle-test oracle/test/serialise.test.js
 * @lemmas EscapeAttrLenGE (|EscapeAttr(s)| >= |s|)
 *
 * @param {string} s
 * @returns {string}
 */
function escapeAttr(s) {
  return s.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/"/g, '&quot;');
}

// =============================================================================
// ToXMLString — main serialisation function  (ECMA-357 §10.1)
// =============================================================================

/**
 * Serialise a DOM node to its XML string representation.
 *
 * @ecma357 §10.1 (ToXMLString)
 *
 * @proof dafny/Serialise.dfy#ToXMLString
 *   Dispatches by node kind; structural invariants proved:
 *     SerialiseNonEmpty   — |ToXMLString(x)| > 0 for non-Text nodes
 *     SerialiseComment    — Comment output is "<!--" + value + "-->"
 *     SerialisePI         — PI output is "<?" + target + ... + "?>"
 *     SerialiseElementHasAngleBrackets — element starts "<" ends ">"
 *
 * @proof-status proven
 * @oracle-test oracle/test/serialise.test.js
 *
 * DOM mapping for each nodeType:
 *   1  Element                → <localName attrs>children</localName>
 *   2  Attribute              → localName="escapedValue"
 *   3  Text / 4 CDATA         → EscapeText(node.nodeValue)
 *   7  ProcessingInstruction  → <?target data?>
 *   8  Comment                → <!-- nodeValue -->
 *
 * @param {Node} node — any DOM node
 * @returns {string}
 */
function toXMLString(node) {
  switch (node.nodeType) {
    // ── Text (and CDATA, mapped to text in E4X) ──────────────────────────
    case 3:
    case 4:
      return escapeText(node.nodeValue || '');

    // ── Comment ──────────────────────────────────────────────────────────
    case 8:
      return `<!--${node.data || ''}-->`;

    // ── ProcessingInstruction ─────────────────────────────────────────────
    case 7: {
      const target = node.target || '_';
      const data   = node.data   || '';
      return `<?${target}${data.length > 0 ? ' ' + data : ''}?>`;
    }

    // ── Attribute (rarely serialised standalone) ──────────────────────────
    case 2:
      return `${node.localName}="${escapeAttr(node.value || '')}"`;

    // ── Element ───────────────────────────────────────────────────────────
    case 1: {
      const name = node.localName || '_';
      // Serialise attributes
      const attrs = Array.from(node.attributes || [])
        .map(a => ` ${a.localName}="${escapeAttr(a.value || '')}"`)
        .join('');
      // Serialise children recursively
      const children = Array.from(node.childNodes || [])
        .map(toXMLString)
        .join('');
      return `<${name}${attrs}>${children}</${name}>`;
    }

    default:
      throw new TypeError(`E5X Serialise: unsupported nodeType ${node.nodeType}`);
  }
}

module.exports = { escapeText, escapeAttr, toXMLString };
