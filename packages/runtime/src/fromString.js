'use strict';

// String conversion for the XML and XMLList constructors.
// §10.3.1 and §10.4.1 wrap the string in <parent xmlns='...'>, parse it,
// and unwrap the children. The default namespace string is "" until
// XML.setDefaultNamespace exists. Default settings drop comments,
// processing instructions, and whitespace-only text.
//
// The fragment must pass AssembleXmlList before the host parser sees it.
// A lenient DOMParser would otherwise repair a mismatched tag.

const { assembleXmlList } = require('./assemble');

/** @type {Function|null} */
let DOMParserImpl = null;

/**
 * Host parser used when the environment has no global DOMParser.
 * Node examples pass linkedom's DOMParser. Browsers already have one.
 *
 * @proof dafny/ToXml.dfy#ToXMLFromString
 * @proof-status out-of-scope
 *   Dafny parses with E4XXmlParse. This is the DOM hosting hook, the same
 *   kind of hook as setOwnerDocument.
 * @param {Function} Parser
 */
function setDOMParser(Parser) {
  if (typeof Parser !== 'function') {
    throw new TypeError('E5X: setDOMParser requires a DOMParser constructor.');
  }
  DOMParserImpl = Parser;
}

function resolveDOMParser() {
  if (DOMParserImpl) return DOMParserImpl;
  if (typeof globalThis.DOMParser === 'function') return globalThis.DOMParser;
  throw new TypeError(
    'E5X: no DOMParser. In Node, call setDOMParser(DOMParser) from linkedom.'
  );
}

function parentString(s) {
  return "<parent xmlns=''>" + s + '</parent>';
}

function isXmlWhitespace(s) {
  return /^[ \t\n\r]*$/.test(s);
}

function prune(node) {
  if (node.nodeType !== 1) return;
  for (const child of Array.from(node.childNodes)) {
    if (child.nodeType === 8 || child.nodeType === 7) {
      node.removeChild(child);
    } else if ((child.nodeType === 3 || child.nodeType === 4) &&
               isXmlWhitespace(child.nodeValue || '')) {
      node.removeChild(child);
    } else if (child.nodeType === 1) {
      prune(child);
    }
  }
}

function parseFailed(doc, root) {
  if (!root) return true;
  if (root.localName === 'parsererror') return true;
  if (typeof doc.getElementsByTagName === 'function' &&
      doc.getElementsByTagName('parsererror').length > 0) return true;
  return root.localName !== 'parent';
}

function parseParent(s) {
  if (assembleXmlList('<>' + s + '</>', []) === null) {
    throw new TypeError('E5X: XML literal is not well-formed.');
  }
  const Parser = resolveDOMParser();
  let doc;
  try {
    doc = new Parser().parseFromString(parentString(s), 'text/xml');
  } catch {
    throw new TypeError('E5X: XML literal is not well-formed.');
  }
  const root = doc.documentElement;
  if (parseFailed(doc, root)) {
    throw new TypeError('E5X: XML literal is not well-formed.');
  }
  prune(root);
  return root;
}

/**
 * @ecma357 §10.3.1 ToXML applied to a string, §13.4.1 XML constructor
 * @proof dafny/ToXml.dfy#ToXMLFromString
 * @proof-status proven
 * @oracle-test packages/runtime/test/literal.test.js
 * @param {string} s
 * @returns {Node}
 */
function xmlNodeFromString(s) {
  const root = parseParent(s);
  const kids = Array.from(root.childNodes);
  if (kids.length === 0) return root.ownerDocument.createTextNode('');
  if (kids.length > 1) throw new TypeError('E5X: XML literal is not well-formed.');
  root.removeChild(kids[0]);
  return kids[0];
}

/**
 * @ecma357 §10.4.1 ToXMLList applied to a string, §13.5.1 XMLList constructor
 * @proof dafny/ToXml.dfy#ToXMLListFromString
 * @proof-status proven
 * @oracle-test packages/runtime/test/literal.test.js
 * @param {string} s
 * @returns {Node[]}
 */
function listNodesFromString(s) {
  const root = parseParent(s);
  const kids = Array.from(root.childNodes);
  for (const kid of kids) root.removeChild(kid);
  return kids;
}

module.exports = { setDOMParser, xmlNodeFromString, listNodesFromString };
