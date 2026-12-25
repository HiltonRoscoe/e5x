'use strict';

// E4X [[Name]].uri for a DOM node.
// null is None. A string, including "", is Some.
// A parsed document stores the uri here because linkedom's element
// namespaceURI is the XHTML namespace for every element. A host that
// already records the XML namespace is overridden by the same stamp,
// which follows the xmlns declarations on the wrapper.

/** @type {WeakMap<Node, string|null>} */
const uris = new WeakMap();

/**
 * @proof dafny/Types.dfy#QName
 * @proof-status proven
 * @oracle-test oracle/test/nsops.test.js
 *   Host store for [[Name]].uri. null is None. A string, including "", is Some.
 * @param {Node} node
 * @returns {boolean}
 */
function hasNameUri(node) {
  return uris.has(node);
}

/**
 * @proof dafny/Types.dfy#QName
 * @proof-status proven
 * @oracle-test oracle/test/nsops.test.js
 * @param {Node} node
 * @returns {string|null|undefined}
 */
function getNameUri(node) {
  return uris.get(node);
}

/**
 * @proof dafny/Types.dfy#QName
 * @proof-status proven
 * @oracle-test oracle/test/nsops.test.js
 * @param {Node} node
 * @param {string|null} uri
 */
function setNameUri(node, uri) {
  uris.set(node, uri);
}

/**
 * @param {Node} node
 * @returns {string|null}
 */
function readDomUri(node) {
  const actual = node.namespaceURI;
  if (actual == null) return null;
  return actual;
}

/**
 * @proof dafny/Types.dfy#QName
 * @proof-status proven
 * @oracle-test oracle/test/nsops.test.js
 * @param {Node} node
 * @returns {string|null}
 */
function elementUri(node) {
  if (uris.has(node)) return uris.get(node);
  return readDomUri(node);
}

/**
 * @proof dafny/Types.dfy#QName
 * @proof-status proven
 * @oracle-test oracle/test/nsops.test.js
 * @param {Node} node
 * @returns {string|null}
 */
function attributeUri(node) {
  if (uris.has(node)) return uris.get(node);
  return readDomUri(node);
}

/**
 * @proof dafny/Types.dfy#QName
 * @proof-status proven
 * @oracle-test oracle/test/nsops.test.js
 * @param {Node} src
 * @param {Node} dst
 */
function copyNameUri(src, dst) {
  if (uris.has(src)) uris.set(dst, uris.get(src));
}

module.exports = {
  hasNameUri, getNameUri, setNameUri, elementUri, attributeUri, copyNameUri
};
