'use strict';

// Shared DOM tree metadata, acyclicity, renaming, and namespace-record helpers
// deduplicated across construct.js, fromString.js, nsops.js, specstring.js,
// edit-xml.js, and XML.js.

const { copyNameUri, setNameUri, hasNameUri, getNameUri } = require('./nameuri');
const { getBindings, addBinding } = require('./nsbind');

const copyTreeMeta = (src, dst) => {
  copyNameUri(src, dst);
  if (src.nodeType === 1) {
    for (const b of getBindings(src)) {
      addBinding(dst, b.prefix, b.uri);
    }
    const srcAttrs = Array.from(src.attributes || []);
    const dstAttrs = Array.from(dst.attributes || []);
    for (let i = 0; i < srcAttrs.length && i < dstAttrs.length; i++) {
      copyNameUri(srcAttrs[i], dstAttrs[i]);
    }
    const srcKids = Array.from(src.childNodes || []);
    const dstKids = Array.from(dst.childNodes || []);
    for (let i = 0; i < srcKids.length && i < dstKids.length; i++) {
      copyTreeMeta(srcKids[i], dstKids[i]);
    }
  }
};

const ancestorOf = (possibleAncestor, node) => {
  let cursor = node;
  const seen = new Set();
  while (cursor && !seen.has(cursor)) {
    if (cursor === possibleAncestor) return true;
    seen.add(cursor);
    cursor = cursor.nodeType === 2 ? (cursor.ownerElement || null) : (cursor.parentNode || null);
  }
  return false;
};

const assertAcyclicPlacement = (parentNode, childNode) => {
  if (ancestorOf(childNode, parentNode)) {
    throw new DOMException(
      'E5X: cannot insert an ancestor into its own descendant.',
      'HierarchyRequestError'
    );
  }
};

const parentElement = (node) => {
  if (node.nodeType === 2) return node.ownerElement || null;
  const parent = node.parentNode;
  if (!parent || parent.nodeType !== 1) return null;
  return parent;
};

const cloneAndRenameElement = (node, localName, uri) => {
  const doc = node.ownerDocument;
  const created = doc.createElement(localName);
  for (const attr of Array.from(node.attributes || [])) {
    const copy = doc.createAttribute(attr.name || attr.localName);
    copy.value = attr.value;
    created.setAttributeNode(copy);
    if (hasNameUri(attr)) setNameUri(copy, getNameUri(attr));
  }
  while (node.firstChild) created.appendChild(node.firstChild);
  for (const binding of getBindings(node)) {
    addBinding(created, binding.prefix, binding.uri);
  }
  if (uri !== undefined) setNameUri(created, uri);
  if (node.parentNode) node.parentNode.replaceChild(created, node);
  return created;
};

const namespaceFromUri = (uri) => ({ uri, prefix: uri === '' ? '' : null });

const getNamespace = (uri, inScope) => {
  for (const ns of inScope) {
    if (ns.uri === uri) return ns;
  }
  return namespaceFromUri(uri);
};

module.exports = {
  copyTreeMeta,
  ancestorOf,
  assertAcyclicPlacement,
  parentElement,
  cloneAndRenameElement,
  namespaceFromUri,
  getNamespace
};
