'use strict';

// Parent-aware namespace methods. Heap.dfy walks [[Parent]]. An attribute's
// parent is its owner element. Names.dfy#RemoveNamespace, SetLocalName, and
// SetNamespace are the updates. An attribute setNamespace stops after the
// name change. A null uri throws, which is [[GetNamespace]] step 1.

const { makeNamespace } = require('./Namespace');
const { QName } = require('./QName');
const { getBindings, addBinding, removeBinding, dropFirstBinding } = require('./nsbind');
const { elementUri, attributeUri, setNameUri, hasNameUri, getNameUri } = require('./nameuri');

function parentElement(node) {
  if (node.nodeType === 2) return node.ownerElement || null;
  const parent = node.parentNode;
  if (!parent || parent.nodeType !== 1) return null;
  return parent;
}

function asRecords(node) {
  if (node.nodeType !== 1) return [];
  return getBindings(node).map(b => ({ uri: b.uri, prefix: b.prefix }));
}

function visibleFrom(acc, records) {
  for (const ns of records) {
    if (!acc.some(item => item.prefix === ns.prefix)) acc.push(ns);
  }
  return acc;
}

function inScopeWalk(node, acc) {
  visibleFrom(acc, asRecords(node));
  const parent = parentElement(node);
  if (!parent) return acc;
  return inScopeWalk(parent, acc);
}

function toNamespace(record) {
  return makeNamespace(record.uri, record.prefix);
}

/**
 * @ecma357 §13.4.4.17 XML.prototype.inScopeNamespaces()
 * @proof dafny/Heap.dfy#InScopeNamespacesOf
 * @proof-status proven
 * @param {Node} node
 * @returns {import('./Namespace').Namespace[]}
 */
function inScopeNamespaces(node) {
  return inScopeWalk(node, []).map(toNamespace);
}

function ancestorNamespaces(node) {
  const parent = parentElement(node);
  if (!parent) return [];
  return inScopeWalk(parent, []);
}

/**
 * @ecma357 §13.4.4.24 XML.prototype.namespaceDeclarations()
 * @proof dafny/Heap.dfy#NamespaceDeclarationsOf
 * @proof-status proven
 * @param {Node} node
 * @returns {import('./Namespace').Namespace[]}
 */
function namespaceDeclarations(node) {
  if (node.nodeType !== 1) return [];
  const ancestors = ancestorNamespaces(node);
  const own = asRecords(node);
  const kept = [];
  for (const ns of own) {
    const seen = ancestors.some(item => item.prefix === ns.prefix && item.uri === ns.uri);
    if (!seen) kept.push(ns);
  }
  return kept.map(toNamespace);
}

function namespaceFromUri(s) {
  if (s === '') return { uri: '', prefix: '' };
  return { uri: s, prefix: null };
}

function getNamespace(uri, records) {
  for (const ns of records) {
    if (ns.uri === uri) return ns;
  }
  return namespaceFromUri(uri);
}

function nodeUri(node) {
  if (node.nodeType === 1) return elementUri(node);
  if (node.nodeType === 2) return attributeUri(node);
  return null;
}

/**
 * @ecma357 §13.4.4.23 XML.prototype.namespace ([prefix])
 * @proof dafny/Heap.dfy#NamespaceOfOmitted
 * @proof-status proven
 * @param {Node} node
 * @param {string} [prefix]
 * @returns {import('./Namespace').Namespace|null|undefined}
 */
function namespaceOf(node, prefix) {
  const kind = node.nodeType;
  if (prefix === undefined) {
    if (kind === 3 || kind === 4 || kind === 8 || kind === 7) return null;
    if (kind !== 1 && kind !== 2) {
      throw new TypeError('E5X: namespace() does not support nodeType ' + kind + '.');
    }
    const uri = nodeUri(node);
    if (uri === null) {
      throw new TypeError('E5X: namespace() requires a namespace uri (§13.3.5.4).');
    }
    const found = getNamespace(uri, inScopeWalk(node, []));
    return toNamespace(found);
  }
  if (typeof prefix !== 'string') {
    throw new TypeError('E5X: namespace(prefix) expects a string.');
  }
  const found = inScopeWalk(node, []).find(ns => ns.prefix === prefix);
  if (!found) return undefined;
  return toNamespace(found);
}

function asNamespace(value) {
  const { Namespace } = require('./Namespace');
  if (value instanceof Namespace) return { uri: value.uri, prefix: value.prefix };
  if (typeof value === 'string') return namespaceFromUri(value);
  if (value instanceof QName) {
    if (value.uri === null) {
      throw new TypeError('E5X: a QName namespace argument requires a uri.');
    }
    return { uri: value.uri, prefix: null };
  }
  throw new TypeError('E5X: expected a Namespace, a string, or a QName with a uri.');
}

function assertResolved(node) {
  if (node.nodeType !== 1) return;
  if (elementUri(node) === null) {
    throw new TypeError('E5X: removeNamespace requires a namespace uri on the element.');
  }
  for (const attr of Array.from(node.attributes || [])) {
    if (attributeUri(attr) === null) {
      throw new TypeError('E5X: removeNamespace requires a namespace uri on every attribute.');
    }
  }
  for (const child of Array.from(node.childNodes || [])) {
    if (child.nodeType === 1) assertResolved(child);
  }
}

function removeAt(node, ns) {
  if (node.nodeType !== 1) return;
  assertResolved(node);
  const nameUri = elementUri(node);
  if (getNamespace(nameUri, asRecords(node)).uri === ns.uri) return;
  for (const attr of Array.from(node.attributes || [])) {
    if (attributeUri(attr) === ns.uri) return;
  }
  if (ns.prefix === null) dropFirstBinding(node, b => b.uri === ns.uri);
  else dropFirstBinding(node, b => b.uri === ns.uri && b.prefix === ns.prefix);
  for (const child of Array.from(node.childNodes || [])) {
    if (child.nodeType === 1) removeAt(child, ns);
  }
}

/**
 * @ecma357 §13.4.4.31 XML.prototype.removeNamespace (namespace)
 * @proof dafny/Names.dfy#RemoveNamespace
 * @proof-status proven
 * @param {Node} node
 * @param {import('./Namespace').Namespace|string|QName} value
 */
function removeNamespace(node, value) {
  removeAt(node, asNamespace(value));
}

function localNameOf(node) {
  if (node.nodeType === 7) return node.target;
  return node.localName;
}

function replaceNode(node, localName, uri) {
  const doc = node.ownerDocument;
  if (node.nodeType === 1) {
    const created = doc.createElement(localName);
    for (const attr of Array.from(node.attributes || [])) {
      const createdAttr = doc.createAttribute(attr.localName || attr.name);
      createdAttr.value = attr.value;
      created.setAttributeNode(createdAttr);
      if (hasNameUri(attr)) setNameUri(createdAttr, getNameUri(attr));
    }
    while (node.firstChild) created.appendChild(node.firstChild);
    for (const binding of getBindings(node)) addBinding(created, binding.prefix, binding.uri);
    setNameUri(created, uri);
    if (node.parentNode) node.parentNode.replaceChild(created, node);
    return created;
  }
  if (node.nodeType === 2) {
    const created = doc.createAttribute(localName);
    created.value = node.value;
    setNameUri(created, uri);
    const owner = node.ownerElement;
    if (owner) {
      owner.removeAttributeNode(node);
      owner.setAttributeNode(created);
    }
    return created;
  }
  if (node.nodeType === 7) {
    const created = doc.createProcessingInstruction(localName, node.data || '');
    if (node.parentNode) node.parentNode.replaceChild(created, node);
    return created;
  }
  return node;
}

/**
 * @ecma357 §13.4.4.34 XML.prototype.setLocalName (name)
 * @proof dafny/Names.dfy#SetLocalName
 * @proof-status proven
 * @param {Node} node
 * @param {string|QName} name
 * @returns {Node}
 */
function setLocalName(node, name) {
  let local;
  if (typeof name === 'string') local = name;
  else if (name instanceof QName) local = name.localName;
  else throw new TypeError('E5X: setLocalName expects a string or a QName.');
  const kind = node.nodeType;
  if (kind === 3 || kind === 4 || kind === 8) return node;
  if (kind !== 1 && kind !== 2 && kind !== 7) return node;
  if (kind === 7 && !node.target) return node;
  if (localNameOf(node) === local) return node;
  const uri = kind === 7 ? null : nodeUri(node);
  return replaceNode(node, local, uri);
}

function addInScope(node, ns) {
  if (node.nodeType !== 1) return;
  if (ns.prefix === null) return;
  if (ns.prefix === '' && elementUri(node) === '') return;
  const existing = asRecords(node).filter(item => item.prefix === ns.prefix);
  const last = existing[existing.length - 1];
  if (last && last.uri !== ns.uri) removeBinding(node, ns.prefix);
  if (!last || last.uri !== ns.uri) addBinding(node, ns.prefix, ns.uri);
}

/**
 * @ecma357 §13.4.4.36 XML.prototype.setNamespace (ns)
 * @proof dafny/Names.dfy#SetNamespace
 * @proof-status proven
 * @param {Node} node
 * @param {import('./Namespace').Namespace|string|QName} value
 * @returns {Node}
 */
function setNamespace(node, value) {
  const kind = node.nodeType;
  if (kind === 3 || kind === 4 || kind === 8 || kind === 7) return node;
  if (kind !== 1 && kind !== 2) return node;
  const ns = asNamespace(value);
  const local = localNameOf(node);
  let renamed = node;
  if (nodeUri(node) !== ns.uri) renamed = replaceNode(node, local, ns.uri);
  else setNameUri(renamed, ns.uri);
  if (renamed.nodeType === 2) return renamed;
  addInScope(renamed, ns);
  return renamed;
}

module.exports = {
  inScopeNamespaces, namespaceDeclarations, namespaceOf, removeNamespace, setLocalName, setNamespace
};
