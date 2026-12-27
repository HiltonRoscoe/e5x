'use strict';

// Parent-aware namespace methods. Heap.dfy walks [[Parent]]. An attribute's
// parent is its owner element. Names.dfy#RemoveNamespace, SetLocalName,
// SetNamespace, and SetName are the updates. An attribute setNamespace stops
// after the name change. SetName step 7.b calls [[AddInScopeNamespace]] on
// an attribute's parent. A null uri throws, which is [[GetNamespace]] step 1.

const { makeNamespace } = require('./Namespace');
const { QName } = require('./QName');
const { getDefaultNamespace } = require('./settings');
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
 * @oracle-test oracle/test/nsops.test.js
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
 * @oracle-test oracle/test/nsops.test.js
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
 * @oracle-test oracle/test/nsops.test.js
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
 * @oracle-test oracle/test/nsops.test.js
 * @param {Node} node
 * @param {import('./Namespace').Namespace|string|QName} value
 */
function removeNamespace(node, value) {
  const ns = asNamespace(value);
  if (node.nodeType !== 1) return;
  assertResolved(node);
  removeAt(node, ns);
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
 * @oracle-test oracle/test/nsops.test.js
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
 * @proof dafny/HeapSetName.dfy#HeapSetNamespace
 * @proof-status proven
 * @oracle-test oracle/test/nsops.test.js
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
  if (renamed.nodeType === 2) {
    if (renamed.ownerElement) addInScope(renamed.ownerElement, ns);
    return renamed;
  }
  addInScope(renamed, ns);
  return renamed;
}

// Steps 2 and 3. A null-uri QName is the localName string, then the
// one-argument constructor. Some("") is a uri, so it is copied.
// "*" is a null uri. new QName(name) for every other string stores
// GetDefaultNamespace().uri. The one-argument constructor still throws
// for that string; this call is the proved result of new QName(name).
function constructedSetName(name) {
  if (name instanceof QName) {
    if (name.uri === null) return constructedSetName(name.localName);
    return new QName(name);
  }
  if (typeof name !== 'string') {
    throw new TypeError('E5X: setName expects a string or a QName.');
  }
  if (name === '*') return new QName(name);
  return new QName(getDefaultNamespace(), name);
}

// Step 6. QNamePrefix is None. A present uri is NamespaceTwo(None, uri).
// A null uri is NamespaceFromNullUriQName: ToString of null is "null".
function setNameNamespace(q) {
  if (q.uri === null) return { uri: 'null', prefix: null };
  if (q.uri === '') return { uri: '', prefix: '' };
  return { uri: q.uri, prefix: null };
}

/**
 * @ecma357 §13.4.4.35 XML.prototype.setName (name)
 * @proof dafny/Names.dfy#SetName
 * @proof-status proven
 * @oracle-test oracle/test/nsops.test.js
 *   Text and comment return at step 1. A processing-instruction takes the
 *   constructed local name. An element runs step 8, and the list does not
 *   grow. An attribute with a parent is HeapSetName.dfy HeapSetName step 7.b.
 * @param {Node} node
 * @param {string|QName} name
 * @returns {Node}
 */
function setName(node, name) {
  const kind = node.nodeType;
  if (kind === 3 || kind === 4 || kind === 8) return node;
  if (kind !== 1 && kind !== 2 && kind !== 7) return node;
  if (kind === 7 && !node.target) return node;

  const built = constructedSetName(name);
  const local = built.localName;
  let renamed = node;
  if (localNameOf(node) !== local) {
    renamed = replaceNode(node, local, kind === 7 ? null : built.uri);
  } else if (kind !== 7 && nodeUri(node) !== built.uri) {
    setNameUri(renamed, built.uri);
  }

  if (kind === 1) addInScope(renamed, setNameNamespace(built));
  else if (kind === 2) {
    const owner = renamed.ownerElement || null;
    if (owner) addInScope(owner, setNameNamespace(built));
  }
  return renamed;
}

module.exports = {
  inScopeNamespaces, namespaceDeclarations, namespaceOf, removeNamespace,
  setLocalName, setName, setNamespace
};
