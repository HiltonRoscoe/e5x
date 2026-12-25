'use strict';

// Single-node XML mutations: [[Put]], [[Delete]], [[Insert]], [[Replace]],
// §13.4.4 child editors, and §11.4.1 XML addition.
// Acyclic DAG module: uses symbols.js brand/factory helpers instead of
// importing XML.js or XMLList.js.

const {
  isCanonicalIndex,
  isXml,
  isXmlList,
  isQName,
  wrapXmlList
} = require('./symbols');
const { parsePropertyKey } = require('./propkey');
const { ancestorOf } = require('./domops');
const { isNCName } = require('./xmlname');
const { elementUri, attributeUri, setNameUri } = require('./nameuri');
const { getDefaultNamespace } = require('./settings');

function accept(value) {
  if (typeof value === 'string' || isXml(value) || isXmlList(value)) return value;
  throw new TypeError(
    'E5X: [[Put]] accepts a string, XML, or XMLList. Boolean, Number, and ordinary objects throw.'
  );
}

function docOf(node) {
  const doc = node.ownerDocument;
  if (doc && typeof doc.createTextNode === 'function') return doc;
  throw new TypeError('E5X: the node has no owner document.');
}

function localOf(node) {
  if (node.nodeType === 2) return node.localName || node.name || '';
  if (node.nodeType === 1 || node.nodeType === 7) return node.localName || node.target || '';
  return '';
}

function hitChild(node, localName, uri) {
  const named = localName === '*' || (node.nodeType === 1 && localOf(node) === localName);
  if (!named) return false;
  if (uri == null) return true;
  return node.nodeType === 1 && elementUri(node) === uri;
}

function hitAttr(node, localName, uri) {
  if (!node || node.nodeType !== 2) return false;
  if (localName !== '*' && localOf(node) !== localName) return false;
  if (uri == null) return true;
  return attributeUri(node) === uri;
}

function keyOf(prop) {
  if (typeof prop === 'string') {
    const parsed = parsePropertyKey(prop);
    return parsed.kind === 'numeric'
      ? parsed
      : { kind: parsed.kind, localName: parsed.localName, uri: null };
  }
  return prop;
}

function propString(prop) {
  if (!prop || prop.kind === 'numeric') return null;
  if (prop.kind === 'attr') return prop.localName === '*' ? '@*' : `@${prop.localName}`;
  return prop.localName;
}

function hierarchyError() {
  return new DOMException(
    'E5X: inserting a node under itself or its descendant (Acyclic).',
    'HierarchyRequestError'
  );
}

function assertPlaceable(parent, value) {
  if (typeof value === 'string') return;
  if (isXml(value)) {
    if (value.domNode.nodeType !== 2 && ancestorOf(value.domNode, parent)) throw hierarchyError();
    return;
  }
  for (const item of value.toArray()) {
    const node = item.domNode;
    if (node.nodeType !== 2 && ancestorOf(node, parent)) throw hierarchyError();
  }
}

function indexOfNode(nodes, node) {
  for (let i = 0; i < nodes.length; i++) if (nodes[i] === node) return i;
  return -1;
}

function unlink(node) {
  if (node.nodeType === 2) {
    if (node.ownerElement) node.ownerElement.removeAttributeNode(node);
    return;
  }
  if (node.parentNode) node.parentNode.removeChild(node);
}

function writeText(parent, index, text) {
  const doc = docOf(parent);
  if (index < parent.childNodes.length) parent.removeChild(parent.childNodes[index]);
  const textNode = doc.createTextNode(text);
  const ref = index < parent.childNodes.length ? parent.childNodes[index] : null;
  parent.insertBefore(textNode, ref);
  return textNode;
}

// PlaceOne. An attribute is attached as an attribute and the child index stays.
// Any other node is inserted among the children.
function placeChild(parent, index, node) {
  let i = index;
  if (node.nodeType !== 2 && node.parentNode === parent) {
    const old = indexOfNode(parent.childNodes, node);
    if (old >= 0 && old < i) i -= 1;
  }
  unlink(node);
  if (node.nodeType === 2) {
    parent.setAttributeNode(node);
    return i;
  }
  const ref = i < parent.childNodes.length ? parent.childNodes[i] : null;
  parent.insertBefore(node, ref);
  return i + 1;
}

// MoveNode. The occupant at the index is detached, then the incoming node
// takes that slot. The same node already in the slot is a no-op.
function swapChild(parent, index, node) {
  if (index < parent.childNodes.length && parent.childNodes[index] === node) return;
  let i = index;
  if (node.parentNode === parent) {
    const old = indexOfNode(parent.childNodes, node);
    if (old >= 0 && old < i) i -= 1;
  }
  unlink(node);
  if (i < parent.childNodes.length) {
    const occupant = parent.childNodes[i];
    if (occupant !== node) parent.removeChild(occupant);
  }
  const ref = i < parent.childNodes.length ? parent.childNodes[i] : null;
  parent.insertBefore(node, ref);
}

function stringForPut(value) {
  if (typeof value === 'string') return value;
  if (isXml(value)) {
    const kind = value.nodeKind();
    if (kind === 'text' || kind === 'attribute') return value.toString();
  }
  return null;
}

function joinedText(value) {
  if (typeof value === 'string') return value;
  if (isXml(value)) return value.toString();
  const items = value.toArray();
  if (items.length === 0) return '';
  return items.map((item) => item.toString()).join(' ');
}

function contentOf(value) {
  if (typeof value === 'string') return value;
  if (isXml(value)) {
    const kind = value.nodeKind();
    if (kind === 'text' || kind === 'attribute') return value.toString();
    return value.copy();
  }
  return wrapXmlList(value.toArray().map((item) => item.copy()));
}

function firstChild(parent, localName, uri) {
  const kids = parent.childNodes;
  for (let i = 0; i < kids.length; i++) {
    if (hitChild(kids[i], localName, uri)) return i;
  }
  return -1;
}

function dropLaterChildren(parent, keep, localName, uri) {
  const kids = Array.from(parent.childNodes);
  for (let i = kids.length - 1; i > keep; i--) {
    if (hitChild(kids[i], localName, uri)) parent.removeChild(kids[i]);
  }
}

function putAttribute(parent, localName, uri, text) {
  if (!isNCName(localName)) return;
  const attrs = Array.from(parent.attributes || []);
  let keep = -1;
  for (let i = 0; i < attrs.length; i++) {
    if (hitAttr(attrs[i], localName, uri)) { keep = i; break; }
  }
  if (keep < 0) {
    const attr = docOf(parent).createAttribute(localName);
    attr.value = text;
    // AttributeNameOf: a null query uri stores Some("").
    setNameUri(attr, uri == null ? '' : uri);
    parent.setAttributeNode(attr);
    return;
  }
  const kept = attrs[keep];
  for (let i = attrs.length - 1; i > keep; i--) {
    if (hitAttr(attrs[i], localName, uri)) parent.removeAttributeNode(attrs[i]);
  }
  kept.value = text;
}

function putPrimitive(parent, localName, uri, text) {
  const keep = firstChild(parent, localName, uri);
  if (keep < 0) {
    const el = docOf(parent).createElement(localName);
    // AssignedName: a null query uri stores Some(defaultNs), including Some("").
    setNameUri(el, uri == null ? getDefaultNamespace().uri : uri);
    parent.appendChild(el);
    if (text !== '') el.appendChild(docOf(parent).createTextNode(text));
    return;
  }
  dropLaterChildren(parent, keep, localName, uri);
  const kept = parent.childNodes[keep];
  while (kept.firstChild) kept.removeChild(kept.firstChild);
  if (text !== '') kept.appendChild(docOf(parent).createTextNode(text));
}

function applyReplace(parent, index, value) {
  if (parent.nodeType !== 1) return;
  assertPlaceable(parent, value);
  const len = parent.childNodes.length;
  const at = index >= len ? len : index;
  if (typeof value === 'string') {
    writeText(parent, at, value);
    return;
  }
  if (isXml(value)) {
    const node = value.domNode;
    if (node.nodeType === 2) writeText(parent, at, value.toString());
    else swapChild(parent, at, node);
    return;
  }
  const items = value.toArray();
  if (index >= len) {
    applyInsert(parent, len, value);
    return;
  }
  parent.removeChild(parent.childNodes[index]);
  let cursor = index;
  for (const item of items) cursor = placeChild(parent, cursor, item.domNode);
}

// §9.1.1.11 steps 8–11. The tail from i is shifted by n, then [[Replace]] fills
// the hole. A string or one XML value therefore inserts; the previous children
// stay. A single attribute becomes a text node of its string-value. An attribute
// inside a list stays an attribute. i greater than [[Length]] does nothing.
function applyInsert(parent, index, value) {
  if (parent.nodeType !== 1) return;
  if (index > parent.childNodes.length) return;
  assertPlaceable(parent, value);
  if (typeof value === 'string') {
    const text = docOf(parent).createTextNode(value);
    const ref = index < parent.childNodes.length ? parent.childNodes[index] : null;
    parent.insertBefore(text, ref);
    return;
  }
  if (isXml(value)) {
    const node = value.domNode;
    if (node.nodeType === 2) {
      const text = docOf(parent).createTextNode(value.toString());
      const ref = index < parent.childNodes.length ? parent.childNodes[index] : null;
      parent.insertBefore(text, ref);
      return;
    }
    placeChild(parent, index, node);
    return;
  }
  const items = value.toArray();
  if (items.length === 0) return;
  let cursor = index;
  for (const item of items) cursor = placeChild(parent, cursor, item.domNode);
}

function putStructured(parent, localName, uri, value) {
  assertPlaceable(parent, value);
  const keep = firstChild(parent, localName, uri);
  if (keep < 0) {
    applyReplace(parent, parent.childNodes.length, value);
    return;
  }
  dropLaterChildren(parent, keep, localName, uri);
  applyReplace(parent, keep, value);
}

/**
 * XML.[[Put]](P, V). A numeric key throws TypeError. A non-element is unchanged.
 *
 * @ecma357 §9.1.1.2 [[Put]] (P, V)
 * @proof dafny/HeapMut.dfy#XmlPut
 * @proof-status proven
 * @oracle-test oracle/test/phase3.test.js
 * @param {import('./XML').XML} xml
 * @param {string|object} prop
 * @param {string|import('./XML').XML|import('./XMLList').XMLList} value
 * @returns {import('./XML').XML}
 */
function putXml(xml, prop, value) {
  const key = keyOf(prop);
  if (key.kind === 'numeric') {
    throw new TypeError('E5X: [[Put]] on a numeric key throws TypeError (§9.1.1.2).');
  }
  const node = xml.domNode;
  if (node.nodeType !== 1) return xml;
  const stored = accept(value);
  if (key.kind === 'attr') {
    putAttribute(node, key.localName, key.uri ?? null, joinedText(stored));
    return xml;
  }
  if (!isNCName(key.localName) && key.localName !== '*') return xml;
  const prepared = contentOf(stored);
  const uri = key.uri ?? null;
  if (typeof prepared === 'string' && key.localName !== '*') putPrimitive(node, key.localName, uri, prepared);
  else putStructured(node, key.localName, uri, prepared);
  return xml;
}

/**
 * XML.[[Delete]](P). A numeric key throws TypeError. The detached node stays alive.
 *
 * @ecma357 §9.1.1.3 [[Delete]] (P)
 * @proof dafny/HeapMut.dfy#XmlDelete
 * @proof-status proven
 * @oracle-test oracle/test/phase3.test.js
 * @param {import('./XML').XML} xml
 * @param {string|object} prop
 * @returns {boolean}
 */
function deleteXml(xml, prop) {
  const key = keyOf(prop);
  if (key.kind === 'numeric') {
    throw new TypeError('E5X: [[Delete]] on a numeric key throws TypeError (§9.1.1.3).');
  }
  const node = xml.domNode;
  if (node.nodeType !== 1) return true;
  if (key.kind === 'attr') {
    const attrs = Array.from(node.attributes || []);
    for (let i = attrs.length - 1; i >= 0; i--) {
      if (hitAttr(attrs[i], key.localName, key.uri ?? null)) node.removeAttributeNode(attrs[i]);
    }
    return true;
  }
  const kids = Array.from(node.childNodes);
  for (let i = kids.length - 1; i >= 0; i--) {
    if (hitChild(kids[i], key.localName, key.uri ?? null)) node.removeChild(kids[i]);
  }
  return true;
}

/**
 * Append a child. A non-element returns the receiver. The child is moved.
 *
 * @ecma357 §13.4.4.3 XML.prototype.appendChild (child)
 * @proof dafny/HeapMut.dfy#AppendChild
 * @proof-status proven
 * @oracle-test oracle/test/phase3.test.js
 * @param {import('./XML').XML} xml
 * @param {string|import('./XML').XML|import('./XMLList').XMLList} child
 * @returns {import('./XML').XML}
 */
function appendChild(xml, child) {
  const node = xml.domNode;
  if (node.nodeType !== 1) return xml;
  const stored = accept(child);
  applyInsert(node, node.childNodes.length, stored);
  return xml;
}

/**
 * Insert at the start. A non-element returns the receiver.
 *
 * @ecma357 §13.4.4.29 XML.prototype.prependChild (value)
 * @proof dafny/HeapMut.dfy#PrependChild
 * @proof-status proven
 * @oracle-test oracle/test/phase3.test.js
 * @param {import('./XML').XML} xml
 * @param {string|import('./XML').XML|import('./XMLList').XMLList} child
 * @returns {import('./XML').XML}
 */
function prependChild(xml, child) {
  const node = xml.domNode;
  if (node.nodeType !== 1) return xml;
  const stored = accept(child);
  applyInsert(node, 0, stored);
  return xml;
}

function childNode(child1) {
  if (isXml(child1)) return child1.domNode;
  return null;
}

/**
 * Insert child2 after child1. null inserts at the start.
 * A non-element, or a child1 that is not a child, returns undefined.
 *
 * @ecma357 §13.4.4.18 XML.prototype.insertChildAfter (child1, child2)
 * @proof dafny/HeapMut.dfy#InsertChildAfter
 * @proof-status proven
 * @oracle-test oracle/test/phase3.test.js
 * @param {import('./XML').XML} xml
 * @param {import('./XML').XML|null|undefined} child1
 * @param {string|import('./XML').XML|import('./XMLList').XMLList} child2
 * @returns {import('./XML').XML|undefined}
 */
function insertChildAfter(xml, child1, child2) {
  const node = xml.domNode;
  if (node.nodeType !== 1) return undefined;
  let index;
  if (child1 === null || child1 === undefined) index = 0;
  else {
    const target = childNode(child1);
    if (!target) return undefined;
    const found = indexOfNode(node.childNodes, target);
    if (found < 0) return undefined;
    index = found + 1;
  }
  applyInsert(node, index, accept(child2));
  return xml;
}

/**
 * Insert child2 before child1. null inserts at the end.
 * A non-element, or a child1 that is not a child, returns undefined.
 *
 * @ecma357 §13.4.4.19 XML.prototype.insertChildBefore (child1, child2)
 * @proof dafny/HeapMut.dfy#InsertChildBefore
 * @proof-status proven
 * @oracle-test oracle/test/phase3.test.js
 * @param {import('./XML').XML} xml
 * @param {import('./XML').XML|null|undefined} child1
 * @param {string|import('./XML').XML|import('./XMLList').XMLList} child2
 * @returns {import('./XML').XML|undefined}
 */
function insertChildBefore(xml, child1, child2) {
  const node = xml.domNode;
  if (node.nodeType !== 1) return undefined;
  let index;
  if (child1 === null || child1 === undefined) index = node.childNodes.length;
  else {
    const target = childNode(child1);
    if (!target) return undefined;
    const found = indexOfNode(node.childNodes, target);
    if (found < 0) return undefined;
    index = found;
  }
  applyInsert(node, index, accept(child2));
  return xml;
}

/**
 * [[Put]](x, "*", value), then return the receiver.
 *
 * @ecma357 §13.4.4.33 XML.prototype.setChildren (value)
 * @proof dafny/HeapMut.dfy#SetChildren
 * @proof-status proven
 * @oracle-test oracle/test/phase3.test.js
 * @param {import('./XML').XML} xml
 * @param {string|import('./XML').XML|import('./XMLList').XMLList} value
 * @returns {import('./XML').XML}
 */
function setChildren(xml, value) {
  putXml(xml, { kind: 'child', localName: '*', uri: null }, value);
  return xml;
}

function replaceKey(propertyName) {
  if (isQName(propertyName)) {
    return { kind: 'child', localName: propertyName.localName, uri: propertyName.uri };
  }
  if (typeof propertyName === 'number') {
    if (Number.isSafeInteger(propertyName) && propertyName >= 0) {
      return { kind: 'numeric', index: propertyName };
    }
    throw new TypeError('E5X: replace propertyName must be a canonical index, "*", or a QName.');
  }
  if (typeof propertyName === 'string') {
    if (propertyName === '*') return { kind: 'child', localName: '*', uri: null };
    if (isCanonicalIndex(propertyName)) {
      return { kind: 'numeric', index: Number(propertyName) };
    }
    throw new TypeError('E5X: replace propertyName must be a canonical index, "*", or a QName.');
  }
  throw new TypeError('E5X: replace propertyName must be a canonical index, "*", or a QName.');
}

/**
 * Replace the matched child. A canonical index, "*", or a QName is accepted.
 * Any other raw string throws. No match returns the receiver.
 *
 * @ecma357 §13.4.4.32 XML.prototype.replace (propertyName, value)
 * @proof dafny/HeapMut.dfy#ReplaceCall
 * @proof-status proven
 * @oracle-test oracle/test/phase3.test.js
 * @param {import('./XML').XML} xml
 * @param {string|number|import('./QName').QName} propertyName
 * @param {string|import('./XML').XML|import('./XMLList').XMLList} value
 * @returns {import('./XML').XML}
 */
function replace(xml, propertyName, value) {
  const node = xml.domNode;
  if (node.nodeType !== 1) return xml;
  // §13.4.4.32 step 2 converts value before step 5 reads the property name.
  const prepared = contentOf(accept(value));
  const key = replaceKey(propertyName);
  if (key.kind === 'numeric') {
    applyReplace(node, key.index, prepared);
    return xml;
  }
  const keep = firstChild(node, key.localName, key.uri ?? null);
  if (keep < 0) return xml;
  assertPlaceable(node, prepared);
  dropLaterChildren(node, keep, key.localName, key.uri ?? null);
  applyReplace(node, keep, prepared);
  return xml;
}

function appendAddend(items, value) {
  if (isXml(value)) items.push(value);
  else items.push(...value.toArray());
}

/**
 * Addition when both operands are XML or XMLList. The result is a new list
 * of the same nodes. Steps 6–9 are not defined.
 *
 * @ecma357 §11.4.1 The Addition operator, step 5
 * @proof dafny/Internal.dfy#XmlAddition
 * @proof-status proven
 * @oracle-test oracle/test/internal.test.js
 * @param {import('./XML').XML|import('./XMLList').XMLList} left
 * @param {import('./XML').XML|import('./XMLList').XMLList} right
 * @returns {import('./XMLList').XMLList}
 */
function addXml(left, right) {
  if (!(isXml(left) || isXmlList(left)) || !(isXml(right) || isXmlList(right))) {
    throw new TypeError(
      'E5X: addition is defined when both operands are XML or XMLList (§11.4.1 step 5).'
    );
  }
  const items = [];
  appendAddend(items, left);
  appendAddend(items, right);
  return wrapXmlList(items);
}

const _internal = {
  accept,
  docOf,
  keyOf,
  propString,
  indexOfNode,
  placeChild,
  applyReplace,
  stringForPut
};

module.exports = {
  putXml,
  deleteXml,
  appendChild,
  prependChild,
  insertChildBefore,
  insertChildAfter,
  setChildren,
  replace,
  addXml,
  _internal
};
