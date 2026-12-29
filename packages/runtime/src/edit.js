'use strict';

// [[Put]], [[Delete]], [[Insert]], [[Replace]], and the §13.4.4 editors.
// Lists created by [[Get]] carry [[TargetObject]] and [[TargetProperty]].
// createList and the other builders do not.
//
// A string stored under a name becomes that element's text. A string stored
// under "*" or passed to replace becomes a text node; "<a/>" is not parsed.
// appendChild, prependChild, and the insert methods move a node.
// [[Put]] and replace copy an element. An ancestor insert throws
// HierarchyRequestError before the tree changes.

const { XML, parsePropertyKey } = require('./XML');
const { XMLList, LIST_ITEMS, LIST_TARGET, LIST_PROP } = require('./XMLList');
const { isNCName } = require('./xmlname');
const { elementUri, attributeUri, setNameUri } = require('./nameuri');
const { getBindings, addBinding, removeBinding } = require('./nsbind');
const { getDefaultNamespace } = require('./settings');

const FUEL = 128;

function accept(value) {
  if (typeof value === 'string' || value instanceof XML || value instanceof XMLList) return value;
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

function ancestorOf(node, parent) {
  let cur = parent;
  const seen = new Set();
  while (cur && !seen.has(cur)) {
    if (cur === node) return true;
    seen.add(cur);
    cur = cur.nodeType === 2 ? cur.ownerElement : cur.parentNode;
  }
  return false;
}

function hierarchyError() {
  return new DOMException(
    'E5X: inserting a node under itself or its descendant (Acyclic).',
    'HierarchyRequestError'
  );
}

function assertPlaceable(parent, value) {
  if (typeof value === 'string') return;
  if (value instanceof XML) {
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

// PlaceOne (§9.1.1.11 steps 6–10 / §9.1.1.12 steps 5–6).
// An attribute node cannot appear in childNodes; convert it to a Text node
// with its string-value so parent.attributes is unchanged and cursor advances.
function placeChild(parent, index, node) {
  if (node.nodeType === 2) {
    const text = docOf(parent).createTextNode(node.value || '');
    const ref = index < parent.childNodes.length ? parent.childNodes[index] : null;
    parent.insertBefore(text, ref);
    return index + 1;
  }
  let i = index;
  if (node.parentNode === parent) {
    const old = indexOfNode(parent.childNodes, node);
    if (old >= 0 && old < i) i -= 1;
  }
  unlink(node);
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
  if (value instanceof XML) {
    const kind = value.nodeKind();
    if (kind === 'text' || kind === 'attribute') return value.toString();
  }
  return null;
}

function joinedText(value) {
  if (typeof value === 'string') return value;
  if (value instanceof XML) return value.toString();
  const items = value.toArray();
  if (items.length === 0) return '';
  return items.map((item) => item.toString()).join(' ');
}

function contentOf(value) {
  if (typeof value === 'string') return value;
  if (value instanceof XML) {
    const kind = value.nodeKind();
    if (kind === 'text' || kind === 'attribute') return value.toString();
    return value.copy();
  }
  return new XMLList(value.toArray().map((item) => item.copy()));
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
    const resolvedUri = uri == null ? '' : uri;
    setNameUri(attr, resolvedUri);
    parent.setAttributeNode(attr);
    // ECMA-357 §9.1.1.2 step 7.d / HeapMut.dfy#CreateAttribute:
    // ns = GetNamespace(QName(Some(resolvedUri), localName), []).
    // Only resolvedUri === '' yields a defined prefix (''), which HeapAddInScope
    // records when parent's elementUri !== '' (§9.1.1.13 step 2.a).
    if (resolvedUri === '' && elementUri(parent) !== '') {
      const existing = getBindings(parent).find(b => b.prefix === '');
      if (existing && existing.uri !== '') removeBinding(parent, '');
      if (!existing || existing.uri !== '') addBinding(parent, '', '');
    }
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
  if (value instanceof XML) {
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
// stay. An attribute — whether standalone or inside a list (§9.1.1.12 step 6) —
// becomes a text node of its string-value. i greater than [[Length]] does nothing.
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
  if (value instanceof XML) {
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

function nodesFor(xml, prop) {
  const name = propString(prop);
  if (!name || !xml) return [];
  let nodes = xml._get(name).toArray();
  if (prop.uri != null) {
    nodes = nodes.filter((item) => {
      const uri = item.nodeKind() === 'attribute' ? attributeUri(item.domNode) : elementUri(item.domNode);
      return uri === prop.uri;
    });
  }
  return nodes;
}

function nodesForItems(items, prop) {
  const out = [];
  for (const item of items) {
    if (item.nodeKind() !== 'element') continue;
    out.push(...nodesFor(item, prop));
  }
  return out;
}

function readItems(list) {
  return list[LIST_ITEMS];
}

function blocked(prop) {
  if (!prop || prop.kind === 'numeric' || prop.kind === 'attr') return true;
  return prop.kind === 'child' && prop.localName === '*';
}

/**
 * [[ResolveValue]] for a list. An empty list with no target is null.
 * An empty list aimed at an element creates the named child by [[Put]] of "".
 *
 * @ecma357 §9.1.1.10 [[ResolveValue]]
 * @proof dafny/HeapMut.dfy#ListResolve
 * @proof-status proven
 * @oracle-test oracle/test/phase3.test.js
 * @param {XMLList} list
 * @param {number} fuel
 * @returns {{ kind: 'list', items: XML[], target: object|null, prop: object|null }|null}
 */
function listResolve(list, fuel) {
  const items = readItems(list);
  if (items.length > 0) {
    return { kind: 'list', items, target: list[LIST_TARGET], prop: list[LIST_PROP] };
  }
  const target = list[LIST_TARGET];
  const prop = list[LIST_PROP];
  if (fuel === 0 || !target || blocked(prop)) return null;
  if (target.kind === 'xml') {
    let got = nodesFor(target.xml, prop);
    if (got.length === 0) {
      putXml(target.xml, prop, '');
      got = nodesFor(target.xml, prop);
    }
    return { kind: 'list', items: got, target, prop };
  }
  const base = listResolve(target.list, fuel - 1);
  if (!base) return null;
  const got = nodesForItems(base.items, prop);
  if (got.length === 0 && base.items.length > 1) return null;
  if (got.length > 0) return { kind: 'list', items: got, target: base.target, prop };
  const synthetic = new XMLList(base.items.slice(), base.target, base.prop);
  putList(synthetic, prop, '');
  return {
    kind: 'list',
    items: nodesForItems(readItems(synthetic), prop),
    target: synthetic[LIST_TARGET],
    prop: synthetic[LIST_PROP]
  };
}

function resolveTarget(list, fuel) {
  const target = list[LIST_TARGET];
  if (!target || fuel === 0) return null;
  if (target.kind === 'xml') return { kind: 'xml', xml: target.xml };
  return listResolve(target.list, fuel - 1);
}

function wrapNode(node) {
  return new XML(node);
}

function placedChildren(parent, index, count) {
  const kids = parent.childNodes;
  const out = [];
  for (let i = 0; i < count && index + i < kids.length; i++) out.push(wrapNode(kids[index + i]));
  return out;
}

function spliceItems(items, index, inserted) {
  const next = items.slice();
  next.splice(index, 1, ...inserted);
  return next;
}

function writeAt(list, items, index, value) {
  const item = items[index];
  const node = item.domNode;
  const asString = stringForPut(value);
  const stored = asString !== null ? asString : value;

  if (node.nodeType === 2) {
    const owner = node.ownerElement;
    if (!owner || item.localName() == null) return null;
    const uri = attributeUri(node);
    putXml(wrapNode(owner), { kind: 'attr', localName: item.localName(), uri }, stored);
    const got = nodesFor(wrapNode(owner), { kind: 'attr', localName: item.localName(), uri });
    if (got.length === 0) return null;
    const next = items.slice();
    next[index] = got[0];
    return next;
  }

  if (stored instanceof XMLList) {
    const parent = node.parentNode;
    const inserted = stored.toArray();
    if (!parent) return spliceItems(items, index, inserted);
    const at = indexOfNode(parent.childNodes, node);
    if (at < 0) return spliceItems(items, index, inserted);
    applyReplace(parent, at, stored);
    return spliceItems(items, index, placedChildren(parent, at, inserted.length));
  }

  if (node.parentNode) {
    const parent = node.parentNode;
    const at = indexOfNode(parent.childNodes, node);
    if (at < 0) return null;
    applyReplace(parent, at, stored);
    if (at >= parent.childNodes.length) return null;
    const next = items.slice();
    next[index] = wrapNode(parent.childNodes[at]);
    return next;
  }

  if (asString !== null) {
    const next = items.slice();
    next[index] = wrapNode(docOf(node).createTextNode(asString));
    return next;
  }
  const next = items.slice();
  next[index] = stored;
  return next;
}

function childPos(parent, items) {
  if (items.length === 0) return parent.childNodes.length;
  const prev = items[items.length - 1].domNode;
  const found = indexOfNode(parent.childNodes, prev);
  if (found < 0) return parent.childNodes.length;
  return found + 1;
}

function finishChild(list, items, host, fresh, value) {
  const parent = host.domNode;
  const pos = childPos(parent, items);
  placeChild(parent, pos, fresh.domNode);
  const extended = items.concat([fresh]);
  return writeAt(list, extended, extended.length - 1, value);
}

function attributeForIndex(list, host, value) {
  const prop = list[LIST_PROP];
  if (!prop || !isNCName(prop.localName)) return null;
  if (nodesFor(host, prop).length > 0) return null;
  const attr = docOf(host.domNode).createAttribute(prop.localName);
  attr.value = '';
  // AddAttribute stores the query uri. None stays unset. Some("") is stamped.
  if (prop.uri != null) setNameUri(attr, prop.uri);
  host.domNode.setAttributeNode(attr);
  const items = readItems(list).slice();
  items.push(wrapNode(attr));
  return writeAt(list, items, items.length - 1, value);
}

function createForIndex(list, host, value) {
  const prop = list[LIST_PROP];
  const el = docOf(host.domNode).createElement(prop.localName);
  if (prop.uri != null) setNameUri(el, prop.uri);
  return finishChild(list, readItems(list).slice(), host, wrapNode(el), value);
}

function textForIndex(list, host, value) {
  const text = docOf(host.domNode).createTextNode('');
  return finishChild(list, readItems(list).slice(), host, wrapNode(text), value);
}

function extendHost(list, host, value) {
  if (!(host instanceof XML) || host.domNode.nodeType !== 1) return null;
  const prop = list[LIST_PROP];
  if (prop && prop.kind === 'attr') return attributeForIndex(list, host, value);
  if (prop && prop.kind === 'child' && prop.localName !== '*') return createForIndex(list, host, value);
  return textForIndex(list, host, value);
}

function putOnItems(list, key, value, fuel) {
  const items = readItems(list);
  if (items.length > 1) return null;
  if (items.length === 1) {
    putXml(items[0], key, value);
    return null;
  }
  const resolved = listResolve(list, fuel);
  if (!resolved) return null;
  if (resolved.items.length !== 1) return null;
  putXml(resolved.items[0], key, value);
  return { items: resolved.items, target: resolved.target, prop: resolved.prop };
}

function listPut(list, key, value, fuel) {
  if (fuel === 0) return null;
  const items = readItems(list);
  if (key.kind === 'numeric') {
    if (key.index < items.length) {
      if (list[LIST_TARGET] && list[LIST_TARGET].kind === 'list') {
        if (!resolveTarget(list, fuel)) return null;
      }
      const next = writeAt(list, items, key.index, value);
      return next ? { items: next } : null;
    }
    if (!list[LIST_TARGET]) return null;
    const resolved = resolveTarget(list, fuel);
    if (!resolved) return null;
    const host = resolved.kind === 'xml'
      ? resolved.xml
      : (resolved.items.length === 1 ? resolved.items[0] : null);
    if (!host) return null;
    const next = extendHost(list, host, value);
    return next ? { items: next } : null;
  }
  return putOnItems(list, key, value, fuel);
}

function applyListUpdate(list, update) {
  if (!update) return;
  if (update.items) list[LIST_ITEMS] = update.items;
  if (Object.prototype.hasOwnProperty.call(update, 'target')) list[LIST_TARGET] = update.target;
  if (Object.prototype.hasOwnProperty.call(update, 'prop')) list[LIST_PROP] = update.prop;
}

/**
 * XML.[[Put]](P, V). A numeric key throws TypeError. A non-element is unchanged.
 *
 * @ecma357 §9.1.1.2 [[Put]] (P, V)
 * @proof dafny/HeapMut.dfy#XmlPut
 * @proof-status proven
 * @oracle-test oracle/test/phase3.test.js
 * @param {XML} xml
 * @param {string|object} prop
 * @param {string|XML|XMLList} value
 * @returns {XML}
 */
function putXml(xml, prop, value) {
  const key = keyOf(prop);
  // §9.1.1.2 step 1 throws before the value is read. Step 2 returns for a
  // non-element before ToString. Boolean, Number, and ordinary objects throw
  // where step 3 would call ToString.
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
 * @param {XML} xml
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
 * XMLList.[[Put]](P, V). One item calls [[Put]] on that item. An empty list
 * with no target is unchanged. An empty [[Get]] list creates the named child.
 *
 * @ecma357 §9.2.1.2 [[Put]] (P, V)
 * @proof dafny/HeapMut.dfy#ListPut
 * @proof-status proven
 * @oracle-test oracle/test/phase3.test.js
 * @param {XMLList} list
 * @param {string|object} prop
 * @param {string|XML|XMLList} value
 * @returns {XMLList}
 */
function putList(list, prop, value) {
  const key = keyOf(prop);
  const items = readItems(list);
  // §9.2.1.2 returns before ToString when the name hits several items, and
  // when a past-the-end index has no target. An empty list with a target
  // rejects a bad value before [[ResolveValue]] creates a child.
  if (key.kind !== 'numeric') {
    if (items.length > 1) return list;
    if (items.length === 1) {
      putXml(items[0], key, value);
      return list;
    }
    if (!list[LIST_TARGET] || blocked(list[LIST_PROP])) return list;
  } else if (key.index >= items.length) {
    const target = list[LIST_TARGET];
    if (!target) return list;
    // [[ResolveValue]] of a non-element is that node, and §9.2.1.2 step 2.c.ii
    // returns before ToString when the host is not an element.
    if (target.kind === 'xml' && target.xml.domNode.nodeType !== 1) return list;
  }
  const stored = accept(value);
  applyListUpdate(list, listPut(list, key, stored, FUEL));
  return list;
}

function unlinkListed(xml) {
  const node = xml.domNode;
  if (!node.parentNode && node.nodeType !== 2) return;
  if (node.nodeType === 2 && node.ownerElement) {
    deleteXml(wrapNode(node.ownerElement), {
      kind: 'attr',
      localName: xml.localName(),
      uri: attributeUri(node)
    });
    return;
  }
  if (node.parentNode) node.parentNode.removeChild(node);
}

/**
 * XMLList.[[Delete]](P). A numeric key detaches that item and shortens the list.
 * A name calls [[Delete]] on each element item.
 *
 * @ecma357 §9.2.1.3 [[Delete]] (P)
 * @proof dafny/HeapMut.dfy#ListDelete
 * @proof-status proven
 * @oracle-test oracle/test/phase3.test.js
 * @param {XMLList} list
 * @param {string|object} prop
 * @returns {boolean}
 */
function deleteList(list, prop) {
  const key = keyOf(prop);
  const items = readItems(list);
  if (key.kind === 'numeric') {
    if (key.index >= items.length) return true;
    unlinkListed(items[key.index]);
    const next = items.slice();
    next.splice(key.index, 1);
    list[LIST_ITEMS] = next;
    return true;
  }
  for (const item of items) {
    if (item.nodeKind() === 'element') deleteXml(item, key);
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
 * @param {XML} xml
 * @param {string|XML|XMLList} child
 * @returns {XML}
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
 * @param {XML} xml
 * @param {string|XML|XMLList} child
 * @returns {XML}
 */
function prependChild(xml, child) {
  const node = xml.domNode;
  if (node.nodeType !== 1) return xml;
  const stored = accept(child);
  applyInsert(node, 0, stored);
  return xml;
}

function childNode(child1) {
  if (child1 instanceof XML) return child1.domNode;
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
 * @param {XML} xml
 * @param {XML|null|undefined} child1
 * @param {string|XML|XMLList} child2
 * @returns {XML|undefined}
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
 * @param {XML} xml
 * @param {XML|null|undefined} child1
 * @param {string|XML|XMLList} child2
 * @returns {XML|undefined}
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
 * @param {XML} xml
 * @param {string|XML|XMLList} value
 * @returns {XML}
 */
function setChildren(xml, value) {
  putXml(xml, { kind: 'child', localName: '*', uri: null }, value);
  return xml;
}

function replaceKey(propertyName) {
  const { QName } = require('./QName');
  if (propertyName instanceof QName) {
    return { kind: 'child', localName: propertyName.localName, uri: propertyName.uri };
  }
  if (typeof propertyName === 'number') {
    if (Number.isSafeInteger(propertyName) && propertyName >= 0 && propertyName < 4294967296) {
      return { kind: 'numeric', index: propertyName };
    }
    throw new TypeError('E5X: replace propertyName must be a uint32 index, string, or QName.');
  }
  if (typeof propertyName === 'string') {
    if (propertyName === '*') return { kind: 'child', localName: '*', uri: null };
    if (/^(0|[1-9]\d*)$/.test(propertyName)) {
      const idx = Number(propertyName);
      if (idx < 4294967296) return { kind: 'numeric', index: idx };
    }
    // §13.4.4.32 step 5: construct QName(P) using GetDefaultNamespace().
    return { kind: 'child', localName: propertyName, uri: getDefaultNamespace().uri };
  }
  throw new TypeError('E5X: replace propertyName must be a uint32 index, string, or QName.');
}

/**
 * Replace the matched child. A canonical uint32 index, "*", a plain string
 * (resolved via GetDefaultNamespace per §13.4.4.32 step 5), or a QName is
 * accepted. No match returns the receiver.
 *
 * @ecma357 §13.4.4.32 XML.prototype.replace (propertyName, value)
 * @proof dafny/HeapMut.dfy#ReplaceByString
 * @proof-status proven
 * @oracle-test oracle/test/phase3.test.js
 * @param {XML} xml
 * @param {string|number|QName} propertyName
 * @param {string|XML|XMLList} value
 * @returns {XML}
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
  if (value instanceof XML) items.push(value);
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
 * @param {XML|XMLList} left
 * @param {XML|XMLList} right
 * @returns {XMLList}
 */
function addXml(left, right) {
  if (!(left instanceof XML || left instanceof XMLList) ||
      !(right instanceof XML || right instanceof XMLList)) {
    throw new TypeError(
      'E5X: addition is defined when both operands are XML or XMLList (§11.4.1 step 5).'
    );
  }
  const items = [];
  appendAddend(items, left);
  appendAddend(items, right);
  return new XMLList(items);
}

function normalizeElementNode(el) {
  let i = 0;
  while (i < el.childNodes.length) {
    const child = el.childNodes[i];
    if (child.nodeType === 1) {
      normalizeElementNode(child);
      i += 1;
    } else if (child.nodeType === 3 || child.nodeType === 4) {
      while (
        i + 1 < el.childNodes.length &&
        (el.childNodes[i + 1].nodeType === 3 || el.childNodes[i + 1].nodeType === 4)
      ) {
        const next = el.childNodes[i + 1];
        child.nodeValue = (child.nodeValue || '') + (next.nodeValue || '');
        el.removeChild(next);
      }
      if ((child.nodeValue || '').length === 0) {
        el.removeChild(child);
      } else {
        i += 1;
      }
    } else {
      i += 1;
    }
  }
}

/**
 * Merges adjacent text nodes, removes empty text nodes, and recursively
 * normalizes element children in place, returning the receiver.
 *
 * @ecma357 §13.4.4.26 XML.prototype.normalize()
 * @proof dafny/Internal.dfy#Normalize
 * @proof-status proven
 * @oracle-test oracle/test/internal.test.js
 * @param {XML} xml
 * @returns {XML}
 */
function normalizeXml(xml) {
  if (xml.domNode.nodeType === 1) {
    normalizeElementNode(xml.domNode);
  }
  return xml;
}

/**
 * Normalizes element items, merges adjacent text items, and removes empty text
 * items in place (detaching merged/empty text nodes from any DOM parent),
 * returning the receiver.
 *
 * @ecma357 §13.5.4.16 XMLList.prototype.normalize()
 * @proof dafny/Internal.dfy#NormalizeList
 * @proof-status proven
 * @oracle-test oracle/test/internal.test.js
 * @param {XMLList} list
 * @returns {XMLList}
 */
function normalizeList(list) {
  const items = readItems(list);
  let i = 0;
  while (i < items.length) {
    const node = items[i].domNode;
    if (node.nodeType === 1) {
      normalizeElementNode(node);
      i += 1;
    } else if (node.nodeType === 3 || node.nodeType === 4) {
      while (
        i + 1 < items.length &&
        (items[i + 1].domNode.nodeType === 3 || items[i + 1].domNode.nodeType === 4)
      ) {
        const nextNode = items[i + 1].domNode;
        node.nodeValue = (node.nodeValue || '') + (nextNode.nodeValue || '');
        if (nextNode.parentNode) nextNode.parentNode.removeChild(nextNode);
        items.splice(i + 1, 1);
      }
      if ((node.nodeValue || '').length === 0) {
        if (node.parentNode) node.parentNode.removeChild(node);
        items.splice(i, 1);
      } else {
        i += 1;
      }
    } else {
      i += 1;
    }
  }
  return list;
}

module.exports = {
  putXml, deleteXml, putList, deleteList, listResolve,
  appendChild, prependChild, insertChildBefore, insertChildAfter,
  setChildren, replace, addXml, normalizeXml, normalizeList
};
