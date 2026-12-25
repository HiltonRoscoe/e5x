'use strict';

// XMLList mutations and target resolution: [[ResolveValue]], XMLList.[[Put]],
// and XMLList.[[Delete]]. Depends only on symbols.js, xmlname.js, nameuri.js,
// and edit-xml.js (strict DAG, zero circular require() edges).

const {
  LIST_ITEMS,
  LIST_TARGET,
  LIST_PROP,
  isXml,
  isXmlList,
  wrapXml,
  wrapXmlList
} = require('./symbols');
const { isNCName } = require('./xmlname');
const { elementUri, attributeUri, setNameUri } = require('./nameuri');
const { putXml, deleteXml, _internal } = require('./edit-xml');

const {
  accept,
  docOf,
  keyOf,
  propString,
  indexOfNode,
  placeChild,
  applyReplace,
  stringForPut
} = _internal;

const FUEL = 128;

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
 * @param {import('./XMLList').XMLList} list
 * @param {number} fuel
 * @returns {{ kind: 'list', items: import('./XML').XML[], target: object|null, prop: object|null }|null}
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
  const synthetic = wrapXmlList(base.items.slice(), base.target, base.prop);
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

function placedChildren(parent, index, count) {
  const kids = parent.childNodes;
  const out = [];
  for (let i = 0; i < count && index + i < kids.length; i++) out.push(wrapXml(kids[index + i]));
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
    const ownerXml = wrapXml(owner);
    putXml(ownerXml, { kind: 'attr', localName: item.localName(), uri }, stored);
    const got = nodesFor(ownerXml, { kind: 'attr', localName: item.localName(), uri });
    if (got.length === 0) return null;
    const next = items.slice();
    next[index] = got[0];
    return next;
  }

  if (isXmlList(stored)) {
    const parent = node.parentNode;
    const inserted = stored.toArray();
    if (!parent) return spliceItems(items, index, inserted);
    const at = indexOfNode(parent.childNodes, node);
    if (at < 0) return spliceItems(items, index, inserted);
    applyReplace(parent, at, stored);
    const childCount = inserted.filter((entry) => entry.domNode.nodeType !== 2).length;
    return spliceItems(items, index, placedChildren(parent, at, childCount));
  }

  if (node.parentNode) {
    const parent = node.parentNode;
    const at = indexOfNode(parent.childNodes, node);
    if (at < 0) return null;
    applyReplace(parent, at, stored);
    if (at >= parent.childNodes.length) return null;
    const next = items.slice();
    next[index] = wrapXml(parent.childNodes[at]);
    return next;
  }

  if (asString !== null) {
    const next = items.slice();
    next[index] = wrapXml(docOf(node).createTextNode(asString));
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
  items.push(wrapXml(attr));
  return writeAt(list, items, items.length - 1, value);
}

function createForIndex(list, host, value) {
  const prop = list[LIST_PROP];
  const el = docOf(host.domNode).createElement(prop.localName);
  if (prop.uri != null) setNameUri(el, prop.uri);
  return finishChild(list, readItems(list).slice(), host, wrapXml(el), value);
}

function textForIndex(list, host, value) {
  const text = docOf(host.domNode).createTextNode('');
  return finishChild(list, readItems(list).slice(), host, wrapXml(text), value);
}

function extendHost(list, host, value) {
  if (!isXml(host) || host.domNode.nodeType !== 1) return null;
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
 * XMLList.[[Put]](P, V). One item calls [[Put]] on that item. An empty list
 * with no target is unchanged. An empty [[Get]] list creates the named child.
 *
 * @ecma357 §9.2.1.2 [[Put]] (P, V)
 * @proof dafny/HeapMut.dfy#ListPut
 * @proof-status proven
 * @oracle-test oracle/test/phase3.test.js
 * @param {import('./XMLList').XMLList} list
 * @param {string|object} prop
 * @param {string|import('./XML').XML|import('./XMLList').XMLList} value
 * @returns {import('./XMLList').XMLList}
 */
function putList(list, prop, value) {
  const key = keyOf(prop);
  const items = readItems(list);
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
    deleteXml(wrapXml(node.ownerElement), {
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
 * @param {import('./XMLList').XMLList} list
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

module.exports = { listResolve, putList, deleteList };
