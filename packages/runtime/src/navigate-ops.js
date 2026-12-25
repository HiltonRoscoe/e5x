'use strict';

// Navigation operations: contains, copy, hasOwnProperty, propertyIsEnumerable,
// filter predicates, propertyNames (for-in), and forEachValues (for-each-in).

const {
  VALID_NODE_KINDS,
  isCanonicalIndex,
  isXml,
  isXmlList,
  wrapXml,
  wrapXmlList
} = require('./symbols');
const { copyTreeMeta } = require('./domops');
const { canonicalInRange } = require('./navigate-query');

const FILTER_MSG =
  'E5X: filter accepts { true: true }, { false: true }, { kind }, { localName }, ' +
  'or { child, equals }. Other tests use for...of or toArray().';

function requireStringKey(p) {
  if (typeof p !== 'string' || p === '') {
    throw new TypeError('E5X: the property name is already a string.');
  }
  return p;
}

function storedValue(xml) {
  const node = xml.domNode;
  switch (node.nodeType) {
    case 1: return '';
    case 2: return node.value || '';
    case 3:
    case 4: return node.nodeValue || '';
    case 7:
    case 8: return node.data || '';
    default: return '';
  }
}

function namesEqual(a, b) {
  const left = a.name();
  const right = b.name();
  if (left === null || right === null) return left === null && right === null;
  return left.localName === right.localName && left.uri === right.uri;
}

function sameAttribute(a, b) {
  return namesEqual(a, b) && storedValue(a) === storedValue(b);
}

function contentEquals(a, b) {
  if (a.nodeKind() !== b.nodeKind()) return false;
  if (!namesEqual(a, b)) return false;
  if (storedValue(a) !== storedValue(b)) return false;
  const leftAttrs = a.attributes().toArray();
  const rightAttrs = b.attributes().toArray();
  if (leftAttrs.length !== rightAttrs.length) return false;
  if (!leftAttrs.every(attr => rightAttrs.some(other => sameAttribute(attr, other)))) return false;
  const leftKids = a.children().toArray();
  const rightKids = b.children().toArray();
  if (leftKids.length !== rightKids.length) return false;
  for (let i = 0; i < leftKids.length; i++) {
    if (!contentEquals(leftKids[i], rightKids[i])) return false;
  }
  return true;
}

function textOrAttr(xml) {
  const kind = xml.nodeKind();
  return kind === 'text' || kind === 'attribute';
}

function xmlEqual(a, b) {
  if ((textOrAttr(a) && b.hasSimpleContent()) || (textOrAttr(b) && a.hasSimpleContent())) {
    return a.toString() === b.toString();
  }
  return contentEquals(a, b);
}

function assertContainsArg(value) {
  if (typeof value === 'string' || isXml(value) || isXmlList(value)) return;
  throw new TypeError('E5X: contains compares an XML value, an XMLList, or a string.');
}

/**
 * @ecma357 §13.4.4.10 XML.prototype.contains (value)
 * @proof dafny/Internal.dfy#Contains
 * @proof-status proven
 * @oracle-test oracle/test/internal.test.js
 * @param {import('./XML').XML} xml
 * @param {string|import('./XML').XML|import('./XMLList').XMLList} value
 * @returns {boolean}
 */
function containsValue(xml, value) {
  assertContainsArg(value);
  if (typeof value === 'string') return xml.hasSimpleContent() && xml.toString() === value;
  if (isXml(value)) return xmlEqual(xml, value);
  const items = isXmlList(value) ? value.toArray() : [];
  return items.length === 1 && xmlEqual(items[0], xml);
}

/**
 * @ecma357 §13.5.4.8 XMLList.prototype.contains (value)
 * @proof dafny/Internal.dfy#ListContains
 * @proof-status proven
 * @oracle-test oracle/test/internal.test.js
 * @param {import('./XMLList').XMLList} list
 * @param {string|import('./XML').XML|import('./XMLList').XMLList} value
 * @returns {boolean}
 */
function containsList(list, value) {
  assertContainsArg(value);
  for (const item of list.toArray()) {
    if (containsValue(item, value)) return true;
  }
  return false;
}

/**
 * @ecma357 §13.4.4.11 XML.prototype.copy()
 * @proof dafny/Internal.dfy#Copy
 * @proof-status proven
 * @oracle-test oracle/test/internal.test.js
 * @param {import('./XML').XML} xml
 * @returns {import('./XML').XML}
 */
function copyXml(xml) {
  const clone = xml.domNode.cloneNode(true);
  copyTreeMeta(xml.domNode, clone);
  return wrapXml(clone);
}

/**
 * @ecma357 §13.5.4.9 XMLList.prototype.copy()
 * @proof dafny/Internal.dfy#CopyList
 * @proof-status proven
 * @oracle-test oracle/test/internal.test.js
 * @param {import('./XMLList').XMLList} list
 * @returns {import('./XMLList').XMLList}
 */
function copyXmlList(list) {
  return wrapXmlList(list.toArray().map(item => copyXml(item)));
}

/**
 * @ecma357 §13.4.4.14 XML.prototype.hasOwnProperty (P)
 * @proof dafny/Internal.dfy#HasOwnPropertyInstance
 * @proof-status proven
 * @oracle-test oracle/test/internal.test.js
 * @param {import('./XML').XML} xml
 * @param {string} propertyName
 * @returns {boolean}
 */
function hasOwnXml(xml, propertyName) {
  return xml._hasProperty(requireStringKey(propertyName));
}

/**
 * @ecma357 §13.5.4.12 XMLList.prototype.hasOwnProperty (P)
 * @proof dafny/Internal.dfy#HasOwnPropertyList
 * @proof-status proven
 * @oracle-test oracle/test/internal.test.js
 * @param {import('./XMLList').XMLList} list
 * @param {string} propertyName
 * @returns {boolean}
 */
function hasOwnList(list, propertyName) {
  return list._hasProperty(requireStringKey(propertyName));
}

/**
 * @ecma357 §13.4.4.30 XML.prototype.propertyIsEnumerable (P)
 * @proof dafny/Internal.dfy#PropertyIsEnumerable
 * @proof-status proven
 * @oracle-test oracle/test/internal.test.js
 * @param {string} propertyName
 * @returns {boolean}
 */
function enumerableXml(propertyName) {
  return requireStringKey(propertyName) === '0';
}

/**
 * @ecma357 §13.5.4.19 XMLList.prototype.propertyIsEnumerable (P)
 * @proof dafny/Internal.dfy#PropertyIsEnumerableList
 * @proof-status proven
 * @oracle-test oracle/test/internal.test.js
 * @param {import('./XMLList').XMLList} list
 * @param {string} propertyName
 * @returns {boolean}
 */
function enumerableList(list, propertyName) {
  requireStringKey(propertyName);
  return canonicalInRange(propertyName, list.length());
}

function isChildQueryName(name) {
  if (typeof name !== 'string' || name === '') return false;
  if (isCanonicalIndex(name)) return false;
  if (name[0] === '@') return false;
  return true;
}

function parseFilter(test) {
  if (test === null || typeof test !== 'object' || Array.isArray(test)) {
    throw new TypeError(FILTER_MSG);
  }
  const keys = Object.keys(test);
  if (keys.length === 2 && keys.includes('child') && keys.includes('equals')) {
    if (!isChildQueryName(test.child) || typeof test.equals !== 'string') {
      throw new TypeError(FILTER_MSG);
    }
    return { type: 'childEquals', child: test.child, equals: test.equals };
  }
  if (keys.length !== 1) throw new TypeError(FILTER_MSG);
  const key = keys[0];
  if (key === 'true' && test.true === true) return { type: 'true' };
  if (key === 'false' && test.false === true) return { type: 'false' };
  if (key === 'kind') {
    if (typeof test.kind !== 'string' || !VALID_NODE_KINDS.has(test.kind)) {
      throw new TypeError(
        'E5X: filter kind is element, attribute, text, comment, or processing-instruction.'
      );
    }
    return { type: 'kind', kind: test.kind };
  }
  if (key === 'localName' && typeof test.localName === 'string') {
    return { type: 'localName', localName: test.localName };
  }
  throw new TypeError(FILTER_MSG);
}

function holds(test, xml) {
  if (test.type === 'true') return true;
  if (test.type === 'false') return false;
  if (test.type === 'kind') return xml.nodeKind() === test.kind;
  if (test.type === 'childEquals') {
    const got = xml._get(test.child);
    return got.length() === 1 && containsValue(got.item(0), test.equals);
  }
  return xml.nodeKind() === 'element' && xml.localName() === test.localName;
}

/**
 * @ecma357 §11.2.4 XML filtering predicate operator
 * @proof dafny/Accessors.dfy#FilterAccessor
 * @proof-status proven
 * @oracle-test oracle/test/internal.test.js
 * @param {import('./XML').XML} xml
 * @param {object} test
 * @returns {import('./XMLList').XMLList}
 */
function filterXml(xml, test) {
  const parsed = parseFilter(test);
  return wrapXmlList(holds(parsed, xml) ? [xml] : []);
}

/**
 * @ecma357 §11.2.4 XML filtering predicate operator
 * @proof dafny/Accessors.dfy#FilterAccessor
 * @proof-status proven
 * @oracle-test oracle/test/internal.test.js
 * @param {import('./XMLList').XMLList} list
 * @param {object} test
 * @returns {import('./XMLList').XMLList}
 */
function filterList(list, test) {
  const parsed = parseFilter(test);
  return wrapXmlList(list.toArray().filter(item => holds(parsed, item)));
}

/**
 * @ecma357 §12.2 The for-in Statement
 * @proof dafny/Statements.dfy#ForIn
 * @proof-status proven
 * @oracle-test oracle/test/internal.test.js
 * @returns {string[]}
 */
function propertyNamesXml() {
  return ['0'];
}

/**
 * @ecma357 §12.2 The for-in Statement
 * @proof dafny/Statements.dfy#ForIn
 * @proof-status proven
 * @oracle-test oracle/test/internal.test.js
 * @param {import('./XMLList').XMLList} list
 * @returns {string[]}
 */
function propertyNamesList(list) {
  const names = [];
  const count = list.length();
  for (let i = 0; i < count; i++) names.push(String(i));
  return names;
}

/**
 * The §12.3 value sequence. An XML value is that one node. An XMLList is
 * its items, in order. Any other value throws TypeError. Children are not
 * enumerated. Break, continue, labels, and completion records are the host
 * loop, not this sequence.
 *
 * @ecma357 §12.3 The for-each-in Statement
 * @proof dafny/Statements.dfy#ForEach
 * @proof-status proven
 * @oracle-test oracle/test/phase2.test.js
 * @param {unknown} base
 * @returns {import('./XML').XML[]}
 */
function forEachValues(base) {
  if (isXml(base)) return [base];
  if (isXmlList(base)) return base.toArray();
  throw new TypeError('E5X: for each expects an XML value or an XMLList.');
}

module.exports = {
  containsValue,
  containsList,
  copyXml,
  copyXmlList,
  hasOwnXml,
  hasOwnList,
  enumerableXml,
  enumerableList,
  filterXml,
  filterList,
  propertyNamesXml,
  propertyNamesList,
  forEachValues
};
