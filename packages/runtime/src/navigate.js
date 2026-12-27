'use strict';

// Navigation that refines the proved read surface.
// A plain descendant name is ToXMLNameString: new QName(s) with the walked uri.
// 1.0, 0x10, and 1e2 stay residue and are not turned into a child query.
// child() accepts a canonical digit string only.

const { QName } = require('./QName');
const { hasNameUri, elementUri, attributeUri } = require('./nameuri');

const FILTER_MSG =
  'E5X: filter accepts { true: true }, { false: true }, { kind }, { localName }, ' +
  'or { child, equals }. Other tests use for...of or toArray().';

const NODE_KINDS = new Set([
  'element', 'attribute', 'text', 'comment', 'processing-instruction'
]);

// ECMA-357 §10.6.1 step 1, §13.4.4.6 step 1; ECMA-262 §7.1.7 ToUint32:
// canonical decimal uint32 string in [0, 2^32 - 1].
function isCanonicalDigits(s) {
  return typeof s === 'string' && /^(0|[1-9]\d*)$/.test(s) && Number(s) < 4294967296;
}

function isDigitChar(c) {
  return c >= '0' && c <= '9';
}

function isHexChar(c) {
  return isDigitChar(c) || (c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F');
}

function allDigits(s) {
  for (let i = 0; i < s.length; i++) {
    if (!isDigitChar(s[i])) return false;
  }
  return true;
}

function allHexDigits(s) {
  for (let i = 0; i < s.length; i++) {
    if (!isHexChar(s[i])) return false;
  }
  return true;
}

function digitRun(s) {
  let n = 0;
  while (n < s.length && isDigitChar(s[n])) n++;
  return n;
}

function exponentTail(s) {
  if (s.length < 2 || (s[0] !== 'e' && s[0] !== 'E')) return false;
  if ((s[1] === '+' || s[1] === '-') && s.length >= 3 && allDigits(s.slice(2))) return true;
  return isDigitChar(s[1]) && allDigits(s.slice(1));
}

// Convert.dfy OtherNumericSpelling. "00" and "element" are not this spelling.
function otherNumericSpelling(s) {
  if (s.length >= 3 && s[0] === '0' && (s[1] === 'x' || s[1] === 'X') && allHexDigits(s.slice(2))) {
    return true;
  }
  const n = digitRun(s);
  if (n === s.length) return false;
  if (s[n] === '.') {
    const after = s.slice(n + 1);
    const m = digitRun(after);
    return (n > 0 || m > 0) &&
      (m === after.length || (m < after.length && exponentTail(after.slice(m))));
  }
  return n > 0 && exponentTail(s.slice(n));
}

function canonicalInRange(s, length) {
  if (!isCanonicalDigits(s)) return false;
  const bound = String(length);
  if (s.length !== bound.length) return s.length < bound.length;
  return s < bound;
}

function requireStringKey(p) {
  if (typeof p !== 'string' || p === '') {
    throw new TypeError('E5X: the property name is already a string.');
  }
  return p;
}

function storedUri(node) {
  // [[Name]].uri is the stamp from the parser. linkedom's namespaceURI is
  // the XHTML namespace for every element, so a QName query uses the stamp.
  if (node.nodeType === 1) return elementUri(node);
  if (node.nodeType === 2) return attributeUri(node);
  const actual = node.namespaceURI;
  if (actual == null) return null;
  return actual;
}

function uriMatches(node, uri) {
  if (uri === null) return true;
  return storedUri(node) === uri;
}

function attrMatches(attr, localName, uri) {
  if (localName !== '*' && attr.localName !== localName) return false;
  return uriMatches(attr, uri);
}

function childMatches(node, localName, uri) {
  if (localName === '*') {
    if (uri === null) return true;
    return node.nodeType === 1 && uriMatches(node, uri);
  }
  if (node.nodeType !== 1 || node.localName !== localName) return false;
  return uriMatches(node, uri);
}

function descendantKey(name) {
  if (name === undefined) return { kind: 'child', localName: '*', uri: null };
  if (name instanceof QName) {
    return { kind: 'child', localName: name.localName, uri: name.uri };
  }
  if (typeof name !== 'string') {
    throw new TypeError('E5X: descendants expects no name, a string, or a QName.');
  }
  // ToXMLNameString. A canonical integer is step 1. "@..." is step 2.
  // "*" is QName(None, "*"). A numeric spelling stays residue. Any other
  // string is new QName(s): the uri is the walked namespace, and Some("")
  // is not a null uri.
  if (isCanonicalDigits(name)) {
    throw new TypeError('E5X: descendants rejects a canonical integer name.');
  }
  if (name.startsWith('@')) {
    return { kind: 'attr', localName: name.slice(1), uri: '' };
  }
  if (name === '*') return { kind: 'child', localName: '*', uri: null };
  if (otherNumericSpelling(name)) {
    throw new TypeError(
      'E5X: descendants does not query a numeric spelling such as 1.0, 0x10, or 1e2.'
    );
  }
  const walked = require('./settings').getDefaultNamespace();
  return { kind: 'child', localName: name, uri: walked.uri };
}

function collectDescendants(xml, key, out) {
  const { XML } = require('./XML');
  const node = xml.domNode;
  if (key.kind === 'attr' && node.nodeType === 1) {
    for (const attr of Array.from(node.attributes)) {
      if (attrMatches(attr, key.localName, key.uri)) out.push(new XML(attr));
    }
  }
  if (node.nodeType !== 1) return;
  for (const child of Array.from(node.childNodes)) {
    const wrapped = new XML(child);
    if (key.kind === 'child' && childMatches(child, key.localName, key.uri)) {
      out.push(wrapped);
    }
    collectDescendants(wrapped, key, out);
  }
}

/**
 * @ecma357 §11.2.3 XML descendant accessor, §13.4.4.12 descendants ([name])
 * @proof dafny/Accessors.dfy#DescendantsByIdent
 * @proof-status proven
 * @oracle-test oracle/test/phase2.test.js
 * @param {import('./XML').XML} xml
 * @param {string|QName|undefined} name
 * @returns {import('./XMLList').XMLList}
 */
function descendantsOf(xml, name) {
  const { XMLList } = require('./XMLList');
  const out = [];
  collectDescendants(xml, descendantKey(name), out);
  return new XMLList(out);
}

/**
 * @ecma357 §13.5.4.10 XMLList.prototype.descendants ([name])
 * @proof dafny/Internal.dfy#ListDescendants
 * @proof-status proven
 * @oracle-test oracle/test/internal.test.js
 * @param {import('./XMLList').XMLList} list
 * @param {string|QName|undefined} name
 * @returns {import('./XMLList').XMLList}
 */
function descendantsList(list, name) {
  const { XMLList } = require('./XMLList');
  const key = descendantKey(name);
  const out = [];
  for (const item of list.toArray()) {
    if (item.nodeKind() !== 'element') continue;
    collectDescendants(item, key, out);
  }
  return new XMLList(out);
}

function attributesNamed(xml, localName, uri) {
  const { XML } = require('./XML');
  const { XMLList: List } = require('./XMLList');
  const node = xml.domNode;
  if (node.nodeType !== 1) return new List([]);
  const out = [];
  for (const attr of Array.from(node.attributes)) {
    if (attrMatches(attr, localName, uri)) out.push(new XML(attr));
  }
  return new List(out);
}

function attributeKey(attributeName) {
  if (attributeName instanceof QName) {
    return { localName: attributeName.localName, uri: attributeName.uri };
  }
  if (typeof attributeName === 'string') {
    return { localName: attributeName, uri: '' };
  }
  throw new TypeError('E5X: attribute expects a string or QName attribute name.');
}

/**
 * @ecma357 §13.4.4.4 XML.prototype.attribute (attributeName)
 * @proof dafny/Accessors.dfy#AttributeByName
 * @proof-status proven
 * @oracle-test oracle/test/internal.test.js
 * @param {import('./XML').XML} xml
 * @param {string|QName} attributeName
 * @returns {import('./XMLList').XMLList}
 */
function attributeByName(xml, attributeName) {
  const key = attributeKey(attributeName);
  return attributesNamed(xml, key.localName, key.uri);
}

/**
 * @ecma357 §13.5.4.2 XMLList.prototype.attribute (attributeName)
 * @proof dafny/Accessors.dfy#ListAttributeByName
 * @proof-status proven
 * @oracle-test oracle/test/internal.test.js
 * @param {import('./XMLList').XMLList} list
 * @param {string|QName} attributeName
 * @returns {import('./XMLList').XMLList}
 */
function attributeList(list, attributeName) {
  const key = attributeKey(attributeName);
  const { XMLList } = require('./XMLList');
  const out = [];
  for (const item of list.toArray()) {
    out.push(...attributesNamed(item, key.localName, key.uri).toArray());
  }
  return new XMLList(out);
}

function childQueryKey(propertyName) {
  if (typeof propertyName === 'number') {
    if (Number.isSafeInteger(propertyName) && propertyName >= 0 && propertyName < 4294967296) {
      return { kind: 'numeric', digits: String(propertyName) };
    }
    throw new TypeError('E5X: child expects a uint32 index, string, or QName.');
  }
  if (propertyName instanceof QName) {
    return { kind: 'child', localName: propertyName.localName, uri: propertyName.uri };
  }
  if (typeof propertyName !== 'string') {
    throw new TypeError('E5X: child expects a uint32 index, string, or QName.');
  }
  if (isCanonicalDigits(propertyName)) {
    return { kind: 'numeric', digits: propertyName };
  }
  if (propertyName.startsWith('@')) {
    return { kind: 'attr', localName: propertyName.slice(1), uri: '' };
  }
  if (propertyName === '*') {
    return { kind: 'child', localName: '*', uri: null };
  }
  if (otherNumericSpelling(propertyName)) {
    throw new TypeError(
      'E5X: child does not query a numeric spelling such as 1.0, 0x10, or 1e2.'
    );
  }
  const walked = require('./settings').getDefaultNamespace();
  return { kind: 'child', localName: propertyName, uri: walked.uri };
}

function directChildrenMatching(xml, key) {
  const { XML } = require('./XML');
  const { XMLList } = require('./XMLList');
  if (key.kind === 'numeric') {
    const kids = xml.children();
    if (!canonicalInRange(key.digits, kids.length())) return new XMLList([]);
    return kids._get(key.digits);
  }
  if (key.kind === 'attr') {
    return attributesNamed(xml, key.localName, key.uri);
  }
  const node = xml.domNode;
  if (node.nodeType !== 1) return new XMLList([]);
  const out = [];
  for (const child of Array.from(node.childNodes)) {
    if (childMatches(child, key.localName, key.uri)) out.push(new XML(child));
  }
  return new XMLList(out);
}

/**
 * @ecma357 §13.4.4.6 XML.prototype.child (propertyName)
 * @proof dafny/Accessors.dfy#ChildByName
 * @proof-status proven
 * @oracle-test oracle/test/internal.test.js
 * @param {import('./XML').XML} xml
 * @param {string|number|QName} propertyName
 * @returns {import('./XMLList').XMLList}
 */
function childByIndex(xml, propertyName) {
  return directChildrenMatching(xml, childQueryKey(propertyName));
}

/**
 * @ecma357 §13.5.4.4 XMLList.prototype.child (propertyName)
 * @proof dafny/Accessors.dfy#ChildListByName
 * @proof-status proven
 * @oracle-test oracle/test/internal.test.js
 * @param {import('./XMLList').XMLList} list
 * @param {string|number|QName} propertyName
 * @returns {import('./XMLList').XMLList}
 */
function childList(list, propertyName) {
  const { XMLList } = require('./XMLList');
  const key = childQueryKey(propertyName);
  const out = [];
  for (const item of list.toArray()) {
    const found = directChildrenMatching(item, key);
    if (found.length() > 0) out.push(...found.toArray());
  }
  return new XMLList(out);
}

/**
 * @ecma357 §13.4.4.7 XML.prototype.childIndex()
 * @proof dafny/Heap.dfy#ChildIndex
 * @proof-status proven
 * @oracle-test oracle/test/phase3.test.js
 * @param {import('./XML').XML} xml
 * @returns {number}
 */
function childIndexOf(xml) {
  const node = xml.domNode;
  if (node.nodeType === 2) return -1;
  const parent = node.parentNode;
  if (!parent || parent.nodeType !== 1) return -1;
  return Array.prototype.indexOf.call(parent.childNodes, node);
}

/**
 * @ecma357 §13.4.4.27 XML.prototype.parent()
 * @proof dafny/Heap.dfy#ParentOf
 * @proof-status proven
 * @oracle-test oracle/test/phase3.test.js
 * @param {import('./XML').XML} xml
 * @returns {import('./XML').XML|null}
 */
function parentOfXml(xml) {
  const { XML } = require('./XML');
  const node = xml.domNode;
  if (node.nodeType === 2) {
    return node.ownerElement ? new XML(node.ownerElement) : null;
  }
  const parent = node.parentNode;
  if (!parent || parent.nodeType !== 1) return null;
  return new XML(parent);
}

/**
 * @ecma357 §13.5.4.17 XMLList.prototype.parent()
 * @proof dafny/Heap.dfy#ListParent
 * @proof-status proven
 * @oracle-test oracle/test/phase3.test.js
 * @param {import('./XMLList').XMLList} list
 * @returns {import('./XML').XML|null|undefined}
 */
function parentOfList(list) {
  const items = list.toArray();
  if (items.length === 0) return undefined;
  const first = parentOfXml(items[0]);
  const firstNode = first && first.domNode;
  for (let i = 1; i < items.length; i++) {
    const parent = parentOfXml(items[i]);
    const node = parent && parent.domNode;
    if (node !== firstNode) return undefined;
  }
  return first;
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
  const { XML } = require('./XML');
  const { XMLList } = require('./XMLList');
  if (typeof value === 'string' || value instanceof XML || value instanceof XMLList) return;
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
  const { XML } = require('./XML');
  const { XMLList } = require('./XMLList');
  assertContainsArg(value);
  if (typeof value === 'string') return xml.hasSimpleContent() && xml.toString() === value;
  if (value instanceof XML) return xmlEqual(xml, value);
  const items = value instanceof XMLList ? value.toArray() : [];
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

function copyBindings(src, dst) {
  const { getBindings, addBinding } = require('./nsbind');
  const { copyNameUri } = require('./nameuri');
  copyNameUri(src, dst);
  if (src.nodeType !== 1 || dst.nodeType !== 1) return;
  for (const binding of getBindings(src)) addBinding(dst, binding.prefix, binding.uri);
  const srcAttrs = src.attributes ? Array.from(src.attributes) : [];
  const dstAttrs = dst.attributes ? Array.from(dst.attributes) : [];
  for (let i = 0; i < srcAttrs.length && i < dstAttrs.length; i++) {
    copyNameUri(srcAttrs[i], dstAttrs[i]);
  }
  const srcKids = src.childNodes;
  const dstKids = dst.childNodes;
  for (let i = 0; i < srcKids.length; i++) copyBindings(srcKids[i], dstKids[i]);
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
  const { XML } = require('./XML');
  const clone = xml.domNode.cloneNode(true);
  copyBindings(xml.domNode, clone);
  return new XML(clone);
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
  const { XMLList } = require('./XMLList');
  return new XMLList(list.toArray().map(item => copyXml(item)));
}

function hasOwnKey(propertyName) {
  if (typeof propertyName === 'number') {
    if (Number.isSafeInteger(propertyName) && propertyName >= 0 && propertyName < 4294967296) {
      return { kind: 'numeric', index: propertyName };
    }
    throw new TypeError('E5X: hasOwnProperty expects a uint32 index, non-empty string, or QName.');
  }
  if (propertyName instanceof QName) {
    return { kind: 'child', localName: propertyName.localName, uri: propertyName.uri, explicitQName: true };
  }
  const s = requireStringKey(propertyName);
  if (isCanonicalDigits(s)) {
    return { kind: 'numeric', index: Number(s) };
  }
  if (s.startsWith('@')) {
    return { kind: 'attr', localName: s.slice(1), uri: '' };
  }
  if (s === '*') {
    return { kind: 'child', localName: '*', uri: null, explicitQName: false };
  }
  if (otherNumericSpelling(s)) {
    throw new TypeError(
      'E5X: hasOwnProperty does not query a numeric spelling such as 1.0, 0x10, or 1e2.'
    );
  }
  const walked = require('./settings').getDefaultNamespace();
  return { kind: 'child', localName: s, uri: walked.uri, explicitQName: false };
}

function xmlHasKey(xml, key) {
  if (key.kind === 'numeric') return key.index === 0;
  if (key.kind === 'attr') {
    return attributesNamed(xml, key.localName, key.uri).length() > 0;
  }
  const node = xml.domNode;
  if (node.nodeType !== 1) return false;
  for (const child of Array.from(node.childNodes)) {
    if (key.localName === '*') {
      if (key.uri === null) return true;
      if (child.nodeType === 1 && elementUriMatches(child, key.uri, key.explicitQName)) return true;
    } else if (
      child.nodeType === 1 &&
      child.localName === key.localName &&
      elementUriMatches(child, key.uri, key.explicitQName)
    ) {
      return true;
    }
  }
  return false;
}

/**
 * @ecma357 §13.4.4.14 XML.prototype.hasOwnProperty (P)
 * @proof dafny/Accessors.dfy#HasOwnPropertyByName
 * @proof-status proven
 * @oracle-test oracle/test/internal.test.js
 * @param {import('./XML').XML} xml
 * @param {string|number|QName} propertyName
 * @returns {boolean}
 */
function hasOwnXml(xml, propertyName) {
  return xmlHasKey(xml, hasOwnKey(propertyName));
}

/**
 * @ecma357 §13.5.4.12 XMLList.prototype.hasOwnProperty (P)
 * @proof dafny/Accessors.dfy#HasOwnPropertyListByName
 * @proof-status proven
 * @oracle-test oracle/test/internal.test.js
 * @param {import('./XMLList').XMLList} list
 * @param {string|number|QName} propertyName
 * @returns {boolean}
 */
function hasOwnList(list, propertyName) {
  const key = hasOwnKey(propertyName);
  if (key.kind === 'numeric') return key.index < list.length();
  for (const item of list.toArray()) {
    if (xmlHasKey(item, key)) return true;
  }
  return false;
}

/**
 * @ecma357 §13.4.4.30 XML.prototype.propertyIsEnumerable (P)
 * @proof dafny/Internal.dfy#PropertyIsEnumerable
 * @proof-status proven
 * @oracle-test oracle/test/internal.test.js
 * @param {string|number} propertyName
 * @returns {boolean}
 */
function enumerableXml(propertyName) {
  if (typeof propertyName === 'number') return propertyName === 0;
  return requireStringKey(propertyName) === '0';
}

/**
 * @ecma357 §13.5.4.19 XMLList.prototype.propertyIsEnumerable (P)
 * @proof dafny/Internal.dfy#PropertyIsEnumerableList
 * @proof-status proven
 * @oracle-test oracle/test/internal.test.js
 * @param {import('./XMLList').XMLList} list
 * @param {string|number} propertyName
 * @returns {boolean}
 */
function enumerableList(list, propertyName) {
  if (typeof propertyName === 'number') {
    return Number.isSafeInteger(propertyName) && propertyName >= 0 && propertyName < list.length();
  }
  requireStringKey(propertyName);
  return canonicalInRange(propertyName, list.length());
}

function isChildQueryName(name) {
  if (typeof name !== 'string' || name === '') return false;
  if (isCanonicalDigits(name)) return false;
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
    if (typeof test.kind !== 'string' || !NODE_KINDS.has(test.kind)) {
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
  const { XMLList } = require('./XMLList');
  const parsed = parseFilter(test);
  return new XMLList(holds(parsed, xml) ? [xml] : []);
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
  const { XMLList } = require('./XMLList');
  const parsed = parseFilter(test);
  return new XMLList(list.toArray().filter(item => holds(parsed, item)));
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
  const { XML } = require('./XML');
  const { XMLList } = require('./XMLList');
  if (base instanceof XML) return [base];
  if (base instanceof XMLList) return base.toArray();
  throw new TypeError('E5X: for each expects an XML value or an XMLList.');
}

function elementUriMatches(node, uri, explicitQName) {
  if (uri === null) return true;
  if (hasNameUri(node)) return elementUri(node) === uri;
  if (!explicitQName && uri === '') return true;
  return elementUri(node) === uri;
}

function elementsKey(name) {
  if (name === undefined || name === '*') {
    return { kind: 'element', localName: '*', uri: null, explicitQName: false };
  }
  if (name instanceof QName) {
    return { kind: 'element', localName: name.localName, uri: name.uri, explicitQName: true };
  }
  if (typeof name !== 'string') {
    throw new TypeError('E5X: elements expects no name, a string, or a QName.');
  }
  if (isCanonicalDigits(name)) {
    throw new TypeError('E5X: elements rejects a canonical uint32 integer name.');
  }
  if (name.startsWith('@')) {
    return { kind: 'none' };
  }
  if (otherNumericSpelling(name)) {
    throw new TypeError('E5X: elements does not query a numeric spelling such as 1.0, 0x10, or 1e2.');
  }
  const walked = require('./settings').getDefaultNamespace();
  return { kind: 'element', localName: name, uri: walked.uri, explicitQName: false };
}

function directElementsMatching(xml, key) {
  const { XML } = require('./XML');
  const { XMLList } = require('./XMLList');
  if (key.kind === 'none') return new XMLList([]);
  const node = xml.domNode;
  if (node.nodeType !== 1) return new XMLList([]);
  const out = [];
  for (const c of Array.from(node.childNodes)) {
    if (c.nodeType !== 1) continue;
    if (key.localName !== '*' && c.localName !== key.localName) continue;
    if (!elementUriMatches(c, key.uri, key.explicitQName)) continue;
    out.push(new XML(c));
  }
  return new XMLList(out);
}

/**
 * @ecma357 §13.4.4.13 XML.prototype.elements ([name])
 * @proof dafny/Accessors.dfy#ElementsByName
 * @proof-status proven
 * @oracle-test oracle/test/internal.test.js
 * @param {import('./XML').XML} xml
 * @param {string|QName|undefined} name
 * @returns {import('./XMLList').XMLList}
 */
function elementsOf(xml, name) {
  return directElementsMatching(xml, elementsKey(name));
}

/**
 * @ecma357 §13.5.4.11 XMLList.prototype.elements ([name])
 * @proof dafny/Accessors.dfy#ListElementsByName
 * @proof-status proven
 * @oracle-test oracle/test/internal.test.js
 * @param {import('./XMLList').XMLList} list
 * @param {string|QName|undefined} name
 * @returns {import('./XMLList').XMLList}
 */
function elementsList(list, name) {
  const { XMLList } = require('./XMLList');
  const key = elementsKey(name);
  const out = [];
  for (const item of list.toArray()) {
    out.push(...directElementsMatching(item, key).toArray());
  }
  return new XMLList(out);
}

function piKey(name) {
  if (name === undefined || name === '*') return { kind: 'pi', target: '*' };
  if (name instanceof QName) return { kind: 'pi', target: name.localName };
  if (typeof name !== 'string') {
    throw new TypeError('E5X: processingInstructions expects no name, a string, or a QName.');
  }
  if (isCanonicalDigits(name)) {
    throw new TypeError('E5X: processingInstructions rejects a canonical uint32 integer name.');
  }
  if (name.startsWith('@')) return { kind: 'none' };
  if (otherNumericSpelling(name)) {
    throw new TypeError(
      'E5X: processingInstructions does not query a numeric spelling such as 1.0, 0x10, or 1e2.'
    );
  }
  return { kind: 'pi', target: name };
}

function directPIsMatching(xml, key) {
  const { XML } = require('./XML');
  const { XMLList } = require('./XMLList');
  if (key.kind === 'none') return new XMLList([]);
  const node = xml.domNode;
  if (node.nodeType !== 1) return new XMLList([]);
  const out = [];
  for (const c of Array.from(node.childNodes)) {
    if (c.nodeType !== 7) continue;
    if (key.target !== '*' && c.target !== key.target) continue;
    out.push(new XML(c));
  }
  return new XMLList(out);
}

/**
 * @ecma357 §13.4.4.28 XML.prototype.processingInstructions ([name])
 * @proof dafny/Accessors.dfy#PIsByName
 * @proof-status proven
 * @oracle-test oracle/test/internal.test.js
 * @param {import('./XML').XML} xml
 * @param {string|QName|undefined} name
 * @returns {import('./XMLList').XMLList}
 */
function processingInstructionsOf(xml, name) {
  return directPIsMatching(xml, piKey(name));
}

/**
 * @ecma357 §13.5.4.18 XMLList.prototype.processingInstructions ([name])
 * @proof dafny/Accessors.dfy#ListPIsByName
 * @proof-status proven
 * @oracle-test oracle/test/internal.test.js
 * @param {import('./XMLList').XMLList} list
 * @param {string|QName|undefined} name
 * @returns {import('./XMLList').XMLList}
 */
function processingInstructionsList(list, name) {
  const { XMLList } = require('./XMLList');
  const key = piKey(name);
  const out = [];
  for (const item of list.toArray()) {
    out.push(...directPIsMatching(item, key).toArray());
  }
  return new XMLList(out);
}

module.exports = {
  descendantsOf,
  descendantsList,
  attributeByName,
  attributeList,
  childByIndex,
  childList,
  elementsOf,
  elementsList,
  processingInstructionsOf,
  processingInstructionsList,
  childIndexOf,
  parentOfXml,
  parentOfList,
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
