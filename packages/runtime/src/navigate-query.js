'use strict';

// Navigation queries that refine the proved read surface:
// descendants, attribute, child, childIndex, and parent.
// A plain descendant name is ToXMLNameString: new QName(s) with the walked uri.
// 1.0, 0x10, and 1e2 stay residue and are not turned into a child query.
// child() accepts a canonical digit string only.

const { isCanonicalIndex, wrapXml, wrapXmlList } = require('./symbols');
const { QName } = require('./QName');
const { elementUri, attributeUri } = require('./nameuri');
const { getDefaultNamespace } = require('./settings');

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

const canonicalInRange = (s, length) => {
  if (!isCanonicalIndex(s)) return false;
  const bound = String(length);
  if (s.length !== bound.length) return s.length < bound.length;
  return s < bound;
};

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
  if (isCanonicalIndex(name)) {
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
  const walked = getDefaultNamespace();
  return { kind: 'child', localName: name, uri: walked.uri };
}

// Walk DOM nodes directly so non-matching nodes avoid Proxy allocation.
function collectDescendantsNode(node, key, out) {
  if (node.nodeType !== 1) return;
  if (key.kind === 'attr') {
    for (const attr of Array.from(node.attributes || [])) {
      if (attrMatches(attr, key.localName, key.uri)) out.push(wrapXml(attr));
    }
  }
  for (const child of Array.from(node.childNodes || [])) {
    if (key.kind === 'child' && childMatches(child, key.localName, key.uri)) {
      out.push(wrapXml(child));
    }
    if (child.nodeType === 1) collectDescendantsNode(child, key, out);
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
  const out = [];
  collectDescendantsNode(xml.domNode, descendantKey(name), out);
  return wrapXmlList(out);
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
  const key = descendantKey(name);
  const out = [];
  for (const item of list.toArray()) {
    if (item.nodeKind() !== 'element') continue;
    collectDescendantsNode(item.domNode, key, out);
  }
  return wrapXmlList(out);
}

function attributesNamed(xml, attributeName) {
  const node = xml.domNode;
  if (node.nodeType !== 1) return wrapXmlList([]);
  const out = [];
  for (const attr of Array.from(node.attributes || [])) {
    if (attrMatches(attr, attributeName, '')) out.push(wrapXml(attr));
  }
  return wrapXmlList(out);
}

/**
 * @ecma357 §13.4.4.4 XML.prototype.attribute (attributeName)
 * @proof dafny/Prototype.dfy#attribute
 * @proof-status proven
 * @oracle-test oracle/test/internal.test.js
 * @param {import('./XML').XML} xml
 * @param {string} attributeName
 * @returns {import('./XMLList').XMLList}
 */
function attributeByName(xml, attributeName) {
  if (typeof attributeName !== 'string') {
    throw new TypeError('E5X: attribute expects a string attribute name.');
  }
  return attributesNamed(xml, attributeName);
}

/**
 * @ecma357 §13.5.4.2 XMLList.prototype.attribute (attributeName)
 * @proof dafny/Internal.dfy#ListAttribute
 * @proof-status proven
 * @oracle-test oracle/test/internal.test.js
 * @param {import('./XMLList').XMLList} list
 * @param {string} attributeName
 * @returns {import('./XMLList').XMLList}
 */
function attributeList(list, attributeName) {
  if (typeof attributeName !== 'string') {
    throw new TypeError('E5X: attribute expects a string attribute name.');
  }
  const out = [];
  for (const item of list.toArray()) out.push(...attributesNamed(item, attributeName).toArray());
  return wrapXmlList(out);
}

/**
 * @ecma357 §13.4.4.6 XML.prototype.child (propertyName)
 * @proof dafny/Internal.dfy#ChildIndex
 * @proof-status proven
 * @oracle-test oracle/test/internal.test.js
 * @param {import('./XML').XML} xml
 * @param {string} propertyName
 * @returns {import('./XMLList').XMLList}
 */
function childByIndex(xml, propertyName) {
  if (!isCanonicalIndex(propertyName)) {
    throw new TypeError(
      'E5X: child accepts a canonical digit string ("0", "1", …). Other spellings are outside this method.'
    );
  }
  const kids = xml.children();
  if (!canonicalInRange(propertyName, kids.length())) return wrapXmlList([]);
  return kids._get(propertyName);
}

/**
 * @ecma357 §13.5.4.4 XMLList.prototype.child (propertyName)
 * @proof dafny/Internal.dfy#ChildIndexList
 * @proof-status proven
 * @oracle-test oracle/test/internal.test.js
 * @param {import('./XMLList').XMLList} list
 * @param {string} propertyName
 * @returns {import('./XMLList').XMLList}
 */
function childList(list, propertyName) {
  if (!isCanonicalIndex(propertyName)) {
    throw new TypeError(
      'E5X: child accepts a canonical digit string ("0", "1", …). Other spellings are outside this method.'
    );
  }
  const out = [];
  for (const item of list.toArray()) {
    const found = childByIndex(item, propertyName);
    if (found.length() > 0) out.push(...found.toArray());
  }
  return wrapXmlList(out);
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
  const node = xml.domNode;
  if (node.nodeType === 2) {
    return node.ownerElement ? wrapXml(node.ownerElement) : null;
  }
  const parent = node.parentNode;
  if (!parent || parent.nodeType !== 1) return null;
  return wrapXml(parent);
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

module.exports = {
  canonicalInRange,
  descendantsOf,
  descendantsList,
  attributeByName,
  attributeList,
  childByIndex,
  childList,
  childIndexOf,
  parentOfXml,
  parentOfList
};
