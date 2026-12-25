'use strict';

// Internal helpers for XML.js: read-only DOM queries, Proxy trap factory with
// bound-method caching, and index-based child mutation helpers.

const {
  DOM_NODE,
  IS_XML,
  isXml,
  wrapXml,
  wrapXmlList
} = require('./symbols');
const { parsePropertyKey } = require('./propkey');
const { ancestorOf } = require('./domops');
const { makeQName } = require('./QName');
const { elementUri, attributeUri } = require('./nameuri');
const { putXml, deleteXml } = require('./edit');

const XML_MEMBERS = new Set([
  'domNode', 'nodeKind', 'length', 'localName', 'name', 'children', 'attributes',
  'elements', 'text', 'comments', 'processingInstructions', 'hasComplexContent',
  'hasSimpleContent', 'valueOf', 'toXMLString', 'toString', '_get', '_hasProperty',
  'addNamespace', 'inScopeNamespaces', 'namespace', 'namespaceDeclarations',
  'removeNamespace', 'setLocalName', 'setName', 'setNamespace',
  'removeChildAt', 'insertChildAt', 'replaceChildAt',
  'appendChild', 'prependChild', 'insertChildBefore', 'insertChildAfter',
  'setChildren', 'replace',
  'descendants', 'attribute', 'child', 'childIndex', 'parent', 'contains', 'copy',
  'hasOwnProperty', 'propertyIsEnumerable', 'filter', 'propertyNames',
  'constructor'
]);

const boundXmlMethods = new WeakMap();

const getBoundXmlMethod = (receiver, prop, fn) => {
  let cache = boundXmlMethods.get(receiver);
  if (!cache) {
    cache = new Map();
    boundXmlMethods.set(receiver, cache);
  }
  let bound = cache.get(prop);
  if (!bound) {
    bound = fn.bind(receiver);
    cache.set(prop, bound);
  }
  return bound;
};

const xmlProxyHandler = {
  get(target, prop, receiver) {
    if (prop === IS_XML) return true;
    if (prop === DOM_NODE) return target[DOM_NODE];
    if (prop === Symbol.toStringTag) return 'XML';
    if (typeof prop === 'symbol') return undefined;
    if (XML_MEMBERS.has(prop)) {
      const value = Reflect.get(target, prop, receiver);
      return typeof value === 'function' ? getBoundXmlMethod(receiver, prop, value) : value;
    }
    return target._get.call(receiver, prop);
  },
  set(target, prop, value, receiver) {
    if (prop === DOM_NODE) {
      target[DOM_NODE] = value;
      return true;
    }
    if (typeof prop !== 'string') {
      throw new TypeError('E5X: [[Put]] expects a string property name (§9.1.1.2).');
    }
    putXml(receiver, prop, value);
    return true;
  },
  deleteProperty(target, prop) {
    if (typeof prop !== 'string') {
      throw new TypeError('E5X: [[Delete]] expects a string property name (§9.1.1.3).');
    }
    deleteXml(target, prop);
    return true;
  },
  has(target, prop) {
    if (prop === IS_XML || prop === DOM_NODE || prop === Symbol.toStringTag) return true;
    if (typeof prop === 'symbol') return false;
    if (XML_MEMBERS.has(prop)) return true;
    if (prop === '') return false;
    return target._hasProperty(prop);
  },
  ownKeys() {
    return ['0'];
  },
  getOwnPropertyDescriptor(target, prop) {
    if (prop === '0') {
      return {
        configurable: true,
        enumerable: true,
        writable: true,
        value: target._get('0')
      };
    }
    return Reflect.getOwnPropertyDescriptor(target, prop);
  }
};

const readLocalName = (node) => {
  switch (node.nodeType) {
    case 1:
    case 2:
      return node.localName;
    case 7:
      return node.target;
    case 3:
    case 4:
    case 8:
      return null;
    default:
      throw new TypeError(`E5X: cannot call localName() on nodeType ${node.nodeType}`);
  }
};

const readQName = (node) => {
  switch (node.nodeType) {
    case 1:
      return makeQName(elementUri(node), node.localName);
    case 2:
      return makeQName(attributeUri(node), node.localName);
    case 7:
      return makeQName(null, node.target);
    case 3:
    case 4:
    case 8:
      return null;
    default:
      throw new TypeError(`E5X: cannot call name() on nodeType ${node.nodeType}`);
  }
};

const readHasSimpleContent = (node) => {
  switch (node.nodeType) {
    case 2:
    case 3:
    case 4:
      return true;
    case 8:
    case 7:
      return false;
    case 1:
      return !Array.from(node.childNodes).some(c => c.nodeType === 1);
    default:
      throw new TypeError(`E5X: cannot call hasSimpleContent() on nodeType ${node.nodeType}`);
  }
};

const getPropertyImpl = (xml, node, key) => {
  const parsed = parsePropertyKey(key);
  switch (parsed.kind) {
    case 'numeric':
      return wrapXmlList(parsed.index === 0 ? [xml] : []);
    case 'attr': {
      const prop = { kind: 'attr', localName: parsed.localName, uri: null };
      const target = { kind: 'xml', xml };
      if (node.nodeType !== 1) return wrapXmlList([], target, prop);
      const attrs = node.attributes;
      if (parsed.localName === '*') {
        return wrapXmlList(Array.from(attrs).map(a => wrapXml(a)), target, prop);
      }
      const a = attrs.getNamedItem(parsed.localName);
      return wrapXmlList(a ? [wrapXml(a)] : [], target, prop);
    }
    case 'child': {
      const prop = { kind: 'child', localName: parsed.localName, uri: null };
      const target = { kind: 'xml', xml };
      if (node.nodeType !== 1) return wrapXmlList([], target, prop);
      const kids = Array.from(node.childNodes);
      if (parsed.localName === '*') {
        return wrapXmlList(kids.map(c => wrapXml(c)), target, prop);
      }
      return wrapXmlList(
        kids.filter(c => c.nodeType === 1 && c.localName === parsed.localName).map(c => wrapXml(c)),
        target,
        prop
      );
    }
    default:
      throw new Error(`E5X internal: unknown parsed key kind "${parsed.kind}"`);
  }
};

// Direct existence check matching Lemma L5 (HasProperty ⟺ |Get| > 0) without
// allocating intermediate XML / XMLList wrappers.
const hasPropertyImpl = (node, key) => {
  const parsed = parsePropertyKey(key);
  switch (parsed.kind) {
    case 'numeric':
      return parsed.index === 0;
    case 'attr': {
      if (node.nodeType !== 1) return false;
      const attrs = node.attributes;
      if (parsed.localName === '*') return attrs.length > 0;
      return attrs.getNamedItem(parsed.localName) !== null;
    }
    case 'child': {
      if (node.nodeType !== 1) return false;
      const kids = node.childNodes;
      if (parsed.localName === '*') return kids.length > 0;
      for (let i = 0; i < kids.length; i++) {
        if (kids[i].nodeType === 1 && kids[i].localName === parsed.localName) return true;
      }
      return false;
    }
    default:
      return false;
  }
};

const validateIndexedChild = (methodName, parentNode, child) => {
  if (parentNode.nodeType !== 1) {
    throw new TypeError(`E5X: ${methodName} requires an element.`);
  }
  if (!isXml(child)) {
    throw new TypeError(`E5X: ${methodName} requires an XML child.`);
  }
  const childNode = child.domNode;
  if (childNode.nodeType === 2) {
    throw new TypeError(`E5X: ${methodName} rejects attribute nodes.`);
  }
  if (childNode.parentNode !== null) {
    throw new TypeError(
      `E5X: ${methodName} requires a parentless node (parent == null). removeChildAt it first.`
    );
  }
  if (childNode === parentNode) {
    throw new TypeError(`E5X: ${methodName} rejects inserting a node as its own child.`);
  }
  // Enforce acyclicity explicitly; linkedom does not reject ancestor cycles.
  if (ancestorOf(childNode, parentNode)) {
    throw new DOMException(
      'E5X: inserting a node under itself or its descendant (Acyclic).',
      'HierarchyRequestError'
    );
  }
  return childNode;
};

module.exports = {
  xmlProxyHandler,
  readLocalName,
  readQName,
  readHasSimpleContent,
  getPropertyImpl,
  hasPropertyImpl,
  validateIndexedChild
};
