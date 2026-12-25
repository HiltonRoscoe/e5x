'use strict';

const {
  LIST_ITEMS,
  LIST_TARGET,
  LIST_PROP,
  IS_XMLLIST,
  isCanonicalIndex,
  registerXmlList,
  wrapXml
} = require('./symbols');
const { parsePropertyKey } = require('./propkey');
const { toXMLString: serialiseNode } = require('./Serialise');
const { toXMLStringList } = require('./specstring');
const { settings } = require('./settings');
const { listNodesFromString } = require('./fromString');
const nav = require('./navigate');
const { putList, deleteList } = require('./edit');

const XMLLIST_MEMBERS = new Set([
  'length', 'item', 'children', 'attributes', 'elements', 'text', 'comments',
  'processingInstructions', 'hasComplexContent', 'hasSimpleContent',
  'descendants', 'attribute', 'child', 'parent', 'contains', 'copy',
  'hasOwnProperty', 'propertyIsEnumerable', 'filter', 'propertyNames',
  'appendChild',
  '_get', '_hasProperty', 'toString', 'toXMLString', 'valueOf', 'toArray', 'constructor'
]);

const boundListMethods = new WeakMap();

function getBoundListMethod(receiver, prop, fn) {
  let cache = boundListMethods.get(receiver);
  if (!cache) {
    cache = new Map();
    boundListMethods.set(receiver, cache);
  }
  let bound = cache.get(prop);
  if (!bound) {
    bound = fn.bind(receiver);
    cache.set(prop, bound);
  }
  return bound;
}

/**
 * Property trap for XMLList. String keys are [[Get]], [[Put]], [[HasProperty]],
 * and [[Delete]]. The item, target, and property slots stay host data.
 *
 * @ecma357 §9.2.1.1 XMLList.[[Get]](P), §9.2.1.2 [[Put]](P, V), §9.2.1.3 [[Delete]](P)
 * @proof dafny/E4XListPrototype.dfy#Get
 * @proof-status proven
 */
const xmlListProxyHandler = {
  get(target, prop, receiver) {
    if (prop === IS_XMLLIST) return true;
    if (prop === LIST_ITEMS || prop === LIST_TARGET || prop === LIST_PROP) return target[prop];
    if (prop === Symbol.toStringTag) return 'XMLList';
    if (prop === Symbol.iterator) return getBoundListMethod(receiver, Symbol.iterator, target[Symbol.iterator]);
    if (typeof prop === 'symbol') return undefined;
    if (XMLLIST_MEMBERS.has(prop)) {
      const value = Reflect.get(target, prop, receiver);
      return typeof value === 'function' ? getBoundListMethod(receiver, prop, value) : value;
    }
    return target._get.call(receiver, prop);
  },
  set(target, prop, value, receiver) {
    if (prop === LIST_ITEMS || prop === LIST_TARGET || prop === LIST_PROP) {
      target[prop] = value;
      return true;
    }
    if (typeof prop !== 'string') {
      throw new TypeError('E5X: XMLList.[[Put]] expects a string property name (§9.2.1.2).');
    }
    putList(receiver, prop, value);
    return true;
  },
  deleteProperty(target, prop) {
    if (typeof prop !== 'string') {
      throw new TypeError('E5X: XMLList.[[Delete]] expects a string property name (§9.2.1.3).');
    }
    deleteList(target, prop);
    return true;
  },
  has(target, prop) {
    if (prop === IS_XMLLIST || prop === LIST_ITEMS || prop === LIST_TARGET || prop === LIST_PROP ||
        prop === Symbol.toStringTag || prop === Symbol.iterator) {
      return true;
    }
    if (typeof prop === 'symbol') return false;
    if (XMLLIST_MEMBERS.has(prop)) return true;
    if (prop === '') return false;
    return target._hasProperty(prop);
  },
  ownKeys(target) {
    return target[LIST_ITEMS].map((_, i) => String(i));
  },
  getOwnPropertyDescriptor(target, prop) {
    if (typeof prop === 'string' && isCanonicalIndex(prop)) {
      const idx = Number(prop);
      if (idx < target[LIST_ITEMS].length) {
        return {
          configurable: true,
          enumerable: true,
          writable: true,
          value: target._get(prop)
        };
      }
    }
    return Reflect.getOwnPropertyDescriptor(target, prop);
  }
};

/**
 * XMLList — ordered list of XML objects  (ECMA-357 §9.2, §13.5.4)
 *
 * DOM-backed reification of dafny/E4XListPrototype.dfy (E4XListPrototype module).
 *
 * @proof dafny/E4XListPrototype.dfy#E4XListPrototype
 * @proof-status proven
 */
class XMLList {
  /**
   * An array is the sequence itself. A string is §13.5.1 ToXMLListFromString.
   * null is the empty string, which is an empty list. Boolean, Number, and
   * ordinary objects throw.
   *
   * @param {import('./XML').XML[]|string|null|undefined} items
   *
   * @ecma357 §9.2 The XMLList Type
   * @proof dafny/Types.dfy#XMLList
   * @proof-status proven
   * @oracle-test oracle/test/list-prototype.test.js
   * @param {object|null} [target]
   * @param {object|null} [prop]
   */
  constructor(items = [], target = null, prop = null) {
    if (typeof items === 'string' || items === null) {
      const nodes = listNodesFromString(items === null ? '' : items);
      items = nodes.map((node) => wrapXml(node));
    }
    if (!Array.isArray(items)) {
      throw new TypeError('E5X: XMLList constructor expects an array of XML objects or a string.');
    }
    this[LIST_ITEMS] = items;
    this[LIST_TARGET] = target;
    this[LIST_PROP] = prop;
    return new Proxy(this, xmlListProxyHandler);
  }

  /**
   * When this list holds one element, append the child to that element.
   * Any other list is returned unchanged.
   *
   * @ecma357 §13.4.4.3 XML.prototype.appendChild (child)
   * @proof dafny/HeapMut.dfy#AppendChild
   * @proof-status proven
   * @oracle-test oracle/test/phase3.test.js
   * @param {string|import('./XML').XML|XMLList} child
   * @returns {import('./XML').XML|XMLList}
   */
  appendChild(child) {
    const items = this[LIST_ITEMS];
    if (items.length === 1 && items[0].nodeKind() === 'element') {
      return items[0].appendChild(child);
    }
    return this;
  }

  /**
   * Returns the number of XML objects in this XMLList.
   *
   * @ecma357 §13.5.4.14 XMLList.prototype.length()
   * @proof dafny/E4XListPrototype.dfy#length
   * @proof-status proven
   * @lemmas L_XL1 (ListLengthIsSize)
   * @oracle-test oracle/test/list-prototype.test.js
   * @returns {number}
   */
  length() { return this[LIST_ITEMS].length; }

  /**
   * Returns the XML object at index `i`, or `null` if out of bounds.
   *
   * @ecma357 §9.2.1.1 XMLList.[[Get]](P) numeric case
   * @proof dafny/E4XListPrototype.dfy#Get
   * @proof-status proven
   * @oracle-test oracle/test/list-prototype.test.js
   * @param {number} i
   * @returns {import('./XML').XML|null}
   */
  item(i) { return this[LIST_ITEMS][i] ?? null; }

  /**
   * Returns an XMLList of all children of all items (flatMap).
   *
   * @ecma357 §13.5.4.4 XMLList.prototype.children()
   * @proof dafny/E4XListPrototype.dfy#children
   * @proof-status proven
   * @lemmas L_XL2 (ListChildrenNoAttributes)
   * @oracle-test oracle/test/list-prototype.test.js
   * @returns {XMLList}
   */
  children() {
    return new XMLList(this[LIST_ITEMS].flatMap(x => x.children().toArray()));
  }

  /**
   * Returns an XMLList of all attributes of all items (flatMap).
   *
   * @ecma357 §13.5.4.1 XMLList.prototype.attributes()
   * @proof dafny/E4XListPrototype.dfy#attributes
   * @proof-status proven
   * @lemmas L_XL3 (ListAttributesAllAttrs)
   * @oracle-test oracle/test/list-prototype.test.js
   * @returns {XMLList}
   */
  attributes() {
    return new XMLList(this[LIST_ITEMS].flatMap(x => x.attributes().toArray()));
  }

  /**
   * Returns an XMLList of matching element-children across all items.
   *
   * @ecma357 §13.5.4.6 XMLList.prototype.elements([name])
   * @proof dafny/E4XListPrototype.dfy#elements
   * @proof-status proven
   * @lemmas L_XL4 (ListElementsAllElements)
   * @oracle-test oracle/test/list-prototype.test.js
   * @param {string} [name="*"]
   * @returns {XMLList}
   */
  elements(name = '*') {
    return new XMLList(this[LIST_ITEMS].flatMap(x => x.elements(name).toArray()));
  }

  /**
   * Returns an XMLList of text children across all items.
   *
   * @ecma357 §13.5.4.19 XMLList.prototype.text()
   * @proof dafny/E4XListPrototype.dfy#text
   * @proof-status proven
   * @lemmas L_XL5 (ListTextAllText)
   * @oracle-test oracle/test/list-prototype.test.js
   * @returns {XMLList}
   */
  text() {
    return new XMLList(this[LIST_ITEMS].flatMap(x => x.text().toArray()));
  }

  /**
   * Returns an XMLList of comment children across all items.
   *
   * @ecma357 §13.5.4.5 XMLList.prototype.comments()
   * @proof dafny/E4XListPrototype.dfy#comments
   * @proof-status proven
   * @lemmas L_XL6 (ListCommentsAllComments)
   * @oracle-test oracle/test/list-prototype.test.js
   * @returns {XMLList}
   */
  comments() {
    return new XMLList(this[LIST_ITEMS].flatMap(x => x.comments().toArray()));
  }

  /**
   * Returns an XMLList of PI children across all items.
   *
   * @ecma357 §13.5.4.17 XMLList.prototype.processingInstructions([name])
   * @proof dafny/E4XListPrototype.dfy#processingInstructions
   * @proof-status proven
   * @lemmas L_XL7 (ListPIsAllPIs)
   * @oracle-test oracle/test/list-prototype.test.js
   * @param {string} [name="*"]
   * @returns {XMLList}
   */
  processingInstructions(name = '*') {
    return new XMLList(this[LIST_ITEMS].flatMap(x => x.processingInstructions(name).toArray()));
  }

  /**
   * @ecma357 §13.5.4.13 XMLList.prototype.hasComplexContent()
   * @proof dafny/E4XListPrototype.dfy#hasComplexContent
   * @proof-status proven
   * @oracle-test oracle/test/list-prototype.test.js
   * @returns {boolean}
   */
  hasComplexContent() {
    const items = this[LIST_ITEMS];
    if (items.length === 0) return false;
    if (items.length === 1) return items[0].hasComplexContent();
    return items.some(item => item.nodeKind() === 'element');
  }

  /**
   * @ecma357 §13.5.4.14 XMLList.prototype.hasSimpleContent()
   * @proof dafny/E4XListPrototype.dfy#hasSimpleContent
   * @proof-status proven
   * @oracle-test oracle/test/list-prototype.test.js
   * @returns {boolean}
   */
  hasSimpleContent() {
    const items = this[LIST_ITEMS];
    if (items.length === 0) return true;
    if (items.length === 1) return items[0].hasSimpleContent();
    return !items.some(item => item.nodeKind() === 'element');
  }

  /**
   * @ecma357 §13.5.4.10 XMLList.prototype.descendants ([name])
   * @proof dafny/Internal.dfy#ListDescendants
   * @proof-status proven
   * @oracle-test oracle/test/internal.test.js
   * @param {string|import('./QName').QName} [name]
   * @returns {XMLList}
   */
  descendants(name) {
    return nav.descendantsList(this, name);
  }

  /**
   * @ecma357 §13.5.4.2 XMLList.prototype.attribute (attributeName)
   * @proof dafny/Internal.dfy#ListAttribute
   * @proof-status proven
   * @oracle-test oracle/test/internal.test.js
   * @param {string} attributeName
   * @returns {XMLList}
   */
  attribute(attributeName) {
    return nav.attributeList(this, attributeName);
  }

  /**
   * @ecma357 §13.5.4.4 XMLList.prototype.child (propertyName)
   * @proof dafny/Internal.dfy#ChildIndexList
   * @proof-status proven
   * @oracle-test oracle/test/internal.test.js
   * @param {string} propertyName
   * @returns {XMLList}
   */
  child(propertyName) {
    return nav.childList(this, propertyName);
  }

  /**
   * @ecma357 §13.5.4.17 XMLList.prototype.parent()
   * @proof dafny/Heap.dfy#ListParent
   * @proof-status proven
   * @oracle-test oracle/test/phase3.test.js
   * @returns {import('./XML').XML|null|undefined}
   */
  parent() {
    return nav.parentOfList(this);
  }

  /**
   * @ecma357 §13.5.4.8 XMLList.prototype.contains (value)
   * @proof dafny/Internal.dfy#ListContains
   * @proof-status proven
   * @oracle-test oracle/test/internal.test.js
   * @param {string|import('./XML').XML|XMLList} value
   * @returns {boolean}
   */
  contains(value) {
    return nav.containsList(this, value);
  }

  /**
   * @ecma357 §13.5.4.9 XMLList.prototype.copy()
   * @proof dafny/Internal.dfy#CopyList
   * @proof-status proven
   * @oracle-test oracle/test/internal.test.js
   * @returns {XMLList}
   */
  copy() {
    return nav.copyXmlList(this);
  }

  /**
   * @ecma357 §13.5.4.12 XMLList.prototype.hasOwnProperty (P)
   * @proof dafny/Internal.dfy#HasOwnPropertyList
   * @proof-status proven
   * @oracle-test oracle/test/internal.test.js
   * @param {string} propertyName
   * @returns {boolean}
   */
  hasOwnProperty(propertyName) {
    return nav.hasOwnList(this, propertyName);
  }

  /**
   * @ecma357 §13.5.4.19 XMLList.prototype.propertyIsEnumerable (P)
   * @proof dafny/Internal.dfy#PropertyIsEnumerableList
   * @proof-status proven
   * @oracle-test oracle/test/internal.test.js
   * @param {string} propertyName
   * @returns {boolean}
   */
  propertyIsEnumerable(propertyName) {
    return nav.enumerableList(this, propertyName);
  }

  /**
   * @ecma357 §11.2.4 XML filtering predicate operator
   * @proof dafny/Accessors.dfy#FilterAccessor
   * @proof-status proven
   * @oracle-test oracle/test/internal.test.js
   * @param {{ true: true } | { false: true } | { kind: string } | { localName: string } | { child: string, equals: string }} test
   * @returns {XMLList}
   */
  filter(test) {
    return nav.filterList(this, test);
  }

  /**
   * @ecma357 §12.2 The for-in Statement
   * @proof dafny/Statements.dfy#ForIn
   * @proof-status proven
   * @oracle-test oracle/test/internal.test.js
   * @returns {string[]}
   */
  propertyNames() {
    return nav.propertyNamesList(this);
  }

  /**
   * XMLList [[Get]]: numeric keys index the list directly;
   * named/attribute keys aggregate across all items.
   *
   * @ecma357 §9.2.1.1 XMLList.[[Get]](P)
   * @proof dafny/E4XListPrototype.dfy#Get
   * @proof-status proven
   * @lemmas L_XL9 (ListHasPropertyIffGetNonEmpty)
   * @oracle-test oracle/test/list-prototype.test.js
   * @param {string} key
   * @returns {XMLList}
   */
  _get(key) {
    const parsed = parsePropertyKey(key);
    if (parsed.kind === 'numeric') {
      const items = this[LIST_ITEMS];
      return new XMLList(parsed.index < items.length ? [items[parsed.index]] : []);
    }
    const items = [];
    for (const item of this[LIST_ITEMS]) {
      if (item.nodeKind() !== 'element') continue;
      items.push(...item._get(key).toArray());
    }
    const prop = { kind: parsed.kind, localName: parsed.localName, uri: null };
    return new XMLList(items, { kind: 'list', list: this }, prop);
  }

  /**
   * Returns true iff [[Get]](key) is non-empty, without materializing an XMLList.
   *
   * @ecma357 §9.2.1.6 XMLList.[[HasProperty]](P)
   * @proof dafny/E4XListPrototype.dfy#HasProperty
   * @proof-status proven
   * @lemmas L_XL9 (HasProperty ⟺ |Get| > 0)
   * @oracle-test oracle/test/list-prototype.test.js
   * @param {string} key
   * @returns {boolean}
   */
  _hasProperty(key) {
    const parsed = parsePropertyKey(key);
    const items = this[LIST_ITEMS];
    if (parsed.kind === 'numeric') {
      return parsed.index < items.length;
    }
    for (const item of items) {
      if (item.nodeKind() === 'element' && item._hasProperty(key)) return true;
    }
    return false;
  }

  /**
   * @proof dafny/Types.dfy#XMLList
   * @proof-status out-of-scope
   *   `Symbol.toStringTag` is an ECMAScript inspection hook, not an ECMA-357 operation.
   */
  get [Symbol.toStringTag]() { return 'XMLList'; }

  /**
   * @proof dafny/Types.dfy#XMLList
   * @proof-status out-of-scope
   *   Iteration walks this list in order. It is an ECMAScript inspection hook.
   */
  [Symbol.iterator]() { return this[LIST_ITEMS][Symbol.iterator](); }

  /**
   * @ecma357 §13.5.4.21 XMLList.prototype.toString()
   * @proof dafny/Internal.dfy#ToStringList
   * @proof-status proven
   * @oracle-test oracle/test/list-prototype.test.js
   * @returns {string}
   */
  toString() {
    const items = this[LIST_ITEMS];
    if (this.hasSimpleContent()) {
      let s = '';
      for (const item of items) {
        const kind = item.nodeKind();
        if (kind === 'comment' || kind === 'processing-instruction') continue;
        s += item.toString();
      }
      return s;
    }
    let s = '';
    for (const item of items) s += serialiseNode(item.domNode);
    return s;
  }

  /**
   * @ecma357 §13.5.4.22 XMLList.prototype.toXMLString()
   * @proof dafny/Serialise.dfy#ToXMLStringList
   * @proof-status proven
   * @oracle-test oracle/test/toxmlstring-spec.test.js
   * @returns {string}
   */
  toXMLString() {
    const nodes = this[LIST_ITEMS].map(item => item.domNode);
    return toXMLStringList(nodes, [], settings());
  }

  /**
   * @ecma357 §13.5.4.23 XMLList.prototype.valueOf()
   * @proof dafny/E4XListPrototype.dfy#valueOf
   * @proof-status proven
   * @oracle-test oracle/test/list-prototype.test.js
   * @returns {XMLList}
   */
  valueOf() {
    return this;
  }

  /**
   * Copy of the underlying sequence, for oracle tests.
   *
   * @proof dafny/Types.dfy#XMLList
   * @proof-status out-of-scope
   *   Not an ECMA-357 operation.
   * @returns {import('./XML').XML[]}
   */
  toArray() { return [...this[LIST_ITEMS]]; }
}

Object.defineProperty(XMLList.prototype, IS_XMLLIST, { value: true });
registerXmlList(XMLList);

module.exports = { XMLList, LIST_ITEMS, LIST_TARGET, LIST_PROP };
