'use strict';

const { parsePropertyKey } = require('./XML');

/**
 * Item array. A symbol so the [[Get]] trap does not treat it as a property name.
 * @type {symbol}
 */
const LIST_ITEMS = Symbol('e5x.listItems');
const LIST_TARGET = Symbol('e5x.listTarget');
const LIST_PROP = Symbol('e5x.listProp');

const XMLLIST_MEMBERS = new Set([
  'length', 'item', 'children', 'attributes', 'elements', 'text', 'comments',
  'processingInstructions', 'hasComplexContent', 'hasSimpleContent',
  'descendants', 'attribute', 'child', 'parent', 'contains', 'copy',
  'hasOwnProperty', 'propertyIsEnumerable', 'filter', 'propertyNames',
  'appendChild',
  '_get', '_hasProperty', 'toString', 'toXMLString', 'valueOf', 'toArray', 'constructor'
]);

/**
 * Property trap for XMLList. String keys are [[Get]], [[Put]], and [[Delete]].
 * The item, target, and property slots stay host data.
 *
 * @ecma357 §9.2.1.1 XMLList.[[Get]](P), §9.2.1.2 [[Put]](P, V), §9.2.1.3 [[Delete]](P)
 * @proof dafny/E4XListPrototype.dfy#Get
 * @proof-status proven
 */
const xmlListProxyHandler = {
  get(target, prop, receiver) {
    if (prop === LIST_ITEMS || prop === LIST_TARGET || prop === LIST_PROP) return target[prop];
    if (prop === Symbol.toStringTag) return 'XMLList';
    if (prop === Symbol.iterator) return target[Symbol.iterator].bind(receiver);
    if (typeof prop === 'symbol') return undefined;
    if (XMLLIST_MEMBERS.has(prop)) {
      const value = Reflect.get(target, prop, receiver);
      return typeof value === 'function' ? value.bind(receiver) : value;
    }
    return target._get.call(receiver, prop);
  },
  set(target, prop, value) {
    if (prop === LIST_ITEMS || prop === LIST_TARGET || prop === LIST_PROP) {
      target[prop] = value;
      return true;
    }
    if (typeof prop !== 'string') {
      throw new TypeError('E5X: XMLList.[[Put]] expects a string property name (§9.2.1.2).');
    }
    require('./edit').putList(target, prop, value);
    return true;
  },
  deleteProperty(target, prop) {
    if (typeof prop !== 'string') {
      throw new TypeError('E5X: XMLList.[[Delete]] expects a string property name (§9.2.1.3).');
    }
    require('./edit').deleteList(target, prop);
    return true;
  }
};

/**
 * XMLList — ordered list of XML objects  (ECMA-357 §9.2, §13.5.4)
 *
 * DOM-backed reification of dafny/E4XListPrototype.dfy (E4XListPrototype module).
 *
 * Key distinction from XML methods: XMLList methods AGGREGATE across all items
 * via flatMap — e.g. xmlList.children() = concat of item.children() for all items.
 * This is what makes `xmlList.foo` return elements from ALL items, not just one.
 *
 * @proof dafny/E4XListPrototype.dfy#E4XListPrototype
 * @proof-status proven  (206 checks, 0 errors — see dafny:verify)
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
   * @proof-status axiomatized
   *   `type XMLList = seq<XMLNode>` is the abstract sequence. This object is
   *   that sequence plus the Proxy that dispatches [[Get]]. Lists produced by
   *   [[Get]] store [[TargetObject]] and [[TargetProperty]]. createList and the
   *   other builders pass no target. The string form is ToXMLListFromString.
   * @param {object|null} [target]
   * @param {object|null} [prop]
   */
  constructor(items = [], target = null, prop = null) {
    if (typeof items === 'string' || items === null) {
      const { listNodesFromString } = require('./fromString');
      const { XML } = require('./XML');
      const nodes = listNodesFromString(items === null ? '' : items);
      items = nodes.map((node) => new XML(node));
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
   * @oracle-test packages/runtime/test/edit.test.js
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

  // ===========================================================================
  // §13.5.4.14 — XMLList.prototype.length()
  // ===========================================================================
  /**
   * Returns the number of XML objects in this XMLList.
   *
   * @ecma357 §13.5.4.14 XMLList.prototype.length()
   * @proof dafny/E4XListPrototype.dfy#length
   *   function length(list: XMLList): nat ensures length(list) == |list| { |list| }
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
   * @proof-status axiomatized
   * @proof-gap `item(i)` is the single node inside `Get(NumericKey(i))`, or
   *   `null` when that list is empty. `Get` itself returns a list.
   * @param {number} i
   * @returns {import('./XML').XML|null}
   */
  item(i) { return this[LIST_ITEMS][i] ?? null; }

  // ===========================================================================
  // §13.5.4.4 — XMLList.prototype.children()
  // ===========================================================================
  /**
   * Returns an XMLList of all children of all items (flatMap).
   * No Attribute nodes are included (Lemma L_XL2).
   *
   * @ecma357 §13.5.4.4 XMLList.prototype.children()
   * @proof dafny/E4XListPrototype.dfy#children
   * @proof-status proven
   * @lemmas L_XL2 (ListChildrenNoAttributes)
   * @oracle-test oracle/test/list-prototype.test.js
   * @returns {XMLList}
   */
  children() {
    // x.children() is an XMLList. flatMap only flattens arrays, so take toArray().
    return new XMLList(this[LIST_ITEMS].flatMap(x => x.children().toArray()));
  }

  // ===========================================================================
  // §13.5.4.1 — XMLList.prototype.attributes()
  // ===========================================================================
  /**
   * Returns an XMLList of all attributes of all items (flatMap).
   * Every result node is an Attribute node (Lemma L_XL3).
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

  // ===========================================================================
  // §13.5.4.6 — XMLList.prototype.elements([name])
  // ===========================================================================
  /**
   * Returns an XMLList of matching element-children across all items.
   * Every result node is an Element node (Lemma L_XL4).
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

  // ===========================================================================
  // §13.5.4.19 — XMLList.prototype.text()
  // ===========================================================================
  /**
   * Returns an XMLList of text children across all items.
   * Every result node is a Text node (Lemma L_XL5).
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

  // ===========================================================================
  // §13.5.4.5 — XMLList.prototype.comments()
  // ===========================================================================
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

  // ===========================================================================
  // §13.5.4.17 — XMLList.prototype.processingInstructions([name])
  // ===========================================================================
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

  // ===========================================================================
  // §13.5.4.13 — XMLList.prototype.hasComplexContent()
  // ===========================================================================
  /**
   * Returns true when the list is a single complex XML value, or when a
   * longer list contains an element.
   *   |list| == 0 → false
   *   |list| == 1 → list[0].hasComplexContent()
   *   |list| >  1 → true iff some item is an element
   *
   * @ecma357 §13.5.4.13 XMLList.prototype.hasComplexContent()
   *   1. If length is 0, return false.
   *   2. If length is 1, return the item's hasComplexContent().
   *   3. If any item's [[Class]] is "element", return true.
   *   4. Return false.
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

  // ===========================================================================
  // §13.5.4.14 — XMLList.prototype.hasSimpleContent()
  // ===========================================================================
  /**
   * Returns true when the list is empty, a single simple XML value, or a
   * longer list that contains no element.
   *   |list| == 0 → true
   *   |list| == 1 → list[0].hasSimpleContent()
   *   |list| >  1 → true iff no item is an element
   *
   * @ecma357 §13.5.4.14 XMLList.prototype.hasSimpleContent()
   *   1. If length is not 0:
   *      a. If length is 1, return the item's hasSimpleContent().
   *      b. If any item's [[Class]] is "element", return false.
   *   2. Return true.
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
   * Descendants of the element items. The items themselves are not appended.
   * Name resolution matches XML.prototype.descendants.
   *
   * @ecma357 §13.5.4.10 XMLList.prototype.descendants ([name])
   * @proof dafny/Internal.dfy#ListDescendants
   * @proof-status proven
   * @oracle-test packages/runtime/test/navigate.test.js
   * @param {string|import('./QName').QName} [name]
   * @returns {XMLList}
   */
  descendants(name) {
    return require('./navigate').descendantsList(this, name);
  }

  /**
   * Attributes of each item, looked up by ToAttributeName.
   *
   * @ecma357 §13.5.4.2 XMLList.prototype.attribute (attributeName)
   * @proof dafny/Internal.dfy#ListAttribute
   * @proof-status proven
   * @oracle-test packages/runtime/test/navigate.test.js
   * @param {string} attributeName
   * @returns {XMLList}
   */
  attribute(attributeName) {
    return require('./navigate').attributeList(this, attributeName);
  }

  /**
   * child() of each item, appending only the non-empty results.
   *
   * @ecma357 §13.5.4.4 XMLList.prototype.child (propertyName)
   * @proof dafny/Internal.dfy#ChildIndexList
   * @proof-status proven
   * @oracle-test packages/runtime/test/navigate.test.js
   * @param {string} propertyName
   * @returns {XMLList}
   */
  child(propertyName) {
    return require('./navigate').childList(this, propertyName);
  }

  /**
   * The shared parent, null when every item has a null parent, or undefined
   * when the list is empty or the parents disagree.
   *
   * @ecma357 §13.5.4.17 XMLList.prototype.parent()
   * @proof dafny/Heap.dfy#ListParent
   * @proof-status proven
   * @oracle-test packages/runtime/test/navigate.test.js
   * @returns {import('./XML').XML|null|undefined}
   */
  parent() {
    return require('./navigate').parentOfList(this);
  }

  /**
   * True when some item contains `value`.
   *
   * @ecma357 §13.5.4.8 XMLList.prototype.contains (value)
   * @proof dafny/Internal.dfy#ListContains
   * @proof-status proven
   * @oracle-test packages/runtime/test/navigate.test.js
   * @param {string|import('./XML').XML|XMLList} value
   * @returns {boolean}
   */
  contains(value) {
    return require('./navigate').containsList(this, value);
  }

  /**
   * A deep copy of each item. Target properties are not stored.
   *
   * @ecma357 §13.5.4.9 XMLList.prototype.copy()
   * @proof dafny/Internal.dfy#CopyList
   * @proof-status proven
   * @oracle-test packages/runtime/test/navigate.test.js
   * @returns {XMLList}
   */
  copy() {
    return require('./navigate').copyXmlList(this);
  }

  /**
   * True when [[HasProperty]](P) holds.
   *
   * @ecma357 §13.5.4.12 XMLList.prototype.hasOwnProperty (P)
   * @proof dafny/Internal.dfy#HasOwnPropertyList
   * @proof-status proven
   * @oracle-test packages/runtime/test/navigate.test.js
   * @param {string} propertyName
   * @returns {boolean}
   */
  hasOwnProperty(propertyName) {
    return require('./navigate').hasOwnList(this, propertyName);
  }

  /**
   * True when `propertyName` is a canonical index inside this list.
   *
   * @ecma357 §13.5.4.19 XMLList.prototype.propertyIsEnumerable (P)
   * @proof dafny/Internal.dfy#PropertyIsEnumerableList
   * @proof-status proven
   * @oracle-test packages/runtime/test/navigate.test.js
   * @param {string} propertyName
   * @returns {boolean}
   */
  propertyIsEnumerable(propertyName) {
    return require('./navigate').enumerableList(this, propertyName);
  }

  /**
   * The items for which the test holds, in order. The test is one of the
   * four closed tests, or { child, equals } on each item.
   *
   * @ecma357 §11.2.4 XML filtering predicate operator
   * @proof dafny/Accessors.dfy#FilterAccessor
   * @proof-status proven
   * @oracle-test packages/runtime/test/navigate.test.js
   * @param {{ true: true } | { false: true } | { kind: string } | { localName: string } | { child: string, equals: string }} test
   * @returns {XMLList}
   */
  filter(test) {
    return require('./navigate').filterList(this, test);
  }

  /**
   * The for-in names "0" .. length-1. An empty list has no names.
   *
   * @ecma357 §12.2 The for-in Statement
   * @proof dafny/Statements.dfy#ForIn
   * @proof-status proven
   * @oracle-test packages/runtime/test/navigate.test.js
   * @returns {string[]}
   */
  propertyNames() {
    return require('./navigate').propertyNamesList(this);
  }

  // ===========================================================================
  // §9.2.1.1 — XMLList.[[Get]](P)
  // ===========================================================================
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
      // Numeric [[Get]] has no [[TargetObject]] and no [[TargetProperty]].
      const items = this[LIST_ITEMS];
      return new XMLList(parsed.index < items.length ? [items[parsed.index]] : []);
    }
    // Named / attr: aggregate element items. The result aims at this list.
    const items = [];
    for (const item of this[LIST_ITEMS]) {
      if (item.nodeKind() !== 'element') continue;
      items.push(...item._get(key).toArray());
    }
    const prop = { kind: parsed.kind, localName: parsed.localName, uri: null };
    return new XMLList(items, { kind: 'list', list: this }, prop);
  }

  // ===========================================================================
  // §9.2.1.6 — XMLList.[[HasProperty]](P)
  // ===========================================================================
  /**
   * Returns true iff [[Get]](key) is non-empty.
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
    return this._get(key).length() > 0;
  }

  // ===========================================================================
  // Object inspection
  // ===========================================================================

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
   *   `ForEach` in `Statements.dfy` is the §12.3 value sequence. The host loop
   *   walks that sequence; this iterator is not that statement.
   */
  [Symbol.iterator]() { return this[LIST_ITEMS][Symbol.iterator](); }

  /**
   * @ecma357 §13.5.4.21 XMLList.prototype.toString()
   *   Returns ToString(list) (§10.1.2). Simple content concatenates ToString
   *   of each item whose [[Class]] is not comment or processing-instruction.
   *   Otherwise each item is serialised with the subset ToXMLString and the
   *   strings are concatenated. Step 2 names ToXMLString(list) (§10.2.2);
   *   this method uses the same subset serialiser as XML toString.
   *   The printed steps write `x` for the parameter `list`.
   * @proof dafny/Internal.dfy#ToStringList
   * @proof-status proven
   * @oracle-test oracle/test/list-prototype.test.js
   * @returns {string}
   */
  toString() {
    const { toXMLString: serialiseNode } = require('./Serialise');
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
   * @oracle-test packages/runtime/test/pretty.test.js
   * @returns {string}
   */
  toXMLString() {
    const { toXMLStringList } = require('./specstring');
    const { settings } = require('./settings');
    const nodes = this[LIST_ITEMS].map(item => item.domNode);
    return toXMLStringList(nodes, [], settings());
  }

  /**
   * @ecma357 §13.5.4.23 XMLList.prototype.valueOf()
   *   1. Return list.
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

module.exports = { XMLList, LIST_ITEMS, LIST_TARGET, LIST_PROP };
