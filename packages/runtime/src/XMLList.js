'use strict';

const { parsePropertyKey } = require('./XML');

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
  /** @type {import('./XML').XML[]} */
  #items;

  /**
   * @param {import('./XML').XML[]} items — ordered array of XML objects
   */
  constructor(items = []) {
    if (!Array.isArray(items)) {
      throw new TypeError('E5X XMLList: constructor requires an array of XML objects');
    }
    this.#items = items;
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
  length() { return this.#items.length; }

  /**
   * Returns the XML object at index `i`, or `null` if out of bounds.
   * @param {number} i
   * @returns {import('./XML').XML|null}
   */
  item(i) { return this.#items[i] ?? null; }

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
    return new XMLList(this.#items.flatMap(x => x.children()));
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
    return new XMLList(this.#items.flatMap(x => x.attributes()));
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
    return new XMLList(this.#items.flatMap(x => x.elements(name)));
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
    return new XMLList(this.#items.flatMap(x => x.text()));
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
    return new XMLList(this.#items.flatMap(x => x.comments()));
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
    return new XMLList(this.#items.flatMap(x => x.processingInstructions(name)));
  }

  // ===========================================================================
  // §13.5.4.9 — XMLList.prototype.hasComplexContent()
  // ===========================================================================
  /**
   * Returns true if this XMLList has complex content:
   *   |list| == 0 → false
   *   |list| == 1 → list[0].hasComplexContent()
   *   |list| >  1 → true  (multiple items = complex)
   *
   * @ecma357 §13.5.4.9 XMLList.prototype.hasComplexContent()
   * @proof dafny/E4XListPrototype.dfy#hasComplexContent
   * @proof-status proven
   * @oracle-test oracle/test/list-prototype.test.js
   * @returns {boolean}
   */
  hasComplexContent() {
    if (this.#items.length === 0) return false;
    if (this.#items.length === 1) return this.#items[0].hasComplexContent();
    return true;
  }

  // ===========================================================================
  // §13.5.4.10 — XMLList.prototype.hasSimpleContent()
  // ===========================================================================
  /**
   * Returns true if this XMLList has simple content:
   *   |list| == 0 → true  (empty = vacuously simple)
   *   |list| == 1 → list[0].hasSimpleContent()
   *   |list| >  1 → false
   *
   * @ecma357 §13.5.4.10 XMLList.prototype.hasSimpleContent()
   * @proof dafny/E4XListPrototype.dfy#hasSimpleContent
   * @proof-status proven
   * @oracle-test oracle/test/list-prototype.test.js
   * @returns {boolean}
   */
  hasSimpleContent() {
    if (this.#items.length === 0) return true;
    if (this.#items.length === 1) return this.#items[0].hasSimpleContent();
    return false;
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
    switch (parsed.kind) {
      case 'numeric':
        // Numeric: return the item at that index (or empty list if OOB).
        return new XMLList(parsed.index < this.#items.length
          ? [this.#items[parsed.index]]
          : []);
      case 'attr':
      case 'child':
        // Named / attr: aggregate _get(key) across all items.
        return new XMLList(this.#items.flatMap(x => x._get(key)));
    }
    /* istanbul ignore next */
    return new XMLList([]);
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

  get [Symbol.toStringTag]() { return 'XMLList'; }

  [Symbol.iterator]() { return this.#items[Symbol.iterator](); }

  toString() {
    if (this.#items.length === 1) return this.#items[0].toString();
    return `[XMLList(${this.#items.length})]`;
  }

  /** Expose the raw XML[] array for oracle conformance tests. */
  toArray() { return [...this.#items]; }
}

module.exports = { XMLList };
