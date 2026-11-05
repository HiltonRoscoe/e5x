'use strict';

const { QName } = require('./QName');
const { escapeText, escapeAttr, toXMLString: serialiseNode } = require('./Serialise');

/**
 * XML — thin mutable wrapper over a DOM Node.
 *
 * Architecture (from DESIGN.md):
 *   - Dafny spec: immutable `XMLNode` algebraic datatype (dafny/Types.dfy)
 *   - DOM backing: a live DOM `Node` reference
 *   - This class is the "concrete refinement" in the sense of TRACEABILITY.md §2.2:
 *     every method preserves the postconditions proved about the abstract XMLNode.
 *
 * DOM nodeType → E4X [[Class]] mapping:
 *   1  ELEMENT_NODE                → "element"
 *   2  ATTRIBUTE_NODE              → "attribute"
 *   3  TEXT_NODE                   → "text"
 *   4  CDATA_SECTION_NODE          → "text"  (E4X §9.1 has no CDATA class; treat as text)
 *   7  PROCESSING_INSTRUCTION_NODE → "processing-instruction"
 *   8  COMMENT_NODE                → "comment"
 *
 * Dafny WellFormed structural constraints enforced by DOM backing:
 *   - Non-element nodes have no child nodes  (childNodes is empty; attributes is null)
 *   - Only element nodes have attributes     (node.attributes is null for non-elements)
 *   - Attribute nodes are never in childNodes (DOM spec; no Attr in childNodes)
 */

/** @type {Map<number, string>} DOM nodeType → E4X [[Class]] string */
const DOM_NODE_KIND = new Map([
  [1, 'element'],
  [2, 'attribute'],
  [3, 'text'],
  [4, 'text'],          // CDATA_SECTION_NODE — mapped to text (E4X §9.1)
  [7, 'processing-instruction'],
  [8, 'comment']
]);

/** Valid E4X [[Class]] strings — corresponds to Dafny `NodeKind` datatype variants. */
const VALID_NODE_KINDS = new Set(DOM_NODE_KIND.values());

/**
 * Map a DOM `nodeType` integer to an E4X [[Class]] string.
 * Throws for unsupported node types (Document, DocumentFragment, etc.)
 * which are outside the E4X data model (§9.1).
 *
 * @param {Node} node — any DOM node
 * @returns {string}
 */
function domNodeKind(node) {
  const kind = DOM_NODE_KIND.get(node.nodeType);
  if (kind === undefined) {
    throw new TypeError(
      `E5X: DOM nodeType ${node.nodeType} has no E4X [[Class]] mapping. ` +
      `E4X §9.1 defines five node kinds: element, attribute, text, comment, processing-instruction.`
    );
  }
  return kind;
}

// =============================================================================
// ParsePropertyKey — DOM-side implementation of Types.dfy#ParsePropertyKey
// =============================================================================

/**
 * Classify a raw property string key into a parsed form understood by [[Get]] / [[HasProperty]].
 *
 * @proof dafny/Types.dfy#ParsePropertyKey
 *   Dafny spec (verbatim):
 *     function ParsePropertyKey(p: string): XMLPropertyKey
 *       requires p != ""
 *     { if IsNonNegativeIntString(p) then NumericKey(ParseNat(p))
 *       else if p == "@*"            then AttrQuery("*", None)
 *       else if p[0] == '@'          then AttrQuery(p[1..], None)
 *       else if p == "*"             then ChildQuery("*", None)
 *       else                              ChildQuery(p, None) }
 *
 * @proof-status proven
 *   ParsePropertyKey is part of the 71 verified checks in Types.dfy.
 *
 * @returns {{ kind: 'numeric', index: number }
 *          | { kind: 'attr',  localName: string }
 *          | { kind: 'child', localName: string }}
 */
function parsePropertyKey(p) {
  if (typeof p !== 'string' || p === '') {
    throw new TypeError('E5X: property key must be a non-empty string');
  }
  // IsNonNegativeIntString: all digits, no leading zeros (except "0" itself).
  if (/^(0|[1-9]\d*)$/.test(p)) {
    return { kind: 'numeric', index: Number(p) };
  }
  if (p === '@*') {
    return { kind: 'attr', localName: '*' };
  }
  if (p[0] === '@') {
    return { kind: 'attr', localName: p.slice(1) };
  }
  if (p === '*') {
    return { kind: 'child', localName: '*' };
  }
  return { kind: 'child', localName: p };
}

// =============================================================================
// XML class
// =============================================================================

class XML {
  /** @type {Node} */
  #node;

  /**
   * Wraps a DOM node as an E4X XML object.
   * @param {Node} node
   */
  constructor(node) {
    if (!node || typeof node.nodeType !== 'number') {
      throw new TypeError('E5X XML: constructor requires a DOM Node.');
    }
    this.#node = node;
  }

  /** The underlying DOM node (read-only). */
  get domNode() { return this.#node; }

  // ===========================================================================
  // §13.4.4.25 — XML.prototype.nodeKind()
  // ===========================================================================
  /**
   * Returns the [[Class]] of this XML object as a string.
   *
   * @ecma357 §13.4.4.25 XML.prototype.nodeKind()
   * @proof dafny/Prototype.dfy#nodeKind
   * @proof-status proven
   * @lemmas L2 (NodeKindStringInRange)
   * @oracle-test oracle/test/nodeKind.test.js
   * @returns {"element"|"attribute"|"text"|"comment"|"processing-instruction"}
   */
  nodeKind() {
    return domNodeKind(this.#node);
  }

  // ===========================================================================
  // §13.4.4.20 — XML.prototype.length()
  // ===========================================================================
  /**
   * Returns 1 for all XML objects.
   *
   * @ecma357 §13.4.4.20 XML.prototype.length()
   *   "The length method always returns the integer 1 for XML objects.
   *    This treatment intentionally blurs the distinction between a single XML
   *    object and an XMLList containing only one value."
   *
   * @proof dafny/Prototype.dfy#length
   *   function length(x: XMLNode): nat
   *     ensures length(x) == 1
   *   { 1 }
   *
   * @proof-status proven
   * @lemmas L1 (LengthAlwaysOne)
   * @oracle-test oracle/test/prototype.test.js
   * @returns {1}
   */
  length() {
    return 1;
  }

  // ===========================================================================
  // §13.4.4.21 — XML.prototype.localName()
  // ===========================================================================
  /**
   * Returns the local part of the node's name, or `null` when [[Name]] is null.
   *
   * @ecma357 §13.4.4.21 XML.prototype.localName()
   *   "Return the [[Name]] property of this XML object."
   *   (The spec returns the QName; for XML with no name it returns null.)
   *
   * @proof dafny/Prototype.dfy#localName
   *   function localName(x: XMLNode): Option<string> {
   *     match x.name
   *     case None    => None
   *     case Some(q) => Some(q.localName)
   *   }
   *   DOM refinement:
   *     Element/Attribute   → node.localName    (DOM NCName)
   *     ProcessingInstruction → node.target     (PI target = [[Name]].localName per §9.1)
   *     Text/Comment        → null              (no [[Name]])
   *
   * @proof-status proven
   * @oracle-test oracle/test/prototype.test.js
   * @returns {string|null}
   */
  localName() {
    switch (this.#node.nodeType) {
      case 1: // Element
      case 2: // Attribute
        return this.#node.localName;
      case 7: // ProcessingInstruction — target is the [[Name]].localName (§9.1)
        return this.#node.target;
      case 3: // Text
      case 4: // CDATA → text
      case 8: // Comment
        return null;
      default:
        throw new TypeError(`E5X: cannot call localName() on nodeType ${this.#node.nodeType}`);
    }
  }

  // ===========================================================================
  // §13.4.4.22 — XML.prototype.name()
  // ===========================================================================
  /**
   * Returns the full QName of the node, or `null` when [[Name]] is null.
   *
   * @ecma357 §13.4.4.22 XML.prototype.name()
   *   "Return the [[Name]] property of this XML object."
   *
   * @proof dafny/Prototype.dfy#name
   *   function name(x: XMLNode): Option<QName> { x.name }
   *   DOM refinement:
   *     Element   → new QName(node.namespaceURI || null, node.localName)
   *     Attribute → new QName(node.namespaceURI || null, node.localName)
   *     PI        → new QName(null, node.target)   (PIs have no namespace per §9.1)
   *     Text/Comment → null
   *
   * @proof-status proven
   * @oracle-test oracle/test/prototype.test.js
   * @returns {QName|null}
   */
  name() {
    switch (this.#node.nodeType) {
      case 1: // Element
      case 2: // Attribute
        return new QName(this.#node.namespaceURI || null, this.#node.localName);
      case 7: // ProcessingInstruction — no namespace, target = localName
        return new QName(null, this.#node.target);
      case 3: // Text
      case 4: // CDATA → text
      case 8: // Comment
        return null;
      default:
        throw new TypeError(`E5X: cannot call name() on nodeType ${this.#node.nodeType}`);
    }
  }

  // ===========================================================================
  // §13.4.4.8 — XML.prototype.children()
  // ===========================================================================
  /**
   * Returns an XMLList of all child nodes (element, text, comment, PI).
   * Attribute nodes are never included (they live in a separate namespace per §9.1).
   *
   * @ecma357 §13.4.4.8 XML.prototype.children()
   *   "Return the results of calling the [[Get]] method of x with argument '*'"
   *
   * @proof dafny/Prototype.dfy#children
   *   function children(x: XMLNode): XMLList
   *     requires WellFormed(x)
   *     ensures children(x) == x.children
   *     ensures forall i | 0 <= i < |children(x)| :: children(x)[i].kind != Attribute
   *
   * @proof-status proven
   * @lemmas L11 (ChildrenAreNotAttributes), L15 (GetWildcardNoneIsChildren)
   * @oracle-test oracle/test/prototype.test.js
   * @returns {XML[]}  XMLList — ordered sequence of XML objects, no Attribute nodes.
   */
  children() {
    // Non-element nodes are WellFormed with empty children (§9.1 / Types.dfy).
    if (this.#node.nodeType !== 1) return [];
    return Array.from(this.#node.childNodes).map(c => new XML(c));
  }

  // ===========================================================================
  // §13.4.4.5 — XML.prototype.attributes()
  // ===========================================================================
  /**
   * Returns an XMLList of all attribute nodes of this element.
   *
   * @ecma357 §13.4.4.5 XML.prototype.attributes()
   *   "Return the result of calling the [[Get]] method of x with argument ToAttributeName('*')"
   *
   * @proof dafny/Prototype.dfy#attributes
   *   function attributes(x: XMLNode): XMLList
   *     requires WellFormed(x)
   *     ensures attributes(x) == x.attributes
   *     ensures forall i | 0 <= i < |attributes(x)| :: attributes(x)[i].kind == Attribute
   *
   * @proof-status proven
   * @lemmas L12 (AttributesAreAllAttributes)
   * @oracle-test oracle/test/prototype.test.js
   * @returns {XML[]}  XMLList — all entries are Attribute nodes.
   */
  attributes() {
    // Non-element nodes have no attributes per WellFormed (Types.dfy).
    // DOM: node.attributes is null for non-Element nodes.
    if (this.#node.nodeType !== 1) return [];
    return Array.from(this.#node.attributes).map(a => new XML(a));
  }

  // ===========================================================================
  // §13.4.4.13 — XML.prototype.elements([name])
  // ===========================================================================
  /**
   * Returns an XMLList of element children whose localName matches `name`.
   * When `name` is "*" (the default), returns ALL element children.
   *
   * Note: elements("*") ≠ children() when x has non-element children (text, comment, PI).
   *
   * @ecma357 §13.4.4.13 XML.prototype.elements([name])
   *   "Returns an XMLList containing all the children of this XML object that
   *    are XML elements with the given name."
   *
   * @proof dafny/Prototype.dfy#elements
   *   function elements(x: XMLNode, localName: string): XMLList
   *     requires WellFormed(x)
   *     ensures forall i | 0 <= i < |elements(x, localName)| :: elements(x, localName)[i].kind == Element
   *     ensures |elements(x, localName)| <= |x.children|
   *   DOM refinement:
   *     "*" → all childNodes with nodeType === 1
   *     "foo" → childNodes with nodeType === 1 AND localName === "foo"
   *
   * @proof-status proven
   * @lemmas L7 (GetNamedQueryReturnsElements), L10 (ElementsSubsetOfChildren)
   * @oracle-test oracle/test/prototype.test.js
   * @param {string} [name="*"]
   * @returns {XML[]}  XMLList — all entries are Element nodes.
   */
  elements(name = '*') {
    if (this.#node.nodeType !== 1) return [];
    const kids = Array.from(this.#node.childNodes);
    if (name === '*') {
      return kids.filter(c => c.nodeType === 1).map(c => new XML(c));
    }
    return kids.filter(c => c.nodeType === 1 && c.localName === name).map(c => new XML(c));
  }

  // ===========================================================================
  // §13.4.4.37 — XML.prototype.text()
  // ===========================================================================
  /**
   * Returns an XMLList of Text child nodes (nodeType 3 and 4/CDATA, both map to E4X "text").
   *
   * @ecma357 §13.4.4.37 XML.prototype.text()
   *   "Returns an XMLList containing all XML properties of this XML object
   *    that represent XML text nodes."
   *
   * @proof dafny/Prototype.dfy#text
   *   function text(x: XMLNode): XMLList
   *     requires WellFormed(x)
   *     ensures forall i | 0 <= i < |text(x)| :: text(x)[i].kind == Text
   *     ensures |text(x)| <= |x.children|
   *     ensures text(x) == FilterByKind(x.children, Text)
   *
   * @proof-status proven
   * @lemmas L8 (TextSubsetOfChildren)
   * @oracle-test oracle/test/prototype.test.js
   * @returns {XML[]}  XMLList — all entries are Text nodes.
   */
  text() {
    if (this.#node.nodeType !== 1) return [];
    return Array.from(this.#node.childNodes)
      .filter(c => c.nodeType === 3 || c.nodeType === 4)
      .map(c => new XML(c));
  }

  // ===========================================================================
  // §13.4.4.9 — XML.prototype.comments()
  // ===========================================================================
  /**
   * Returns an XMLList of Comment child nodes.
   *
   * @ecma357 §13.4.4.9 XML.prototype.comments()
   *   "Returns an XMLList containing all the children of this XML object
   *    that are XML comments."
   *
   * @proof dafny/Prototype.dfy#comments
   *   function comments(x: XMLNode): XMLList
   *     requires WellFormed(x)
   *     ensures forall i | 0 <= i < |comments(x)| :: comments(x)[i].kind == Comment
   *     ensures |comments(x)| <= |x.children|
   *     ensures comments(x) == FilterByKind(x.children, Comment)
   *
   * @proof-status proven
   * @lemmas L9 (CommentsSubsetOfChildren)
   * @oracle-test oracle/test/prototype.test.js
   * @returns {XML[]}  XMLList — all entries are Comment nodes.
   */
  comments() {
    if (this.#node.nodeType !== 1) return [];
    return Array.from(this.#node.childNodes)
      .filter(c => c.nodeType === 8)
      .map(c => new XML(c));
  }

  // ===========================================================================
  // §13.4.4.28 — XML.prototype.processingInstructions([name])
  // ===========================================================================
  /**
   * Returns an XMLList of ProcessingInstruction child nodes, optionally filtered
   * by PI target name.
   *
   * @ecma357 §13.4.4.28 XML.prototype.processingInstructions([name])
   *   "Returns an XMLList containing all the children of this XML object
   *    that are processing-instructions with the given name."
   *
   * @proof dafny/Prototype.dfy#processingInstructions
   *   function processingInstructions(x: XMLNode, targetName: string): XMLList
   *     requires WellFormed(x)
   *     ensures forall i | 0 <= i < |processingInstructions(x, targetName)|
   *               :: processingInstructions(x, targetName)[i].kind == ProcessingInstruction
   *     ensures |processingInstructions(x, targetName)| <= |x.children|
   *   DOM refinement:
   *     targetName == "*" → all PI children  (target is not checked)
   *     else             → PI children where node.target === targetName
   *
   * @proof-status proven
   * @lemmas L14 (ChildrenPartition)
   * @oracle-test oracle/test/prototype.test.js
   * @param {string} [name="*"]
   * @returns {XML[]}  XMLList — all entries are ProcessingInstruction nodes.
   */
  processingInstructions(name = '*') {
    if (this.#node.nodeType !== 1) return [];
    const kids = Array.from(this.#node.childNodes).filter(c => c.nodeType === 7);
    if (name === '*') return kids.map(c => new XML(c));
    return kids.filter(c => c.target === name).map(c => new XML(c));
  }

  // ===========================================================================
  // §13.4.4.15 — XML.prototype.hasComplexContent()
  // ===========================================================================
  /**
   * Returns true iff this is an Element node that has at least one Element child.
   *
   * @ecma357 §13.4.4.15 XML.prototype.hasComplexContent()
   *   "An XML object is considered to contain complex content if it represents
   *    an XML element that has child elements."
   *
   * @proof dafny/Prototype.dfy#hasComplexContent
   *   function hasComplexContent(x: XMLNode): bool
   *     requires WellFormed(x)
   *   {
   *     x.kind == Element
   *     && (exists i | 0 <= i < |x.children| :: x.children[i].kind == Element)
   *   }
   *   DOM refinement:
   *     node.nodeType === 1  AND  at least one childNode has nodeType === 1
   *
   * @proof-status proven
   * @lemmas L13 (SimpleComplexComplement)
   * @oracle-test oracle/test/prototype.test.js
   * @returns {boolean}
   */
  hasComplexContent() {
    if (this.#node.nodeType !== 1) return false;
    return Array.from(this.#node.childNodes).some(c => c.nodeType === 1);
  }

  // ===========================================================================
  // §13.4.4.16 — XML.prototype.hasSimpleContent()
  // ===========================================================================
  /**
   * Returns true for text/attribute nodes and for elements with no child elements.
   * Returns false for comment and processing-instruction nodes.
   *
   * @ecma357 §13.4.4.16 XML.prototype.hasSimpleContent()
   *   "An XML object is considered to contain simple content if it represents
   *    a text node, an attribute node or an XML element that has no child elements."
   *
   * @proof dafny/Prototype.dfy#hasSimpleContent
   *   function hasSimpleContent(x: XMLNode): bool
   *     requires WellFormed(x)
   *   {
   *     match x.kind
   *     case Text | Attribute => true
   *     case Comment | ProcessingInstruction => false
   *     case Element =>
   *       !(exists i | 0 <= i < |x.children| :: x.children[i].kind == Element)
   *   }
   *   Lemma L13: for Element x, hasSimpleContent(x) ⟺ !hasComplexContent(x)
   *
   * @proof-status proven
   * @lemmas L13 (SimpleComplexComplement)
   * @oracle-test oracle/test/prototype.test.js
   * @returns {boolean}
   */
  hasSimpleContent() {
    switch (this.#node.nodeType) {
      case 2: // Attribute
      case 3: // Text
      case 4: // CDATA → text
        return true;
      case 8: // Comment
      case 7: // ProcessingInstruction
        return false;
      case 1: // Element — simple iff no child elements (Lemma L13)
        return !Array.from(this.#node.childNodes).some(c => c.nodeType === 1);
      default:
        throw new TypeError(`E5X: cannot call hasSimpleContent() on nodeType ${this.#node.nodeType}`);
    }
  }

  // ===========================================================================
  // §9.1.1.1 — [[Get]](P)  (read-only path)
  // ===========================================================================
  /**
   * Internal [[Get]] operation: read a property of this XML object by key string.
   *
   * Key syntax (defined by Types.dfy#ParsePropertyKey):
   *   "0"       → NumericKey(0)  → returns [this]       (length-1 XMLList blur)
   *   "1", "2"… → NumericKey(n≠0) → returns []
   *   "@*"      → AttrQuery("*")  → returns all attributes
   *   "@foo"    → AttrQuery("foo") → returns attribute named "foo" (or [])
   *   "*"       → ChildQuery("*") → returns ALL children (element + text + comment + PI)
   *   "foo"     → ChildQuery("foo") → returns Element children named "foo"
   *
   * @ecma357 §9.1.1.1 [[Get]](P)
   *
   * @proof dafny/Core.dfy#Get
   *   function Get(x: XMLNode, key: XMLPropertyKey): XMLList
   *     requires WellFormed(x)
   *     ensures WellFormedList(Get(x, key))
   *     ensures key.AttrQuery?    ==> all results are Attribute nodes
   *     ensures (key.ChildQuery? && key.localName != "*") ==> all results are Element nodes
   *     ensures (key.NumericKey? && key.index != 0) ==> Get(x, key) == []
   *     ensures (key.NumericKey? && key.index == 0) ==> Get(x, key) == [x]
   *
   * @proof-status proven
   * @lemmas L3 (NumericZeroReturnsSelf), L4 (NumericNonZeroReturnsEmpty),
   *         L5 (HasPropertyIffGetNonEmpty), L6 (GetAttrQueryReturnsAttrs),
   *         L7 (GetNamedQueryReturnsElements), L15 (GetWildcardNoneIsChildren)
   * @oracle-test oracle/test/core.test.js
   *
   * @param {string} key — property key string (must be non-empty)
   * @returns {XML[]}  XMLList of matching nodes.
   */
  _get(key) {
    const parsed = parsePropertyKey(key);

    switch (parsed.kind) {
      // -----------------------------------------------------------------------
      // NumericKey — treat this XML object as a length-1 XMLList (§9.1.1.1 step 1).
      // -----------------------------------------------------------------------
      case 'numeric':
        return parsed.index === 0 ? [this] : [];   // L3, L4

      // -----------------------------------------------------------------------
      // AttrQuery — filter [[Attributes]] (§9.1.1.1 step 4).
      // Non-element nodes have no attributes per WellFormed.
      // -----------------------------------------------------------------------
      case 'attr': {
        if (this.#node.nodeType !== 1) return [];
        const attrs = this.#node.attributes;
        if (parsed.localName === '*') {
          return Array.from(attrs).map(a => new XML(a));
        }
        // uri is always None in ParsePropertyKey (prototype subset).
        const a = attrs.getNamedItem(parsed.localName);
        return a ? [new XML(a)] : [];
      }

      // -----------------------------------------------------------------------
      // ChildQuery — filter [[Children]] (§9.1.1.1 step 5).
      // Non-element nodes have no children per WellFormed.
      // -----------------------------------------------------------------------
      case 'child': {
        if (this.#node.nodeType !== 1) return [];
        const kids = Array.from(this.#node.childNodes);
        if (parsed.localName === '*') {
          // Wildcard with uri=None → ALL children (any kind); no Attribute nodes appear
          // in childNodes by DOM spec.  Corresponds to children() / L15.
          return kids.map(c => new XML(c));
        }
        // Named child query: only Element children with matching localName (L7).
        return kids
          .filter(c => c.nodeType === 1 && c.localName === parsed.localName)
          .map(c => new XML(c));
      }

      /* istanbul ignore next */
      default:
        throw new Error(`E5X internal: unknown parsed key kind "${parsed.kind}"`);
    }
  }

  // ===========================================================================
  // §13.4.4 (string-value) — XML.prototype.valueOf()
  // ===========================================================================
  /**
   * Returns the primitive string value of this XML node.
   *   Text/CDATA/Comment/PI/Attribute  → the stored data string directly.
   *   Element                           → concatenation of all Text-node
   *                                       values in the descendant subtree.
   *
   * @ecma357 §13.4.4 (string-value, used by toString() for simple-content)
   *
   * @proof dafny/Prototype.dfy#valueOf
   *   function valueOf(x: XMLNode, fuel: nat): string
   *     ensures x.kind == Text => valueOf(x, fuel) == x.value  (etc.)
   *   DOM refinement:
   *     Text/CDATA: node.nodeValue
   *     Attribute:  node.value
   *     Comment/PI: node.data
   *     Element:    node.textContent  (concatenates all descendant text nodes;
   *                 DOM excludes comment/PI data, matching Dafny TextValueSeq)
   *
   * @proof-status proven
   * @oracle-test oracle/test/serialise.test.js
   * @returns {string}
   */
  valueOf() {
    switch (this.#node.nodeType) {
      case 1:  return this.#node.textContent || '';    // Element: text subtree
      case 2:  return this.#node.value       || '';    // Attribute
      case 3:  // Text
      case 4:  return this.#node.nodeValue   || '';    // CDATA → text
      case 7:  return this.#node.data        || '';    // PI
      case 8:  return this.#node.data        || '';    // Comment
      default: throw new TypeError(`E5X: cannot call valueOf() on nodeType ${this.#node.nodeType}`);
    }
  }

  // ===========================================================================
  // §10.1 — XML.prototype.toXMLString()
  // ===========================================================================
  /**
   * Serialises this XML object to its XML string representation.
   *
   * @ecma357 §10.1 (ToXMLString)
   *
   * @proof dafny/Serialise.dfy#ToXMLString
   *   Structural invariants proved (see Serialise.dfy):
   *     SerialiseNonEmpty — |ToXMLString(x)| > 0 for non-Text nodes
   *     SerialiseComment  — Comment output is "<!--" + value + "-->"
   *     SerialiseElementHasAngleBrackets — Element starts "<" ends ">"
   *
   * @proof-status proven
   * @oracle-test oracle/test/serialise.test.js
   * @returns {string}
   */
  toXMLString() {
    return serialiseNode(this.#node);
  }

  // ===========================================================================
  // §9.1.1.6 — [[HasProperty]](P)
  // ===========================================================================
  /**
   * Returns true iff [[Get]](key) would return a non-empty list.
   *
   * @ecma357 §9.1.1.6 [[HasProperty]](P)
   *
   * @proof dafny/Core.dfy#HasProperty
   *   function HasProperty(x: XMLNode, key: XMLPropertyKey): bool
   *     requires WellFormed(x)
   *
   * @proof-status proven
   * @lemmas L5 (HasPropertyIffGetNonEmpty: HasProperty(x,k) ⟺ |Get(x,k)| > 0)
   * @oracle-test oracle/test/core.test.js
   *
   * @param {string} key
   * @returns {boolean}
   */
  _hasProperty(key) {
    // Lemma L5 proves HasProperty(x,k) ⟺ |Get(x,k)| > 0.
    // Implementing via _get() correctly captures this equivalence.
    return this._get(key).length > 0;
  }

  // ===========================================================================
  // Object inspection
  // ===========================================================================

  get [Symbol.toStringTag]() { return 'XML'; }

  /**
   * ECMA-357 §13.4.4.33 toString():
   * If hasSimpleContent() → valueOf() (the text value).
   * Otherwise → toXMLString() (the full serialisation).
   *
   * @proof-gap §13.4.4.33 round-trip not formalised in Dafny.
   */
  toString() {
    return this.hasSimpleContent() ? this.valueOf() : this.toXMLString();
  }
}

module.exports = {
  XML, domNodeKind, parsePropertyKey,
  DOM_NODE_KIND, VALID_NODE_KINDS,
  // Serialise helpers re-exported for convenience
  escapeText, escapeAttr, serialiseNode
};
