'use strict';

const { makeQName } = require('./QName');
const { escapeText, escapeAttr, toXMLString: serialiseNode } = require('./Serialise');

/**
 * Wrap a node array as an XMLList.
 *
 * Lazy require: XMLList.js imports parsePropertyKey from this module, so a
 * top-level require would see an unfinished export table.
 *
 * @param {XML[]} items
 * @returns {import('./XMLList').XMLList}
 */
function asList(items) {
  const { XMLList } = require('./XMLList');
  return new XMLList(items);
}

/**
 * [[Get]] of a name records [[TargetObject]] and [[TargetProperty]].
 * Numeric [[Get]] stays target-free via asList.
 *
 * @param {XML} xml
 * @param {XML[]} items
 * @param {{ kind: 'attr'|'child', localName: string, uri: null }} prop
 */
function targetedList(xml, items, prop) {
  const { XMLList } = require('./XMLList');
  return new XMLList(items, { kind: 'xml', xml }, prop);
}

/**
 * String-value used by toString on simple content.
 * Prototype.dfy#valueOf is this helper. §13.4.4.40 valueOf returns the node.
 *
 * @param {Node} node
 * @returns {string}
 */
function stringValue(node) {
  switch (node.nodeType) {
    case 1: return node.textContent || '';
    case 2: return node.value || '';
    case 3:
    case 4: return node.nodeValue || '';
    case 7:
    case 8: return node.data || '';
    default:
      throw new TypeError('E5X: cannot read the string-value of nodeType ' + node.nodeType + '.');
  }
}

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
 *
 * @ecma357 §13.4.4.25 nodeKind()
 * @proof dafny/Types.dfy#NodeKindString
 *   DOM nodeType 1, 2, 3, 7, 8 map to the five NodeKind strings.
 *   CDATA (nodeType 4) maps to "text": E4X §9.1 has no CDATA class.
 *   Document and fragment node types throw. They are outside §9.1.
 * @proof-status proven
 * @oracle-test oracle/test/nodeKind.test.js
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

/**
 * Wrapped DOM node. A symbol so the [[Get]] trap does not treat it as a property name.
 * @type {symbol}
 */
const DOM_NODE = Symbol('e5x.domNode');

/**
 * Names that resolve to methods or accessors, not to [[Get]].
 * ECMA-357 property access is [[Get]] for every other string.
 */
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

/**
 * Property trap. String keys are [[Get]], [[Put]], and [[Delete]].
 * DOM_NODE stays a host slot so setLocalName and setName can retarget the wrapper.
 *
 * @ecma357 §9.1.1.1 [[Get]](P), §9.1.1.2 [[Put]](P, V), §9.1.1.3 [[Delete]](P)
 * @proof dafny/Core.dfy#Get
 * @proof-status proven
 */
const xmlProxyHandler = {
  get(target, prop, receiver) {
    if (prop === DOM_NODE) return target[DOM_NODE];
    if (prop === Symbol.toStringTag) return 'XML';
    if (typeof prop === 'symbol') return undefined;
    if (XML_MEMBERS.has(prop)) {
      const value = Reflect.get(target, prop, receiver);
      return typeof value === 'function' ? value.bind(receiver) : value;
    }
    // String key → proved [[Get]]. Receiver is the proxy the caller holds.
    return target._get.call(receiver, prop);
  },
  set(target, prop, value) {
    if (prop === DOM_NODE) {
      target[DOM_NODE] = value;
      return true;
    }
    if (typeof prop !== 'string') {
      throw new TypeError('E5X: [[Put]] expects a string property name (§9.1.1.2).');
    }
    require('./edit').putXml(target, prop, value);
    return true;
  },
  deleteProperty(target, prop) {
    if (typeof prop !== 'string') {
      throw new TypeError('E5X: [[Delete]] expects a string property name (§9.1.1.3).');
    }
    require('./edit').deleteXml(target, prop);
    return true;
  }
};

class XML {
  /**
   * Wraps a DOM node as an E4X XML object.
   *
   * Returns a Proxy so `xml['title']` is [[Get]] ("title"). The proxy is the
   * object callers hold; methods read the node through `DOM_NODE` on the target.
   *
   * @ecma357 §9.1 The XML Type
   * @proof dafny/Types.dfy#XMLNode
   * @proof-status axiomatized
   *   The datatype is immutable and has no parent pointer. This wrapper is the
   *   DOM refinement of that datatype: node identity is the DOM node, and
   *   [[Parent]] is `node.parentNode`.
   * A string is §13.4.1: ToXMLFromString with the default namespace "".
   * null and undefined are the empty string, which is an empty text node.
   * Boolean, Number, and ordinary objects throw.
   *
   * @param {Node|string|null|undefined} value
   */
  constructor(value) {
    if (value && typeof value.nodeType === 'number') {
      this[DOM_NODE] = value;
      return new Proxy(this, xmlProxyHandler);
    }
    if (value === null || value === undefined) value = '';
    if (typeof value !== 'string') {
      throw new TypeError('E5X: XML constructor expects a DOM Node or a string.');
    }
    const { xmlNodeFromString } = require('./fromString');
    this[DOM_NODE] = xmlNodeFromString(value);
    return new Proxy(this, xmlProxyHandler);
  }

  /**
   * The underlying DOM node.
   *
   * @proof dafny/Types.dfy#XMLNode
   * @proof-status out-of-scope
   *   Not an ECMA-357 operation. It exposes the concrete DOM identity used by
   *   the refinement (TRACEABILITY.md §2.2).
   * @returns {Node}
   */
  get domNode() { return this[DOM_NODE]; }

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
    return domNodeKind(this[DOM_NODE]);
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
    switch (this[DOM_NODE].nodeType) {
      case 1: // Element
      case 2: // Attribute
        return this[DOM_NODE].localName;
      case 7: // ProcessingInstruction — target is the [[Name]].localName (§9.1)
        return this[DOM_NODE].target;
      case 3: // Text
      case 4: // CDATA → text
      case 8: // Comment
        return null;
      default:
        throw new TypeError(`E5X: cannot call localName() on nodeType ${this[DOM_NODE].nodeType}`);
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
   *     Element   → QName(elementUri, localName). null is None. A string, including "", is Some.
   *     Attribute → QName(attributeUri, localName)
   *     PI        → QName(null, target)
   *     Text/Comment → null
   *
   * @proof-status proven
   * @oracle-test oracle/test/prototype.test.js
   * @returns {QName|null}
   */
  name() {
    switch (this[DOM_NODE].nodeType) {
      case 1: { // Element
        const { elementUri } = require('./nameuri');
        return makeQName(elementUri(this[DOM_NODE]), this[DOM_NODE].localName);
      }
      case 2: { // Attribute
        const { attributeUri } = require('./nameuri');
        return makeQName(attributeUri(this[DOM_NODE]), this[DOM_NODE].localName);
      }
      case 7: // ProcessingInstruction — no namespace, target = localName
        return makeQName(null, this[DOM_NODE].target);
      case 3: // Text
      case 4: // CDATA → text
      case 8: // Comment
        return null;
      default:
        throw new TypeError(`E5X: cannot call name() on nodeType ${this[DOM_NODE].nodeType}`);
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
   * @returns {import('./XMLList').XMLList} Ordered XMLList. No Attribute nodes.
   *   Deviation from a bare array: Dafny `children` returns `XMLList`, so callers
   *   can chain (`xml.children().elements()`). Use `.length()` and `.item(i)`.
   */
  children() {
    // Non-element nodes are WellFormed with empty children (§9.1 / Types.dfy).
    if (this[DOM_NODE].nodeType !== 1) return asList([]);
    return asList(Array.from(this[DOM_NODE].childNodes).map(c => new XML(c)));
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
   * @returns {import('./XMLList').XMLList} All entries are Attribute nodes.
   */
  attributes() {
    // Non-element nodes have no attributes per WellFormed (Types.dfy).
    // DOM: node.attributes is null for non-Element nodes.
    if (this[DOM_NODE].nodeType !== 1) return asList([]);
    return asList(Array.from(this[DOM_NODE].attributes).map(a => new XML(a)));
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
   * @returns {import('./XMLList').XMLList} All entries are Element nodes.
   */
  elements(name = '*') {
    if (this[DOM_NODE].nodeType !== 1) return asList([]);
    const kids = Array.from(this[DOM_NODE].childNodes);
    if (name === '*') {
      return asList(kids.filter(c => c.nodeType === 1).map(c => new XML(c)));
    }
    return asList(kids.filter(c => c.nodeType === 1 && c.localName === name).map(c => new XML(c)));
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
   * @returns {import('./XMLList').XMLList} All entries are Text nodes.
   */
  text() {
    if (this[DOM_NODE].nodeType !== 1) return asList([]);
    return asList(Array.from(this[DOM_NODE].childNodes)
      .filter(c => c.nodeType === 3 || c.nodeType === 4)
      .map(c => new XML(c)));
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
   * @returns {import('./XMLList').XMLList} All entries are Comment nodes.
   */
  comments() {
    if (this[DOM_NODE].nodeType !== 1) return asList([]);
    return asList(Array.from(this[DOM_NODE].childNodes)
      .filter(c => c.nodeType === 8)
      .map(c => new XML(c)));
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
   * @returns {import('./XMLList').XMLList} All entries are ProcessingInstruction nodes.
   */
  processingInstructions(name = '*') {
    if (this[DOM_NODE].nodeType !== 1) return asList([]);
    const kids = Array.from(this[DOM_NODE].childNodes).filter(c => c.nodeType === 7);
    if (name === '*') return asList(kids.map(c => new XML(c)));
    return asList(kids.filter(c => c.target === name).map(c => new XML(c)));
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
    if (this[DOM_NODE].nodeType !== 1) return false;
    return Array.from(this[DOM_NODE].childNodes).some(c => c.nodeType === 1);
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
    switch (this[DOM_NODE].nodeType) {
      case 2: // Attribute
      case 3: // Text
      case 4: // CDATA → text
        return true;
      case 8: // Comment
      case 7: // ProcessingInstruction
        return false;
      case 1: // Element — simple iff no child elements (Lemma L13)
        return !Array.from(this[DOM_NODE].childNodes).some(c => c.nodeType === 1);
      default:
        throw new TypeError(`E5X: cannot call hasSimpleContent() on nodeType ${this[DOM_NODE].nodeType}`);
    }
  }

  /**
   * Descendants of this XML value. An omitted name or "*" walks every descendant.
   * "@name" selects attributes whose namespace is empty. A QName selects elements
   * by that name. A canonical integer throws. A plain string is ToXMLNameString,
   * new QName(s), so the uri is the walked default namespace. 1.0, 0x10, and 1e2
   * stay residue.
   *
   * @ecma357 §13.4.4.12 XML.prototype.descendants ([name])
   * @proof dafny/Accessors.dfy#DescendantsByIdent
   * @proof-status proven
   * @oracle-test oracle/test/phase2.test.js
   * @param {string|import('./QName').QName} [name]
   * @returns {import('./XMLList').XMLList}
   */
  descendants(name) {
    return require('./navigate').descendantsOf(this, name);
  }

  /**
   * Direct attributes whose uri is "" and whose local name is `attributeName`.
   * "*" selects every attribute with that empty uri. A parsed attribute in no
   * namespace has a null uri, so attributes() and "@name" return it.
   *
   * @ecma357 §13.4.4.4 XML.prototype.attribute (attributeName)
   * @proof dafny/Prototype.dfy#attribute
   * @proof-status proven
   * @oracle-test packages/runtime/test/navigate.test.js
   * @param {string} attributeName
   * @returns {import('./XMLList').XMLList}
   */
  attribute(attributeName) {
    return require('./navigate').attributeByName(this, attributeName);
  }

  /**
   * The child at a canonical index ("0", "1", …). The result is a list of
   * length 0 or 1. Other spellings of `propertyName` throw.
   *
   * @ecma357 §13.4.4.6 XML.prototype.child (propertyName)
   * @proof dafny/Internal.dfy#ChildIndex
   * @proof-status proven
   * @oracle-test packages/runtime/test/navigate.test.js
   * @param {string} propertyName
   * @returns {import('./XMLList').XMLList}
   */
  child(propertyName) {
    return require('./navigate').childByIndex(this, propertyName);
  }

  /**
   * Position of this node among its parent's children, or -1 when this node
   * is a root or an attribute.
   *
   * @ecma357 §13.4.4.7 XML.prototype.childIndex()
   * @proof dafny/Heap.dfy#ChildIndex
   * @proof-status proven
   * @oracle-test packages/runtime/test/navigate.test.js
   * @returns {number}
   */
  childIndex() {
    return require('./navigate').childIndexOf(this);
  }

  /**
   * The parent element, or null when this node has no parent. An attribute's
   * parent is its owner element.
   *
   * @ecma357 §13.4.4.27 XML.prototype.parent()
   * @proof dafny/Heap.dfy#ParentOf
   * @proof-status proven
   * @oracle-test packages/runtime/test/navigate.test.js
   * @returns {XML|null}
   */
  parent() {
    return require('./navigate').parentOfXml(this);
  }

  /**
   * Equality with an XML value, a one-item XMLList, or a string when this
   * node has simple content.
   *
   * @ecma357 §13.4.4.10 XML.prototype.contains (value)
   * @proof dafny/Internal.dfy#Contains
   * @proof-status proven
   * @oracle-test packages/runtime/test/navigate.test.js
   * @param {string|XML|import('./XMLList').XMLList} value
   * @returns {boolean}
   */
  contains(value) {
    return require('./navigate').containsValue(this, value);
  }

  /**
   * A deep copy whose parent is null. Namespace bindings stored on elements
   * are copied with the tree.
   *
   * @ecma357 §13.4.4.11 XML.prototype.copy()
   * @proof dafny/Internal.dfy#Copy
   * @proof-status proven
   * @oracle-test packages/runtime/test/navigate.test.js
   * @returns {XML}
   */
  copy() {
    return require('./navigate').copyXml(this);
  }

  /**
   * True when [[HasProperty]](P) holds. An XML value has no expando properties.
   *
   * @ecma357 §13.4.4.14 XML.prototype.hasOwnProperty (P)
   * @proof dafny/Internal.dfy#HasOwnPropertyInstance
   * @proof-status proven
   * @oracle-test packages/runtime/test/navigate.test.js
   * @param {string} propertyName
   * @returns {boolean}
   */
  hasOwnProperty(propertyName) {
    return require('./navigate').hasOwnXml(this, propertyName);
  }

  /**
   * True only for the property name "0".
   *
   * @ecma357 §13.4.4.30 XML.prototype.propertyIsEnumerable (P)
   * @proof dafny/Internal.dfy#PropertyIsEnumerable
   * @proof-status proven
   * @oracle-test packages/runtime/test/navigate.test.js
   * @param {string} propertyName
   * @returns {boolean}
   */
  propertyIsEnumerable(propertyName) {
    return require('./navigate').enumerableXml(propertyName);
  }

  /**
   * Keep this XML value when the test holds. The value is filtered as
   * a one-item list. The test is one of the four closed tests, or
   * { child, equals }: [[Get]] of that child key has one child and that
   * child equals the string. A general callback is rejected.
   *
   * @ecma357 §11.2.4 XML filtering predicate operator
   * @proof dafny/Accessors.dfy#FilterAccessor
   * @proof-status proven
   * @oracle-test packages/runtime/test/navigate.test.js
   * @param {{ true: true } | { false: true } | { kind: string } | { localName: string } | { child: string, equals: string }} test
   * @returns {import('./XMLList').XMLList}
   */
  filter(test) {
    return require('./navigate').filterXml(this, test);
  }

  /**
   * The for-in names of this XML value. The value is a one-item list, so the
   * only name is "0". Child names come from children().
   *
   * @ecma357 §12.2 The for-in Statement
   * @proof dafny/Statements.dfy#ForIn
   * @proof-status proven
   * @oracle-test packages/runtime/test/navigate.test.js
   * @returns {string[]}
   */
  propertyNames() {
    return require('./navigate').propertyNamesXml();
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
   * @returns {import('./XMLList').XMLList} Matching nodes, in document order.
   */
  _get(key) {
    const parsed = parsePropertyKey(key);

    switch (parsed.kind) {
      // -----------------------------------------------------------------------
      // NumericKey — treat this XML object as a length-1 XMLList (§9.1.1.1 step 1).
      // -----------------------------------------------------------------------
      case 'numeric':
        return asList(parsed.index === 0 ? [this] : []);   // L3, L4

      // -----------------------------------------------------------------------
      // AttrQuery — filter [[Attributes]] (§9.1.1.1 step 4).
      // Non-element nodes have no attributes per WellFormed.
      // -----------------------------------------------------------------------
      case 'attr': {
        const prop = { kind: 'attr', localName: parsed.localName, uri: null };
        if (this[DOM_NODE].nodeType !== 1) return targetedList(this, [], prop);
        const attrs = this[DOM_NODE].attributes;
        if (parsed.localName === '*') {
          return targetedList(this, Array.from(attrs).map(a => new XML(a)), prop);
        }
        // uri is always None in ParsePropertyKey (prototype subset).
        // The XMLPropertyKey.uri slot stays available for a later prefix lookup.
        const a = attrs.getNamedItem(parsed.localName);
        return targetedList(this, a ? [new XML(a)] : [], prop);
      }

      // -----------------------------------------------------------------------
      // ChildQuery — filter [[Children]] (§9.1.1.1 step 5).
      // Non-element nodes have no children per WellFormed.
      // -----------------------------------------------------------------------
      case 'child': {
        const prop = { kind: 'child', localName: parsed.localName, uri: null };
        if (this[DOM_NODE].nodeType !== 1) return targetedList(this, [], prop);
        const kids = Array.from(this[DOM_NODE].childNodes);
        if (parsed.localName === '*') {
          // Wildcard with uri=None → ALL children (any kind); no Attribute nodes appear
          // in childNodes by DOM spec.  Corresponds to children() / L15.
          return targetedList(this, kids.map(c => new XML(c)), prop);
        }
        // Named child query: only Element children with matching localName (L7).
        return targetedList(this, kids
          .filter(c => c.nodeType === 1 && c.localName === parsed.localName)
          .map(c => new XML(c)), prop);
      }

      /* istanbul ignore next */
      default:
        throw new Error(`E5X internal: unknown parsed key kind "${parsed.kind}"`);
    }
  }

  /**
   * Returns this XML value.
   *
   * @ecma357 §13.4.4.40 XML.prototype.valueOf()
   *   The step returns this XML object. The string-value helper used by
   *   toString is stringValue, proved as Prototype.dfy#valueOf.
   *   XMLList.prototype.valueOf is the proved "return the receiver" step.
   * @proof dafny/E4XListPrototype.dfy#valueOf
   * @proof-status proven
   * @oracle-test packages/runtime/test/pretty.test.js
   * @returns {XML}
   */
  valueOf() {
    return this;
  }

  /**
   * Spec serialiser: ancestor declarations, prettyIndent, and settings.
   * A null uri on an element or attribute throws. toString of complex
   * content keeps the subset serialiser.
   *
   * @ecma357 §13.4.4.39 XML.prototype.toXMLString(), §10.2.1
   * @proof dafny/Serialise.dfy#ToXMLStringSpec
   * @proof-status proven
   * @oracle-test packages/runtime/test/pretty.test.js
   * @returns {string}
   */
  toXMLString() {
    const { toXMLStringSpec } = require('./specstring');
    const { settings } = require('./settings');
    return toXMLStringSpec(this[DOM_NODE], [], 0, settings());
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
    return this._get(key).length() > 0;
  }

  // ===========================================================================
  // Object inspection
  // ===========================================================================

  /**
   * @proof dafny/Types.dfy#XMLNode
   * @proof-status out-of-scope
   *   ECMAScript inspection hook, not an ECMA-357 operation.
   */
  get [Symbol.toStringTag]() { return 'XML'; }

  /**
   * Simple content returns the string-value. Other nodes return the subset
   * serialiser. The public toXMLString is §10.2 and is not this method.
   *
   * @ecma357 §13.4.4.33 XML.prototype.toString()
   * @proof dafny/Serialise.dfy#ToString
   * @proof-status proven
   * @oracle-test oracle/test/serialise.test.js
   */
  toString() {
    return this.hasSimpleContent() ? stringValue(this[DOM_NODE]) : serialiseNode(this[DOM_NODE]);
  }

  // ===========================================================================
  // §9.1.1.13 — [[AddInScopeNamespace]]
  // ===========================================================================
  /**
   * Record a namespace binding on this element.
   *
   * @ecma357 §9.1.1.13 [[AddInScopeNamespace]](N)
   *   Replaces any binding with the same prefix. Does not change children,
   *   attributes, or any other node.
   *
   * @proof dafny/E4xMutations.dfy#AddNamespaceBinding
   *   `ensures ns in store'[elemId].nsBind` and every other binding has a
   *   different prefix. `forall id != elemId :: store'[id] == store[id]`.
   *
   *   Deviation: DOM has no per-element binding set separate from attributes.
   *   Bindings live in a WeakMap keyed by the element node (see nsbind.js).
   *   They are not written as xmlns attributes, because that would change
   *   attrIds and toXMLString. ECMA-357 §9.1.1.13 (LocalNsBindings) takes
   *   precedence over XDM dm:namespace-bindings (ComputedNsBindings), which
   *   walks ancestors. This set is not inherited.
   *
   *   `Namespace.prefix === null` (Dafny `None`) is rejected. `NSBinding.prefix`
   *   is a string; `""` is the default namespace.
   *
   * @proof-status proven
   * @oracle-test oracle/test/mutations.test.js
   * @param {import('./Namespace').Namespace} ns
   * @returns {XML} this wrapper, so callers can chain
   */
  addNamespace(ns) {
    const { Namespace } = require('./Namespace');
    const { addBinding } = require('./nsbind');
    if (this[DOM_NODE].nodeType !== 1) {
      throw new TypeError(
        'E5X: addNamespace requires an element (AddNamespaceBinding requires XdmElemNode).'
      );
    }
    if (!(ns instanceof Namespace)) {
      throw new TypeError('E5X: addNamespace requires a Namespace.');
    }
    if (ns.prefix === null) {
      throw new TypeError(
        'E5X: addNamespace requires a concrete prefix. Use "" for the default namespace.'
      );
    }
    addBinding(this[DOM_NODE], ns.prefix, ns.uri);
    return this;
  }

  /**
   * Namespaces visible from this node. The walk starts here and follows
   * the parent. The first namespace of each prefix is kept. The local
   * binding store is still the WeakMap; this method is the §13.4.4.17 walk.
   *
   * @ecma357 §13.4.4.17 XML.prototype.inScopeNamespaces()
   * @proof dafny/Heap.dfy#InScopeNamespacesOf
   * @proof-status proven
   * @oracle-test packages/runtime/test/pretty.test.js
   * @returns {import('./Namespace').Namespace[]}
   */
  inScopeNamespaces() {
    return require('./nsops').inScopeNamespaces(this[DOM_NODE]);
  }

  /**
   * @ecma357 §13.4.4.23 XML.prototype.namespace ([prefix])
   * @proof dafny/Heap.dfy#NamespaceOfOmitted
   * @proof-status proven
   * @oracle-test packages/runtime/test/pretty.test.js
   * @param {string} [prefix]
   * @returns {import('./Namespace').Namespace|null|undefined}
   */
  namespace(prefix) {
    return require('./nsops').namespaceOf(this[DOM_NODE], prefix);
  }

  /**
   * @ecma357 §13.4.4.24 XML.prototype.namespaceDeclarations()
   * @proof dafny/Heap.dfy#NamespaceDeclarationsOf
   * @proof-status proven
   * @oracle-test packages/runtime/test/pretty.test.js
   * @returns {import('./Namespace').Namespace[]}
   */
  namespaceDeclarations() {
    return require('./nsops').namespaceDeclarations(this[DOM_NODE]);
  }

  /**
   * @ecma357 §13.4.4.31 XML.prototype.removeNamespace (namespace)
   * @proof dafny/Names.dfy#RemoveNamespace
   * @proof-status proven
   * @oracle-test packages/runtime/test/pretty.test.js
   * @param {import('./Namespace').Namespace|string|QName} namespace
   * @returns {XML}
   */
  removeNamespace(namespace) {
    require('./nsops').removeNamespace(this[DOM_NODE], namespace);
    return this;
  }

  /**
   * @ecma357 §13.4.4.34 XML.prototype.setLocalName (name)
   * @proof dafny/Names.dfy#SetLocalName
   * @proof-status proven
   * @oracle-test packages/runtime/test/pretty.test.js
   * @param {string|QName} name
   * @returns {XML}
   */
  setLocalName(name) {
    const next = require('./nsops').setLocalName(this[DOM_NODE], name);
    if (next !== this[DOM_NODE]) this[DOM_NODE] = next;
    return this;
  }

  /**
   * An attribute stops after the name update. An element also records the
   * namespace when its prefix is defined.
   *
   * @ecma357 §13.4.4.36 XML.prototype.setNamespace (ns)
   * @proof dafny/Names.dfy#SetNamespace
   * @proof-status proven
   * @oracle-test packages/runtime/test/pretty.test.js
   * @param {import('./Namespace').Namespace|string|QName} ns
   * @returns {XML}
   */
  setNamespace(ns) {
    const next = require('./nsops').setNamespace(this[DOM_NODE], ns);
    if (next !== this[DOM_NODE]) this[DOM_NODE] = next;
    return this;
  }

  /**
   * Step 3 is new QName(name). A string other than "*" uses the default
   * namespace. Text and comment return unchanged. An attribute with a parent
   * records the step 6 namespace on that parent. The element's own in-scope
   * list does not change. A stored prefix is not applied.
   *
   * @ecma357 §13.4.4.35 XML.prototype.setName (name)
   * @proof dafny/Names.dfy#SetName
   * @proof-status proven
   * @oracle-test packages/runtime/test/set-name.test.js
   * @param {string|QName} name
   * @returns {XML}
   */
  setName(name) {
    const next = require('./nsops').setName(this[DOM_NODE], name);
    if (next !== this[DOM_NODE]) this[DOM_NODE] = next;
    return this;
  }

  // ===========================================================================
  // Child-list mutations — [[DeleteByIndex]], [[Insert]], [[Replace]]
  // ===========================================================================

  /**
   * Remove the child at `index`. The detached node stays alive with no parent.
   *
   * @ecma357 §9.1.1.3 [[DeleteByIndex]] — the index case of [[Delete]]
   * @proof dafny/E4xMutations.dfy#DeleteChild
   *   Length drops by 1. The prefix `[0, index)` is unchanged. The suffix
   *   shifts down by one. The removed node's parent is None. Store keys are
   *   unchanged, so the node object is not destroyed.
   * @proof-status proven
   * @oracle-test oracle/test/mutations.test.js
   * @param {number} index
   * @returns {XML} the detached child
   */
  removeChildAt(index) {
    const node = this[DOM_NODE];
    if (node.nodeType !== 1) {
      throw new TypeError('E5X: removeChildAt requires an element (DeleteChild requires XdmElemNode).');
    }
    const kids = node.childNodes;
    if (!Number.isInteger(index) || index < 0 || index >= kids.length) {
      throw new RangeError(
        `E5X: removeChildAt index ${index} is outside 0..${kids.length - 1} (childIdx < |childIds|).`
      );
    }
    const removed = kids[index];
    node.removeChild(removed);
    return new XML(removed);
  }

  /**
   * Insert `child` at `index`. `child` must be parentless and not an attribute.
   *
   * @ecma357 §9.1.1.11 [[Insert]] — index form proved as InsertChild
   * @proof dafny/E4xMutations.dfy#InsertChild
   *   Length grows by 1. `childIds[index] == newId`. The prefix is unchanged
   *   and the suffix shifts up. The child's parent becomes this element.
   *   Requires `NodeParent(newId) == None`, `newId != parentId`, and the node
   *   is not an attribute. A node that already has a parent is not auto-detached.
   *
   *   DOM additionally throws HierarchyRequestError if `child` is an ancestor
   *   of this element. The Dafny requires do not state that case; Acyclic(store')
   *   is still `assume {:axiom}` for it. This method lets that DOM exception
   *   propagate. It does not accept a cycle.
   *
   * @proof-status axiomatized
   * @proof-gap assume {:axiom} Acyclic(store') in InsertChildWellFormed.
   *   Blocked on a missing precondition: a root must not be inserted under its
   *   own descendant. DOM rejects that insertion.
   * @oracle-test oracle/test/mutations.test.js
   * @param {number} index
   * @param {XML} child
   * @returns {XML} child
   */
  insertChildAt(index, child) {
    const node = this[DOM_NODE];
    if (node.nodeType !== 1) {
      throw new TypeError('E5X: insertChildAt requires an element (InsertChild requires XdmElemNode).');
    }
    if (!(child instanceof XML)) {
      throw new TypeError('E5X: insertChildAt requires an XML child.');
    }
    const childNode = child.domNode;
    if (childNode.nodeType === 2) {
      throw new TypeError('E5X: insertChildAt rejects attribute nodes (!XdmAttrNode? is required).');
    }
    if (childNode.parentNode !== null) {
      throw new TypeError(
        'E5X: insertChildAt requires a parentless node (NodeParent == None). removeChildAt it first.'
      );
    }
    if (childNode === node) {
      throw new TypeError('E5X: insertChildAt rejects inserting a node as its own child.');
    }
    const kids = node.childNodes;
    if (!Number.isInteger(index) || index < 0 || index > kids.length) {
      throw new RangeError(
        `E5X: insertChildAt index ${index} is outside 0..${kids.length} (insertIdx <= |childIds|).`
      );
    }
    node.insertBefore(childNode, index === kids.length ? null : kids[index]);
    return child;
  }

  /**
   * Replace the child at `index` with `child`. The old child is detached.
   *
   * @ecma357 §9.1.1.12 [[Replace]] — index form proved as ReplaceChild
   * @proof dafny/E4xMutations.dfy#ReplaceChild
   *   Length is unchanged. Slot `index` is `newId`. Every other slot is
   *   unchanged. The new node's parent is this element. The old node's parent
   *   is None.
   * @proof-status axiomatized
   * @proof-gap assume {:axiom} Acyclic(store') in ReplaceChildWellFormed.
   *   Same ancestor gap as InsertChild. DOM HierarchyRequestError propagates.
   * @oracle-test oracle/test/mutations.test.js
   * @param {number} index
   * @param {XML} child
   * @returns {XML} the detached previous child
   */
  replaceChildAt(index, child) {
    const node = this[DOM_NODE];
    if (node.nodeType !== 1) {
      throw new TypeError('E5X: replaceChildAt requires an element (ReplaceChild requires XdmElemNode).');
    }
    if (!(child instanceof XML)) {
      throw new TypeError('E5X: replaceChildAt requires an XML child.');
    }
    const childNode = child.domNode;
    if (childNode.nodeType === 2) {
      throw new TypeError('E5X: replaceChildAt rejects attribute nodes.');
    }
    if (childNode.parentNode !== null) {
      throw new TypeError(
        'E5X: replaceChildAt requires a parentless node (NodeParent == None). removeChildAt it first.'
      );
    }
    if (childNode === node) {
      throw new TypeError('E5X: replaceChildAt rejects replacing a child with the parent.');
    }
    const kids = node.childNodes;
    if (!Number.isInteger(index) || index < 0 || index >= kids.length) {
      throw new RangeError(
        `E5X: replaceChildAt index ${index} is outside 0..${kids.length - 1} (childIdx < |childIds|).`
      );
    }
    const old = kids[index];
    node.replaceChild(childNode, old);
    return new XML(old);
  }

  /**
   * Append a child and return this XML object.
   *
   * @ecma357 §13.4.4.3 XML.prototype.appendChild (child)
   * @proof dafny/HeapMut.dfy#AppendChild
   * @proof-status proven
   * @oracle-test oracle/test/phase3.test.js
   * @param {string|XML|import('./XMLList').XMLList} child
   * @returns {XML}
   */
  appendChild(child) {
    return require('./edit').appendChild(this, child);
  }

  /**
   * Insert value before the existing children and return this XML object.
   *
   * @ecma357 §13.4.4.29 XML.prototype.prependChild (value)
   * @proof dafny/HeapMut.dfy#PrependChild
   * @proof-status proven
   * @oracle-test oracle/test/phase3.test.js
   * @param {string|XML|import('./XMLList').XMLList} value
   * @returns {XML}
   */
  prependChild(value) {
    return require('./edit').prependChild(this, value);
  }

  /**
   * Insert child2 before child1. null inserts at the end.
   *
   * @ecma357 §13.4.4.19 XML.prototype.insertChildBefore (child1, child2)
   * @proof dafny/HeapMut.dfy#InsertChildBefore
   * @proof-status proven
   * @oracle-test oracle/test/phase3.test.js
   * @param {XML|null|undefined} child1
   * @param {string|XML|import('./XMLList').XMLList} child2
   * @returns {XML|undefined}
   */
  insertChildBefore(child1, child2) {
    return require('./edit').insertChildBefore(this, child1, child2);
  }

  /**
   * Insert child2 after child1. null inserts at the start.
   *
   * @ecma357 §13.4.4.18 XML.prototype.insertChildAfter (child1, child2)
   * @proof dafny/HeapMut.dfy#InsertChildAfter
   * @proof-status proven
   * @oracle-test oracle/test/phase3.test.js
   * @param {XML|null|undefined} child1
   * @param {string|XML|import('./XMLList').XMLList} child2
   * @returns {XML|undefined}
   */
  insertChildAfter(child1, child2) {
    return require('./edit').insertChildAfter(this, child1, child2);
  }

  /**
   * Replace the children with value and return this XML object.
   *
   * @ecma357 §13.4.4.33 XML.prototype.setChildren (value)
   * @proof dafny/HeapMut.dfy#SetChildren
   * @proof-status proven
   * @oracle-test oracle/test/phase3.test.js
   * @param {string|XML|import('./XMLList').XMLList} value
   * @returns {XML}
   */
  setChildren(value) {
    return require('./edit').setChildren(this, value);
  }

  /**
   * Replace the property named propertyName. A canonical index, "*", or a
   * QName is accepted. Any other raw string throws. No match returns this.
   *
   * @ecma357 §13.4.4.32 XML.prototype.replace (propertyName, value)
   * @proof dafny/HeapMut.dfy#ReplaceCall
   * @proof-status proven
   * @oracle-test oracle/test/phase3.test.js
   * @param {string|number|QName} propertyName
   * @param {string|XML|import('./XMLList').XMLList} value
   * @returns {XML}
   */
  replace(propertyName, value) {
    return require('./edit').replace(this, propertyName, value);
  }
}

const {
  settings, setSettings, defaultSettings, setDefaultNamespace, getDefaultNamespace,
  enterFunctionContainingDefault, popScopeFrame
} = require('./settings');
XML.settings = settings;
XML.setSettings = setSettings;
XML.defaultSettings = defaultSettings;
XML.setDefaultNamespace = setDefaultNamespace;
XML.getDefaultNamespace = getDefaultNamespace;

module.exports = {
  XML, domNodeKind, parsePropertyKey,
  DOM_NODE_KIND, VALID_NODE_KINDS,
  escapeText, escapeAttr, serialiseNode,
  settings, setSettings, defaultSettings, setDefaultNamespace, getDefaultNamespace,
  enterFunctionContainingDefault, popScopeFrame
};
