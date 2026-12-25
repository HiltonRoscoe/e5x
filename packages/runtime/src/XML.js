'use strict';

const {
  DOM_NODE,
  IS_XML,
  DOM_NODE_KIND,
  VALID_NODE_KINDS,
  domNodeKind,
  stringValueOf,
  registerXml,
  wrapXmlList
} = require('./symbols');
const { parsePropertyKey } = require('./propkey');
const { Namespace } = require('./Namespace');
const { escapeText, escapeAttr, toXMLString: serialiseNode } = require('./Serialise');
const { toXMLStringSpec } = require('./specstring');
const {
  settings, setSettings, defaultSettings, setDefaultNamespace, getDefaultNamespace,
  enterFunctionContainingDefault, popScopeFrame
} = require('./settings');
const { addBinding } = require('./nsbind');
const nsops = require('./nsops');
const { xmlNodeFromString } = require('./fromString');
const nav = require('./navigate');
const edit = require('./edit');
// Ensure XMLList is registered before any XML method constructs an XMLList.
require('./XMLList');
const {
  xmlProxyHandler,
  readLocalName,
  readQName,
  readHasSimpleContent,
  getPropertyImpl,
  hasPropertyImpl,
  validateIndexedChild
} = require('./xml-helpers');

/**
 * XML — thin mutable wrapper over a DOM Node  (ECMA-357 §9.1, §13.4.4)
 *
 * Concrete DOM refinement of `dafny/Types.dfy`, `Prototype.dfy`, `Core.dfy`,
 * `Heap.dfy`, `HeapOps.dfy`, `HeapMut.dfy`, and `HeapSetName.dfy`.
 */
class XML {
  /**
   * Wraps a DOM node as an E4X XML object.
   *
   * Returns a Proxy so `xml['title']` is [[Get]] ("title"). The proxy is the
   * object callers hold; methods read the node through `DOM_NODE` on the target.
   *
   * @ecma357 §9.1 The XML Type
   * @proof dafny/Types.dfy#XMLNode
   * @proof-status proven
   * @oracle-test oracle/test/core.test.js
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

  /**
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

  /**
   * @ecma357 §13.4.4.20 XML.prototype.length()
   * @proof dafny/Prototype.dfy#length
   * @proof-status proven
   * @lemmas L1 (LengthAlwaysOne)
   * @oracle-test oracle/test/prototype.test.js
   * @returns {1}
   */
  length() {
    return 1;
  }

  /**
   * @ecma357 §13.4.4.21 XML.prototype.localName()
   * @proof dafny/Prototype.dfy#localName
   * @proof-status proven
   * @oracle-test oracle/test/prototype.test.js
   * @returns {string|null}
   */
  localName() {
    return readLocalName(this[DOM_NODE]);
  }

  /**
   * @ecma357 §13.4.4.22 XML.prototype.name()
   * @proof dafny/Prototype.dfy#name
   * @proof-status proven
   * @oracle-test oracle/test/prototype.test.js
   * @returns {import('./QName').QName|null}
   */
  name() {
    return readQName(this[DOM_NODE]);
  }

  /**
   * @ecma357 §13.4.4.8 XML.prototype.children()
   * @proof dafny/Prototype.dfy#children
   * @proof-status proven
   * @lemmas L11 (ChildrenAreNotAttributes), L15 (GetWildcardNoneIsChildren)
   * @oracle-test oracle/test/prototype.test.js
   * @returns {import('./XMLList').XMLList}
   */
  children() {
    if (this[DOM_NODE].nodeType !== 1) return wrapXmlList([]);
    return wrapXmlList(Array.from(this[DOM_NODE].childNodes).map(c => new XML(c)));
  }

  /**
   * @ecma357 §13.4.4.5 XML.prototype.attributes()
   * @proof dafny/Prototype.dfy#attributes
   * @proof-status proven
   * @lemmas L12 (AttributesAreAllAttributes)
   * @oracle-test oracle/test/prototype.test.js
   * @returns {import('./XMLList').XMLList}
   */
  attributes() {
    if (this[DOM_NODE].nodeType !== 1) return wrapXmlList([]);
    return wrapXmlList(Array.from(this[DOM_NODE].attributes).map(a => new XML(a)));
  }

  /**
   * @ecma357 §13.4.4.13 XML.prototype.elements([name])
   * @proof dafny/Prototype.dfy#elements
   * @proof-status proven
   * @lemmas L7 (GetNamedQueryReturnsElements), L10 (ElementsSubsetOfChildren)
   * @oracle-test oracle/test/prototype.test.js
   * @param {string} [name="*"]
   * @returns {import('./XMLList').XMLList}
   */
  elements(name = '*') {
    if (this[DOM_NODE].nodeType !== 1) return wrapXmlList([]);
    const kids = Array.from(this[DOM_NODE].childNodes);
    if (name === '*') {
      return wrapXmlList(kids.filter(c => c.nodeType === 1).map(c => new XML(c)));
    }
    return wrapXmlList(kids.filter(c => c.nodeType === 1 && c.localName === name).map(c => new XML(c)));
  }

  /**
   * @ecma357 §13.4.4.37 XML.prototype.text()
   * @proof dafny/Prototype.dfy#text
   * @proof-status proven
   * @lemmas L8 (TextSubsetOfChildren)
   * @oracle-test oracle/test/prototype.test.js
   * @returns {import('./XMLList').XMLList}
   */
  text() {
    if (this[DOM_NODE].nodeType !== 1) return wrapXmlList([]);
    return wrapXmlList(
      Array.from(this[DOM_NODE].childNodes)
        .filter(c => c.nodeType === 3 || c.nodeType === 4)
        .map(c => new XML(c))
    );
  }

  /**
   * @ecma357 §13.4.4.9 XML.prototype.comments()
   * @proof dafny/Prototype.dfy#comments
   * @proof-status proven
   * @lemmas L9 (CommentsSubsetOfChildren)
   * @oracle-test oracle/test/prototype.test.js
   * @returns {import('./XMLList').XMLList}
   */
  comments() {
    if (this[DOM_NODE].nodeType !== 1) return wrapXmlList([]);
    return wrapXmlList(
      Array.from(this[DOM_NODE].childNodes)
        .filter(c => c.nodeType === 8)
        .map(c => new XML(c))
    );
  }

  /**
   * @ecma357 §13.4.4.28 XML.prototype.processingInstructions([name])
   * @proof dafny/Prototype.dfy#processingInstructions
   * @proof-status proven
   * @lemmas L14 (ChildrenPartition)
   * @oracle-test oracle/test/prototype.test.js
   * @param {string} [name="*"]
   * @returns {import('./XMLList').XMLList}
   */
  processingInstructions(name = '*') {
    if (this[DOM_NODE].nodeType !== 1) return wrapXmlList([]);
    const kids = Array.from(this[DOM_NODE].childNodes).filter(c => c.nodeType === 7);
    if (name === '*') return wrapXmlList(kids.map(c => new XML(c)));
    return wrapXmlList(kids.filter(c => c.target === name).map(c => new XML(c)));
  }

  /**
   * @ecma357 §13.4.4.15 XML.prototype.hasComplexContent()
   * @proof dafny/Prototype.dfy#hasComplexContent
   * @proof-status proven
   * @lemmas L13 (SimpleComplexComplement)
   * @oracle-test oracle/test/prototype.test.js
   * @returns {boolean}
   */
  hasComplexContent() {
    if (this[DOM_NODE].nodeType !== 1) return false;
    return Array.from(this[DOM_NODE].childNodes).some(c => c.nodeType === 1);
  }

  /**
   * @ecma357 §13.4.4.16 XML.prototype.hasSimpleContent()
   * @proof dafny/Prototype.dfy#hasSimpleContent
   * @proof-status proven
   * @lemmas L13 (SimpleComplexComplement)
   * @oracle-test oracle/test/prototype.test.js
   * @returns {boolean}
   */
  hasSimpleContent() {
    return readHasSimpleContent(this[DOM_NODE]);
  }

  /**
   * @ecma357 §13.4.4.12 XML.prototype.descendants ([name])
   * @proof dafny/Accessors.dfy#DescendantsByIdent
   * @proof-status proven
   * @oracle-test oracle/test/phase2.test.js
   * @param {string|import('./QName').QName} [name]
   * @returns {import('./XMLList').XMLList}
   */
  descendants(name) {
    return nav.descendantsOf(this, name);
  }

  /**
   * @ecma357 §13.4.4.4 XML.prototype.attribute (attributeName)
   * @proof dafny/Prototype.dfy#attribute
   * @proof-status proven
   * @oracle-test oracle/test/internal.test.js
   * @param {string} attributeName
   * @returns {import('./XMLList').XMLList}
   */
  attribute(attributeName) {
    return nav.attributeByName(this, attributeName);
  }

  /**
   * @ecma357 §13.4.4.6 XML.prototype.child (propertyName)
   * @proof dafny/Internal.dfy#ChildIndex
   * @proof-status proven
   * @oracle-test oracle/test/internal.test.js
   * @param {string} propertyName
   * @returns {import('./XMLList').XMLList}
   */
  child(propertyName) {
    return nav.childByIndex(this, propertyName);
  }

  /**
   * @ecma357 §13.4.4.7 XML.prototype.childIndex()
   * @proof dafny/Heap.dfy#ChildIndex
   * @proof-status proven
   * @oracle-test oracle/test/phase3.test.js
   * @returns {number}
   */
  childIndex() {
    return nav.childIndexOf(this);
  }

  /**
   * @ecma357 §13.4.4.27 XML.prototype.parent()
   * @proof dafny/Heap.dfy#ParentOf
   * @proof-status proven
   * @oracle-test oracle/test/phase3.test.js
   * @returns {XML|null}
   */
  parent() {
    return nav.parentOfXml(this);
  }

  /**
   * @ecma357 §13.4.4.10 XML.prototype.contains (value)
   * @proof dafny/Internal.dfy#Contains
   * @proof-status proven
   * @oracle-test oracle/test/internal.test.js
   * @param {string|XML|import('./XMLList').XMLList} value
   * @returns {boolean}
   */
  contains(value) {
    return nav.containsValue(this, value);
  }

  /**
   * @ecma357 §13.4.4.11 XML.prototype.copy()
   * @proof dafny/Internal.dfy#Copy
   * @proof-status proven
   * @oracle-test oracle/test/internal.test.js
   * @returns {XML}
   */
  copy() {
    return nav.copyXml(this);
  }

  /**
   * @ecma357 §13.4.4.14 XML.prototype.hasOwnProperty (P)
   * @proof dafny/Internal.dfy#HasOwnPropertyInstance
   * @proof-status proven
   * @oracle-test oracle/test/internal.test.js
   * @param {string} propertyName
   * @returns {boolean}
   */
  hasOwnProperty(propertyName) {
    return nav.hasOwnXml(this, propertyName);
  }

  /**
   * @ecma357 §13.4.4.30 XML.prototype.propertyIsEnumerable (P)
   * @proof dafny/Internal.dfy#PropertyIsEnumerable
   * @proof-status proven
   * @oracle-test oracle/test/internal.test.js
   * @param {string} propertyName
   * @returns {boolean}
   */
  propertyIsEnumerable(propertyName) {
    return nav.enumerableXml(propertyName);
  }

  /**
   * @ecma357 §11.2.4 XML filtering predicate operator
   * @proof dafny/Accessors.dfy#FilterAccessor
   * @proof-status proven
   * @oracle-test oracle/test/internal.test.js
   * @param {{ true: true } | { false: true } | { kind: string } | { localName: string } | { child: string, equals: string }} test
   * @returns {import('./XMLList').XMLList}
   */
  filter(test) {
    return nav.filterXml(this, test);
  }

  /**
   * @ecma357 §12.2 The for-in Statement
   * @proof dafny/Statements.dfy#ForIn
   * @proof-status proven
   * @oracle-test oracle/test/internal.test.js
   * @returns {string[]}
   */
  propertyNames() {
    return nav.propertyNamesXml();
  }

  /**
   * @ecma357 §9.1.1.1 [[Get]](P)
   * @proof dafny/Core.dfy#Get
   * @proof-status proven
   * @lemmas L3, L4, L5, L6, L7, L15
   * @oracle-test oracle/test/core.test.js
   * @param {string} key
   * @returns {import('./XMLList').XMLList}
   */
  _get(key) {
    return getPropertyImpl(this, this[DOM_NODE], key);
  }

  /**
   * @ecma357 §13.4.4.40 XML.prototype.valueOf()
   * @proof dafny/E4XListPrototype.dfy#valueOf
   * @proof-status proven
   * @oracle-test oracle/test/convert.test.js
   * @returns {XML}
   */
  valueOf() {
    return this;
  }

  /**
   * @ecma357 §13.4.4.39 XML.prototype.toXMLString(), §10.2.1
   * @proof dafny/Serialise.dfy#ToXMLStringSpec
   * @proof-status proven
   * @oracle-test oracle/test/toxmlstring-spec.test.js
   * @returns {string}
   */
  toXMLString() {
    return toXMLStringSpec(this[DOM_NODE], [], 0, settings());
  }

  /**
   * @ecma357 §9.1.1.6 [[HasProperty]](P)
   * @proof dafny/Core.dfy#HasProperty
   * @proof-status proven
   * @lemmas L5 (HasPropertyIffGetNonEmpty)
   * @oracle-test oracle/test/core.test.js
   * @param {string} key
   * @returns {boolean}
   */
  _hasProperty(key) {
    return hasPropertyImpl(this[DOM_NODE], key);
  }

  /**
   * @proof dafny/Types.dfy#XMLNode
   * @proof-status out-of-scope
   *   ECMAScript inspection hook, not an ECMA-357 operation.
   */
  get [Symbol.toStringTag]() { return 'XML'; }

  /**
   * @ecma357 §13.4.4.33 XML.prototype.toString()
   * @proof dafny/Serialise.dfy#ToString
   * @proof-status proven
   * @oracle-test oracle/test/serialise.test.js
   * @returns {string}
   */
  toString() {
    return this.hasSimpleContent() ? stringValueOf(this[DOM_NODE]) : serialiseNode(this[DOM_NODE]);
  }

  /**
   * @ecma357 §9.1.1.13 [[AddInScopeNamespace]](N)
   * @proof dafny/HeapMut.dfy#HeapAddInScope
   * @proof-status proven
   * @oracle-test oracle/test/mutations.test.js
   * @param {Namespace} ns
   * @returns {XML}
   */
  addNamespace(ns) {
    if (this[DOM_NODE].nodeType !== 1) {
      throw new TypeError(
        'E5X: addNamespace requires an element (HeapAddInScope requires Element).'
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
   * @ecma357 §13.4.4.17 XML.prototype.inScopeNamespaces()
   * @proof dafny/Heap.dfy#InScopeNamespacesOf
   * @proof-status proven
   * @oracle-test oracle/test/nsops.test.js
   * @returns {Namespace[]}
   */
  inScopeNamespaces() {
    return nsops.inScopeNamespaces(this[DOM_NODE]);
  }

  /**
   * @ecma357 §13.4.4.23 XML.prototype.namespace ([prefix])
   * @proof dafny/Heap.dfy#NamespaceOfOmitted
   * @proof-status proven
   * @oracle-test oracle/test/nsops.test.js
   * @param {string} [prefix]
   * @returns {Namespace|null|undefined}
   */
  namespace(prefix) {
    return nsops.namespaceOf(this[DOM_NODE], prefix);
  }

  /**
   * @ecma357 §13.4.4.24 XML.prototype.namespaceDeclarations()
   * @proof dafny/Heap.dfy#NamespaceDeclarationsOf
   * @proof-status proven
   * @oracle-test oracle/test/nsops.test.js
   * @returns {Namespace[]}
   */
  namespaceDeclarations() {
    return nsops.namespaceDeclarations(this[DOM_NODE]);
  }

  /**
   * @ecma357 §13.4.4.31 XML.prototype.removeNamespace (namespace)
   * @proof dafny/Names.dfy#RemoveNamespace
   * @proof-status proven
   * @oracle-test oracle/test/nsops.test.js
   * @param {Namespace|string|import('./QName').QName} namespace
   * @returns {XML}
   */
  removeNamespace(namespace) {
    nsops.removeNamespace(this[DOM_NODE], namespace);
    return this;
  }

  /**
   * @ecma357 §13.4.4.34 XML.prototype.setLocalName (name)
   * @proof dafny/Names.dfy#SetLocalName
   * @proof-status proven
   * @oracle-test oracle/test/nsops.test.js
   * @param {string|import('./QName').QName} name
   * @returns {XML}
   */
  setLocalName(name) {
    const next = nsops.setLocalName(this[DOM_NODE], name);
    if (next !== this[DOM_NODE]) this[DOM_NODE] = next;
    return this;
  }

  /**
   * @ecma357 §13.4.4.36 XML.prototype.setNamespace (ns)
   * @proof dafny/Names.dfy#SetNamespace
   * @proof-status proven
   * @oracle-test oracle/test/nsops.test.js
   * @param {Namespace|string|import('./QName').QName} ns
   * @returns {XML}
   */
  setNamespace(ns) {
    const next = nsops.setNamespace(this[DOM_NODE], ns);
    if (next !== this[DOM_NODE]) this[DOM_NODE] = next;
    return this;
  }

  /**
   * @ecma357 §13.4.4.35 XML.prototype.setName (name)
   * @proof dafny/Names.dfy#SetName
   * @proof-status proven
   * @oracle-test oracle/test/nsops.test.js
   * @param {string|import('./QName').QName} name
   * @returns {XML}
   */
  setName(name) {
    const next = nsops.setName(this[DOM_NODE], name);
    if (next !== this[DOM_NODE]) this[DOM_NODE] = next;
    return this;
  }

  /**
   * @ecma357 §9.1.1.4 [[DeleteByIndex]] — the index case of [[Delete]]
   * @proof dafny/HeapMut.dfy#XmlDeleteByIndex
   * @proof-status proven
   * @oracle-test oracle/test/mutations.test.js
   * @param {number} index
   * @returns {XML}
   */
  removeChildAt(index) {
    const node = this[DOM_NODE];
    if (node.nodeType !== 1) {
      throw new TypeError('E5X: removeChildAt requires an element (XmlDeleteByIndex requires Element).');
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
   * @ecma357 §9.1.1.11 [[Insert]] — single-node index insertion proved as Attach
   * @proof dafny/HeapOps.dfy#Attach
   * @proof-status proven
   * @oracle-test oracle/test/mutations.test.js
   * @param {number} index
   * @param {XML} child
   * @returns {XML}
   */
  insertChildAt(index, child) {
    const node = this[DOM_NODE];
    const childNode = validateIndexedChild('insertChildAt', node, child);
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
   * @ecma357 §9.1.1.12 [[Replace]] — index form proved as XmlReplace
   * @proof dafny/HeapMut.dfy#XmlReplace
   * @proof-status proven
   * @oracle-test oracle/test/mutations.test.js
   * @param {number} index
   * @param {XML} child
   * @returns {XML}
   */
  replaceChildAt(index, child) {
    const node = this[DOM_NODE];
    const childNode = validateIndexedChild('replaceChildAt', node, child);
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
   * @ecma357 §13.4.4.3 XML.prototype.appendChild (child)
   * @proof dafny/HeapMut.dfy#AppendChild
   * @proof-status proven
   * @oracle-test oracle/test/phase3.test.js
   * @param {string|XML|import('./XMLList').XMLList} child
   * @returns {XML}
   */
  appendChild(child) {
    return edit.appendChild(this, child);
  }

  /**
   * @ecma357 §13.4.4.29 XML.prototype.prependChild (value)
   * @proof dafny/HeapMut.dfy#PrependChild
   * @proof-status proven
   * @oracle-test oracle/test/phase3.test.js
   * @param {string|XML|import('./XMLList').XMLList} value
   * @returns {XML}
   */
  prependChild(value) {
    return edit.prependChild(this, value);
  }

  /**
   * @ecma357 §13.4.4.19 XML.prototype.insertChildBefore (child1, child2)
   * @proof dafny/HeapMut.dfy#InsertChildBefore
   * @proof-status proven
   * @oracle-test oracle/test/phase3.test.js
   * @param {XML|null|undefined} child1
   * @param {string|XML|import('./XMLList').XMLList} child2
   * @returns {XML|undefined}
   */
  insertChildBefore(child1, child2) {
    return edit.insertChildBefore(this, child1, child2);
  }

  /**
   * @ecma357 §13.4.4.18 XML.prototype.insertChildAfter (child1, child2)
   * @proof dafny/HeapMut.dfy#InsertChildAfter
   * @proof-status proven
   * @oracle-test oracle/test/phase3.test.js
   * @param {XML|null|undefined} child1
   * @param {string|XML|import('./XMLList').XMLList} child2
   * @returns {XML|undefined}
   */
  insertChildAfter(child1, child2) {
    return edit.insertChildAfter(this, child1, child2);
  }

  /**
   * @ecma357 §13.4.4.33 XML.prototype.setChildren (value)
   * @proof dafny/HeapMut.dfy#SetChildren
   * @proof-status proven
   * @oracle-test oracle/test/phase3.test.js
   * @param {string|XML|import('./XMLList').XMLList} value
   * @returns {XML}
   */
  setChildren(value) {
    return edit.setChildren(this, value);
  }

  /**
   * @ecma357 §13.4.4.32 XML.prototype.replace (propertyName, value)
   * @proof dafny/HeapMut.dfy#ReplaceCall
   * @proof-status proven
   * @oracle-test oracle/test/phase3.test.js
   * @param {string|number|import('./QName').QName} propertyName
   * @param {string|XML|import('./XMLList').XMLList} value
   * @returns {XML}
   */
  replace(propertyName, value) {
    return edit.replace(this, propertyName, value);
  }
}

Object.defineProperty(XML.prototype, IS_XML, { value: true });
registerXml(XML);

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
