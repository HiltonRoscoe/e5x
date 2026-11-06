'use strict';
(function (global) {
  const factories = {};
  const cache = {};
  function normalize(fromKey, id) {
    const slash = fromKey.lastIndexOf('/');
    const dir = slash < 0 ? '' : fromKey.slice(0, slash);
    const parts = [];
    for (const part of (dir + '/' + id).split('/')) {
      if (part === '' || part === '.') continue;
      if (part === '..') parts.pop();
      else parts.push(part);
    }
    let key = parts.join('/');
    if (!key.endsWith('.js')) key += '.js';
    return key;
  }
  function req(key) {
    if (cache[key]) return cache[key].exports;
    const factory = factories[key];
    if (!factory) throw new Error('E5X bundle: missing ' + key);
    const module = { exports: {} };
    cache[key] = module;
    function localRequire(id) {
      return req(normalize(key, id));
    }
    factory(localRequire, module, module.exports);
    return module.exports;
  }
  factories["Namespace.js"] = function (require, module, exports) {
'use strict';

/**
 * Namespace — prefix and URI  (ECMA-357 §13.2)
 *
 * @ecma357 §13.2 Namespace objects
 * @proof dafny/Types.dfy#Namespace
 *   `datatype Namespace = Namespace(uri: string, prefix: Option<string>)`.
 *   `null` prefix is `None`. A string prefix, including `""`, is `Some`.
 * @proof-status axiomatized
 *   The datatype is the layout. The constructor below is the proved
 *   §13.2.2 dispatch. `toString` is NamespacePrototypeToString and is not
 *   a separate method here; callers read `uri`.
 */
class Namespace {
  /** @type {string} */
  #uri;
  /** @type {string|null} */
  #prefix;

  /**
   * @param {string|Namespace|import('./QName').QName|symbol} [a]
   * @param {string|{uri: string, prefix: string|null}} [b]
   *
   * @ecma357 §13.2.2 Namespace constructor
   * @proof dafny/Names.dfy#NamespaceZero
   * @proof-status proven
   *   No arguments is NamespaceZero. One Namespace is NamespaceCopy.
   *   One string is NamespaceFromUriString. One QName whose uri is not
   *   null is NamespaceFromQName; a null uri throws. Two strings are
   *   NamespaceTwo. An empty uri with a non-empty prefix throws.
   */
  constructor(a, b) {
    if (a === BUILD) {
      this.#uri = b.uri;
      this.#prefix = b.prefix;
      return;
    }
    const argc = arguments.length;
    if (argc === 0) {
      this.#uri = '';
      this.#prefix = '';
      return;
    }
    if (argc === 1) {
      if (a instanceof Namespace) {
        this.#uri = a.uri;
        this.#prefix = a.prefix;
        return;
      }
      if (typeof a === 'string') {
        this.#uri = a;
        this.#prefix = a === '' ? '' : null;
        return;
      }
      const { QName } = require('./QName');
      if (a instanceof QName) {
        if (a.uri === null) {
          throw new TypeError(
            'E5X: new Namespace(qname) requires a uri. A null uri is §13.2.2 step 3.c and is not defined.'
          );
        }
        this.#uri = a.uri;
        this.#prefix = null;
        return;
      }
      throw new TypeError('E5X: Namespace accepts no arguments, a string, a Namespace, or a QName.');
    }
    if (argc === 2) {
      if (typeof a !== 'string' || typeof b !== 'string') {
        throw new TypeError('E5X: new Namespace(prefix, uri) requires two strings.');
      }
      if (b === '' && a !== '') {
        throw new TypeError(
          'E5X: new Namespace(prefix, "") rejects a non-empty prefix (§13.2.2 step 4.c.ii).'
        );
      }
      if (b === '') {
        this.#uri = '';
        this.#prefix = '';
        return;
      }
      const { isNCName } = require('./xmlname');
      if (isNCName(a)) {
        this.#uri = b;
        this.#prefix = a;
        return;
      }
      this.#uri = b;
      this.#prefix = null;
      return;
    }
    throw new TypeError('E5X: Namespace accepts at most two arguments.');
  }

  /**
   * @proof dafny/Types.dfy#Namespace
   * @proof-status axiomatized
   * @returns {string}
   */
  get uri() { return this.#uri; }

  /**
   * @proof dafny/Types.dfy#Namespace
   * @proof-status axiomatized
   *   `null` means `None`. `""` means `Some("")`.
   * @returns {string|null}
   */
  get prefix() { return this.#prefix; }

  /**
   * @proof dafny/Types.dfy#Namespace
   * @proof-status out-of-scope
   *   ECMAScript inspection hook, not an ECMA-357 operation.
   */
  get [Symbol.toStringTag]() { return 'Namespace'; }
}

const BUILD = Symbol('namespace-build');

/**
 * Layout builder for a uri and a prefix the public constructor would
 * rewrite. `null` prefix is None. `""` is Some("").
 *
 * @proof dafny/Types.dfy#Namespace
 * @proof-status axiomatized
 * @param {string} uri
 * @param {string|null} prefix
 * @returns {Namespace}
 */
function makeNamespace(uri, prefix) {
  return new Namespace(BUILD, { uri, prefix });
}

/**
 * The no-namespace namespace: empty URI and empty prefix (`Some("")`).
 *
 * @proof dafny/Types.dfy#NoNamespace
 * @proof-status proven
 * @type {Namespace}
 */
const NoNamespace = new Namespace();

module.exports = { Namespace, NoNamespace, makeNamespace };

};
factories["QName.js"] = function (require, module, exports) {
'use strict';

const BUILD = Symbol('qname-build');

/**
 * QName — qualified XML name  (ECMA-357 §13.3)
 *
 * @ecma357 §13.3.2 QName constructor
 * @proof dafny/Names.dfy#QNameConstruct
 * @proof-status proven
 *   The proved shapes are `new QName("*")`, `new QName(qname)`,
 *   `new QName(null, name)`, and `new QName(namespace, name)`.
 *   `new QName()` and `new QName(name)` for a name other than `"*"` call
 *   GetDefaultNamespace and throw. A string namespace is not a proved argument.
 *   `toString` remains the brace encoding, QNameToString.
 */
class QName {
  /** @type {string|null} */
  #uri;
  /** @type {string} */
  #localName;

  /**
   * @param {string|null|Namespace|QName|symbol} [a]
   * @param {string|QName|{uri: string|null, localName: string}} [b]
   *
   * @ecma357 §13.3.2 QName constructor
   * @proof dafny/Names.dfy#QNameConstruct
   * @proof-status proven
   */
  constructor(a, b) {
    if (a === BUILD) {
      this.#uri = b.uri;
      this.#localName = b.localName;
      return;
    }
    const argc = arguments.length;
    if (argc === 0) {
      throw new TypeError(
        'E5X: new QName() calls GetDefaultNamespace (§12.1.1), which is not defined. new QName("*") is the proved name.'
      );
    }
    if (argc === 1) {
      if (a instanceof QName) {
        this.#uri = a.uri;
        this.#localName = a.localName;
        return;
      }
      if (a === '*') {
        this.#uri = null;
        this.#localName = '*';
        return;
      }
      if (typeof a === 'string') {
        throw new TypeError(
          'E5X: new QName(name) for a name other than "*" calls GetDefaultNamespace (§12.1.1), which is not defined.'
        );
      }
      throw new TypeError('E5X: QName accepts "*", a QName, null, or a Namespace.');
    }
    if (argc === 2) {
      let local;
      if (typeof b === 'string') local = b;
      else if (b instanceof QName) local = b.localName;
      else throw new TypeError('E5X: QName name must be a string or a QName.');
      if (a === null) {
        this.#uri = null;
        this.#localName = local;
        return;
      }
      const { Namespace } = require('./Namespace');
      if (a instanceof Namespace) {
        this.#uri = a.uri;
        this.#localName = local;
        return;
      }
      throw new TypeError(
        'E5X: QName namespace must be null or a Namespace. A string namespace is not a proved constructor argument.'
      );
    }
    throw new TypeError('E5X: QName accepts at most two arguments.');
  }

  /**
   * Namespace URI, or `null` when this name is in no namespace.
   * `null` is Option.None. A string, including `""`, is Some.
   *
   * @proof dafny/Types.dfy#QName
   * @proof-status axiomatized
   * @returns {string|null}
   */
  get uri() { return this.#uri; }

  /**
   * Local part of the name.
   *
   * @proof dafny/Types.dfy#QName
   * @proof-status axiomatized
   * @returns {string}
   */
  get localName() { return this.#localName; }

  /**
   * Brace encoding: `null` returns `localName`, and a string uri returns
   * `"{" + uri + "}" + localName`, including when uri is empty.
   *
   * ECMA-357 §13.3.4.2 is `QNamePrototypeToString` in Types.dfy.
   * This method is not that clause.
   *
   * @proof dafny/Types.dfy#QNameToString
   * @proof-status proven
   * @returns {string}
   */
  toString() {
    return this.#uri === null
      ? this.#localName
      : `{${this.#uri}}${this.#localName}`;
  }

  /**
   * @proof dafny/Types.dfy#QName
   * @proof-status out-of-scope
   *   ECMAScript inspection hook, not an ECMA-357 operation.
   */
  get [Symbol.toStringTag]() { return 'QName'; }
}

/**
 * Layout builder. `null` uri is None. A string uri, including `""`, is Some.
 *
 * @proof dafny/Types.dfy#QName
 * @proof-status axiomatized
 * @param {string|null} uri
 * @param {string} localName
 * @returns {QName}
 */
function makeQName(uri, localName) {
  return new QName(BUILD, { uri, localName });
}

module.exports = { QName, makeQName };

};
factories["Serialise.js"] = function (require, module, exports) {
'use strict';

/**
 * Serialise.js — XML serialisation helpers
 *
 * DOM-backed reification of dafny/Serialise.dfy (E4XSerialise module).
 * Every function here has a corresponding proved Dafny function.
 *
 * @proof dafny/Serialise.dfy#E4XSerialise
 * @proof-status proven  (206 checks, 0 errors — see dafny:verify)
 */

// =============================================================================
// §10.1 — Escaping helpers
// =============================================================================

/**
 * Escape text node content for embedding in XML.
 * Replaces: & → &amp;,  < → &lt;
 *
 * @proof dafny/Serialise.dfy#EscapeText
 * @proof-status proven
 * @lemmas EscapeTextLenGE (|EscapeText(s)| >= |s|)
 *
 * @param {string} s
 * @returns {string}
 */
function escapeText(s) {
  return s.replace(/&/g, '&amp;').replace(/</g, '&lt;');
}

/**
 * Escape attribute value for embedding inside double-quoted attribute syntax.
 * Replaces: & → &amp;,  < → &lt;,  " → &quot;
 *
 * @proof dafny/Serialise.dfy#EscapeAttr
 * @proof-status proven
 * @lemmas EscapeAttrLenGE (|EscapeAttr(s)| >= |s|)
 *
 * @param {string} s
 * @returns {string}
 */
function escapeAttr(s) {
  return s.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/"/g, '&quot;');
}

// =============================================================================
// ToXMLString — main serialisation function  (ECMA-357 §10.1)
// =============================================================================

/**
 * Serialise a DOM node to its XML string representation.
 *
 * @ecma357 §10.1 (ToXMLString)
 *
 * @proof dafny/Serialise.dfy#ToXMLString
 *   Dispatches by node kind; structural invariants proved:
 *     SerialiseNonEmpty   — |ToXMLString(x)| > 0 for non-Text nodes
 *     SerialiseComment    — Comment output is "<!--" + value + "-->"
 *     SerialisePI         — PI output is "<?" + target + ... + "?>"
 *     SerialiseElementHasAngleBrackets — element starts "<" ends ">"
 *
 * @proof-status proven
 * @oracle-test oracle/test/serialise.test.js
 *
 * DOM mapping for each nodeType:
 *   1  Element                → <localName attrs>children</localName>
 *   2  Attribute              → localName="escapedValue"
 *   3  Text / 4 CDATA         → EscapeText(node.nodeValue)
 *   7  ProcessingInstruction  → <?target data?>
 *   8  Comment                → <!-- nodeValue -->
 *
 * @param {Node} node — any DOM node
 * @returns {string}
 */
function toXMLString(node) {
  switch (node.nodeType) {
    // ── Text (and CDATA, mapped to text in E4X) ──────────────────────────
    case 3:
    case 4:
      return escapeText(node.nodeValue || '');

    // ── Comment ──────────────────────────────────────────────────────────
    case 8:
      return `<!--${node.data || ''}-->`;

    // ── ProcessingInstruction ─────────────────────────────────────────────
    case 7: {
      const target = node.target || '_';
      const data   = node.data   || '';
      return `<?${target}${data.length > 0 ? ' ' + data : ''}?>`;
    }

    // ── Attribute (rarely serialised standalone) ──────────────────────────
    case 2:
      return `${node.localName}="${escapeAttr(node.value || '')}"`;

    // ── Element ───────────────────────────────────────────────────────────
    case 1: {
      const name = node.localName || '_';
      // Serialise attributes
      const attrs = Array.from(node.attributes || [])
        .map(a => ` ${a.localName}="${escapeAttr(a.value || '')}"`)
        .join('');
      // Serialise children recursively
      const children = Array.from(node.childNodes || [])
        .map(toXMLString)
        .join('');
      return `<${name}${attrs}>${children}</${name}>`;
    }

    default:
      throw new TypeError(`E5X Serialise: unsupported nodeType ${node.nodeType}`);
  }
}

module.exports = { escapeText, escapeAttr, toXMLString };

};
factories["XML.js"] = function (require, module, exports) {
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
  'removeNamespace', 'setLocalName', 'setNamespace',
  'removeChildAt', 'insertChildAt', 'replaceChildAt',
  'descendants', 'attribute', 'child', 'childIndex', 'parent', 'contains', 'copy',
  'hasOwnProperty', 'propertyIsEnumerable', 'filter', 'propertyNames',
  'constructor'
]);

/**
 * Read-only property trap.
 *
 * @ecma357 §9.1.1.1 [[Get]](P) and §9.1.1.6 [[HasProperty]](P) are internal methods.
 *   E4X spells them as property access. `set` and `deleteProperty` are [[Put]] and
 *   [[Delete]] (§9.1.1.2–3). Those operations are proved and are not wired up yet,
 *   so the traps throw.
 *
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
    throw new TypeError(
      'E5X: property assignment ([[Put]], ECMA-357 §9.1.1.2) is not available yet.'
    );
  },
  deleteProperty() {
    throw new TypeError(
      'E5X: property deletion ([[Delete]], ECMA-357 §9.1.1.3) is not available yet.'
    );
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
   * by that name. A canonical integer throws. Any other string is left unqueried.
   *
   * @ecma357 §13.4.4.12 XML.prototype.descendants ([name])
   * @proof dafny/Accessors.dfy#DescendantsByIdent
   * @proof-status proven
   * @oracle-test packages/runtime/test/navigate.test.js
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
   * Keep this XML value when the closed test holds. The value is filtered as
   * a one-item list. A general callback is rejected.
   *
   * @ecma357 §11.2.4 XML filtering predicate operator
   * @proof dafny/Accessors.dfy#FilterAccessor
   * @proof-status proven
   * @oracle-test packages/runtime/test/navigate.test.js
   * @param {{ true?: true, false?: true, kind?: string, localName?: string }} test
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
        if (this[DOM_NODE].nodeType !== 1) return asList([]);
        const attrs = this[DOM_NODE].attributes;
        if (parsed.localName === '*') {
          return asList(Array.from(attrs).map(a => new XML(a)));
        }
        // uri is always None in ParsePropertyKey (prototype subset).
        // The XMLPropertyKey.uri slot stays available for a later prefix lookup.
        const a = attrs.getNamedItem(parsed.localName);
        return asList(a ? [new XML(a)] : []);
      }

      // -----------------------------------------------------------------------
      // ChildQuery — filter [[Children]] (§9.1.1.1 step 5).
      // Non-element nodes have no children per WellFormed.
      // -----------------------------------------------------------------------
      case 'child': {
        if (this[DOM_NODE].nodeType !== 1) return asList([]);
        const kids = Array.from(this[DOM_NODE].childNodes);
        if (parsed.localName === '*') {
          // Wildcard with uri=None → ALL children (any kind); no Attribute nodes appear
          // in childNodes by DOM spec.  Corresponds to children() / L15.
          return asList(kids.map(c => new XML(c)));
        }
        // Named child query: only Element children with matching localName (L7).
        return asList(kids
          .filter(c => c.nodeType === 1 && c.localName === parsed.localName)
          .map(c => new XML(c)));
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
}

const {
  settings, setSettings, defaultSettings, setDefaultNamespace, getDefaultNamespace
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
  settings, setSettings, defaultSettings, setDefaultNamespace, getDefaultNamespace
};

};
factories["XMLList.js"] = function (require, module, exports) {
'use strict';

const { parsePropertyKey } = require('./XML');

/**
 * Item array. A symbol so the [[Get]] trap does not treat it as a property name.
 * @type {symbol}
 */
const LIST_ITEMS = Symbol('e5x.listItems');

const XMLLIST_MEMBERS = new Set([
  'length', 'item', 'children', 'attributes', 'elements', 'text', 'comments',
  'processingInstructions', 'hasComplexContent', 'hasSimpleContent',
  'descendants', 'attribute', 'child', 'parent', 'contains', 'copy',
  'hasOwnProperty', 'propertyIsEnumerable', 'filter', 'propertyNames',
  '_get', '_hasProperty', 'toString', 'toXMLString', 'valueOf', 'toArray', 'constructor'
]);

/**
 * Read-only property trap for XMLList. String keys go through [[Get]].
 * Assignment and deletion are [[Put]] / [[Delete]]. Those operations are
 * proved and are not wired up yet, so the traps throw.
 *
 * @ecma357 §9.2.1.1 XMLList.[[Get]](P)
 * @proof dafny/E4XListPrototype.dfy#Get
 * @proof-status proven
 */
const xmlListProxyHandler = {
  get(target, prop, receiver) {
    if (prop === LIST_ITEMS) return target[LIST_ITEMS];
    if (prop === Symbol.toStringTag) return 'XMLList';
    if (prop === Symbol.iterator) return target[Symbol.iterator].bind(receiver);
    if (typeof prop === 'symbol') return undefined;
    if (XMLLIST_MEMBERS.has(prop)) {
      const value = Reflect.get(target, prop, receiver);
      return typeof value === 'function' ? value.bind(receiver) : value;
    }
    return target._get.call(receiver, prop);
  },
  set() {
    throw new TypeError(
      'E5X: property assignment (XMLList.[[Put]], ECMA-357 §9.2.1.2) is not available yet.'
    );
  },
  deleteProperty() {
    throw new TypeError(
      'E5X: property deletion (XMLList.[[Delete]], ECMA-357 §9.2.1.3) is not available yet.'
    );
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
   *   that sequence plus the Proxy that dispatches [[Get]]. [[TargetObject]] and
   *   [[TargetProperty]] are not stored: write-through assignment is [[Put]],
   *   which is not wired up yet. The string form is ToXMLListFromString.
   */
  constructor(items = []) {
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
    return new Proxy(this, xmlListProxyHandler);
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
   * The items for which the closed test holds, in order.
   *
   * @ecma357 §11.2.4 XML filtering predicate operator
   * @proof dafny/Accessors.dfy#FilterAccessor
   * @proof-status proven
   * @oracle-test packages/runtime/test/navigate.test.js
   * @param {{ true?: true, false?: true, kind?: string, localName?: string }} test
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
    switch (parsed.kind) {
      case 'numeric':
        // Numeric: return the item at that index (or empty list if OOB).
        return new XMLList(parsed.index < this[LIST_ITEMS].length
          ? [this[LIST_ITEMS][parsed.index]]
          : []);
      case 'attr':
      case 'child':
        // Named / attr: aggregate _get(key) across all items.
        return new XMLList(this[LIST_ITEMS].flatMap(x => x._get(key).toArray()));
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

  /**
   * @proof dafny/Types.dfy#XMLList
   * @proof-status out-of-scope
   *   `Symbol.toStringTag` is an ECMAScript inspection hook, not an ECMA-357 operation.
   */
  get [Symbol.toStringTag]() { return 'XMLList'; }

  /**
   * @proof dafny/Types.dfy#XMLList
   * @proof-status out-of-scope
   *   Iteration yields the sequence in order. ECMA-357 `for-each-in` is removed from E5X.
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

module.exports = { XMLList };

};
factories["assemble.js"] = function (require, module, exports) {
'use strict';

// Assemble an XML or XMLList initialiser from a source string and
// already-evaluated holes. A backslash is not an escape. A hole is "{...}"
// with balanced braces, and the text inside the braces is ignored.
// Callers that start from a JavaScript tagged template rebuild that source
// by joining the raw parts with "{}".

const FAIL = { ok: false };
const { toXMLString: serialiseNode } = require('./Serialise');
const { escapeElementValue, escapeAttributeValue } = require('./specstring');

function isChar(cp) {
  const n = cp.codePointAt(0);
  return n === 0x9 || n === 0xA || n === 0xD ||
    (n >= 0x20 && n <= 0xD7FF) ||
    (n >= 0xE000 && n <= 0xFFFD) ||
    (n >= 0x10000 && n <= 0x10FFFF);
}

function isNameStart(cp) {
  const n = cp.codePointAt(0);
  return cp === ':' || (cp >= 'A' && cp <= 'Z') || cp === '_' || (cp >= 'a' && cp <= 'z') ||
    (n >= 0xC0 && n <= 0xD6) || (n >= 0xD8 && n <= 0xF6) || (n >= 0xF8 && n <= 0x2FF) ||
    (n >= 0x370 && n <= 0x37D) || (n >= 0x37F && n <= 0x1FFF) ||
    (n >= 0x200C && n <= 0x200D) || (n >= 0x2070 && n <= 0x218F) ||
    (n >= 0x2C00 && n <= 0x2FEF) || (n >= 0x3001 && n <= 0xD7FF) ||
    (n >= 0xF900 && n <= 0xFDCF) || (n >= 0xFDF0 && n <= 0xFFFD) ||
    (n >= 0x10000 && n <= 0xEFFFF);
}

function isNameChar(cp) {
  const n = cp.codePointAt(0);
  return isNameStart(cp) || cp === '-' || cp === '.' || (cp >= '0' && cp <= '9') ||
    n === 0xB7 || (n >= 0x0300 && n <= 0x036F) || (n >= 0x203F && n <= 0x2040);
}

function isS(cp) {
  return cp === ' ' || cp === '\t' || cp === '\n' || cp === '\r';
}

function isTagChar(cp) {
  return isChar(cp) && cp !== '=' && cp !== '>' && cp !== '{' &&
    cp !== "'" && cp !== '"' && cp !== '/' && !isS(cp);
}

function startsWith(cps, i, lit) {
  if (i + lit.length > cps.length) return false;
  for (let k = 0; k < lit.length; k++) {
    if (cps[i + k] !== lit[k]) return false;
  }
  return true;
}

function slice(cps, i, j) {
  return cps.slice(i, j).join('');
}

function ok(text, next, used) {
  return { ok: true, text, next, used };
}

function scanWsEnd(cps, i) {
  let j = i;
  while (j < cps.length && isS(cps[j])) j++;
  return j;
}

function scanTextEnd(cps, i) {
  let j = i;
  while (j < cps.length && cps[j] !== '{' && cps[j] !== '<' && isChar(cps[j])) j++;
  return j;
}

function scanQuoted(cps, i, quote) {
  let j = i;
  while (j < cps.length) {
    if (cps[j] === quote) return j + 1;
    if (!isChar(cps[j])) return null;
    j++;
  }
  return null;
}

function scanBalanced(cps, i, depth) {
  let j = i;
  let d = depth;
  while (j < cps.length) {
    if (cps[j] === '{') d++;
    else if (cps[j] === '}') {
      if (d === 1) return j + 1;
      if (d > 1) d--;
      else return null;
    }
    j++;
  }
  return null;
}

function parseXmlName(cps, i) {
  if (i >= cps.length || !isNameStart(cps[i])) return null;
  let j = i + 1;
  while (j < cps.length && isNameChar(cps[j])) j++;
  return { name: slice(cps, i, j), next: j };
}

function isXmlTarget(target) {
  return target.length === 3 &&
    (target[0] === 'x' || target[0] === 'X') &&
    (target[1] === 'm' || target[1] === 'M') &&
    (target[2] === 'l' || target[2] === 'L');
}

function parseComment(cps, i) {
  if (!startsWith(cps, i, '<!--')) return null;
  let j = i + 4;
  while (j < cps.length) {
    if (startsWith(cps, j, '-->')) return j + 3;
    if (startsWith(cps, j, '--')) return null;
    if (!isChar(cps[j])) return null;
    j++;
  }
  return null;
}

function parseCData(cps, i) {
  if (!startsWith(cps, i, '<![CDATA[')) return null;
  let j = i + 9;
  while (j < cps.length) {
    if (startsWith(cps, j, ']]>')) return j + 3;
    if (!isChar(cps[j])) return null;
    j++;
  }
  return null;
}

function parsePI(cps, i) {
  if (!startsWith(cps, i, '<?')) return null;
  const name = parseXmlName(cps, i + 2);
  if (!name || isXmlTarget(name.name)) return null;
  if (startsWith(cps, name.next, '?>')) return name.next + 2;
  if (name.next < cps.length && isS(cps[name.next])) {
    let j = scanWsEnd(cps, name.next);
    while (j < cps.length) {
      if (startsWith(cps, j, '?>')) return j + 2;
      if (!isChar(cps[j])) return null;
      j++;
    }
  }
  return null;
}

function markupRaw(cps, i) {
  let next = null;
  if (startsWith(cps, i, '<!--')) next = parseComment(cps, i);
  else if (startsWith(cps, i, '<![CDATA[')) next = parseCData(cps, i);
  else if (startsWith(cps, i, '<?')) next = parsePI(cps, i);
  if (next === null) return null;
  return { text: slice(cps, i, next), next };
}

function markupPrefix(cps, i) {
  return startsWith(cps, i, '<!--') ||
    startsWith(cps, i, '<![CDATA[') ||
    startsWith(cps, i, '<?');
}

function holeToString(hole) {
  if (typeof hole === 'string') return hole;
  if (hole && typeof hole.toString === 'function' && (hole.domNode || hole.toArray)) {
    return hole.toString();
  }
  return null;
}

function holeToXMLString(hole) {
  if (typeof hole === 'string') return escapeElementValue(hole);
  if (hole && typeof hole.toArray === 'function') {
    return hole.toArray().map((item) => serialiseNode(item.domNode)).join('');
  }
  if (hole && hole.domNode) return serialiseNode(hole.domNode);
  return null;
}

function holePiece(hole, mode) {
  if (mode === 'content') {
    const text = holeToXMLString(hole);
    if (text === null) return null;
    return text;
  }
  const text = holeToString(hole);
  if (text === null) return null;
  if (mode === 'attr') return '"' + escapeAttributeValue(text) + '"';
  if (mode === 'spread') return ' ' + text;
  return text;
}

function useHole(cps, i, holes, h, mode) {
  if (h >= holes.length || cps[i] !== '{') return FAIL;
  const next = scanBalanced(cps, i + 1, 1);
  if (next === null) return FAIL;
  const text = holePiece(holes[h], mode);
  if (text === null) return FAIL;
  return ok(text, next, h + 1);
}

function concatAsm(prefix, rest) {
  if (!rest.ok) return FAIL;
  return ok(prefix + rest.text, rest.next, rest.used);
}

function assembleAttributes(cps, i, holes, h) {
  const j = scanWsEnd(cps, i);
  if (j === i || j === cps.length) return ok('', i, h);
  if (cps[j] === '{') return useHole(cps, j, holes, h, 'spread');
  if (!isNameStart(cps[j])) return ok('', i, h);
  const name = parseXmlName(cps, j);
  if (!name) return FAIL;
  const eqAt = scanWsEnd(cps, name.next);
  if (eqAt === cps.length || cps[eqAt] !== '=') return FAIL;
  const valAt = scanWsEnd(cps, eqAt + 1);
  if (valAt === cps.length) return FAIL;
  if (cps[valAt] === '{') {
    const hole = useHole(cps, valAt, holes, h, 'attr');
    if (!hole.ok) return FAIL;
    const rest = assembleAttributes(cps, hole.next, holes, hole.used);
    return concatAsm(' ' + name.name + '=', concatAsm(hole.text, rest));
  }
  if (cps[valAt] === '"' || cps[valAt] === "'") {
    const next = scanQuoted(cps, valAt + 1, cps[valAt]);
    if (next === null) return FAIL;
    const rest = assembleAttributes(cps, next, holes, h);
    return concatAsm(' ' + name.name + '=', concatAsm(slice(cps, valAt, next), rest));
  }
  return FAIL;
}

function assembleTagName(cps, i, holes, h) {
  if (i < cps.length && cps[i] === '{') return useHole(cps, i, holes, h, 'tag');
  const name = parseXmlName(cps, i);
  if (!name) return FAIL;
  return ok(name.name, name.next, h);
}

function assembleTagContent(cps, i, holes, h) {
  const name = assembleTagName(cps, i, holes, h);
  if (!name.ok) return FAIL;
  const attrs = assembleAttributes(cps, name.next, holes, name.used);
  return concatAsm(name.text, attrs);
}

function assembleContent(cps, i, holes, h) {
  if (i === cps.length) return ok('', i, h);
  if (cps[i] === '{') {
    const hole = useHole(cps, i, holes, h, 'content');
    if (!hole.ok) return FAIL;
    return concatAsm(hole.text, assembleContent(cps, hole.next, holes, hole.used));
  }
  if (cps[i] !== '<') {
    if (!isChar(cps[i]) || cps[i] === '{') return FAIL;
    const j = scanTextEnd(cps, i);
    if (j === i) return FAIL;
    return concatAsm(slice(cps, i, j), assembleContent(cps, j, holes, h));
  }
  if (startsWith(cps, i, '</')) return ok('', i, h);
  if (markupPrefix(cps, i)) {
    const raw = markupRaw(cps, i);
    if (!raw) return FAIL;
    return concatAsm(raw.text, assembleContent(cps, raw.next, holes, h));
  }
  if (i + 1 < cps.length && (cps[i + 1] === '?' || cps[i + 1] === '!')) return FAIL;
  const elem = assembleElementAt(cps, i, holes, h);
  if (!elem.ok) return FAIL;
  return concatAsm(elem.text, assembleContent(cps, elem.next, holes, elem.used));
}

function assembleElementAt(cps, i, holes, h) {
  if (i === cps.length || cps[i] !== '<') return FAIL;
  if (startsWith(cps, i, '</')) return FAIL;
  if (i + 1 < cps.length && (cps[i + 1] === '?' || cps[i + 1] === '!')) return FAIL;
  const tag = assembleTagContent(cps, i + 1, holes, h);
  if (!tag.ok) return FAIL;
  const k = scanWsEnd(cps, tag.next);
  if (startsWith(cps, k, '/>')) return ok('<' + tag.text + '/>', k + 2, tag.used);
  if (k < cps.length && cps[k] === '>') {
    const content = assembleContent(cps, k + 1, holes, tag.used);
    if (!content.ok || !startsWith(cps, content.next, '</')) return FAIL;
    const endName = assembleTagName(cps, content.next + 2, holes, content.used);
    if (!endName.ok) return FAIL;
    const f = scanWsEnd(cps, endName.next);
    if (f < cps.length && cps[f] === '>') {
      return ok(
        '<' + tag.text + '>' + content.text + '</' + endName.text + '>',
        f + 1,
        endName.used
      );
    }
  }
  return FAIL;
}

function finishAsm(cps, holes, result) {
  if (!result.ok) return FAIL;
  if (result.next !== cps.length || result.used !== holes.length) return FAIL;
  return result;
}

/**
 * @ecma357 §11.1.4 XML initialiser
 * @proof dafny/Initialiser.dfy#AssembleXml
 * @proof-status proven
 * @oracle-test packages/runtime/test/literal.test.js
 * @param {string} source — initialiser text, holes written as balanced "{...}"
 * @param {Array<string|object>} holes — already-evaluated hole values, in order
 * @returns {string|null} assembled markup, or null when the grammar rejects it
 */
function assembleXml(source, holes) {
  const cps = Array.from(source);
  if (cps.length === 0) return null;
  if (markupPrefix(cps, 0)) {
    const raw = markupRaw(cps, 0);
    if (!raw || raw.next !== cps.length || holes.length !== 0) return null;
    return raw.text;
  }
  const result = finishAsm(cps, holes, assembleElementAt(cps, 0, holes, 0));
  return result.ok ? result.text : null;
}

/**
 * @ecma357 §11.1.5 XMLList initialiser
 * @proof dafny/Initialiser.dfy#AssembleXmlList
 * @proof-status proven
 * @oracle-test packages/runtime/test/literal.test.js
 * @param {string} source
 * @param {Array<string|object>} holes
 * @returns {string|null}
 */
function assembleXmlList(source, holes) {
  const cps = Array.from(source);
  if (!startsWith(cps, 0, '<>')) return null;
  const content = assembleContent(cps, 2, holes, 0);
  if (!content.ok || !startsWith(cps, content.next, '</>')) return null;
  if (content.next + 3 !== cps.length || content.used !== holes.length) return null;
  return content.text;
}

module.exports = { assembleXml, assembleXmlList };

};
factories["construct.js"] = function (require, module, exports) {
'use strict';

/**
 * Builders for the shapes Construct.dfy proves well-formed.
 *
 * The Babel plugin emits createElement(tag, attrs, ...children) and
 * createList(...items). Strings become text nodes. Escaping is left to
 * toXMLString. There is no parser and no namespace URI on constructed names
 * (uri = None), matching ParsePropertyKey.
 *
 * A child that already has a parent is embedded by [[DeepCopy]]. A parentless
 * child is inserted as that node.
 *
 * @proof dafny/Construct.dfy#CreateElement
 * @proof-status proven
 */

const { XML } = require('./XML');
const { XMLList } = require('./XMLList');

/** @type {Document|null} */
let ownerDocument = null;

/**
 * Document used when the host has no global `document` (Node tests).
 *
 * @proof dafny/Construct.dfy#CreateElement
 * @proof-status out-of-scope
 *   Dafny trees have no owner document. This is the DOM hosting hook.
 * @param {Document} doc
 */
function setOwnerDocument(doc) {
  if (!doc || typeof doc.createElement !== 'function') {
    throw new TypeError('E5X: setOwnerDocument requires a DOM Document.');
  }
  ownerDocument = doc;
}

/**
 * @returns {Document}
 */
function resolveDocument() {
  if (ownerDocument) return ownerDocument;
  if (typeof globalThis.document !== 'undefined' &&
      globalThis.document !== null &&
      typeof globalThis.document.createElement === 'function') {
    return globalThis.document;
  }
  throw new TypeError(
    'E5X: no DOM document. Call setOwnerDocument(doc) before createElement.'
  );
}

/**
 * @param {Element} parent
 * @param {string|XML|XMLList} child
 * @param {Document} doc
 */
function appendConstructed(parent, child, doc) {
  if (typeof child === 'string') {
    parent.appendChild(doc.createTextNode(child));
    return;
  }
  if (child instanceof XML) {
    const node = child.domNode;
    if (node.nodeType === 2) {
      throw new TypeError('E5X: attribute nodes cannot be element children (CreateElement).');
    }
    if (node.parentNode !== null) {
      const copied = child.copy().domNode;
      parent.appendChild(copied.ownerDocument === doc ? copied : doc.importNode(copied, true));
      return;
    }
    parent.appendChild(node);
    return;
  }
  if (child instanceof XMLList) {
    for (const item of child.toArray()) appendConstructed(parent, item, doc);
    return;
  }
  throw new TypeError('E5X: createElement child must be a string, XML, or XMLList.');
}

/**
 * @ecma357 §13.4.2 new XML() — element form, no parser
 * @proof dafny/Construct.dfy#CreateElement
 *   Requires a non-empty localName, attribute nodes for attrs, and no attribute
 *   nodes among children. `ensures` the result equals MakeElement and is WellFormed.
 * @proof-status proven
 * @oracle-test oracle/test/construct.test.js
 * @param {string} localName
 * @param {object|null} attrs  string values only. `null` means no attributes.
 * @param {...(string|XML|XMLList)} children
 * @returns {XML}
 */
function createElement(localName, attrs, ...children) {
  if (typeof localName !== 'string' || localName.length === 0) {
    throw new TypeError(
      'E5X: createElement requires a non-empty localName (CreateElement requires |localName| > 0).'
    );
  }
  const doc = resolveDocument();
  const el = doc.createElement(localName);
  if (attrs != null) {
    if (typeof attrs !== 'object' || Array.isArray(attrs)) {
      throw new TypeError('E5X: createElement attrs must be a plain object or null.');
    }
    for (const [name, value] of Object.entries(attrs)) {
      if (typeof name !== 'string' || name.length === 0) {
        throw new TypeError('E5X: attribute name must be a non-empty string (CreateAttribute).');
      }
      if (typeof value !== 'string') {
        throw new TypeError(
          `E5X: attribute "${name}" must be a string (CreateAttribute). Got ${typeof value}.`
        );
      }
      el.setAttribute(name, value);
    }
  }
  for (const child of children) appendConstructed(el, child, doc);
  return new XML(el);
}

/**
 * @ecma357 §9.2 XMLList
 * @proof dafny/Construct.dfy#CreateList
 *   Identity on a sequence of well-formed nodes. A string becomes CreateText.
 * @proof-status proven
 * @oracle-test oracle/test/construct.test.js
 * @param {...(string|XML|XMLList)} items
 * @returns {XMLList}
 */
function createList(...items) {
  const doc = resolveDocument();
  /** @type {XML[]} */
  const out = [];
  for (const item of items) {
    if (typeof item === 'string') {
      out.push(new XML(doc.createTextNode(item)));
    } else if (item instanceof XML) {
      out.push(item);
    } else if (item instanceof XMLList) {
      out.push(...item.toArray());
    } else {
      throw new TypeError('E5X: createList item must be a string, XML, or XMLList.');
    }
  }
  return new XMLList(out);
}

module.exports = { createElement, createList, setOwnerDocument };

};
factories["fromString.js"] = function (require, module, exports) {
'use strict';

// String conversion for the XML and XMLList constructors.
// §10.3.1 and §10.4.1 wrap the string in <parent xmlns='defaultNamespace'>,
// parse it, and unwrap the children. The uri is not escaped. A quote in
// the uri makes the wrapper ill-formed and the parse fails.
// ignoreComments, ignoreProcessingInstructions, and ignoreWhitespace come
// from the settings cell. linkedom does not apply xmlns, so each element
// records the default namespace from that wrapper.
//
// The fragment must pass AssembleXmlList before the host parser sees it.
// A lenient DOMParser would otherwise repair a mismatched tag.

const { assembleXmlList } = require('./assemble');
const { getDefaultNamespace, settings } = require('./settings');
const { setNameUri } = require('./nameuri');
const { addBinding } = require('./nsbind');

/** @type {Function|null} */
let DOMParserImpl = null;

/**
 * Host parser used when the environment has no global DOMParser.
 * Node examples pass linkedom's DOMParser. Browsers already have one.
 *
 * @proof dafny/ToXml.dfy#ToXMLFromString
 * @proof-status out-of-scope
 *   Dafny parses with E4XXmlParse. This is the DOM hosting hook, the same
 *   kind of hook as setOwnerDocument.
 * @param {Function} Parser
 */
function setDOMParser(Parser) {
  if (typeof Parser !== 'function') {
    throw new TypeError('E5X: setDOMParser requires a DOMParser constructor.');
  }
  DOMParserImpl = Parser;
}

function resolveDOMParser() {
  if (DOMParserImpl) return DOMParserImpl;
  if (typeof globalThis.DOMParser === 'function') return globalThis.DOMParser;
  throw new TypeError(
    'E5X: no DOMParser. In Node, call setDOMParser(DOMParser) from linkedom.'
  );
}

function parentString(s) {
  return "<parent xmlns='" + getDefaultNamespace().uri + "'>" + s + '</parent>';
}

function stamp(node, inherited) {
  if (node.nodeType !== 1) return;
  let uri = inherited;
  if (typeof node.hasAttribute === 'function' && node.hasAttribute('xmlns')) {
    const declared = node.getAttribute('xmlns');
    uri = declared === '' ? null : declared;
    node.removeAttribute('xmlns');
  }
  const prefixed = [];
  if (node.attributes) {
    for (const attr of Array.from(node.attributes)) {
      const raw = attr.name || attr.nodeName || '';
      if (raw.startsWith('xmlns:')) {
        prefixed.push({ prefix: raw.slice(6), uri: attr.value });
        node.removeAttribute(raw);
      }
    }
  }
  setNameUri(node, uri);
  if (uri !== null) addBinding(node, '', uri);
  for (const decl of prefixed) addBinding(node, decl.prefix, decl.uri);
  for (const child of Array.from(node.childNodes)) stamp(child, uri);
}

function isXmlWhitespace(s) {
  return /^[ \t\n\r]*$/.test(s);
}

function prune(node) {
  if (node.nodeType !== 1) return;
  const opts = settings();
  for (const child of Array.from(node.childNodes)) {
    if (child.nodeType === 8 && opts.ignoreComments) {
      node.removeChild(child);
    } else if (child.nodeType === 7 && opts.ignoreProcessingInstructions) {
      node.removeChild(child);
    } else if ((child.nodeType === 3 || child.nodeType === 4) &&
               opts.ignoreWhitespace && isXmlWhitespace(child.nodeValue || '')) {
      node.removeChild(child);
    } else if (child.nodeType === 1) {
      prune(child);
    }
  }
}

function parseFailed(doc, root) {
  if (!root) return true;
  if (root.localName === 'parsererror') return true;
  if (typeof doc.getElementsByTagName === 'function' &&
      doc.getElementsByTagName('parsererror').length > 0) return true;
  return root.localName !== 'parent';
}

function parseParent(s) {
  if (assembleXmlList('<>' + s + '</>', []) === null) {
    throw new TypeError('E5X: XML literal is not well-formed.');
  }
  const Parser = resolveDOMParser();
  let doc;
  try {
    doc = new Parser().parseFromString(parentString(s), 'text/xml');
  } catch {
    throw new TypeError('E5X: XML literal is not well-formed.');
  }
  const root = doc.documentElement;
  if (parseFailed(doc, root)) {
    throw new TypeError('E5X: XML literal is not well-formed.');
  }
  // The wrapper is ParentString: xmlns is the default-namespace cell.
  // An empty uri is None. A host that drops the xmlns attribute still
  // starts the walk from that cell; a real xmlns attribute replaces it.
  const fallback = getDefaultNamespace().uri;
  stamp(root, fallback === '' ? null : fallback);
  prune(root);
  return root;
}

/**
 * @ecma357 §10.3.1 ToXML applied to a string, §13.4.1 XML constructor
 * @proof dafny/ToXml.dfy#ToXMLFromString
 * @proof-status proven
 * @oracle-test packages/runtime/test/literal.test.js
 * @param {string} s
 * @returns {Node}
 */
function xmlNodeFromString(s) {
  const root = parseParent(s);
  const kids = Array.from(root.childNodes);
  if (kids.length === 0) return root.ownerDocument.createTextNode('');
  if (kids.length > 1) throw new TypeError('E5X: XML literal is not well-formed.');
  root.removeChild(kids[0]);
  return kids[0];
}

/**
 * @ecma357 §10.4.1 ToXMLList applied to a string, §13.5.1 XMLList constructor
 * @proof dafny/ToXml.dfy#ToXMLListFromString
 * @proof-status proven
 * @oracle-test packages/runtime/test/literal.test.js
 * @param {string} s
 * @returns {Node[]}
 */
function listNodesFromString(s) {
  const root = parseParent(s);
  const kids = Array.from(root.childNodes);
  for (const kid of kids) root.removeChild(kid);
  return kids;
}

module.exports = { setDOMParser, xmlNodeFromString, listNodesFromString };

};
factories["index.js"] = function (require, module, exports) {
'use strict';
/**
 * @e5x/runtime — public API
 *
 * Exports only what is formally proved in Dafny.
 * Per TRACEABILITY.md: functions may only appear here once
 * @proof-status is `proven` or `axiomatized`.
 *
 * Read path: Prototype.dfy, Core.dfy, E4XListPrototype.dfy, Serialise.dfy.
 * Mutations: E4xMutations.dfy (InsertChild and ReplaceChild are axiomatized).
 * Constructors: Construct.dfy (createElement, createList).
 * Literals: Initialiser.dfy (xml, xmlList) and ToXml.dfy (string constructors).
 */
const { XML, domNodeKind, parsePropertyKey, DOM_NODE_KIND, VALID_NODE_KINDS,
        escapeText, escapeAttr, serialiseNode,
        settings, setSettings, defaultSettings, setDefaultNamespace, getDefaultNamespace
      } = require('./XML');
const { QName } = require('./QName');
const { XMLList } = require('./XMLList');
const { Namespace, NoNamespace } = require('./Namespace');
const { createElement, createList, setOwnerDocument } = require('./construct');
const { xml, xmlList } = require('./template');
const { setDOMParser } = require('./fromString');
const { isXMLName } = require('./xmlname');

module.exports = {
  XML, QName, XMLList, Namespace, NoNamespace,
  domNodeKind, parsePropertyKey,
  escapeText, escapeAttr, serialiseNode,
  DOM_NODE_KIND, VALID_NODE_KINDS,
  createElement, createList, setOwnerDocument,
  xml, xmlList, setDOMParser, isXMLName,
  settings, setSettings, defaultSettings, setDefaultNamespace, getDefaultNamespace
};

};
factories["nameuri.js"] = function (require, module, exports) {
'use strict';

// E4X [[Name]].uri for a DOM node.
// null is None. A string, including "", is Some.
// A parsed document stores the uri here because linkedom's element
// namespaceURI is the XHTML namespace for every element. A host that
// already records the XML namespace is overridden by the same stamp,
// which follows the xmlns declarations on the wrapper.

/** @type {WeakMap<Node, string|null>} */
const uris = new WeakMap();

/**
 * @proof dafny/Types.dfy#QName
 * @proof-status axiomatized
 *   Host store for [[Name]].uri. null is None. A string, including "", is Some.
 * @param {Node} node
 * @returns {boolean}
 */
function hasNameUri(node) {
  return uris.has(node);
}

/**
 * @proof dafny/Types.dfy#QName
 * @proof-status axiomatized
 * @param {Node} node
 * @returns {string|null|undefined}
 */
function getNameUri(node) {
  return uris.get(node);
}

/**
 * @proof dafny/Types.dfy#QName
 * @proof-status axiomatized
 * @param {Node} node
 * @param {string|null} uri
 */
function setNameUri(node, uri) {
  uris.set(node, uri);
}

/**
 * @param {Node} node
 * @returns {string|null}
 */
function readDomUri(node) {
  const actual = node.namespaceURI;
  if (actual == null) return null;
  return actual;
}

/**
 * @proof dafny/Types.dfy#QName
 * @proof-status axiomatized
 * @param {Node} node
 * @returns {string|null}
 */
function elementUri(node) {
  if (uris.has(node)) return uris.get(node);
  return readDomUri(node);
}

/**
 * @proof dafny/Types.dfy#QName
 * @proof-status axiomatized
 * @param {Node} node
 * @returns {string|null}
 */
function attributeUri(node) {
  if (uris.has(node)) return uris.get(node);
  return readDomUri(node);
}

/**
 * @proof dafny/Types.dfy#QName
 * @proof-status axiomatized
 * @param {Node} src
 * @param {Node} dst
 */
function copyNameUri(src, dst) {
  if (uris.has(src)) uris.set(dst, uris.get(src));
}

module.exports = {
  hasNameUri, getNameUri, setNameUri, elementUri, attributeUri, copyNameUri
};

};
factories["navigate.js"] = function (require, module, exports) {
'use strict';

// Navigation that refines the proved read surface.
// A residue descendant name is not turned into a child query.
// child() accepts a canonical digit string only.

const { QName } = require('./QName');

const FILTER_MSG =
  'E5X: filter accepts { true: true }, { false: true }, { kind }, or { localName }. ' +
  'Other tests use for...of or toArray().';

const NODE_KINDS = new Set([
  'element', 'attribute', 'text', 'comment', 'processing-instruction'
]);

function isCanonicalDigits(s) {
  return typeof s === 'string' && /^(0|[1-9]\d*)$/.test(s);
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
    throw new TypeError('E5X: descendants expects no name, "*", "@name", or a QName.');
  }
  if (isCanonicalDigits(name)) {
    throw new TypeError('E5X: descendants rejects a canonical integer name.');
  }
  if (name.startsWith('@')) {
    return { kind: 'attr', localName: name.slice(1), uri: '' };
  }
  if (name === '*') return { kind: 'child', localName: '*', uri: null };
  throw new TypeError(
    'E5X: descendants does not query a residue string. Pass "*", "@name", or a QName.'
  );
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
 * @oracle-test packages/runtime/test/navigate.test.js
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
 * @oracle-test packages/runtime/test/navigate.test.js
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

function attributesNamed(xml, attributeName) {
  const { XML } = require('./XML');
  const { XMLList: List } = require('./XMLList');
  const node = xml.domNode;
  if (node.nodeType !== 1) return new List([]);
  const out = [];
  for (const attr of Array.from(node.attributes)) {
    if (attrMatches(attr, attributeName, '')) out.push(new XML(attr));
  }
  return new List(out);
}

/**
 * @ecma357 §13.4.4.4 XML.prototype.attribute (attributeName)
 * @proof dafny/Prototype.dfy#attribute
 * @proof-status proven
 * @oracle-test packages/runtime/test/navigate.test.js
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
 * @oracle-test packages/runtime/test/navigate.test.js
 * @param {import('./XMLList').XMLList} list
 * @param {string} attributeName
 * @returns {import('./XMLList').XMLList}
 */
function attributeList(list, attributeName) {
  if (typeof attributeName !== 'string') {
    throw new TypeError('E5X: attribute expects a string attribute name.');
  }
  const { XMLList } = require('./XMLList');
  const out = [];
  for (const item of list.toArray()) out.push(...attributesNamed(item, attributeName).toArray());
  return new XMLList(out);
}

/**
 * @ecma357 §13.4.4.6 XML.prototype.child (propertyName)
 * @proof dafny/Internal.dfy#ChildIndex
 * @proof-status proven
 * @oracle-test packages/runtime/test/navigate.test.js
 * @param {import('./XML').XML} xml
 * @param {string} propertyName
 * @returns {import('./XMLList').XMLList}
 */
function childByIndex(xml, propertyName) {
  const { XMLList } = require('./XMLList');
  if (!isCanonicalDigits(propertyName)) {
    throw new TypeError(
      'E5X: child accepts a canonical digit string ("0", "1", …). Other spellings are outside this method.'
    );
  }
  const kids = xml.children();
  if (!canonicalInRange(propertyName, kids.length())) return new XMLList([]);
  return kids._get(propertyName);
}

/**
 * @ecma357 §13.5.4.4 XMLList.prototype.child (propertyName)
 * @proof dafny/Internal.dfy#ChildIndexList
 * @proof-status proven
 * @oracle-test packages/runtime/test/navigate.test.js
 * @param {import('./XMLList').XMLList} list
 * @param {string} propertyName
 * @returns {import('./XMLList').XMLList}
 */
function childList(list, propertyName) {
  const { XMLList } = require('./XMLList');
  if (!isCanonicalDigits(propertyName)) {
    throw new TypeError(
      'E5X: child accepts a canonical digit string ("0", "1", …). Other spellings are outside this method.'
    );
  }
  const out = [];
  for (const item of list.toArray()) {
    const found = childByIndex(item, propertyName);
    if (found.length() > 0) out.push(...found.toArray());
  }
  return new XMLList(out);
}

/**
 * @ecma357 §13.4.4.7 XML.prototype.childIndex()
 * @proof dafny/Heap.dfy#ChildIndex
 * @proof-status proven
 * @oracle-test packages/runtime/test/navigate.test.js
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
 * @oracle-test packages/runtime/test/navigate.test.js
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
 * @oracle-test packages/runtime/test/navigate.test.js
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
 * @oracle-test packages/runtime/test/navigate.test.js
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
 * @oracle-test packages/runtime/test/navigate.test.js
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
 * @oracle-test packages/runtime/test/navigate.test.js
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
 * @oracle-test packages/runtime/test/navigate.test.js
 * @param {import('./XMLList').XMLList} list
 * @returns {import('./XMLList').XMLList}
 */
function copyXmlList(list) {
  const { XMLList } = require('./XMLList');
  return new XMLList(list.toArray().map(item => copyXml(item)));
}

/**
 * @ecma357 §13.4.4.14 XML.prototype.hasOwnProperty (P)
 * @proof dafny/Internal.dfy#HasOwnPropertyInstance
 * @proof-status proven
 * @oracle-test packages/runtime/test/navigate.test.js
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
 * @oracle-test packages/runtime/test/navigate.test.js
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
 * @oracle-test packages/runtime/test/navigate.test.js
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
 * @oracle-test packages/runtime/test/navigate.test.js
 * @param {import('./XMLList').XMLList} list
 * @param {string} propertyName
 * @returns {boolean}
 */
function enumerableList(list, propertyName) {
  requireStringKey(propertyName);
  return canonicalInRange(propertyName, list.length());
}

function parseFilter(test) {
  if (test === null || typeof test !== 'object' || Array.isArray(test)) {
    throw new TypeError(FILTER_MSG);
  }
  const keys = Object.keys(test);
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
  return xml.nodeKind() === 'element' && xml.localName() === test.localName;
}

/**
 * @ecma357 §11.2.4 XML filtering predicate operator
 * @proof dafny/Accessors.dfy#FilterAccessor
 * @proof-status proven
 * @oracle-test packages/runtime/test/navigate.test.js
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
 * @oracle-test packages/runtime/test/navigate.test.js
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
 * @oracle-test packages/runtime/test/navigate.test.js
 * @returns {string[]}
 */
function propertyNamesXml() {
  return ['0'];
}

/**
 * @ecma357 §12.2 The for-in Statement
 * @proof dafny/Statements.dfy#ForIn
 * @proof-status proven
 * @oracle-test packages/runtime/test/navigate.test.js
 * @param {import('./XMLList').XMLList} list
 * @returns {string[]}
 */
function propertyNamesList(list) {
  const names = [];
  const count = list.length();
  for (let i = 0; i < count; i++) names.push(String(i));
  return names;
}

module.exports = {
  descendantsOf,
  descendantsList,
  attributeByName,
  attributeList,
  childByIndex,
  childList,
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
  propertyNamesList
};

};
factories["nsbind.js"] = function (require, module, exports) {
'use strict';

/**
 * Per-element [[InScopeNamespaces]] store.
 *
 * ECMA-357 §9.1.1.13 and E4xMutations.dfy#LocalNsBindings store bindings on
 * the element. They do not inherit from ancestors. Xdm.dfy#ComputedNsBindings
 * (XDM dm:namespace-bindings) is a different function and is not used here.
 *
 * Deviation from the DOM: an xmlns attribute would add an attribute node and
 * would change attrIds. AddNamespaceBinding's postcondition keeps attrIds,
 * childIds, and every other node unchanged. The subset serialiser ignores
 * nsBind. ToXMLStringSpec reads these bindings when it emits xmlns. A WeakMap
 * keyed by element identity is that set.
 *
 * @proof dafny/E4xMutations.dfy#LocalNsBindings
 * @proof-status proven
 */

/** @type {WeakMap<Node, Map<string, {prefix: string, uri: string}>>} */
const bindings = new WeakMap();

/**
 * @param {Node} node
 * @returns {{prefix: string, uri: string}[]}
 *
 * @proof dafny/E4xMutations.dfy#LocalNsBindings
 * @proof-status proven
 */
function getBindings(node) {
  const map = bindings.get(node);
  if (!map) return [];
  return [...map.values()];
}

/**
 * Replace any binding with the same prefix, then add `prefix → uri`.
 * Matches AddNamespaceBinding: `newBind = {b in old | b.prefix != ns.prefix} + {ns}`.
 *
 * @param {Node} node
 * @param {string} prefix
 * @param {string} uri
 *
 * @proof dafny/E4xMutations.dfy#AddNamespaceBinding
 * @proof-status proven
 */
function addBinding(node, prefix, uri) {
  let map = bindings.get(node);
  if (!map) {
    map = new Map();
    bindings.set(node, map);
  }
  map.set(prefix, { prefix, uri });
}

/**
 * Delete the binding with this prefix. AddInScopeNamespace removes the
 * last binding with that prefix when its uri differs, then appends, so
 * the prefix moves to the end of the set.
 *
 * @proof dafny/Names.dfy#AddInScopeNamespace
 * @proof-status proven
 * @param {Node} node
 * @param {string} prefix
 */
function removeBinding(node, prefix) {
  const map = bindings.get(node);
  if (!map) return;
  map.delete(prefix);
}

/**
 * Drop the earliest binding that matches `pred`.
 * RemoveNamespace drops one in-scope namespace, then recurses into
 * element children.
 *
 * @proof dafny/Names.dfy#RemoveNamespace
 * @proof-status proven
 * @param {Node} node
 * @param {(binding: {prefix: string, uri: string}) => boolean} pred
 */
function dropFirstBinding(node, pred) {
  const map = bindings.get(node);
  if (!map) return;
  for (const [prefix, binding] of map) {
    if (pred(binding)) {
      map.delete(prefix);
      return;
    }
  }
}

module.exports = { getBindings, addBinding, removeBinding, dropFirstBinding };

};
factories["nsops.js"] = function (require, module, exports) {
'use strict';

// Parent-aware namespace methods. Heap.dfy walks [[Parent]]. An attribute's
// parent is its owner element. Names.dfy#RemoveNamespace, SetLocalName, and
// SetNamespace are the updates. An attribute setNamespace stops after the
// name change. A null uri throws, which is [[GetNamespace]] step 1.

const { makeNamespace } = require('./Namespace');
const { QName } = require('./QName');
const { getBindings, addBinding, removeBinding, dropFirstBinding } = require('./nsbind');
const { elementUri, attributeUri, setNameUri, hasNameUri, getNameUri } = require('./nameuri');

function parentElement(node) {
  if (node.nodeType === 2) return node.ownerElement || null;
  const parent = node.parentNode;
  if (!parent || parent.nodeType !== 1) return null;
  return parent;
}

function asRecords(node) {
  if (node.nodeType !== 1) return [];
  return getBindings(node).map(b => ({ uri: b.uri, prefix: b.prefix }));
}

function visibleFrom(acc, records) {
  for (const ns of records) {
    if (!acc.some(item => item.prefix === ns.prefix)) acc.push(ns);
  }
  return acc;
}

function inScopeWalk(node, acc) {
  visibleFrom(acc, asRecords(node));
  const parent = parentElement(node);
  if (!parent) return acc;
  return inScopeWalk(parent, acc);
}

function toNamespace(record) {
  return makeNamespace(record.uri, record.prefix);
}

/**
 * @ecma357 §13.4.4.17 XML.prototype.inScopeNamespaces()
 * @proof dafny/Heap.dfy#InScopeNamespacesOf
 * @proof-status proven
 * @param {Node} node
 * @returns {import('./Namespace').Namespace[]}
 */
function inScopeNamespaces(node) {
  return inScopeWalk(node, []).map(toNamespace);
}

function ancestorNamespaces(node) {
  const parent = parentElement(node);
  if (!parent) return [];
  return inScopeWalk(parent, []);
}

/**
 * @ecma357 §13.4.4.24 XML.prototype.namespaceDeclarations()
 * @proof dafny/Heap.dfy#NamespaceDeclarationsOf
 * @proof-status proven
 * @param {Node} node
 * @returns {import('./Namespace').Namespace[]}
 */
function namespaceDeclarations(node) {
  if (node.nodeType !== 1) return [];
  const ancestors = ancestorNamespaces(node);
  const own = asRecords(node);
  const kept = [];
  for (const ns of own) {
    const seen = ancestors.some(item => item.prefix === ns.prefix && item.uri === ns.uri);
    if (!seen) kept.push(ns);
  }
  return kept.map(toNamespace);
}

function namespaceFromUri(s) {
  if (s === '') return { uri: '', prefix: '' };
  return { uri: s, prefix: null };
}

function getNamespace(uri, records) {
  for (const ns of records) {
    if (ns.uri === uri) return ns;
  }
  return namespaceFromUri(uri);
}

function nodeUri(node) {
  if (node.nodeType === 1) return elementUri(node);
  if (node.nodeType === 2) return attributeUri(node);
  return null;
}

/**
 * @ecma357 §13.4.4.23 XML.prototype.namespace ([prefix])
 * @proof dafny/Heap.dfy#NamespaceOfOmitted
 * @proof-status proven
 * @param {Node} node
 * @param {string} [prefix]
 * @returns {import('./Namespace').Namespace|null|undefined}
 */
function namespaceOf(node, prefix) {
  const kind = node.nodeType;
  if (prefix === undefined) {
    if (kind === 3 || kind === 4 || kind === 8 || kind === 7) return null;
    if (kind !== 1 && kind !== 2) {
      throw new TypeError('E5X: namespace() does not support nodeType ' + kind + '.');
    }
    const uri = nodeUri(node);
    if (uri === null) {
      throw new TypeError('E5X: namespace() requires a namespace uri (§13.3.5.4).');
    }
    const found = getNamespace(uri, inScopeWalk(node, []));
    return toNamespace(found);
  }
  if (typeof prefix !== 'string') {
    throw new TypeError('E5X: namespace(prefix) expects a string.');
  }
  const found = inScopeWalk(node, []).find(ns => ns.prefix === prefix);
  if (!found) return undefined;
  return toNamespace(found);
}

function asNamespace(value) {
  const { Namespace } = require('./Namespace');
  if (value instanceof Namespace) return { uri: value.uri, prefix: value.prefix };
  if (typeof value === 'string') return namespaceFromUri(value);
  if (value instanceof QName) {
    if (value.uri === null) {
      throw new TypeError('E5X: a QName namespace argument requires a uri.');
    }
    return { uri: value.uri, prefix: null };
  }
  throw new TypeError('E5X: expected a Namespace, a string, or a QName with a uri.');
}

function assertResolved(node) {
  if (node.nodeType !== 1) return;
  if (elementUri(node) === null) {
    throw new TypeError('E5X: removeNamespace requires a namespace uri on the element.');
  }
  for (const attr of Array.from(node.attributes || [])) {
    if (attributeUri(attr) === null) {
      throw new TypeError('E5X: removeNamespace requires a namespace uri on every attribute.');
    }
  }
  for (const child of Array.from(node.childNodes || [])) {
    if (child.nodeType === 1) assertResolved(child);
  }
}

function removeAt(node, ns) {
  if (node.nodeType !== 1) return;
  assertResolved(node);
  const nameUri = elementUri(node);
  if (getNamespace(nameUri, asRecords(node)).uri === ns.uri) return;
  for (const attr of Array.from(node.attributes || [])) {
    if (attributeUri(attr) === ns.uri) return;
  }
  if (ns.prefix === null) dropFirstBinding(node, b => b.uri === ns.uri);
  else dropFirstBinding(node, b => b.uri === ns.uri && b.prefix === ns.prefix);
  for (const child of Array.from(node.childNodes || [])) {
    if (child.nodeType === 1) removeAt(child, ns);
  }
}

/**
 * @ecma357 §13.4.4.31 XML.prototype.removeNamespace (namespace)
 * @proof dafny/Names.dfy#RemoveNamespace
 * @proof-status proven
 * @param {Node} node
 * @param {import('./Namespace').Namespace|string|QName} value
 */
function removeNamespace(node, value) {
  removeAt(node, asNamespace(value));
}

function localNameOf(node) {
  if (node.nodeType === 7) return node.target;
  return node.localName;
}

function replaceNode(node, localName, uri) {
  const doc = node.ownerDocument;
  if (node.nodeType === 1) {
    const created = doc.createElement(localName);
    for (const attr of Array.from(node.attributes || [])) {
      const createdAttr = doc.createAttribute(attr.localName || attr.name);
      createdAttr.value = attr.value;
      created.setAttributeNode(createdAttr);
      if (hasNameUri(attr)) setNameUri(createdAttr, getNameUri(attr));
    }
    while (node.firstChild) created.appendChild(node.firstChild);
    for (const binding of getBindings(node)) addBinding(created, binding.prefix, binding.uri);
    setNameUri(created, uri);
    if (node.parentNode) node.parentNode.replaceChild(created, node);
    return created;
  }
  if (node.nodeType === 2) {
    const created = doc.createAttribute(localName);
    created.value = node.value;
    setNameUri(created, uri);
    const owner = node.ownerElement;
    if (owner) {
      owner.removeAttributeNode(node);
      owner.setAttributeNode(created);
    }
    return created;
  }
  if (node.nodeType === 7) {
    const created = doc.createProcessingInstruction(localName, node.data || '');
    if (node.parentNode) node.parentNode.replaceChild(created, node);
    return created;
  }
  return node;
}

/**
 * @ecma357 §13.4.4.34 XML.prototype.setLocalName (name)
 * @proof dafny/Names.dfy#SetLocalName
 * @proof-status proven
 * @param {Node} node
 * @param {string|QName} name
 * @returns {Node}
 */
function setLocalName(node, name) {
  let local;
  if (typeof name === 'string') local = name;
  else if (name instanceof QName) local = name.localName;
  else throw new TypeError('E5X: setLocalName expects a string or a QName.');
  const kind = node.nodeType;
  if (kind === 3 || kind === 4 || kind === 8) return node;
  if (kind !== 1 && kind !== 2 && kind !== 7) return node;
  if (kind === 7 && !node.target) return node;
  if (localNameOf(node) === local) return node;
  const uri = kind === 7 ? null : nodeUri(node);
  return replaceNode(node, local, uri);
}

function addInScope(node, ns) {
  if (node.nodeType !== 1) return;
  if (ns.prefix === null) return;
  if (ns.prefix === '' && elementUri(node) === '') return;
  const existing = asRecords(node).filter(item => item.prefix === ns.prefix);
  const last = existing[existing.length - 1];
  if (last && last.uri !== ns.uri) removeBinding(node, ns.prefix);
  if (!last || last.uri !== ns.uri) addBinding(node, ns.prefix, ns.uri);
}

/**
 * @ecma357 §13.4.4.36 XML.prototype.setNamespace (ns)
 * @proof dafny/Names.dfy#SetNamespace
 * @proof-status proven
 * @param {Node} node
 * @param {import('./Namespace').Namespace|string|QName} value
 * @returns {Node}
 */
function setNamespace(node, value) {
  const kind = node.nodeType;
  if (kind === 3 || kind === 4 || kind === 8 || kind === 7) return node;
  if (kind !== 1 && kind !== 2) return node;
  const ns = asNamespace(value);
  const local = localNameOf(node);
  let renamed = node;
  if (nodeUri(node) !== ns.uri) renamed = replaceNode(node, local, ns.uri);
  else setNameUri(renamed, ns.uri);
  if (renamed.nodeType === 2) return renamed;
  addInScope(renamed, ns);
  return renamed;
}

module.exports = {
  inScopeNamespaces, namespaceDeclarations, namespaceOf, removeNamespace, setLocalName, setNamespace
};

};
factories["settings.js"] = function (require, module, exports) {
'use strict';

// One settings record and one default-namespace cell.
// setSettings(null | undefined | omitted) restores DefaultSettings.
// A non-object leaves the record. An object copies a property only when
// its type matches. prettyIndent accepts an integer, including negatives.
// A non-integer Number is outside the record and is rejected.
//
// The default namespace is DefaultXmlNamespace: new Namespace("", s),
// which is NamespaceTwo(Some(""), s). There is no scope-chain walk.

const { Namespace, makeNamespace } = require('./Namespace');

const DEFAULTS = Object.freeze({
  ignoreComments: true,
  ignoreProcessingInstructions: true,
  ignoreWhitespace: true,
  prettyPrinting: true,
  prettyIndent: 2
});

let current = {
  ignoreComments: true,
  ignoreProcessingInstructions: true,
  ignoreWhitespace: true,
  prettyPrinting: true,
  prettyIndent: 2
};

/** @type {Namespace} */
let defaultNamespace = new Namespace();

function copySettings(s) {
  return {
    ignoreComments: s.ignoreComments,
    ignoreProcessingInstructions: s.ignoreProcessingInstructions,
    ignoreWhitespace: s.ignoreWhitespace,
    prettyPrinting: s.prettyPrinting,
    prettyIndent: s.prettyIndent
  };
}

/**
 * @ecma357 §13.4.3.9 XML.defaultSettings()
 * @proof dafny/Settings.dfy#DefaultSettings
 * @proof-status proven
 * @oracle-test packages/runtime/test/pretty.test.js
 * @returns {{ignoreComments: boolean, ignoreProcessingInstructions: boolean, ignoreWhitespace: boolean, prettyPrinting: boolean, prettyIndent: number}}
 */
function defaultSettings() {
  return copySettings(DEFAULTS);
}

/**
 * @ecma357 §13.4.3.7 XML.settings()
 * @proof dafny/Settings.dfy#Settings
 * @proof-status proven
 * @oracle-test packages/runtime/test/pretty.test.js
 * @returns {{ignoreComments: boolean, ignoreProcessingInstructions: boolean, ignoreWhitespace: boolean, prettyPrinting: boolean, prettyIndent: number}}
 */
function settings() {
  return copySettings(current);
}

/**
 * @ecma357 §13.4.3.8 XML.setSettings ([settings])
 * @proof dafny/Settings.dfy#SetSettings
 * @proof-status proven
 * @oracle-test packages/runtime/test/pretty.test.js
 * @param {object|null|undefined} [arg]
 */
function setSettings(arg) {
  if (arguments.length === 0 || arg === null || arg === undefined) {
    current = copySettings(DEFAULTS);
    return;
  }
  if (typeof arg !== 'object') return;
  const next = copySettings(current);
  for (const key of [
    'ignoreComments',
    'ignoreProcessingInstructions',
    'ignoreWhitespace',
    'prettyPrinting'
  ]) {
    if (Object.prototype.hasOwnProperty.call(arg, key) && typeof arg[key] === 'boolean') {
      next[key] = arg[key];
    }
  }
  if (Object.prototype.hasOwnProperty.call(arg, 'prettyIndent') &&
      typeof arg.prettyIndent === 'number') {
    if (!Number.isInteger(arg.prettyIndent)) {
      throw new TypeError('E5X: prettyIndent must be an integer.');
    }
    next.prettyIndent = arg.prettyIndent;
  }
  current = next;
}

/**
 * @ecma357 §12.1 default xml namespace
 * @proof dafny/Statements.dfy#DefaultXmlNamespace
 * @proof-status proven
 * @oracle-test packages/runtime/test/pretty.test.js
 * @param {string} s
 * @returns {Namespace}
 */
function setDefaultNamespace(s) {
  if (typeof s !== 'string') {
    throw new TypeError('E5X: setDefaultNamespace requires a string.');
  }
  // NamespaceTwo(Some(""), s). An empty uri keeps prefix "". A non-empty
  // uri fails IsXmlName("") and stores prefix None.
  if (s === '') defaultNamespace = makeNamespace('', '');
  else defaultNamespace = makeNamespace(s, null);
  return defaultNamespace;
}

/**
 * The namespace cell written by setDefaultNamespace. This is not §12.1.1.
 *
 * @ecma357 §12.1 default xml namespace
 * @proof dafny/Statements.dfy#DefaultXmlNamespace
 * @proof-status proven
 * @oracle-test packages/runtime/test/pretty.test.js
 * @returns {Namespace}
 */
function getDefaultNamespace() {
  return defaultNamespace;
}

module.exports = {
  settings, setSettings, defaultSettings, setDefaultNamespace, getDefaultNamespace
};

};
factories["specstring.js"] = function (require, module, exports) {
'use strict';

// §10.2.1 ToXMLStringSpec and §10.2.2 ToXMLStringList.
// The subset serialiser stays in Serialise.js and is what toString uses
// for complex content. Ancestor namespaces are the caller's list.
// An omitted ancestor set is empty and an omitted indent is 0.
// Step 15 looks up an attribute in ancestors only. The xmlns snapshot is
// the declaration list from steps 10 and 11, before step 15.
// Closing indent is level + 1 spaces when level >= 0 (§7.1.3).

const { getBindings } = require('./nsbind');
const { elementUri, attributeUri } = require('./nameuri');

/**
 * @proof dafny/Serialise.dfy#EscapeElementValue
 * @proof-status proven
 * @param {string} s
 * @returns {string}
 */
function escapeElementValue(s) {
  return s.replace(/[<>&]/g, (ch) => (ch === '<' ? '&lt;' : ch === '>' ? '&gt;' : '&amp;'));
}

/**
 * @proof dafny/Serialise.dfy#EscapeAttributeValue
 * @proof-status proven
 * @param {string} s
 * @returns {string}
 */
function escapeAttributeValue(s) {
  return s.replace(/["<&\n\r\t]/g, (ch) => {
    switch (ch) {
      case '"': return '&quot;';
      case '<': return '&lt;';
      case '&': return '&amp;';
      case '\n': return '&#xA;';
      case '\r': return '&#xD;';
      case '\t': return '&#x9;';
      default: return ch;
    }
  });
}

function isXmlWhitespace(c) {
  return c === ' ' || c === '\t' || c === '\n' || c === '\r';
}

function trimXmlWhitespace(s) {
  let i = 0;
  let j = s.length;
  while (i < j && isXmlWhitespace(s[i])) i += 1;
  while (j > i && isXmlWhitespace(s[j - 1])) j -= 1;
  return s.slice(i, j);
}

function spaces(n) {
  if (n <= 0) return '';
  return ' '.repeat(n);
}

function openingCount(level) {
  return level <= 0 ? 0 : level;
}

function closingCount(level) {
  return level < 0 ? 0 : level + 1;
}

function prefixUsed(nss, prefix) {
  for (const ns of nss) {
    if (ns.prefix === prefix) return true;
  }
  return false;
}

function natToDec(n) {
  return String(n);
}

function freshNumbered(used, k) {
  const candidate = 'n' + natToDec(k);
  if (k === used.length || !prefixUsed(used, candidate)) return candidate;
  return freshNumbered(used, k + 1);
}

function freshPrefix(used) {
  if (!prefixUsed(used, '')) return '';
  return freshNumbered(used, 0);
}

function sameBinding(a, b) {
  return a.uri === b.uri && a.prefix === b.prefix;
}

function bindingPresent(ns, nss) {
  for (const item of nss) {
    if (sameBinding(ns, item)) return true;
  }
  return false;
}

function namespaceFromUri(s) {
  if (s === '') return { uri: '', prefix: '' };
  return { uri: s, prefix: null };
}

function getNamespace(uri, inScope) {
  for (const ns of inScope) {
    if (ns.uri === uri) return ns;
  }
  return namespaceFromUri(uri);
}

function ensureDeclared(uri, ancestors, decls) {
  const found = getNamespace(uri, ancestors.concat(decls));
  if (found.prefix !== null) return { ns: found, decls };
  const created = { uri: found.uri, prefix: freshPrefix(ancestors.concat(decls)) };
  return { ns: created, decls: decls.concat([created]) };
}

function qualName(ns, localName) {
  if (ns.prefix !== null && ns.prefix !== '') return ns.prefix + ':' + localName;
  return localName;
}

function ownNamespaces(node) {
  if (node.nodeType !== 1) return [];
  return getBindings(node).map(b => ({ uri: b.uri, prefix: b.prefix }));
}

function newDeclarations(inScope, ancestors) {
  const out = [];
  for (const ns of inScope) {
    if (!bindingPresent(ns, ancestors)) out.push(ns);
  }
  return out;
}

function attrList(node) {
  if (!node.attributes) return [];
  return Array.from(node.attributes);
}

function domChildren(node) {
  if (!node.childNodes) return [];
  return Array.from(node.childNodes);
}

function notSerializable(message) {
  throw new TypeError('E5X: ' + message);
}

function checkElement(node) {
  if (elementUri(node) === null) {
    notSerializable('toXMLString requires a namespace uri on every element (§10.2.1).');
  }
  for (const attr of attrList(node)) {
    if (attributeUri(attr) === null) {
      notSerializable('toXMLString requires a namespace uri on every attribute (§10.2.1).');
    }
  }
  for (const child of domChildren(node)) checkSerializable(child);
}

function checkSerializable(node) {
  switch (node.nodeType) {
    case 1:
      checkElement(node);
      return;
    case 7:
      if (!node.target) notSerializable('toXMLString requires a processing-instruction target.');
      return;
    case 2:
    case 3:
    case 4:
    case 8:
      return;
    default:
      notSerializable('toXMLString does not support nodeType ' + node.nodeType + '.');
  }
}

function textValue(node) {
  return node.nodeValue || node.data || '';
}

function accumulateAttrDecls(attrs, ancestors, decls) {
  let next = decls;
  for (const attr of attrs) {
    const step = ensureDeclared(attributeUri(attr), ancestors, next);
    next = step.decls;
  }
  return next;
}

function emitOneAttr(attr, decls, ancestors) {
  const uri = attributeUri(attr);
  const ans0 = getNamespace(uri, ancestors);
  let ans;
  let next = decls;
  if (ans0.prefix !== null) {
    ans = ans0;
  } else {
    ans = { uri: ans0.uri, prefix: freshPrefix(ancestors.concat(decls)) };
    if (!bindingPresent(ans, ancestors.concat(decls))) next = decls.concat([ans]);
  }
  const spelled = qualName(ans, attr.localName || attr.name);
  const text = ' ' + spelled + '="' + escapeAttributeValue(attr.value || '') + '"';
  return { text, decls: next };
}

function emitAttrs(attrs, decls, ancestors) {
  let text = '';
  let next = decls;
  for (const attr of attrs) {
    const step = emitOneAttr(attr, next, ancestors);
    text += step.text;
    next = step.decls;
  }
  return { text, decls: next };
}

function emitXmlns(ns, live, ancestors) {
  const prefix = ns.prefix !== null ? ns.prefix : freshPrefix(ancestors.concat(live));
  const head = prefix === '' ? ' xmlns="' : ' xmlns:' + prefix + '="';
  return head + escapeAttributeValue(ns.uri) + '"';
}

function emitNsList(snapshot, live, ancestors) {
  let text = '';
  for (const ns of snapshot) text += emitXmlns(ns, live, ancestors);
  return text;
}

/**
 * @ecma357 §10.2.1 ToXMLString, §13.4.4.39 XML.prototype.toXMLString()
 * @proof dafny/Serialise.dfy#ToXMLStringSpec
 * @proof-status proven
 * @oracle-test packages/runtime/test/pretty.test.js
 * @param {Node} node
 * @param {{uri: string, prefix: string|null}[]} ancestors
 * @param {number} indent
 * @param {{prettyPrinting: boolean, prettyIndent: number}} opts
 * @returns {string}
 */
function toXMLStringSpec(node, ancestors, indent, opts) {
  checkSerializable(node);
  const lead = opts.prettyPrinting ? spaces(openingCount(indent)) : '';
  switch (node.nodeType) {
    case 3:
    case 4: {
      const value = textValue(node);
      if (opts.prettyPrinting) return lead + escapeElementValue(trimXmlWhitespace(value));
      return escapeElementValue(value);
    }
    case 2:
      return lead + escapeAttributeValue(node.value || '');
    case 8:
      return lead + '<!--' + (node.data || node.nodeValue || '') + '-->';
    case 7:
      return lead + '<?' + node.target + ' ' + (node.data || '') + '?>';
    case 1: {
      const uri = elementUri(node);
      const decls0 = newDeclarations(ownNamespaces(node), ancestors);
      const named = ensureDeclared(uri, ancestors, decls0);
      const attrs = attrList(node);
      const decls1 = accumulateAttrDecls(attrs, ancestors, named.decls);
      const emitted = emitAttrs(attrs, decls1, ancestors);
      const open = lead + '<' + qualName(named.ns, node.localName) + emitted.text +
        emitNsList(decls1, emitted.decls, ancestors);
      const kids = domChildren(node);
      if (kids.length === 0) return open + '/>';
      const first = kids[0];
      const indentChildren = kids.length > 1 || (first.nodeType !== 3 && first.nodeType !== 4);
      const breakLines = opts.prettyPrinting && indentChildren;
      const next = breakLines ? indent + opts.prettyIndent : 0;
      const body = emitKids(kids, ancestors.concat(decls1), next, opts, breakLines);
      const closeLead = breakLines ? '\n' + spaces(closingCount(indent)) : '';
      const spelled = qualName(named.ns, node.localName);
      return open + '>' + body + closeLead + '</' + spelled + '>';
    }
    default:
      notSerializable('toXMLString does not support nodeType ' + node.nodeType + '.');
  }
}

function emitKids(kids, ancestors, indent, opts, breakLines) {
  let text = '';
  for (const kid of kids) {
    if (breakLines) text += '\n';
    text += toXMLStringSpec(kid, ancestors, indent, opts);
  }
  return text;
}

/**
 * @ecma357 §10.2.2 ToXMLString on XMLList, §13.5.4.22
 * @proof dafny/Serialise.dfy#ToXMLStringList
 * @proof-status proven
 * @oracle-test packages/runtime/test/pretty.test.js
 * @param {Node[]} nodes
 * @param {{uri: string, prefix: string|null}[]} ancestors
 * @param {{prettyPrinting: boolean, prettyIndent: number}} opts
 * @returns {string}
 */
function toXMLStringList(nodes, ancestors, opts) {
  let text = '';
  for (let i = 0; i < nodes.length; i++) {
    if (opts.prettyPrinting && i !== 0) text += '\n';
    text += toXMLStringSpec(nodes[i], ancestors, 0, opts);
  }
  return text;
}

module.exports = {
  escapeElementValue, escapeAttributeValue, toXMLStringSpec, toXMLStringList
};

};
factories["template.js"] = function (require, module, exports) {
'use strict';

const { XML } = require('./XML');
const { XMLList } = require('./XMLList');
const { assembleXml, assembleXmlList } = require('./assemble');

function asHole(value) {
  if (typeof value === 'string') return value;
  if (value instanceof XML || value instanceof XMLList) return value;
  throw new TypeError('E5X: a template hole must be a string, XML, or XMLList.');
}

function sourceFromTemplate(strings) {
  if (!strings || !strings.raw) {
    throw new TypeError('E5X: xml and xmlList are tagged templates.');
  }
  return strings.raw.join('{}');
}

function quotedHole(strings) {
  const raw = strings.raw;
  for (let i = 0; i < raw.length - 1; i++) {
    if (/=\s*["']$/.test(raw[i])) return true;
  }
  return false;
}

/**
 * XML literal. Holes are already-evaluated strings, XML values, or XMLLists.
 * An attribute hole is written `id=${value}`, and the assembler adds the quotes.
 * A backslash is taken from the raw template text, so `\n` stays those two characters.
 *
 * @ecma357 §11.1.4 XML initialiser
 * @proof dafny/Initialiser.dfy#XmlInitialiser
 * @proof-status proven
 * @oracle-test packages/runtime/test/literal.test.js
 * @param {TemplateStringsArray} strings
 * @param {...(string|XML|XMLList)} values
 * @returns {XML}
 */
function xml(strings, ...values) {
  const holes = values.map(asHole);
  if (quotedHole(strings)) {
    throw new TypeError(
      'E5X: an attribute hole is written id=${value}, without quotes around the hole.'
    );
  }
  const text = assembleXml(sourceFromTemplate(strings), holes);
  if (text === null) throw new TypeError('E5X: XML literal is not well-formed.');
  return new XML(text);
}

/**
 * XMLList literal. The source form is `<>...</>`.
 *
 * @ecma357 §11.1.5 XMLList initialiser
 * @proof dafny/Initialiser.dfy#XmlListInitialiser
 * @proof-status proven
 * @oracle-test packages/runtime/test/literal.test.js
 * @param {TemplateStringsArray} strings
 * @param {...(string|XML|XMLList)} values
 * @returns {XMLList}
 */
function xmlList(strings, ...values) {
  const holes = values.map(asHole);
  const source = sourceFromTemplate(strings);
  const text = assembleXmlList(source, holes);
  if (text === null) {
    if (!source.startsWith('<>')) {
      throw new TypeError('E5X: an XMLList literal is written xmlList`<>...</>`.');
    }
    throw new TypeError('E5X: XML literal is not well-formed.');
  }
  return new XMLList(text);
}

module.exports = { xml, xmlList };

};
factories["xmlname.js"] = function (require, module, exports) {
'use strict';

// XML 1.0 Fifth Edition NameStartChar / NameChar, minus ":" (NCName).
// The ranges match dafny/XmlNames.dfy.

function codePoint(cp) {
  return cp.codePointAt(0);
}

function isNameStart(cp) {
  const n = codePoint(cp);
  return cp === ':' || (cp >= 'A' && cp <= 'Z') || cp === '_' || (cp >= 'a' && cp <= 'z') ||
    (n >= 0xC0 && n <= 0xD6) || (n >= 0xD8 && n <= 0xF6) || (n >= 0xF8 && n <= 0x2FF) ||
    (n >= 0x370 && n <= 0x37D) || (n >= 0x37F && n <= 0x1FFF) ||
    (n >= 0x200C && n <= 0x200D) || (n >= 0x2070 && n <= 0x218F) ||
    (n >= 0x2C00 && n <= 0x2FEF) || (n >= 0x3001 && n <= 0xD7FF) ||
    (n >= 0xF900 && n <= 0xFDCF) || (n >= 0xFDF0 && n <= 0xFFFD) ||
    (n >= 0x10000 && n <= 0xEFFFF);
}

function isNameChar(cp) {
  const n = codePoint(cp);
  return isNameStart(cp) || cp === '-' || cp === '.' || (cp >= '0' && cp <= '9') ||
    n === 0xB7 || (n >= 0x0300 && n <= 0x036F) || (n >= 0x203F && n <= 0x2040);
}

/**
 * @proof dafny/XmlNames.dfy#NCName
 * @proof-status proven
 * @param {string} s
 * @returns {boolean}
 */
function isNCName(s) {
  if (typeof s !== 'string' || s.length === 0) return false;
  const chars = Array.from(s);
  if (chars[0] === ':' || !isNameStart(chars[0])) return false;
  for (let i = 1; i < chars.length; i++) {
    if (chars[i] === ':' || !isNameChar(chars[i])) return false;
  }
  return true;
}

/**
 * @ecma357 §13.1.2.1 isXMLName (value)
 * @proof dafny/Names.dfy#IsXmlName
 * @proof-status proven
 * @oracle-test packages/runtime/test/pretty.test.js
 * @param {string|import('./QName').QName} value
 * @returns {boolean}
 */
function isXMLName(value) {
  const { QName } = require('./QName');
  if (typeof value === 'string') return isNCName(value);
  if (value instanceof QName) return isNCName(value.localName);
  throw new TypeError('E5X: isXMLName expects a string or a QName.');
}

module.exports = { isNCName, isXMLName };

};
  global.E5X = req('index.js');
})(globalThis);
