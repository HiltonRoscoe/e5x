'use strict';

// Internal brand symbols, frozen node-kind tables, shared XML 1.0 character
// predicates, and XML/XMLList factory registration.
// Zero internal dependencies so every other runtime module can import this
// leaf without creating circular require() graphs.

const DOM_NODE = Symbol('e5x.domNode');
const LIST_ITEMS = Symbol('e5x.listItems');
const LIST_TARGET = Symbol('e5x.listTarget');
const LIST_PROP = Symbol('e5x.listProp');

const IS_XML = Symbol('e5x.isXml');
const IS_XMLLIST = Symbol('e5x.isXmlList');
const IS_QNAME = Symbol('e5x.isQName');
const IS_NAMESPACE = Symbol('e5x.isNamespace');

function freezeMap(entries) {
  const map = new Map(entries);
  const deny = () => {
    throw new TypeError('E5X: DOM_NODE_KIND is read-only.');
  };
  Object.defineProperties(map, {
    set: { value: deny },
    delete: { value: deny },
    clear: { value: deny }
  });
  return Object.freeze(map);
}

function freezeSet(values) {
  const set = new Set(values);
  const deny = () => {
    throw new TypeError('E5X: VALID_NODE_KINDS is read-only.');
  };
  Object.defineProperties(set, {
    add: { value: deny },
    delete: { value: deny },
    clear: { value: deny }
  });
  return Object.freeze(set);
}

/** @type {ReadonlyMap<number, string>} DOM nodeType → E4X [[Class]] string */
const DOM_NODE_KIND = freezeMap([
  [1, 'element'],
  [2, 'attribute'],
  [3, 'text'],
  [4, 'text'],          // CDATA_SECTION_NODE — mapped to text (E4X §9.1)
  [7, 'processing-instruction'],
  [8, 'comment']
]);

/** Valid E4X [[Class]] strings — corresponds to Dafny `NodeKind` datatype variants. */
const VALID_NODE_KINDS = freezeSet(DOM_NODE_KIND.values());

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

const CANONICAL_INDEX_RE = /^(0|[1-9]\d*)$/;

const isCanonicalIndex = (s) => typeof s === 'string' && CANONICAL_INDEX_RE.test(s);

const isXmlWhitespaceChar = (c) => c === ' ' || c === '\t' || c === '\n' || c === '\r';

const isXmlWhitespace = (s) => {
  for (let i = 0; i < s.length; i++) {
    if (!isXmlWhitespaceChar(s[i])) return false;
  }
  return true;
};

// XML 1.0 Fifth Edition NameStartChar / NameChar ranges (match dafny/XmlNames.dfy).
const isNameStart = (cp) => {
  const n = cp.codePointAt(0);
  return cp === ':' || (cp >= 'A' && cp <= 'Z') || cp === '_' || (cp >= 'a' && cp <= 'z') ||
    (n >= 0xC0 && n <= 0xD6) || (n >= 0xD8 && n <= 0xF6) || (n >= 0xF8 && n <= 0x2FF) ||
    (n >= 0x370 && n <= 0x37D) || (n >= 0x37F && n <= 0x1FFF) ||
    (n >= 0x200C && n <= 0x200D) || (n >= 0x2070 && n <= 0x218F) ||
    (n >= 0x2C00 && n <= 0x2FEF) || (n >= 0x3001 && n <= 0xD7FF) ||
    (n >= 0xF900 && n <= 0xFDCF) || (n >= 0xFDF0 && n <= 0xFFFD) ||
    (n >= 0x10000 && n <= 0xEFFFF);
};

const isNameChar = (cp) => {
  const n = cp.codePointAt(0);
  return isNameStart(cp) || cp === '-' || cp === '.' || (cp >= '0' && cp <= '9') ||
    n === 0xB7 || (n >= 0x0300 && n <= 0x036F) || (n >= 0x203F && n <= 0x2040);
};

const localNameOf = (node) => {
  if (node.nodeType === 7) return node.target;
  return node.localName;
};

const stringValueOf = (node) => {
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
};

// Runtime brand checks (work without importing class constructors).
const isXml = (v) => Boolean(v && v[IS_XML] === true);
const isXmlList = (v) => Boolean(v && v[IS_XMLLIST] === true);
const isQName = (v) => Boolean(v && v[IS_QNAME] === true);
const isNamespace = (v) => Boolean(v && v[IS_NAMESPACE] === true);

// Factory registration so lower-level modules (navigate, edit, XMLList) can
// construct XML / XMLList wrappers without circular require() edges.
let XmlCtor = null;
let XmlListCtor = null;

const registerXml = (ctor) => { XmlCtor = ctor; };
const registerXmlList = (ctor) => { XmlListCtor = ctor; };

const wrapXml = (node) => {
  if (!XmlCtor) throw new Error('E5X internal error: XML class is not registered yet.');
  return new XmlCtor(node);
};

const wrapXmlList = (items = [], target = null, prop = null) => {
  if (!XmlListCtor) throw new Error('E5X internal error: XMLList class is not registered yet.');
  return new XmlListCtor(items, target, prop);
};

module.exports = {
  DOM_NODE,
  LIST_ITEMS,
  LIST_TARGET,
  LIST_PROP,
  IS_XML,
  IS_XMLLIST,
  IS_QNAME,
  IS_NAMESPACE,
  DOM_NODE_KIND,
  VALID_NODE_KINDS,
  domNodeKind,
  CANONICAL_INDEX_RE,
  isCanonicalIndex,
  isXmlWhitespaceChar,
  isXmlWhitespace,
  isNameStart,
  isNameChar,
  localNameOf,
  stringValueOf,
  isXml,
  isXmlList,
  isQName,
  isNamespace,
  registerXml,
  registerXmlList,
  wrapXml,
  wrapXmlList
};
