'use strict';

// String conversion for the XML and XMLList constructors.
// §10.3.1 and §10.4.1 wrap the string in <parent xmlns='walked uri'>,
// parse it, and unwrap the children. The uri is the one GetDefaultNamespace
// already returned. It is not escaped. A quote in the uri makes the wrapper
// ill-formed and the parse fails.
// ignoreComments, ignoreProcessingInstructions, and ignoreWhitespace come
// from the settings cell. linkedom does not apply xmlns: a prefixed tag
// keeps the prefix in localName, and namespaceURI is the XHTML namespace.
// The stamp records [[Name]].uri from the in-scope prefix, and renames the
// element to the local part. An unprefixed element keeps the default
// namespace. A prefixed element does not also take an empty-prefix binding.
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

function xmlnsPrefixOf(attr) {
  const raw = attr.name || attr.nodeName || '';
  if (raw.startsWith('xmlns:')) return raw.slice(6);
  if (attr.prefix === 'xmlns' && attr.localName && attr.localName !== 'xmlns') {
    return attr.localName;
  }
  return '';
}

function prefixedTag(node) {
  if (node.prefix) return { prefix: node.prefix, local: node.localName };
  const raw = node.localName || node.nodeName || '';
  const colon = raw.indexOf(':');
  if (colon <= 0) return null;
  return { prefix: raw.slice(0, colon), local: raw.slice(colon + 1) };
}

function renameElement(node, local) {
  const doc = node.ownerDocument;
  const created = doc.createElement(local);
  for (const attr of Array.from(node.attributes)) {
    const copy = doc.createAttribute(attr.name || attr.localName);
    copy.value = attr.value;
    created.setAttributeNode(copy);
  }
  while (node.firstChild) created.appendChild(node.firstChild);
  if (node.parentNode) node.parentNode.replaceChild(created, node);
  return created;
}

function stamp(node, inheritedUri, inheritedPrefixes) {
  if (node.nodeType !== 1) return;
  let defaultUri = inheritedUri;
  if (typeof node.hasAttribute === 'function' && node.hasAttribute('xmlns')) {
    const declared = node.getAttribute('xmlns');
    defaultUri = declared === '' ? null : declared;
    node.removeAttribute('xmlns');
  }
  const prefixed = [];
  if (node.attributes) {
    for (const attr of Array.from(node.attributes)) {
      const prefix = xmlnsPrefixOf(attr);
      if (!prefix) continue;
      prefixed.push({ prefix, uri: attr.value });
      node.removeAttribute(attr.name || attr.nodeName);
    }
  }
  const prefixes = new Map(inheritedPrefixes);
  for (const decl of prefixed) prefixes.set(decl.prefix, decl.uri);

  const tag = prefixedTag(node);
  let target = node;
  let nameUri = defaultUri;
  if (tag) {
    if (!prefixes.has(tag.prefix)) {
      throw new TypeError('E5X: unbound namespace prefix "' + tag.prefix + '".');
    }
    nameUri = prefixes.get(tag.prefix);
    if (node.localName !== tag.local) target = renameElement(node, tag.local);
  }

  setNameUri(target, nameUri);
  // An empty prefix binding is the default namespace. A prefixed element
  // keeps the prefix binding only, so toXMLString can reuse an ancestor's
  // xmlns:prefix instead of repeating xmlns on every child.
  if (!tag && nameUri !== null) addBinding(target, '', nameUri);
  for (const decl of prefixed) addBinding(target, decl.prefix, decl.uri);
  for (const child of Array.from(target.childNodes)) {
    stamp(child, defaultUri, prefixes);
  }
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
  // The wrapper is ParentString: xmlns is the uri the scope walk returned.
  // An empty uri is None. A host that drops the xmlns attribute still
  // starts from that uri; a real xmlns attribute replaces it.
  const fallback = getDefaultNamespace().uri;
  stamp(root, fallback === '' ? null : fallback, new Map());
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
