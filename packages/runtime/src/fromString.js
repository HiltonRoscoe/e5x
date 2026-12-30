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
const { addBinding, markDefaultUndeclared } = require('./nsbind');
const { isNCName } = require('./xmlname');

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
  const uri = getDefaultNamespace().uri;
  if (uri.includes("'") || uri.includes('<') || uri.includes('&')) {
    throw new TypeError('E5X: default xml namespace URI makes wrapper ill-formed.');
  }
  return "<parent xmlns='" + uri + "'>" + s + '</parent>';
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

const XML_NS = 'http://www.w3.org/XML/1998/namespace';

function stamp(node, inheritedUri, inheritedPrefixes, depth = 0) {
  if (node.nodeType !== 1) return;
  let defaultUri = inheritedUri;
  const hadXmlns = typeof node.hasAttribute === 'function' && node.hasAttribute('xmlns');
  if (hadXmlns) {
    defaultUri = node.getAttribute('xmlns');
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

  // §10.3.2.1 steps 5.b and 6.b: absent [namespace name] maps to "".
  setNameUri(target, nameUri);
  if (target.attributes) {
    const attrs = Array.from(target.attributes);
    const resolved = attrs.map((attr) => {
      const attrTag = prefixedTag(attr);
      if (!attrTag) {
        return { attr, local: attr.localName || attr.name, uri: '', rename: false };
      }
      if (!prefixes.has(attrTag.prefix)) {
        throw new TypeError('E5X: unbound namespace prefix "' + attrTag.prefix + '".');
      }
      return {
        attr,
        local: attrTag.local,
        uri: prefixes.get(attrTag.prefix),
        rename: attr.localName !== attrTag.local
      };
    });
    if (resolved.some((entry) => entry.rename)) {
      const doc = target.ownerDocument;
      for (const entry of resolved) {
        target.removeAttribute(entry.attr.name || entry.attr.nodeName);
      }
      for (const entry of resolved) {
        const fresh = doc.createAttribute(entry.local);
        fresh.value = entry.attr.value;
        target.setAttributeNode(fresh);
        setNameUri(fresh, entry.uri);
      }
    } else {
      for (const entry of resolved) {
        setNameUri(entry.attr, entry.uri);
      }
    }
  }
  // An empty prefix binding is the default namespace. Only a non-empty
  // default namespace is stored in [[InScopeNamespaces]] (§10.3.2.1 step 6.f
  // + XmlParse.dfy ApplyDecl). Top-level parsed elements (depth === 1, direct
  // children of the synthetic <parent> wrapper) carry the active default
  // namespace so it survives detachment; deeper descendants record a local
  // default binding only when they explicitly declare xmlns="...".
  if ((depth <= 1 || hadXmlns) && defaultUri !== '') {
    addBinding(target, '', defaultUri);
  } else if (depth > 1 && hadXmlns && defaultUri === '') {
    markDefaultUndeclared(target);
  }
  for (const decl of prefixed) addBinding(target, decl.prefix, decl.uri);
  for (const child of Array.from(target.childNodes)) {
    stamp(child, defaultUri, prefixes, depth + 1);
  }
}

function isXmlWhitespace(s) {
  return /^[ \t\n\r]*$/.test(s);
}

// ECMA-357 §10.3.2.1 steps 2 and 6.k.iii (Infoset.dfy#TextRun / XmlParse.dfy):
// stitch maximal contiguous character runs into a single Text node before
// whitespace pruning, because DOM parsers such as linkedom split text around
// entity references (e.g. "Item &amp; #0" -> 3 sibling Text nodes).
function coalesceText(node) {
  if (node.nodeType !== 1) return;
  const kids = Array.from(node.childNodes);
  let i = 0;
  while (i < kids.length) {
    const child = kids[i];
    if (child.nodeType === 1) {
      coalesceText(child);
      i += 1;
    } else if (child.nodeType === 3 || child.nodeType === 4) {
      let j = i + 1;
      let merged = child.nodeValue ?? child.data ?? '';
      while (j < kids.length && (kids[j].nodeType === 3 || kids[j].nodeType === 4)) {
        merged += kids[j].nodeValue ?? kids[j].data ?? '';
        j += 1;
      }
      if (j > i + 1 || child.nodeType === 4) {
        if (child.nodeType === 3) {
          child.nodeValue = merged;
        } else {
          const textNode = node.ownerDocument.createTextNode(merged);
          node.replaceChild(textNode, child);
        }
        for (let k = i + 1; k < j; k += 1) {
          node.removeChild(kids[k]);
        }
      }
      i = j;
    } else {
      i += 1;
    }
  }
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

const XMLNS_NS = 'http://www.w3.org/2000/xmlns/';
const PREDEFINED_ENTITIES = new Set(['lt', 'gt', 'amp', 'apos', 'quot']);

function isXmlCharCode(n) {
  return n === 0x9 || n === 0xA || n === 0xD ||
    (n >= 0x20 && n <= 0xD7FF) ||
    (n >= 0xE000 && n <= 0xFFFD) ||
    (n >= 0x10000 && n <= 0x10FFFF);
}

function isValidQName(name) {
  const first = name.indexOf(':');
  if (first < 0) return isNCName(name);
  if (name.indexOf(':', first + 1) >= 0) return false;
  return isNCName(name.slice(0, first)) && isNCName(name.slice(first + 1));
}

// Validate entity/character references starting at '&' (XML 1.0 §4.1 / XmlParse.dfy).
// Returns index immediately after ';', or -1 if ill-formed.
function scanReference(s, i) {
  const semi = s.indexOf(';', i + 1);
  if (semi < 0) return -1;
  const body = s.slice(i + 1, semi);
  if (body.length === 0) return -1;
  if (body[0] === '#') {
    let code;
    if (body[1] === 'x') {
      const hex = body.slice(2);
      if (!/^[0-9a-fA-F]+$/.test(hex)) return -1;
      code = Number.parseInt(hex, 16);
    } else {
      const dec = body.slice(1);
      if (!/^[0-9]+$/.test(dec)) return -1;
      code = Number.parseInt(dec, 10);
    }
    return isXmlCharCode(code) ? semi + 1 : -1;
  }
  return PREDEFINED_ENTITIES.has(body) ? semi + 1 : -1;
}

function decodeAttrRefs(raw) {
  let out = '';
  let i = 0;
  while (i < raw.length) {
    if (raw[i] === '<') return null;
    if (raw[i] === '&') {
      const next = scanReference(raw, i);
      if (next < 0) return null;
      const body = raw.slice(i + 1, next - 1);
      if (body === 'lt') out += '<';
      else if (body === 'gt') out += '>';
      else if (body === 'amp') out += '&';
      else if (body === 'apos') out += "'";
      else if (body === 'quot') out += '"';
      else if (body[0] === '#') {
        const cp = body[1] === 'x'
          ? Number.parseInt(body.slice(2), 16)
          : Number.parseInt(body.slice(1), 10);
        out += String.fromCodePoint(cp);
      }
      i = next;
    } else {
      out += raw[i++];
    }
  }
  return out;
}

function validNsDecl(attrName, value) {
  if (attrName === 'xmlns') {
    return value !== XML_NS && value !== XMLNS_NS;
  }
  const prefix = attrName.slice(6);
  if (!isNCName(prefix) || prefix === 'xmlns') return false;
  if (prefix === 'xml') return value === XML_NS;
  return value !== '' && value !== XML_NS && value !== XMLNS_NS;
}

// XML 1.0 Fifth Edition & Namespaces in XML 1.0 Third Edition well-formedness
// check matching XmlParse.dfy, guarding against lenient host DOMParsers such
// as linkedom silently repairing mismatched tags, duplicate attributes, illegal
// xmlns bindings, invalid QNames, or bare '&' / unknown entity references.
function isWellFormedXmlFragment(xmlText) {
  let i = 0;
  const n = xmlText.length;
  const stack = [];
  while (i < n) {
    if (xmlText.startsWith('<!--', i)) {
      const end = xmlText.indexOf('-->', i + 4);
      if (end < 0 || xmlText.slice(i + 4, end).includes('--')) return false;
      i = end + 3;
    } else if (xmlText.startsWith('<![CDATA[', i)) {
      const end = xmlText.indexOf(']]>', i + 9);
      if (end < 0) return false;
      i = end + 3;
    } else if (xmlText.startsWith('<?', i)) {
      const end = xmlText.indexOf('?>', i + 2);
      if (end < 0) return false;
      i = end + 2;
    } else if (xmlText.startsWith('</', i)) {
      i += 2;
      const start = i;
      while (i < n && !/[ \t\n\r>]/.test(xmlText[i])) i += 1;
      const closeName = xmlText.slice(start, i);
      if (!isValidQName(closeName)) return false;
      while (i < n && /[ \t\n\r]/.test(xmlText[i])) i += 1;
      if (i >= n || xmlText[i] !== '>') return false;
      i += 1;
      if (stack.length === 0 || stack.pop() !== closeName) return false;
    } else if (xmlText[i] === '<') {
      i += 1;
      const start = i;
      while (i < n && !/[ \t\n\r/>]/.test(xmlText[i])) i += 1;
      const tagName = xmlText.slice(start, i);
      if (!isValidQName(tagName)) return false;
      const seenAttrs = new Set();
      let selfClosing = false;
      while (true) {
        const wsStart = i;
        while (i < n && /[ \t\n\r]/.test(xmlText[i])) i += 1;
        if (i >= n) return false;
        if (xmlText.startsWith('/>', i)) {
          selfClosing = true;
          i += 2;
          break;
        }
        if (xmlText[i] === '>') {
          i += 1;
          break;
        }
        if (i === wsStart) return false;
        const nameStart = i;
        while (i < n && !/[ \t\n\r=/>]/.test(xmlText[i])) i += 1;
        const attrName = xmlText.slice(nameStart, i);
        if (!isValidQName(attrName) || seenAttrs.has(attrName)) return false;
        seenAttrs.add(attrName);
        while (i < n && /[ \t\n\r]/.test(xmlText[i])) i += 1;
        if (i >= n || xmlText[i] !== '=') return false;
        i += 1;
        while (i < n && /[ \t\n\r]/.test(xmlText[i])) i += 1;
        if (i >= n || (xmlText[i] !== '"' && xmlText[i] !== "'")) return false;
        const q = xmlText[i++];
        const valStart = i;
        while (i < n && xmlText[i] !== q) i += 1;
        if (i >= n) return false;
        const decoded = decodeAttrRefs(xmlText.slice(valStart, i));
        if (decoded === null) return false;
        i += 1;
        if (attrName === 'xmlns' || attrName.startsWith('xmlns:')) {
          if (!validNsDecl(attrName, decoded)) return false;
        }
      }
      if (!selfClosing) stack.push(tagName);
    } else if (xmlText[i] === '&') {
      const next = scanReference(xmlText, i);
      if (next < 0) return false;
      i = next;
    } else if (xmlText.startsWith(']]>', i)) {
      return false;
    } else {
      i += 1;
    }
  }
  return stack.length === 0;
}

function parseParent(s) {
  if (assembleXmlList('<>' + s + '</>', []) === null || !isWellFormedXmlFragment(s)) {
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
  // The wrapper is ParentString: xmlns is the uri the scope walk returned
  // (including "" for no namespace). A host that drops the xmlns attribute
  // still starts from that uri; a real xmlns attribute replaces it.
  const fallback = getDefaultNamespace().uri;
  stamp(root, fallback, new Map([['xml', XML_NS]]));
  coalesceText(root);
  prune(root);
  return root;
}

/**
 * @ecma357 §10.3.1 ToXML applied to a string, §13.4.1 XML constructor
 * @proof dafny/ToXml.dfy#ToXMLFromString
 * @proof-status proven
 * @oracle-test oracle/test/toxml-spec.test.js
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
 * @oracle-test oracle/test/toxml-spec.test.js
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
