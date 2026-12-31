'use strict';

// §10.2.1 ToXMLStringSpec and §10.2.2 ToXMLStringList.
// The subset serialiser stays in Serialise.js and is what toString uses
// for complex content. Ancestor namespaces are the caller's list.
// An omitted ancestor set is empty and an omitted indent is 0.
// Step 15 looks up an attribute in ancestors only. The xmlns snapshot is
// the declaration list from steps 10 and 11, before step 15.
// Closing indent is level + 1 spaces when level >= 0 (§7.1.3).

const { getBindings, isDefaultUndeclared } = require('./nsbind');
const { elementUri, attributeUri } = require('./nameuri');

/**
 * @proof dafny/Serialise.dfy#EscapeElementValue
 * @proof-status proven
 * @oracle-test oracle/test/toxmlstring-spec.test.js
 * @param {string} s
 * @returns {string}
 */
function escapeElementValue(s) {
  return s.replace(/[<>&]/g, (ch) => (ch === '<' ? '&lt;' : ch === '>' ? '&gt;' : '&amp;'));
}

/**
 * @proof dafny/Serialise.dfy#EscapeAttributeValue
 * @proof-status proven
 * @oracle-test oracle/test/toxmlstring-spec.test.js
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

// Namespaces in XML 1.0 (3rd Ed.) §6.2 vs. ECMA-357 (2nd Ed.) §10.2.1 step 11.b.i:
// Default namespace bindings (prefix "") do not apply to attribute names, so
// namespaced attributes (uri !== '') always receive a non-empty prefix.
function freshAttrPrefix(used) {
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

function getAttrNamespace(uri, inScope) {
  if (uri === '') return { uri: '', prefix: '' };
  for (const ns of inScope) {
    if (ns.uri === uri && ns.prefix !== null && ns.prefix !== '') return ns;
  }
  return { uri, prefix: null };
}

function defaultBoundToNonEmpty(nss) {
  for (let i = nss.length - 1; i >= 0; i -= 1) {
    if (nss[i].prefix === '') return nss[i].uri !== '';
  }
  return false;
}

function ensureDeclared(uri, ancestors, decls) {
  const found = getNamespace(uri, ancestors.concat(decls));
  if (found.prefix !== null) return { ns: found, decls };
  const created = { uri: found.uri, prefix: freshPrefix(ancestors.concat(decls)) };
  return { ns: created, decls: decls.concat([created]) };
}

// Spec conflict: ECMA-357 (2nd Ed.) §10.2.1 step 11.b.i vs. Namespaces in
// XML 1.0 (3rd Ed.) §6.2. Namespaces in XML 1.0 §6.2 takes precedence:
// attributes with non-empty URI always bind to a non-empty prefix.
function ensureAttrDeclared(uri, ancestors, decls) {
  if (uri === '') return { ns: { uri: '', prefix: '' }, decls };
  const found = getAttrNamespace(uri, ancestors.concat(decls));
  if (found.prefix !== null) return { ns: found, decls };
  const created = { uri: found.uri, prefix: freshAttrPrefix(ancestors.concat(decls)) };
  return { ns: created, decls: decls.concat([created]) };
}

// ECMA-357 §10.2.1 step 11 + Namespaces in XML 1.0 (3rd Ed.) §6.2:
// Emit xmlns="" on an element with uri "" when an ancestor binds "" to a
// non-empty URI. Attributes use ensureAttrDeclared because default
// namespaces do not apply to attributes.
function ensureElementDeclared(uri, ancestors, decls) {
  if (uri === '') {
    const ns = { uri: '', prefix: '' };
    if (defaultBoundToNonEmpty(ancestors.concat(decls))) {
      return { ns, decls: decls.concat([ns]) };
    }
    return { ns, decls };
  }
  return ensureDeclared(uri, ancestors, decls);
}

function qualName(ns, localName) {
  if (ns.prefix !== null && ns.prefix !== '') return ns.prefix + ':' + localName;
  return localName;
}

// ECMA-357 §10.2.1 step 10 (Serialise.dfy#ToXMLStringSpec):
// Resolve the element's effective [[InScopeNamespaces]], including bindings
// inherited from DOM ancestors when a child element is serialised standalone.
// Root/detached elements return their own bindings directly; parented elements
// walk top-down from root to node so prefix overrides follow XmlParse.dfy
// ApplyDecl order and an unprefixed child with uri "" clears an inherited
// non-empty default namespace (Namespaces in XML 1.0 §6.2).
function effectiveInScope(node) {
  if (node.nodeType !== 1) return [];
  const chain = [];
  let cur = node;
  while (cur && cur.nodeType === 1) {
    chain.push(cur);
    cur = cur.parentNode;
  }
  if (chain.length === 1) {
    return getBindings(node).map(b => ({ uri: b.uri, prefix: b.prefix }));
  }
  chain.reverse();
  const scope = new Map();
  for (let i = 0; i < chain.length; i += 1) {
    const el = chain[i];
    const local = getBindings(el);
    if (i > 0 && (isDefaultUndeclared(el) || (elementUri(el) === '' && !local.some(b => b.prefix === '')))) {
      scope.delete('');
    }
    for (const b of local) {
      scope.delete(b.prefix);
      scope.set(b.prefix, { uri: b.uri, prefix: b.prefix });
    }
  }
  return [...scope.values()];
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
    const step = ensureAttrDeclared(attributeUri(attr), ancestors, next);
    next = step.decls;
  }
  return next;
}

// Spec conflict: ECMA-357 (2nd Ed.) §10.2.1 step 15.b.i vs. Namespaces in
// XML 1.0 (3rd Ed.) §6.2. Resolves against ancestors + decls via
// getAttrNamespace so emitted attribute prefixes match declared xmlns:prefix
// bindings and never use the default prefix "".
function emitOneAttr(attr, decls, ancestors) {
  const uri = attributeUri(attr);
  const ans0 = getAttrNamespace(uri, ancestors.concat(decls));
  let ans;
  let next = decls;
  if (ans0.prefix !== null) {
    ans = ans0;
  } else {
    ans = { uri: ans0.uri, prefix: freshAttrPrefix(ancestors.concat(decls)) };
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
 * @oracle-test oracle/test/toxmlstring-spec.test.js
 * @param {Node} node
 * @param {{uri: string, prefix: string|null}[]} ancestors
 * @param {number} indent
 * @param {{prettyPrinting: boolean, prettyIndent: number}} opts
 * @returns {string}
 */
function toXMLStringSpec(node, ancestors, indent, opts) {
  checkSerializable(node);
  return renderXMLNode(node, ancestors, indent, opts);
}

function renderXMLNode(node, ancestors, indent, opts) {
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
      const decls0 = newDeclarations(effectiveInScope(node), ancestors);
      const named = ensureElementDeclared(uri, ancestors, decls0);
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
    text += renderXMLNode(kid, ancestors, indent, opts);
  }
  return text;
}

/**
 * @ecma357 §10.2.2 ToXMLString on XMLList, §13.5.4.22
 * @proof dafny/Serialise.dfy#ToXMLStringList
 * @proof-status proven
 * @oracle-test oracle/test/toxmlstring-spec.test.js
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
