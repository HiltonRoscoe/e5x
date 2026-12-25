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
const { setNameUri, copyNameUri } = require('./nameuri');
const { getBindings, addBinding } = require('./nsbind');

function copyTreeMeta(src, dst) {
  copyNameUri(src, dst);
  if (src.nodeType === 1 && dst.nodeType === 1) {
    for (const b of getBindings(src)) addBinding(dst, b.prefix, b.uri);
    const srcAttrs = src.attributes ? Array.from(src.attributes) : [];
    const dstAttrs = dst.attributes ? Array.from(dst.attributes) : [];
    for (let i = 0; i < srcAttrs.length && i < dstAttrs.length; i++) {
      copyNameUri(srcAttrs[i], dstAttrs[i]);
    }
    const srcKids = src.childNodes ? Array.from(src.childNodes) : [];
    const dstKids = dst.childNodes ? Array.from(dst.childNodes) : [];
    for (let i = 0; i < srcKids.length && i < dstKids.length; i++) {
      copyTreeMeta(srcKids[i], dstKids[i]);
    }
  }
}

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
      if (copied.ownerDocument === doc) {
        parent.appendChild(copied);
      } else {
        const imported = doc.importNode(copied, true);
        copyTreeMeta(copied, imported);
        parent.appendChild(imported);
      }
      return;
    }
    if (node.ownerDocument !== doc && typeof doc.importNode === 'function') {
      const imported = doc.importNode(node, true);
      copyTreeMeta(node, imported);
      parent.appendChild(imported);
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
  setNameUri(el, '');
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
      const attrNode = typeof el.getAttributeNode === 'function' ? el.getAttributeNode(name) : null;
      if (attrNode) setNameUri(attrNode, '');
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
