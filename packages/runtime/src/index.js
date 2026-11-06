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
        escapeText, escapeAttr, serialiseNode } = require('./XML');
const { QName } = require('./QName');
const { XMLList } = require('./XMLList');
const { Namespace, NoNamespace } = require('./Namespace');
const { createElement, createList, setOwnerDocument } = require('./construct');
const { xml, xmlList } = require('./template');
const { setDOMParser } = require('./fromString');

module.exports = {
  XML, QName, XMLList, Namespace, NoNamespace,
  domNodeKind, parsePropertyKey,
  escapeText, escapeAttr, serialiseNode,
  DOM_NODE_KIND, VALID_NODE_KINDS,
  createElement, createList, setOwnerDocument,
  xml, xmlList, setDOMParser
};
