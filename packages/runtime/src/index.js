'use strict';
/**
 * @e5x/runtime — public API
 *
 * Exports only what is formally proved in Dafny.
 * Per TRACEABILITY.md: functions may only appear here once
 * @proof-status is `proven` or `axiomatized`.
 *
 * Read path: Prototype.dfy, Core.dfy, E4XListPrototype.dfy, Serialise.dfy.
 * Mutations & editors: HeapMut.dfy ([[AddInScopeNamespace]], [[DeleteByIndex]], [[Insert]], [[Replace]], [[Put]], [[Delete]], appendChild, replace) and Internal.dfy (addXml).
 * Constructors: Construct.dfy (createElement, createList).
 * Literals: Initialiser.dfy (xml, xmlList) and ToXml.dfy (string constructors).
 * Statements: Statements.dfy ForEach (forEachValues), and the §12.1.1 scope chain.
 */
const { XML, domNodeKind, parsePropertyKey, DOM_NODE_KIND, VALID_NODE_KINDS,
        escapeText, escapeAttr, serialiseNode,
        settings, setSettings, defaultSettings, setDefaultNamespace, getDefaultNamespace,
        enterFunctionContainingDefault, popScopeFrame
      } = require('./XML');
const { QName } = require('./QName');
const { XMLList } = require('./XMLList');
const { Namespace, NoNamespace } = require('./Namespace');
const { createElement, createList, setOwnerDocument } = require('./construct');
const { xml, xmlList } = require('./template');
const { setDOMParser } = require('./fromString');
const { isXMLName } = require('./xmlname');
const { addXml } = require('./edit');
const { forEachValues } = require('./navigate');

module.exports = {
  XML, QName, XMLList, Namespace, NoNamespace,
  domNodeKind, parsePropertyKey,
  escapeText, escapeAttr, serialiseNode,
  DOM_NODE_KIND, VALID_NODE_KINDS,
  createElement, createList, setOwnerDocument,
  xml, xmlList, setDOMParser, isXMLName, addXml, forEachValues,
  settings, setSettings, defaultSettings, setDefaultNamespace, getDefaultNamespace,
  enterFunctionContainingDefault, popScopeFrame
};
