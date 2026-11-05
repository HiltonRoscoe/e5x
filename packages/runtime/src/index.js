'use strict';
/**
 * @e5x/runtime — public API
 *
 * Exports only what is formally proved in Dafny.
 * Per TRACEABILITY.md: functions may only appear here once
 * @proof-status is `proven` or `axiomatized`.
 *
 * Proven surface (all from dafny/Prototype.dfy + dafny/Core.dfy):
 *   XML.nodeKind()                   §13.4.4.25  Prototype.dfy#nodeKind
 *   XML.length()                     §13.4.4.20  Prototype.dfy#length
 *   XML.localName()                  §13.4.4.21  Prototype.dfy#localName
 *   XML.name()                       §13.4.4.22  Prototype.dfy#name
 *   XML.children()                   §13.4.4.8   Prototype.dfy#children
 *   XML.attributes()                 §13.4.4.5   Prototype.dfy#attributes
 *   XML.elements([name])             §13.4.4.13  Prototype.dfy#elements
 *   XML.text()                       §13.4.4.37  Prototype.dfy#text
 *   XML.comments()                   §13.4.4.9   Prototype.dfy#comments
 *   XML.processingInstructions([n])  §13.4.4.28  Prototype.dfy#processingInstructions
 *   XML.hasComplexContent()          §13.4.4.15  Prototype.dfy#hasComplexContent
 *   XML.hasSimpleContent()           §13.4.4.16  Prototype.dfy#hasSimpleContent
 *   XML._get(key)                    §9.1.1.1    Core.dfy#Get
 *   XML._hasProperty(key)            §9.1.1.6    Core.dfy#HasProperty
 *   parsePropertyKey(p)              §10.6       Types.dfy#ParsePropertyKey
 *   QName(uri, localName)            §13.3.2     Types.dfy#QName  (axiom)
 */
const { XML, domNodeKind, parsePropertyKey, DOM_NODE_KIND, VALID_NODE_KINDS,
        escapeText, escapeAttr, serialiseNode } = require('./XML');
const { QName } = require('./QName');
const { XMLList } = require('./XMLList');

// createElement and createList are called by @e5x/babel-plugin.
// They are not yet implemented — no Dafny proof exists for them yet.
// When the proof is written, they will be added here with @proof annotations.

module.exports = {
  XML, QName, XMLList,
  domNodeKind, parsePropertyKey,
  escapeText, escapeAttr, serialiseNode,
  DOM_NODE_KIND, VALID_NODE_KINDS
};
