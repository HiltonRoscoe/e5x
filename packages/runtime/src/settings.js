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
