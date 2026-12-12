'use strict';

// One settings record and the §12.1.1 scope chain.
// setSettings(null | undefined | omitted) restores DefaultSettings.
// A non-object leaves the record. An object copies a property only when
// its type matches. prettyIndent accepts an integer, including negatives.
// A non-integer Number is outside the record and is rejected.
//
// Index 0 is the innermost frame. A frame either carries
// [[DefaultNamespace]] or it does not. The initial chain is one carrying
// frame holding NamespaceZero(), the same Namespace as InitialXmlContext.
// setDefaultNamespace writes NamespaceTwo(Some(""), s) onto the innermost
// carrying frame. getDefaultNamespace walks from the front and skips a
// frame that does not carry the property. A nested *.e5x.js function that
// contains the statement pushes a carrying frame of NamespaceZero() and
// pops it on return, so the outer uri comes back.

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

function namespaceZero() {
  return new Namespace();
}

// kind 'default' is CarriesDefault. kind 'plain' does not carry the property.
/** @type {{kind: 'default', ns: Namespace} | {kind: 'plain'}}[] */
let chain = [{ kind: 'default', ns: namespaceZero() }];

function namespaceTwoEmptyPrefix(s) {
  if (s === '') return makeNamespace('', '');
  return makeNamespace(s, null);
}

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
 * @oracle-test oracle/test/phase2.test.js
 * @param {string} s
 * @returns {Namespace}
 */
function setDefaultNamespace(s) {
  if (typeof s !== 'string') {
    throw new TypeError('E5X: setDefaultNamespace requires a string.');
  }
  // NamespaceTwo(Some(""), s). An empty uri keeps prefix "". A non-empty
  // uri fails IsXmlName("") and stores prefix None. The write lands on the
  // innermost frame that carries [[DefaultNamespace]].
  const ns = namespaceTwoEmptyPrefix(s);
  for (let i = 0; i < chain.length; i++) {
    if (chain[i].kind === 'default') {
      chain[i] = { kind: 'default', ns };
      return ns;
    }
  }
  throw new TypeError(
    'E5X: setDefaultNamespace requires a frame that carries [[DefaultNamespace]].'
  );
}

/**
 * §12.1.1. The first carrying frame's [[DefaultNamespace]], or TypeError
 * when none carries it.
 *
 * @ecma357 §12.1.1 GetDefaultNamespace ()
 * @proof dafny/Scope.dfy#GetDefaultNamespace
 * @proof-status proven
 * @oracle-test oracle/test/phase2.test.js
 * @returns {Namespace}
 */
function getDefaultNamespace() {
  for (const frame of chain) {
    if (frame.kind === 'default') return frame.ns;
  }
  throw new TypeError(
    'E5X: GetDefaultNamespace found no [[DefaultNamespace]] (§12.1.1 step 2).'
  );
}

/**
 * The frame a function entry starts with when that function contains
 * default xml namespace. The new activation carries no namespace, which
 * hides the outer uri until the frame is popped.
 *
 * @ecma357 §12.1 default xml namespace
 * @proof dafny/Statements.dfy#EnterFunctionContainingDefault
 * @proof-status proven
 * @oracle-test oracle/test/phase2.test.js
 */
function enterFunctionContainingDefault() {
  chain.unshift({ kind: 'default', ns: namespaceZero() });
}

/**
 * Leaving a function removes its activation from the front of the chain.
 *
 * @ecma357 §12.1 default xml namespace
 * @proof dafny/Scope.dfy#PopScopeFrame
 * @proof-status proven
 * @oracle-test oracle/test/phase2.test.js
 */
function popScopeFrame() {
  if (chain.length === 0) {
    throw new TypeError('E5X: PopScopeFrame requires a frame on the scope chain.');
  }
  chain.shift();
}

module.exports = {
  settings, setSettings, defaultSettings, setDefaultNamespace, getDefaultNamespace,
  enterFunctionContainingDefault, popScopeFrame
};
