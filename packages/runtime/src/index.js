'use strict';
/**
 * @e5x/runtime — public API
 *
 * Currently exports only what is formally proved in Dafny.
 * Per TRACEABILITY.md: functions may only appear here once
 * @proof-status is `proven` or `axiomatized`.
 */
const { XML, domNodeKind, DOM_NODE_KIND, VALID_NODE_KINDS } = require('./XML');

// createElement and createList are called by @e5x/babel-plugin.
// They are not yet implemented — no Dafny proof exists for them yet.
// When the proof is written, they will be added here with @proof annotations.

module.exports = { XML, domNodeKind, DOM_NODE_KIND, VALID_NODE_KINDS };
