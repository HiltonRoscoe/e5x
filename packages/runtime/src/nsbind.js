'use strict';

/**
 * Per-element [[InScopeNamespaces]] store.
 *
 * ECMA-357 §9.1.1.13 and E4xMutations.dfy#LocalNsBindings store bindings on
 * the element. They do not inherit from ancestors. Xdm.dfy#ComputedNsBindings
 * (XDM dm:namespace-bindings) is a different function and is not used here.
 *
 * Deviation from the DOM: an xmlns attribute would add an attribute node and
 * would change ToXMLString. AddNamespaceBinding's postcondition keeps attrIds,
 * childIds, and every other node unchanged, and the proved serialiser ignores
 * nsBind. A WeakMap keyed by element identity is that set.
 *
 * @proof dafny/E4xMutations.dfy#LocalNsBindings
 * @proof-status proven
 */

/** @type {WeakMap<Node, Map<string, {prefix: string, uri: string}>>} */
const bindings = new WeakMap();

/**
 * @param {Node} node
 * @returns {{prefix: string, uri: string}[]}
 *
 * @proof dafny/E4xMutations.dfy#LocalNsBindings
 * @proof-status proven
 */
function getBindings(node) {
  const map = bindings.get(node);
  if (!map) return [];
  return [...map.values()];
}

/**
 * Replace any binding with the same prefix, then add `prefix → uri`.
 * Matches AddNamespaceBinding: `newBind = {b in old | b.prefix != ns.prefix} + {ns}`.
 *
 * @param {Node} node
 * @param {string} prefix
 * @param {string} uri
 *
 * @proof dafny/E4xMutations.dfy#AddNamespaceBinding
 * @proof-status proven
 */
function addBinding(node, prefix, uri) {
  let map = bindings.get(node);
  if (!map) {
    map = new Map();
    bindings.set(node, map);
  }
  map.set(prefix, { prefix, uri });
}

module.exports = { getBindings, addBinding };
