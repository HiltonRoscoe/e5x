'use strict';

/**
 * Per-element [[InScopeNamespaces]] store.
 *
 * ECMA-357 §9.1.1.13 stores in-scope namespace bindings on the element slot
 * (`Heap.dfy#Slot.inScopeNamespaces`). They do not inherit from ancestors.
 *
 * Deviation from the DOM: an xmlns attribute would add an attribute node and
 * would change attributeIds. HeapAddInScope's postcondition keeps attributeIds,
 * childIds, and every other slot unchanged. The subset serialiser ignores
 * in-scope bindings. ToXMLStringSpec reads these bindings when it emits xmlns.
 * A WeakMap keyed by element identity is that set.
 *
 * @proof dafny/Heap.dfy#Slot
 * @proof-status proven
 */

/** @type {WeakMap<Node, Map<string, {prefix: string, uri: string}>>} */
const bindings = new WeakMap();

/**
 * @param {Node} node
 * @returns {{prefix: string, uri: string}[]}
 *
 * @proof dafny/Heap.dfy#Slot
 * @proof-status proven
 * @oracle-test oracle/test/nsops.test.js
 */
function getBindings(node) {
  const map = bindings.get(node);
  if (!map) return [];
  return [...map.values()];
}

/**
 * Replace any binding with the same prefix, then add `prefix → uri`.
 * Matches `HeapMut.dfy#HeapAddInScope` (§9.1.1.13).
 *
 * @param {Node} node
 * @param {string} prefix
 * @param {string} uri
 *
 * @proof dafny/HeapMut.dfy#HeapAddInScope
 * @proof-status proven
 * @oracle-test oracle/test/nsops.test.js
 */
function addBinding(node, prefix, uri) {
  let map = bindings.get(node);
  if (!map) {
    map = new Map();
    bindings.set(node, map);
  }
  map.set(prefix, { prefix, uri });
}

/**
 * Delete the binding with this prefix. AddInScopeNamespace removes the
 * last binding with that prefix when its uri differs, then appends, so
 * the prefix moves to the end of the set.
 *
 * @proof dafny/Names.dfy#AddInScopeNamespace
 * @proof-status proven
 * @oracle-test oracle/test/nsops.test.js
 * @param {Node} node
 * @param {string} prefix
 */
function removeBinding(node, prefix) {
  const map = bindings.get(node);
  if (!map) return;
  map.delete(prefix);
}

/**
 * Drop the earliest binding that matches `pred`.
 * RemoveNamespace drops one in-scope namespace, then recurses into
 * element children.
 *
 * @proof dafny/Names.dfy#RemoveNamespace
 * @proof-status proven
 * @oracle-test oracle/test/nsops.test.js
 * @param {Node} node
 * @param {(binding: {prefix: string, uri: string}) => boolean} pred
 */
function dropFirstBinding(node, pred) {
  const map = bindings.get(node);
  if (!map) return;
  for (const [prefix, binding] of map) {
    if (pred(binding)) {
      map.delete(prefix);
      return;
    }
  }
}

/** @type {WeakSet<Node>} */
const defaultUndeclared = new WeakSet();

/**
 * Record an explicit `xmlns=""` undeclaration on an element so standalone
 * serialisation drops any inherited default namespace even on prefixed elements
 * (Namespaces in XML 1.0 §6.2 / XmlParse.dfy#ApplyDecl).
 *
 * @proof dafny/XmlParse.dfy#ApplyDecl
 * @proof-status proven
 * @oracle-test oracle/test/pbt-parsing-and-initialiser.test.js
 * @param {Node} node
 */
function markDefaultUndeclared(node) {
  defaultUndeclared.add(node);
}

/**
 * Check whether an element explicitly undeclared the default namespace (`xmlns=""`).
 *
 * @proof dafny/XmlParse.dfy#ApplyDecl
 * @proof-status proven
 * @oracle-test oracle/test/pbt-parsing-and-initialiser.test.js
 * @param {Node} node
 * @returns {boolean}
 */
function isDefaultUndeclared(node) {
  return defaultUndeclared.has(node);
}

module.exports = {
  getBindings, addBinding, removeBinding, dropFirstBinding,
  markDefaultUndeclared, isDefaultUndeclared
};
