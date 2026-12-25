'use strict';

const { IS_NAMESPACE, isQName } = require('./symbols');
const { isNCName } = require('./xmlname');

/**
 * Namespace — prefix and URI  (ECMA-357 §13.2)
 *
 * @ecma357 §13.2 Namespace objects
 * @proof dafny/Types.dfy#Namespace
 *   `datatype Namespace = Namespace(uri: string, prefix: Option<string>)`.
 *   `null` prefix is `None`. A string prefix, including `""`, is `Some`.
 * @proof-status proven
 *   The datatype is the layout. The constructor below is the proved
 *   §13.2.2 dispatch and `toString` is NamespacePrototypeToString (§13.2.4.2).
 */
class Namespace {
  /** @type {string} */
  #uri;
  /** @type {string|null} */
  #prefix;

  /**
   * @param {string|Namespace|import('./QName').QName|symbol} [a]
   * @param {string|{uri: string, prefix: string|null}} [b]
   *
   * @ecma357 §13.2.2 Namespace constructor
   * @proof dafny/Names.dfy#NamespaceZero
   * @proof dafny/Names.dfy#NamespaceFromNullUriQName
   * @proof-status proven
   * @oracle-test oracle/test/names.test.js
   *   No arguments is NamespaceZero. One Namespace is NamespaceCopy.
   *   One string is NamespaceFromUriString. One QName whose uri is not
   *   null is NamespaceFromQName. A null uri is NamespaceFromNullUriQName:
   *   ToString of null is "null" and the prefix stays undefined. Two
   *   strings are NamespaceTwo. An empty uri with a non-empty prefix throws.
   */
  constructor(a, b) {
    if (a === BUILD) {
      this.#uri = b.uri;
      this.#prefix = b.prefix;
      return;
    }
    const argc = arguments.length;
    if (argc === 0) {
      this.#uri = '';
      this.#prefix = '';
      return;
    }
    if (argc === 1) {
      if (a instanceof Namespace) {
        this.#uri = a.uri;
        this.#prefix = a.prefix;
        return;
      }
      if (typeof a === 'string') {
        this.#uri = a;
        this.#prefix = a === '' ? '' : null;
        return;
      }
      if (isQName(a)) {
        if (a.uri === null) {
          this.#uri = 'null';
          this.#prefix = null;
          return;
        }
        this.#uri = a.uri;
        this.#prefix = null;
        return;
      }
      throw new TypeError('E5X: Namespace accepts no arguments, a string, a Namespace, or a QName.');
    }
    if (argc === 2) {
      if (typeof a !== 'string' || typeof b !== 'string') {
        throw new TypeError('E5X: new Namespace(prefix, uri) requires two strings.');
      }
      if (b === '' && a !== '') {
        throw new TypeError(
          'E5X: new Namespace(prefix, "") rejects a non-empty prefix (§13.2.2 step 4.c.ii).'
        );
      }
      if (b === '') {
        this.#uri = '';
        this.#prefix = '';
        return;
      }
      if (isNCName(a)) {
        this.#uri = b;
        this.#prefix = a;
        return;
      }
      this.#uri = b;
      this.#prefix = null;
      return;
    }
    throw new TypeError('E5X: Namespace accepts at most two arguments.');
  }

  /**
   * @proof dafny/Types.dfy#Namespace
   * @proof-status proven
   * @oracle-test oracle/test/names.test.js
   * @returns {string}
   */
  get uri() { return this.#uri; }

  /**
   * @proof dafny/Types.dfy#Namespace
   * @proof-status proven
   * @oracle-test oracle/test/names.test.js
   *   `null` means `None`. `""` means `Some("")`.
   * @returns {string|null}
   */
  get prefix() { return this.#prefix; }

  /**
   * @ecma357 §13.2.4.2 Namespace.prototype.toString()
   * @proof dafny/Names.dfy#NamespacePrototypeToString
   * @proof-status proven
   * @oracle-test oracle/test/names.test.js
   * @returns {string}
   */
  toString() { return this.#uri; }

  /**
   * @proof dafny/Types.dfy#Namespace
   * @proof-status out-of-scope
   *   ECMAScript inspection hook, not an ECMA-357 operation.
   */
  get [Symbol.toStringTag]() { return 'Namespace'; }
}

Object.defineProperty(Namespace.prototype, IS_NAMESPACE, { value: true });

const BUILD = Symbol('namespace-build');

/**
 * Layout builder for a uri and a prefix the public constructor would
 * rewrite. `null` prefix is None. `""` is Some("").
 *
 * @proof dafny/Types.dfy#Namespace
 * @proof-status proven
 * @oracle-test oracle/test/names.test.js
 * @param {string} uri
 * @param {string|null} prefix
 * @returns {Namespace}
 */
function makeNamespace(uri, prefix) {
  return new Namespace(BUILD, { uri, prefix });
}

/**
 * The no-namespace namespace: empty URI and empty prefix (`Some("")`).
 *
 * @proof dafny/Types.dfy#NoNamespace
 * @proof-status proven
 * @type {Namespace}
 */
const NoNamespace = new Namespace();

module.exports = { Namespace, NoNamespace, makeNamespace };
