'use strict';

/**
 * Namespace — prefix and URI  (ECMA-357 §13.2)
 *
 * @ecma357 §13.2 Namespace objects
 * @proof dafny/Types.dfy#Namespace
 *   `datatype Namespace = Namespace(uri: string, prefix: Option<string>)`.
 *   `null` prefix is `None`. A string prefix, including `""`, is `Some`.
 *   `NoNamespace` is `Namespace("", Some(""))`, the default namespace, not a
 *   null prefix.
 * @proof-status axiomatized
 *   The datatype is the layout. There is no separate method proof.
 *   `toString` is intentionally absent: it is not a Dafny function.
 */
class Namespace {
  /** @type {string} */
  #uri;
  /** @type {string|null} */
  #prefix;

  /**
   * @param {string} uri
   * @param {string|null} [prefix=null]  `null` is Option.None. `""` is the default namespace.
   *
   * @ecma357 §13.2.2 Namespace constructor
   * @proof dafny/Types.dfy#Namespace
   * @proof-status axiomatized
   */
  constructor(uri, prefix = null) {
    if (typeof uri !== 'string') {
      throw new TypeError('E5X Namespace: uri must be a string');
    }
    if (prefix !== null && typeof prefix !== 'string') {
      throw new TypeError('E5X Namespace: prefix must be a string or null');
    }
    this.#uri = uri;
    this.#prefix = prefix;
  }

  /**
   * @proof dafny/Types.dfy#Namespace
   * @proof-status axiomatized
   * @returns {string}
   */
  get uri() { return this.#uri; }

  /**
   * @proof dafny/Types.dfy#Namespace
   * @proof-status axiomatized
   *   `null` means `None` (no prefix stored). `""` means `Some("")`, which
   *   Xdm.dfy uses as the default-namespace prefix.
   * @returns {string|null}
   */
  get prefix() { return this.#prefix; }

  /**
   * @proof dafny/Types.dfy#Namespace
   * @proof-status out-of-scope
   *   ECMAScript inspection hook, not an ECMA-357 operation.
   */
  get [Symbol.toStringTag]() { return 'Namespace'; }
}

/**
 * The no-namespace namespace: empty URI and empty prefix (`Some("")`).
 *
 * @proof dafny/Types.dfy#NoNamespace
 * @proof-status proven
 * @type {Namespace}
 */
const NoNamespace = new Namespace('', '');

module.exports = { Namespace, NoNamespace };
