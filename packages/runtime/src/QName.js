'use strict';

const BUILD = Symbol('qname-build');

/**
 * QName — qualified XML name  (ECMA-357 §13.3)
 *
 * @ecma357 §13.3.2 QName constructor
 * @proof dafny/Names.dfy#QNameConstruct
 * @proof-status proven
 *   The proved shapes are `new QName("*")`, `new QName(qname)`,
 *   `new QName(null, name)`, `new QName(namespace, name)`, and
 *   `new QName(string, name)`. A string namespace is §13.3.2 step 7.a:
 *   NamespaceFromUriString, then that uri. Some("") stays distinct from null.
 *   `new QName()` and `new QName(name)` for a name other than `"*"` call
 *   GetDefaultNamespace and throw.
 *   `toString` remains the brace encoding, QNameToString.
 */
class QName {
  /** @type {string|null} */
  #uri;
  /** @type {string} */
  #localName;

  /**
   * @param {string|null|Namespace|QName|symbol} [a]
   * @param {string|QName|{uri: string|null, localName: string}} [b]
   *
   * @ecma357 §13.3.2 QName constructor
   * @proof dafny/Names.dfy#QNameConstruct
   * @proof-status proven
   * @oracle-test oracle/test/names.test.js
   *   A string namespace is NamespaceFromUriString, then QnNamespace.
   *   Some("") stays distinct from a null uri.
   */
  constructor(a, b) {
    if (a === BUILD) {
      this.#uri = b.uri;
      this.#localName = b.localName;
      return;
    }
    const argc = arguments.length;
    if (argc === 0) {
      throw new TypeError(
        'E5X: new QName() calls GetDefaultNamespace (§12.1.1), which is not defined. new QName("*") is the proved name.'
      );
    }
    if (argc === 1) {
      if (a instanceof QName) {
        this.#uri = a.uri;
        this.#localName = a.localName;
        return;
      }
      if (a === '*') {
        this.#uri = null;
        this.#localName = '*';
        return;
      }
      if (typeof a === 'string') {
        throw new TypeError(
          'E5X: new QName(name) for a name other than "*" calls GetDefaultNamespace (§12.1.1), which is not defined.'
        );
      }
      throw new TypeError('E5X: QName accepts "*", a QName, null, or a Namespace.');
    }
    if (argc === 2) {
      let local;
      if (typeof b === 'string') local = b;
      else if (b instanceof QName) local = b.localName;
      else throw new TypeError('E5X: QName name must be a string or a QName.');
      if (a === null) {
        this.#uri = null;
        this.#localName = local;
        return;
      }
      const { Namespace } = require('./Namespace');
      if (a instanceof Namespace) {
        this.#uri = a.uri;
        this.#localName = local;
        return;
      }
      if (typeof a === 'string') {
        this.#uri = new Namespace(a).uri;
        this.#localName = local;
        return;
      }
      throw new TypeError(
        'E5X: QName namespace must be a string, null, or a Namespace.'
      );
    }
    throw new TypeError('E5X: QName accepts at most two arguments.');
  }

  /**
   * Namespace URI, or `null` when this name is in no namespace.
   * `null` is Option.None. A string, including `""`, is Some.
   *
   * @proof dafny/Types.dfy#QName
   * @proof-status axiomatized
   * @returns {string|null}
   */
  get uri() { return this.#uri; }

  /**
   * Local part of the name.
   *
   * @proof dafny/Types.dfy#QName
   * @proof-status axiomatized
   * @returns {string}
   */
  get localName() { return this.#localName; }

  /**
   * Brace encoding: `null` returns `localName`, and a string uri returns
   * `"{" + uri + "}" + localName`, including when uri is empty.
   *
   * ECMA-357 §13.3.4.2 is `QNamePrototypeToString` in Types.dfy.
   * This method is not that clause.
   *
   * @proof dafny/Types.dfy#QNameToString
   * @proof-status proven
   * @oracle-test oracle/test/names.test.js
   * @returns {string}
   */
  toString() {
    return this.#uri === null
      ? this.#localName
      : `{${this.#uri}}${this.#localName}`;
  }

  /**
   * @proof dafny/Types.dfy#QName
   * @proof-status out-of-scope
   *   ECMAScript inspection hook, not an ECMA-357 operation.
   */
  get [Symbol.toStringTag]() { return 'QName'; }
}

/**
 * Layout builder. `null` uri is None. A string uri, including `""`, is Some.
 *
 * @proof dafny/Types.dfy#QName
 * @proof-status axiomatized
 * @param {string|null} uri
 * @param {string} localName
 * @returns {QName}
 */
function makeQName(uri, localName) {
  return new QName(BUILD, { uri, localName });
}

module.exports = { QName, makeQName };
