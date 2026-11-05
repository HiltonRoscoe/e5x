'use strict';

/**
 * QName — qualified XML name  (ECMA-357 §13.3)
 *
 * @ecma357 §13.3.2  QName constructor
 *   "new QName(uri, localName)" — ECMA-357 2nd Ed., December 2005.
 *
 * @proof dafny/Types.dfy#QName
 *   The Dafny datatype `datatype QName = QName(uri: Option<string>, localName: string)`
 *   is the formal counterpart of this class.  The datatype is used (not proved) in
 *   Types.dfy, Core.dfy, and Prototype.dfy as a carrier for name information.
 *   The Dafny compilation includes QName as an ADT; there are no separately-proved
 *   methods on QName (toString() is specified only in the ECMA-357 prose).
 *
 * @proof-status axiomatized
 *   The QName data layout (uri, localName) is axiomatically faithful to Types.dfy.
 *
 * @proof-gap The class layout is the datatype. `toString` is `QNameToString`,
 *   the brace encoding. ECMA-357 §13.3.4.2 is `QNamePrototypeToString`
 *   (`*::localName`, `localName`, or `uri::localName`). The runtime method
 *   is not that clause. Only `null` (`None`) omits the braces.
 */
class QName {
  /** @type {string|null} */
  #uri;
  /** @type {string} */
  #localName;

  /**
   * @param {string|null} uri      Namespace URI, or `null` for the no-namespace namespace.
   * @param {string}      localName  The local part of the name.
   *
   * @ecma357 §13.3.2 QName constructor
   * @proof dafny/Types.dfy#QName
   * @proof-status axiomatized
   *   The datatype is the layout. There is no separate constructor method.
   *   `null` uri is `Option.None`. A string uri, including `""`, is `Some`.
   */
  constructor(uri, localName) {
    if (typeof localName !== 'string') {
      throw new TypeError('E5X QName: localName must be a string');
    }
    if (uri !== null && typeof uri !== 'string') {
      throw new TypeError('E5X QName: uri must be a string or null');
    }
    this.#uri = uri;
    this.#localName = localName;
  }

  /**
   * Namespace URI, or `null` when this name is in no namespace.
   * Maps to the `uri: Option<string>` field of Types.dfy#QName:
   *   None  → null
   *   Some(u) → u
   *
   * @proof dafny/Types.dfy#QName
   * @proof-status axiomatized
   *   Field projection of the datatype. No separate lemma.
   * @returns {string|null}
   */
  get uri() { return this.#uri; }

  /**
   * Local part of the name (the XML NCName).
   * Maps to the `localName: string` field of Types.dfy#QName.
   *
   * @proof dafny/Types.dfy#QName
   * @proof-status axiomatized
   *   Field projection of the datatype. No separate lemma.
   * @returns {string}
   */
  get localName() { return this.#localName; }

  /**
   * Brace encoding: `null` returns `localName`, and a string uri returns
   * `"{" + uri + "}" + localName`, including when uri is empty.
   *
   * ECMA-357 §13.3.4.2 is `QNamePrototypeToString` in Types.dfy:
   * null uri returns `"*::" + localName`, `""` returns `localName`, and any
   * other uri returns `uri + "::" + localName`. This method is not that clause.
   *
   * @proof dafny/Types.dfy#QNameToString
   * @proof-status proven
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

module.exports = { QName };
