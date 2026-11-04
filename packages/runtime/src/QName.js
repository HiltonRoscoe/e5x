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
 * @proof-status axiom
 *   The QName data layout (uri, localName) is axiomatically faithful to Types.dfy.
 *   The `toString()` method is a faithful transcription of ECMA-357 §13.3.4.2 with
 *   no Dafny proof obligation (the spec prose has no corresponding Dafny function).
 *
 * @proof-gap §13.3.4.2 toString() — ECMA-357 prose rule, not formalised in Dafny.
 *   The rule is: if uri is null/empty string return localName; else return
 *   "{" + uri + "}" + localName.  This gap is intentional for the prototype subset.
 */
class QName {
  /** @type {string|null} */
  #uri;
  /** @type {string} */
  #localName;

  /**
   * @param {string|null} uri      Namespace URI, or `null` for the no-namespace namespace.
   * @param {string}      localName  The local part of the name.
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
   * @returns {string|null}
   */
  get uri() { return this.#uri; }

  /**
   * Local part of the name (the XML NCName).
   * Maps to the `localName: string` field of Types.dfy#QName.
   * @returns {string}
   */
  get localName() { return this.#localName; }

  /**
   * ECMA-357 §13.3.4.2 — QName.prototype.toString()
   *   "If q.uri is null, return q.localName.
   *    Else return '{' + q.uri + '}' + q.localName."
   *
   * @proof-gap Not formalised in Dafny; faithful transcription of spec prose.
   * @returns {string}
   */
  toString() {
    return this.#uri === null
      ? this.#localName
      : `{${this.#uri}}${this.#localName}`;
  }

  get [Symbol.toStringTag]() { return 'QName'; }
}

module.exports = { QName };
