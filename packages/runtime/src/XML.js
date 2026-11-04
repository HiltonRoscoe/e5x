'use strict';

/**
 * XML — thin mutable wrapper over a DOM Node.
 *
 * Architecture (from DESIGN.md):
 *   - Dafny spec: immutable `XMLNode` algebraic datatype (dafny/Types.dfy)
 *   - DOM backing: a live DOM `Node` reference
 *   - This class is the "concrete refinement" in the sense of TRACEABILITY.md §2.2:
 *     every method preserves the postconditions proved about the abstract XMLNode.
 *
 * DOM nodeType → E4X [[Class]] mapping:
 *   1  ELEMENT_NODE                → "element"
 *   2  ATTRIBUTE_NODE              → "attribute"
 *   3  TEXT_NODE                   → "text"
 *   4  CDATA_SECTION_NODE          → "text"  (E4X §9.1 has no CDATA class; treat as text)
 *   7  PROCESSING_INSTRUCTION_NODE → "processing-instruction"
 *   8  COMMENT_NODE                → "comment"
 */

/** @type {Map<number, string>} DOM nodeType → E4X [[Class]] string */
const DOM_NODE_KIND = new Map([
  [1, 'element'],
  [2, 'attribute'],
  [3, 'text'],
  [4, 'text'],          // CDATA_SECTION_NODE — mapped to text (E4X §9.1)
  [7, 'processing-instruction'],
  [8, 'comment']
]);

/** Valid E4X [[Class]] strings — corresponds to Dafny `NodeKind` datatype variants. */
const VALID_NODE_KINDS = new Set(DOM_NODE_KIND.values());

/**
 * Map a DOM `nodeType` integer to an E4X [[Class]] string.
 * Throws for unsupported node types (Document, DocumentFragment, etc.)
 * which are outside the E4X data model (§9.1).
 *
 * @param {Node} node — any DOM node
 * @returns {string}
 */
function domNodeKind(node) {
  const kind = DOM_NODE_KIND.get(node.nodeType);
  if (kind === undefined) {
    throw new TypeError(
      `E5X: DOM nodeType ${node.nodeType} has no E4X [[Class]] mapping. ` +
      `E4X §9.1 defines five node kinds: element, attribute, text, comment, processing-instruction.`
    );
  }
  return kind;
}

// =============================================================================
// XML class
// =============================================================================

class XML {
  /** @type {Node} */
  #node;

  /**
   * Wraps a DOM node as an E4X XML object.
   * @param {Node} node
   */
  constructor(node) {
    if (!node || typeof node.nodeType !== 'number') {
      throw new TypeError('E5X XML: constructor requires a DOM Node.');
    }
    this.#node = node;
  }

  /** The underlying DOM node (read-only). */
  get domNode() { return this.#node; }

  // ===========================================================================
  // §13.4.4.25 — XML.prototype.nodeKind()
  // ===========================================================================
  /**
   * Returns the [[Class]] of this XML object as a string.
   *
   * @ecma357 §13.4.4.25 XML.prototype.nodeKind()
   *   "The nodeKind method returns a string representing the [[Class]] of this XML object."
   *   ECMA-357 2nd Ed., December 2005.
   *
   * @proof dafny/Prototype.dfy#nodeKind
   *   Dafny spec (verbatim):
   *     function nodeKind(x: XMLNode): string
   *       ensures nodeKind(x) in
   *         {"element","attribute","text","comment","processing-instruction"}
   *     { NodeKindString(x.kind) }
   *   DOM refinement: x.kind is encoded as node.nodeType (integer);
   *   DOM_NODE_KIND maps integers to the same strings NodeKindString produces.
   *
   * @proof-status proven
   *   35 checks pass for Types.dfy + Core.dfy + Prototype.dfy, 0 errors, 0 warnings.
   *
   * @lemmas L2 (NodeKindStringInRange)
   *   Machine-checked: for every XMLNode x,
   *     nodeKind(x) ∈ {"element","attribute","text","comment","processing-instruction"}.
   *   The DOM refinement satisfies this by construction (DOM_NODE_KIND covers only
   *   those five strings, and domNodeKind throws for unsupported nodeTypes).
   *
   * @oracle-test oracle/test/nodeKind.test.js
   *   The conformance test verifies that for each of the 5 node kinds:
   *     E4XTypes.default__.NodeKindString(NodeKind.create_X()) === domNodeKind(domNode)
   *   where domNode.nodeType corresponds to variant X.
   *
   * @returns {"element"|"attribute"|"text"|"comment"|"processing-instruction"}
   */
  nodeKind() {
    return domNodeKind(this.#node);
  }

  // ===========================================================================
  // Object inspection
  // ===========================================================================

  get [Symbol.toStringTag]() { return 'XML'; }

  toString() {
    return `[XML ${this.nodeKind()}]`;
  }
}

module.exports = { XML, domNodeKind, DOM_NODE_KIND, VALID_NODE_KINDS };
