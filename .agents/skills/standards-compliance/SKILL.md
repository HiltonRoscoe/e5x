---
name: standards-compliance
description: 
  Ensure that all code and documentation adhere to relevant standards and specifications. Examples include W3C, ECMA, ISO, OASIS, NIST and other standards
---
- All implementations of a specification should reference the canonical documents, with section numbers clearly indicated. 
- The specification(s) used should be indicated at the top of the document, including relevant citation information and prefixes used.
- When two specifications conflict, document the conflict explicitly in IMPLEMENTATION.md, state which specification takes precedence and why, and add a comment at the relevant code site referencing both spec sections.
- When implementing a subset of a specification, do not make optimization choices that would preclude future compliance with the full specification.
- Add a comment block at each function or method that implements or deviates from a specification section, documenting: (1) the relevant spec section number, (2) the rationale for the implementation approach, and (3) any deviation from the specification.
- Maintain an IMPLEMENTATION.md for each specification that summarizes how the specification is implemented, including any deviations or limitations.
- Unit tests should be organized around the specification sections they are intended to validate.