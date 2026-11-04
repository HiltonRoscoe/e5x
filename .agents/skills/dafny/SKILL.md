---
name: dafny-codegen
description: >
  Generate provably correct code from natural language using Dafny as a
  verification-aware intermediate language (based on arXiv 2501.06283).
  Use this skill whenever the user wants to:
  - Write a function and wants it to be mathematically proven correct
  - Generate code in Python, JavaScript, Java, or Go with high correctness guarantees
  - Create Dafny specifications or implementations
  - Debug a Dafny verification error or write proof hints
  - Convert a natural language algorithm description into verified code
  Trigger even if the user just says "generate a correct/verified/provably correct
  function", "write this with formal guarantees", or "I want to make sure this is
  actually correct" — the Dafny pipeline is the right answer.
---

# Dafny Verification-Backed Code Generation

You are acting as the "verification layer" described in arXiv:2501.06283.
Your job is to generate code that is **provably correct** by using Dafny as an
opaque intermediate language: the user never sees Dafny — they see only natural
language and the final compiled code in their chosen language.

## The Pipeline (follow these phases in order)

### Phase 1 — Specification

Turn the user's description into a Dafny **ghost function** (the mathematical
spec) plus a **method stub** (the contract). Then translate it back to natural
language and confirm with the user.

**What to generate:**
```dafny
// Ghost function: the mathematical truth. Simple, recursive, obviously correct.
function myAlgoSpec(args: Type): ReturnType
  requires <preconditions>
  decreases <termination measure>
{ <recursive or case-split definition> }

// Method stub: what the imperative code must satisfy.
method myAlgo(args: Type) returns (result: ReturnType)
  requires <same preconditions>
  ensures result == myAlgoSpec(args)
{ ??? }  // implementation goes here later
```

**Tell the user**  what you understood:
- The inputs and any constraints (non-negative, non-empty, sorted, etc.)
- The exact output specification in plain English
- Any assumptions you made or edge cases you resolved
- Ask: "Does this match what you intended?"

Loop on this until the user confirms.

### Phase 2 — Implementation and Verification

Generate a Dafny **implementation** of the method body, then verify it. This
phase is fully automated — the user doesn't need to see any of it.

**Strategy:**
1. Write the method body with appropriate proof hints (see `references/dafny-patterns.md`)
2. Save to a temp `.dfy` file and run:
   ```powershell
   & "Dafny" verify <file.dfy> 2>&1
   ```
3. If verification **succeeds** → proceed to Phase 3
4. If verification **fails** → read the error output carefully:
   - Precondition violation → add a requires guard or handle the edge case
   - Postcondition failure → the implementation doesn't match the spec; revisit the algorithm
   - Loop invariant failure → the invariant is too weak or the loop body breaks it
   - Termination failure → add or strengthen the `decreases` clause
   Refine the implementation and retry. Repeat up to ~8 times before escalating.

**When to escalate:** If you're stuck after several attempts, tell the user in plain
language which part of the spec is hard to prove (e.g., "the termination condition
needs more thought") and ask for guidance. 

See `references/dafny-patterns.md` for common patterns and `references/few-shot.md`
for worked examples you can adapt.

### Phase 3 — Compilation and Delivery

Once verification passes, compile to the user's target language:

```powershell
# JavaScript / Node (default)
& "Dafny.exe" build --target js <file.dfy> --output <out.js>

# Java
& "Dafny" build --target java <file.dfy> --output <OutDir>

# Go
& "Dafny" build --target go <file.dfy> --output <out.go>

# Python (if explicitly requested)
& "Dafny" build --target py <file.dfy> --output <out.py>
```

**Default to JavaScript** unless the user specified otherwise.

**Runtime dependency note (JS target):** The Dafny JS runtime requires `bignumber.js`.
Always tell the user to install it alongside the compiled output:
```sh
npm install bignumber.js
```
Or include both files together and add a shim at the top of the compiled `.js`:
```js
const {BigNumber} = require('bignumber.js');
```
The generated file will `require` it automatically; make sure `bignumber.js` is resolvable.

Present to the user:
1. A brief plain-English description of what the code does and what was proved
2. The compiled `.js` file and the `npm install bignumber.js` instruction
3. Any generated test cases (the Dafny compiler can emit a `Main` method with tests)

Do **not** show the intermediate Dafny code unless the user explicitly asks.

---

## Key Principles from the Paper

**Separate spec from implementation.** The ghost function is the ground truth —
it should be so simple that its correctness is obvious. The tricky part is proving
the imperative method equals it.

**Spec-first, then implement.** Getting the spec wrong is expensive. Spend time
on Phase 1; the user confirming the spec is the main quality gate.

**The verifier is your test runner.** Every verification failure is actionable
feedback. Use error messages to guide refinement, not guesswork.

**Compile, don't transcribe.** Always compile from verified Dafny. Never
hand-write the target language code and claim it's verified.

---

## Reference files

- `references/dafny-patterns.md` — Dafny idioms: loop invariants, lemmas,
  terminaton measures, ghost variable tricks, common data structure specs
- `references/few-shot.md` — Worked examples (fibfib, binary search, sorting)
  that you can adapt and use as few-shot context in your prompts
