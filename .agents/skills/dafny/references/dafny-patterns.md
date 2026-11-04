# Dafny Patterns for Code Generation

This file is a lookup reference for common Dafny idioms you need when
implementing the verification pipeline. Read the relevant section before
writing an implementation, not every section every time.

---

## Table of Contents
1. Ghost function / method split (the core pattern)
2. Loop invariants
3. Termination (`decreases`)
4. Common data structure specs
5. Lemmas and calc proofs
6. Handling errors from the verifier
7. Compile-time type notes

---

## 1. Ghost Function / Method Split

This is the foundation of the paper's approach. Always write both.

```dafny
// THE SPEC: pure math, obviously correct, the ground truth.
// Ghost functions are erased at compile time.
ghost function Spec(n: int): int
  requires n >= 0
  decreases n
{
  if n == 0 then 0
  else Spec(n - 1) + n
}

// THE CONTRACT: what the imperative method must deliver.
method Impl(n: int) returns (result: int)
  requires n >= 0
  ensures result == Spec(n)
{
  // Your imperative code here.
  // Dafny will verify `result == Spec(n)` automatically.
  result := 0;
  var i := 0;
  while i < n
    invariant 0 <= i <= n
    invariant result == Spec(i)   // ← relates loop state to ghost function
  {
    i := i + 1;
    result := result + i;
  }
}
```

**Pattern for sequences:** When the spec produces a sequence, use a ghost function
that returns `seq<T>` and prove the method's output array/sequence equals it.

---

## 2. Loop Invariants

The most common source of verification failures. The invariant must be:
- True **before** the loop (base case)
- Preserved by each iteration (inductive step)
- Strong enough to imply the postcondition when the loop exits

**Template:**
```dafny
var i := 0;
while i < n
  invariant 0 <= i <= n                    // bounds (almost always needed)
  invariant result == Spec(i)              // relates partial result to spec
  // invariant <any additional facts needed for the proof>
{
  // update result, then i (or i then result — depends on the algorithm)
  i := i + 1;
}
// At exit: i == n  &&  result == Spec(i) == Spec(n)  ✓
```

**Common mistakes:**
- Missing the bounds invariant `0 <= i <= n`
- The invariant talks about `Spec(n)` instead of `Spec(i)` (off-by-one in thinking)
- Updating `i` before updating `result` when the invariant expects `result == Spec(i)`

**Two-pointer loops:**
```dafny
var lo := 0; var hi := |a| - 1;
while lo <= hi
  invariant 0 <= lo <= hi + 1 <= |a|
  invariant target !in a[..lo] && target !in a[hi+1..]  // what we've excluded
{
  ...
}
```

---

## 3. Termination (`decreases`)

Dafny requires proof that every loop and recursive call terminates.

**Loops:** usually `decreases n - i` (the remaining iterations)
```dafny
while i < n
  invariant ...
  decreases n - i
```

**Recursive functions:** usually a natural-number measure
```dafny
function Fib(n: nat): nat
  decreases n
{ if n < 2 then n else Fib(n-1) + Fib(n-2) }
```

**Multiple measures:** use a tuple when one measure alone is insufficient
```dafny
decreases (a - b, b)
```

**Mutual recursion:** both functions must use the same decreasing measure.

---

## 4. Common Data Structure Specs

### Sorted array predicate
```dafny
predicate Sorted(a: seq<int>) {
  forall i, j | 0 <= i < j < |a| :: a[i] <= a[j]
}
```

### In-bounds array access
Always assert bounds before accessing: Dafny will flag out-of-bounds accesses.
```dafny
requires 0 <= idx < |a|
```

### Permutation (for sorting proofs)
```dafny
predicate IsPermutation(a: seq<int>, b: seq<int>) {
  multiset(a) == multiset(b)
}
```

### Optional value (like Python `Optional[T]`)
Use `Option<T>` from the standard library or define:
```dafny
datatype Option<T> = None | Some(value: T)
```

### Counting occurrences
```dafny
ghost function Count(a: seq<int>, v: int): nat
  decreases |a|
{
  if a == [] then 0
  else (if a[0] == v then 1 else 0) + Count(a[1..], v)
}
```

---

## 5. Lemmas and Calc Proofs

When the verifier needs extra help connecting facts, write a `lemma`.

**Simple helper lemma:**
```dafny
lemma SpecAdditive(n: nat)
  ensures Spec(n + 1) == Spec(n) + (n + 1)
{
  // Usually empty — Dafny can figure it out from the definition.
}
```

**`calc` block for step-by-step arithmetic:**
```dafny
calc {
  Spec(n + 1);
  == { /* by definition */ }
  Spec(n) + (n + 1);
  == { /* by inductive hypothesis */ }
  result + (n + 1);
}
```

**When to write a lemma:** if the verifier reports a postcondition or assertion
failure and you know mathematically why it should hold but can't express it as a
loop invariant, pull it into a lemma.

---

## 6. Handling Verifier Error Messages

| Error message | Likely cause | Fix |
|---|---|---|
| `postcondition might not hold` | Implementation doesn't satisfy `ensures` | Fix the algorithm or strengthen invariants |
| `loop invariant might not be maintained` | Invariant breaks inside the loop body | Weaken or restate the invariant; check update order |
| `loop invariant might not hold on entry` | Invariant is false before the loop starts | Check initial values |
| `precondition might not hold` | Calling a function with invalid args | Add a requires check before the call |
| `index out of range` | Array access without bound proof | Add `requires 0 <= i < |a|` or an in-loop assert |
| `decreases expression might not decrease` | Termination measure doesn't shrink | Use a simpler measure, e.g., `n - i` |
| `this is a ghost context` | Using runtime code in a ghost function | Separate ghost and non-ghost code |

**Strategy when stuck:**
1. Add `assert <intermediate fact>;` statements inside the loop to narrow down where Dafny loses track
2. Split a complex loop into two simpler loops
3. Extract a helper lemma for the tricky arithmetic step
4. Try a different algorithm (e.g., recursive instead of iterative if proving the iterative is hard)

---

## 7. Compile-Time Type Notes

Dafny's type system differs from Python/JS:

- `int` is unbounded (maps to `BigInteger` in most backends); use `nat` for non-negative
- `seq<T>` is immutable; arrays `array<T>` are mutable (use seq for functional specs)
- `string` is `seq<char>`
- Char literals: `'a'` (single quotes)
- No `null` by default: use `Option<T>` or `?` suffix for nullable types

**Sequence operations:**
```dafny
var s: seq<int> := [1, 2, 3];
|s|           // length
s[i]          // element at index i
s[i..j]       // slice [i, j)
s[..j]        // prefix [0, j)
s[i..]        // suffix [i, |s|)
s + [4]       // append
[0] + s       // prepend
```
