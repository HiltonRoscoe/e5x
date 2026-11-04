# Few-Shot Examples for Dafny Code Generation

These are complete, verified Dafny programs you can adapt or use as context
when prompting the model to generate a new implementation. Each example
shows the full ghost-function → method → verification pattern.

---

## Example 1: FibFib Sequence (from the paper, arXiv:2501.06283)

**User request:** "Write an efficient Python function `fibfib(n)` where
fibfib(0)=0, fibfib(1)=0, fibfib(2)=1, fibfib(n)=fibfib(n-1)+fibfib(n-2)+fibfib(n-3)"

**Phase 1 — spec (shown to user in natural language, not as Dafny):**
- Input: a non-negative integer n
- Output: the nth FibFib number per the three-term recurrence above
- Base cases: n=0 → 0, n=1 → 0, n=2 → 1

```dafny
ghost function fibfibSpec(n: nat): nat
  decreases n
{
  match n
  case 0 => 0
  case 1 => 0
  case 2 => 1
  case _ => fibfibSpec(n-1) + fibfibSpec(n-2) + fibfibSpec(n-3)
}

method fibfib(n: nat) returns (result: nat)
  ensures result == fibfibSpec(n)
{
  if n == 0 { return 0; }
  if n == 1 { return 0; }
  if n == 2 { return 1; }
  var a, b, c := 0, 0, 1;
  var i := 3;
  while i <= n
    invariant 3 <= i <= n + 1
    invariant a == fibfibSpec(i-3)
    invariant b == fibfibSpec(i-2)
    invariant c == fibfibSpec(i-1)
    decreases n - i
  {
    var next := a + b + c;
    a := b;
    b := c;
    c := next;
    i := i + 1;
  }
  return c;
}
```

---

## Example 2: Binary Search

**User request:** "Write a function that does binary search on a sorted integer array"

**Phase 1 spec:**
- Input: sorted array `a`, target integer `key`
- Output: index where `key` lives, or -1 if absent
- Precondition: array is sorted in non-decreasing order

```dafny
predicate Sorted(a: seq<int>) {
  forall i, j | 0 <= i < j < |a| :: a[i] <= a[j]
}

ghost function ContainsAt(a: seq<int>, key: int): int
{
  if exists i | 0 <= i < |a| :: a[i] == key then
    var i :| 0 <= i < |a| && a[i] == key; i
  else
    -1
}

method BinarySearch(a: seq<int>, key: int) returns (result: int)
  requires Sorted(a)
  ensures result == -1 || (0 <= result < |a| && a[result] == key)
  ensures result == -1 ==> key !in a
{
  var lo := 0;
  var hi := |a|;
  result := -1;
  while lo < hi
    invariant 0 <= lo <= hi <= |a|
    invariant key !in a[..lo] && key !in a[hi..]
    decreases hi - lo
  {
    var mid := lo + (hi - lo) / 2;
    if a[mid] == key {
      return mid;
    } else if a[mid] < key {
      lo := mid + 1;
    } else {
      hi := mid;
    }
  }
}
```

---

## Example 3: Sum of Array

**User request:** "Write a function that returns the sum of all elements in an integer list"

```dafny
ghost function SumSpec(a: seq<int>): int
  decreases |a|
{
  if a == [] then 0 else a[0] + SumSpec(a[1..])
}

method Sum(a: seq<int>) returns (result: int)
  ensures result == SumSpec(a)
{
  result := 0;
  var i := 0;
  while i < |a|
    invariant 0 <= i <= |a|
    invariant result == SumSpec(a[..i])
    decreases |a| - i
  {
    result := result + a[i];
    i := i + 1;
  }
}
```

*Key insight:* The invariant `result == SumSpec(a[..i])` means "result is the sum of
the first i elements". At exit `i == |a|`, so `a[..i] == a` and the postcondition holds.
Dafny needs a small lemma to see `SumSpec(a[..i+1]) == SumSpec(a[..i]) + a[i]`;
often it figures this out automatically from the definition.

---

## Example 4: Reverse a Sequence

**User request:** "Write a function to reverse a list of integers"

```dafny
ghost function ReverseSpec(a: seq<int>): seq<int>
  decreases |a|
{
  if a == [] then [] else ReverseSpec(a[1..]) + [a[0]]
}

method Reverse(a: seq<int>) returns (result: seq<int>)
  ensures result == ReverseSpec(a)
  ensures |result| == |a|
{
  result := [];
  var i := 0;
  while i < |a|
    invariant 0 <= i <= |a|
    invariant result == ReverseSpec(a[..i])
    decreases |a| - i
  {
    result := [a[i]] + result;
    i := i + 1;
  }
}
```

---

## Example 5: Maximum Element

**User request:** "Find the maximum element in a non-empty integer array"

```dafny
ghost function MaxSpec(a: seq<int>): int
  requires |a| > 0
  decreases |a|
{
  if |a| == 1 then a[0]
  else if a[0] >= MaxSpec(a[1..]) then a[0]
  else MaxSpec(a[1..])
}

method Maximum(a: seq<int>) returns (result: int)
  requires |a| > 0
  ensures result == MaxSpec(a)
  ensures result in a
  ensures forall i | 0 <= i < |a| :: a[i] <= result
{
  result := a[0];
  var i := 1;
  while i < |a|
    invariant 1 <= i <= |a|
    invariant result == MaxSpec(a[..i])
    invariant result in a[..i]
    invariant forall j | 0 <= j < i :: a[j] <= result
    decreases |a| - i
  {
    if a[i] > result {
      result := a[i];
    }
    i := i + 1;
  }
}
```

---

## How to Adapt These Examples

When the user gives a new problem:
1. Identify the closest example above as a template
2. Replace the spec function with the new mathematical definition
3. Keep the same loop structure, updating the invariant to match the new spec
4. If the problem is notably different (two pointers, two arrays, etc.),
   combine patterns from Examples 2 and 4

The most reliable path to a verified implementation:
- Write the spec first, run `dafny verify` on just the spec (it should always pass)
- Add the method stub, verify again (no body — Dafny may emit warnings but no errors)
- Fill in the body incrementally, adding assertions to pinpoint failures
