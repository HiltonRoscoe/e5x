// Scope.dfy — ECMA-357 2nd Edition (December 2005) §12.1.1.
//
// Normative text: references/ECMA-357_2nd_edition_december_2005.pdf
//   §12.1.1. The walk starts at the first object on the scope chain.
//   §12.1 names the frame a function entry starts with. Statements.dfy
//   builds that frame. §13.1.1.1 is the global object's initial value.
//
// A frame carries [[DefaultNamespace]], holds one XML value and does
// not carry that property, or does neither. GetDefaultNamespace walks
// from the innermost frame and returns that Namespace, or TypeError
// when none carries the property. The note on step 2 says the throw
// does not occur, because the global object has the property. The
// initial chain is built in Statements.dfy: one frame holding
// NamespaceZero(), the same Namespace as InitialXmlContext.
//
// The XML frame is §11.2.4 step 6.a. Accessors.dfy pushes it for that
// step and pops it at step 6.d. It does not carry [[DefaultNamespace]],
// so this walk skips it, and SetInnermostDefault leaves it in front of
// the carrying frame. Identifier resolution under with stays out.
//
// §11.1 identifier resolution and ReferenceException, prototypes,
// completion records, CallMethod, Boolean/Number/Object ToString,
// non-integer prettyIndent, and the [[Prefix]] NOTE stay out.
// HeapMut.XmlPut, ToXml, and the initialiser keep the uri this walk
// already returned. IsXmlName stays NCName.

module E4XScope {

  import opened E4XTypes

  // Index 0 is the innermost frame. §12.1.1 step 1.a starts there.
  // WithXml is one XML value on the chain (§11.2.4 step 6.a). It does
  // not carry [[DefaultNamespace]].
  datatype ScopeFrame =
    | CarriesDefault(defaultNamespace: Namespace)
    | NoDefaultNamespace
    | WithXml(node: XMLNode)

  type ScopeChain = seq<ScopeFrame>

  datatype GetDefaultResult =
    | GotDefault(ns: Namespace)
    | GetDefaultTypeError

  predicate HasDefault(chain: ScopeChain)
    decreases |chain|
  {
    |chain| >= 1 && (chain[0].CarriesDefault? || HasDefault(chain[1..]))
  }

  // §12.1.1 steps 1–2. The first carrying frame is o.[[DefaultNamespace]].
  // A frame that does not carry the property is skipped. An empty chain,
  // and a chain of only those frames, is the TypeError in step 2.
  function GetDefaultNamespace(chain: ScopeChain): GetDefaultResult
    ensures HasDefault(chain) ==> GetDefaultNamespace(chain).GotDefault?
    ensures !HasDefault(chain) ==>
      GetDefaultNamespace(chain) == GetDefaultTypeError
    ensures |chain| >= 1 && chain[0].CarriesDefault? ==>
      GetDefaultNamespace(chain) == GotDefault(chain[0].defaultNamespace)
    ensures |chain| >= 1 && chain[0].NoDefaultNamespace? ==>
      GetDefaultNamespace(chain) == GetDefaultNamespace(chain[1..])
    ensures |chain| >= 1 && chain[0].WithXml? ==>
      GetDefaultNamespace(chain) == GetDefaultNamespace(chain[1..])
    decreases |chain|
  {
    if |chain| == 0 then GetDefaultTypeError
    else if chain[0].CarriesDefault? then GotDefault(chain[0].defaultNamespace)
    else GetDefaultNamespace(chain[1..])
  }

  // §12.1 steps 4–5 write the variable object. That object is the
  // innermost frame that carries [[DefaultNamespace]]. Frames in front
  // of it stay where they are.
  function SetInnermostDefault(chain: ScopeChain, ns: Namespace): ScopeChain
    requires HasDefault(chain)
    ensures |SetInnermostDefault(chain, ns)| == |chain|
    ensures HasDefault(SetInnermostDefault(chain, ns))
    ensures GetDefaultNamespace(SetInnermostDefault(chain, ns)) == GotDefault(ns)
    ensures chain[0].CarriesDefault? ==>
      SetInnermostDefault(chain, ns) == [CarriesDefault(ns)] + chain[1..]
    ensures chain[0].NoDefaultNamespace? ==>
      SetInnermostDefault(chain, ns)[0] == chain[0] &&
      SetInnermostDefault(chain, ns)[1..] == SetInnermostDefault(chain[1..], ns)
    ensures chain[0].WithXml? ==>
      SetInnermostDefault(chain, ns)[0] == chain[0] &&
      SetInnermostDefault(chain, ns)[1..] == SetInnermostDefault(chain[1..], ns)
    decreases |chain|
  {
    if chain[0].CarriesDefault? then [CarriesDefault(ns)] + chain[1..]
    else
      var tail := SetInnermostDefault(chain[1..], ns);
      [chain[0]] + tail
  }

  // Leaving a function removes its activation from the front of the chain.
  function PopScopeFrame(chain: ScopeChain): ScopeChain
    requires |chain| >= 1
    ensures PopScopeFrame(chain) == chain[1..]
  {
    chain[1..]
  }

  lemma PlainFrameIsSkipped(ns: Namespace, replacement: Namespace)
    ensures GetDefaultNamespace([NoDefaultNamespace, CarriesDefault(ns)]) ==
      GotDefault(ns)
    ensures var chain := [NoDefaultNamespace, CarriesDefault(ns)];
      var written := SetInnermostDefault(chain, replacement);
      written[0] == NoDefaultNamespace &&
      written[1] == CarriesDefault(replacement) &&
      GetDefaultNamespace(written) == GotDefault(replacement)
  {
    var chain := [NoDefaultNamespace, CarriesDefault(ns)];
    assert GetDefaultNamespace(chain) == GetDefaultNamespace([CarriesDefault(ns)]);
    var written := SetInnermostDefault(chain, replacement);
    assert written[1..] == [CarriesDefault(replacement)];
  }

  lemma NoCarryingFrameIsTypeError()
    ensures GetDefaultNamespace([]) == GetDefaultTypeError
    ensures GetDefaultNamespace([NoDefaultNamespace]) == GetDefaultTypeError
    ensures GetDefaultNamespace([NoDefaultNamespace, NoDefaultNamespace]) ==
      GetDefaultTypeError
  {
  }

  // §11.2.4 step 6.a adds an XML value. That frame does not carry
  // [[DefaultNamespace]], so the walk returns the next carrying frame,
  // and a chain of only that frame is the TypeError in §12.1.1 step 2.
  // Writing the variable object leaves the XML value where it is.
  lemma WithXmlFrameIsSkipped(node: XMLNode, ns: Namespace, replacement: Namespace)
    ensures !WithXml(node).CarriesDefault?
    ensures GetDefaultNamespace([WithXml(node)]) == GetDefaultTypeError
    ensures GetDefaultNamespace([WithXml(node), NoDefaultNamespace]) ==
      GetDefaultTypeError
    ensures GetDefaultNamespace([WithXml(node), CarriesDefault(ns)]) ==
      GotDefault(ns)
    ensures var chain := [WithXml(node), CarriesDefault(ns)];
      var written := SetInnermostDefault(chain, replacement);
      written[0] == WithXml(node) &&
      written[1] == CarriesDefault(replacement) &&
      GetDefaultNamespace(written) == GotDefault(replacement)
  {
    var chain := [WithXml(node), CarriesDefault(ns)];
    assert GetDefaultNamespace(chain) == GetDefaultNamespace([CarriesDefault(ns)]);
    var written := SetInnermostDefault(chain, replacement);
    assert written[1..] == [CarriesDefault(replacement)];
  }
}
