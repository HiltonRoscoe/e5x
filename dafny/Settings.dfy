// Settings.dfy — ECMA-357 2nd Edition (December 2005) §13.4.3.2–§13.4.3.9.
//
// Normative text: references/ECMA-357_2nd_edition_december_2005.pdf
//
// The five XML constructor properties are one record. settings() copies
// all five. setSettings(null | undefined | omitted) restores the defaults.
// setSettings on a non-object other than null and undefined changes nothing.
// setSettings on an object copies a property only when its Type matches:
// Boolean for the four flags, Number for prettyIndent.
//
// Deviation: prettyIndent is an int. §13.4.3.8 step 2.e assigns any
// ECMA-262 Number. This model has no IEEE Number. Non-integer Numbers
// are outside the record. The specified initial value is the integer 2.

module E4XSettings {

  import opened E4XTypes

  datatype XMLSettings = XMLSettings(
    ignoreComments: bool,
    ignoreProcessingInstructions: bool,
    ignoreWhitespace: bool,
    prettyPrinting: bool,
    prettyIndent: int
  )

  // §13.4.3.2–§13.4.3.6 initial values, and §13.4.3.9 defaultSettings().
  function DefaultSettings(): XMLSettings
    ensures DefaultSettings().ignoreComments
    ensures DefaultSettings().ignoreProcessingInstructions
    ensures DefaultSettings().ignoreWhitespace
    ensures DefaultSettings().prettyPrinting
    ensures DefaultSettings().prettyIndent == 2
  {
    XMLSettings(true, true, true, true, 2)
  }

  // §13.4.3.7 settings() copies the five properties.
  function Settings(s: XMLSettings): XMLSettings
    ensures Settings(s) == s
  {
    s
  }

  // None means the property is absent or its Type is not the type step 2 tests.
  datatype SettingsArgument =
    | SettingsAbsent
    | SettingsNonObject
    | SettingsObject(
        ignoreComments: Option<bool>,
        ignoreProcessingInstructions: Option<bool>,
        ignoreWhitespace: Option<bool>,
        prettyPrinting: Option<bool>,
        prettyIndent: Option<int>
      )

  // §13.4.3.8 setSettings([settings]).
  function SetSettings(current: XMLSettings, arg: SettingsArgument): XMLSettings
    ensures arg.SettingsAbsent? ==> SetSettings(current, arg) == DefaultSettings()
    ensures arg.SettingsNonObject? ==> SetSettings(current, arg) == current
  {
    match arg
    case SettingsAbsent => DefaultSettings()
    case SettingsNonObject => current
    case SettingsObject(ic, ip, iw, pp, pi) =>
      XMLSettings(
        if ic.Some? then ic.value else current.ignoreComments,
        if ip.Some? then ip.value else current.ignoreProcessingInstructions,
        if iw.Some? then iw.value else current.ignoreWhitespace,
        if pp.Some? then pp.value else current.prettyPrinting,
        if pi.Some? then pi.value else current.prettyIndent)
  }

}
