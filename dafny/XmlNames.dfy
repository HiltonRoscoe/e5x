// XmlNames.dfy — XML 1.0 Fifth Edition productions [2], [4], [4a], and [5],
// and Namespaces in XML 1.0 Third Edition NCName.
//
// Char, NameStartChar, NameChar, and Name are transcribed from
// references/Extensible Markup Language (XML) 1.0 (Fifth Edition).xml.
// NCName is Name minus ":" (references/xml-names-10-3e.xml, production NCName).
// The XML 1.1 review file is not a source for these ranges.

module E4XXmlNames {

  // [2] Char ::= #x9 | #xA | #xD | [#x20-#xD7FF] | [#xE000-#xFFFD] | [#x10000-#x10FFFF]
  predicate Char(c: char) {
    var n := c as int;
    n == 0x9 || n == 0xA || n == 0xD ||
    (0x20 <= n <= 0xD7FF) ||
    (0xE000 <= n <= 0xFFFD) ||
    (0x10000 <= n <= 0x10FFFF)
  }

  // [4] NameStartChar
  predicate NameStartChar(c: char) {
    var n := c as int;
    c == ':' || ('A' <= c <= 'Z') || c == '_' || ('a' <= c <= 'z') ||
    (0xC0 <= n <= 0xD6) || (0xD8 <= n <= 0xF6) || (0xF8 <= n <= 0x2FF) ||
    (0x370 <= n <= 0x37D) || (0x37F <= n <= 0x1FFF) ||
    (0x200C <= n <= 0x200D) || (0x2070 <= n <= 0x218F) ||
    (0x2C00 <= n <= 0x2FEF) || (0x3001 <= n <= 0xD7FF) ||
    (0xF900 <= n <= 0xFDCF) || (0xFDF0 <= n <= 0xFFFD) ||
    (0x10000 <= n <= 0xEFFFF)
  }

  // [4a] NameChar ::= NameStartChar | "-" | "." | [0-9] | #xB7 | [#x0300-#x036F] | [#x203F-#x2040]
  predicate NameChar(c: char) {
    var n := c as int;
    NameStartChar(c) || c == '-' || c == '.' || ('0' <= c <= '9') ||
    n == 0xB7 || (0x0300 <= n <= 0x036F) || (0x203F <= n <= 0x2040)
  }

  // [5] Name ::= NameStartChar (NameChar)*
  predicate Name(s: string) {
    |s| > 0 && NameStartChar(s[0]) &&
    (forall i | 0 <= i < |s| :: NameChar(s[i]))
  }

  // NCName ::= Name - (Char* ':' Char*)
  predicate NCName(s: string) {
    Name(s) && (forall i | 0 <= i < |s| :: s[i] != ':')
  }

  predicate NCNameStart(c: char) {
    NameStartChar(c) && c != ':'
  }

  predicate NCNameChar(c: char) {
    NameChar(c) && c != ':'
  }

}
