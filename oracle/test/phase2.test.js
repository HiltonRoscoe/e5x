'use strict';

/**
 * ECMA-357 2nd Edition §8.1–§8.3, §11.1.1–§11.1.5, §11.2.3, §11.2.4,
 * §12.1, §12.2, and §12.3.
 *
 * @proof dafny/Phase2.dfy#ContextKeywordSpelling
 * @proof dafny/Phase2.dfy#IsContextKeyword
 * @proof dafny/Phase2.dfy#ContextKeywordIsIdentifier
 * @proof dafny/Phase2.dfy#MatchE4XPunctuator
 * @proof dafny/Phase2.dfy#XmlName
 * @proof dafny/Phase2.dfy#ReadTagElement
 * @proof dafny/Phase2.dfy#ReadContentElement
 * @proof dafny/Phase2.dfy#BalancedHoleEnd
 * @proof dafny/Phase2.dfy#AssembleXml
 * @proof dafny/Phase2.dfy#AssembleXmlList
 * @proof dafny/Phase2.dfy#XmlInitialiser
 * @proof dafny/Phase2.dfy#XmlListInitialiser
 * @proof dafny/Phase2.dfy#InitialXmlContext
 * @proof dafny/Phase2.dfy#DefaultXmlNamespace
 * @proof dafny/Phase2.dfy#AttributeFromSelector
 * @proof dafny/Phase2.dfy#AttributeFromQualified
 * @proof dafny/Phase2.dfy#AttributeFromExpression
 * @proof dafny/Phase2.dfy#QualifiedIdentifier
 * @proof dafny/Phase2.dfy#WildcardIdentifier
 * @proof dafny/Phase2.dfy#DescendantsByIdent
 * @proof dafny/Phase2.dfy#DescendantsByProperty
 * @proof dafny/Phase2.dfy#FilterAccessor
 * @proof dafny/Phase2.dfy#ForIn
 * @proof dafny/Phase2.dfy#ForEach
 */

const { assert } = require('chai');
const BigNumber = require('bignumber.js');
const oracle = require('../e4x-core.js');
const h = require('./helpers');

const { _dafny, E4XTypes, E4XSettings, E4XConvert, E4XPhase2 } = oracle;
const P = E4XPhase2.__default;
const CK = E4XPhase2.ContextKeyword;
const HV = E4XPhase2.HoleValue;
const QN = E4XPhase2.QualNs;
const NI = E4XConvert.NameInput;
const DX = E4XPhase2.DescBase;
const FT = E4XPhase2.FilterTest;
const FB = E4XPhase2.FilterBase;
const EB = E4XPhase2.EnumBase;
const ds = s => _dafny.Seq.UnicodeFromString(s);
const none = () => E4XTypes.Option.create_None();
const some = v => E4XTypes.Option.create_Some(v);
const bn = n => new BigNumber(n);
const noHoles = () => _dafny.Seq.of();
const KINDS = ['element', 'attribute', 'text', 'comment', 'processing-instruction'];

function qname(uri, local) {
  const u = uri === null ? none() : some(ds(uri));
  return E4XTypes.QName.create_QName(u, ds(local));
}

function namespace(uri, prefix) {
  const p = prefix === null ? none() : some(ds(prefix));
  return E4XTypes.Namespace.create_Namespace(ds(uri), p);
}

function element(local, uri, children = [], attrs = []) {
  return E4XTypes.XMLNode.create_XMLNode(
    E4XTypes.NodeKind.create_Element(),
    some(qname(uri, local)),
    ds(''),
    _dafny.Seq.of(...children),
    _dafny.Seq.of(...attrs),
    _dafny.Seq.of()
  );
}

function attr(local, uri, val) {
  return E4XTypes.XMLNode.create_XMLNode(
    E4XTypes.NodeKind.create_Attribute(),
    some(qname(uri, local)),
    ds(val),
    _dafny.Seq.of(),
    _dafny.Seq.of(),
    _dafny.Seq.of()
  );
}

function qUri(q) { return h.dafnyStringOption(q.uri); }
function qLocal(q) { return h.dafnyStr(q.localName); }
function kind(node) { return KINDS[node.kind.$tag]; }
function localOf(node) {
  return node.name.$tag === 0 ? null : h.dafnyStr(node.name.value.localName);
}
function uriOf(node) {
  return node.name.$tag === 0 ? null : h.dafnyStringOption(node.name.value.uri);
}
function valueOf(node) { return h.dafnyStr(node.value); }

function holeStr(s) { return HV.create_HoleString(ds(s)); }
function holeXml(node) { return HV.create_HoleXml(node); }
function holeList(...nodes) { return HV.create_HoleList(_dafny.Seq.of(...nodes)); }
function holes(...hs) { return _dafny.Seq.of(...hs); }

function defaults() { return E4XSettings.__default.DefaultSettings(); }
function keepAll() {
  return E4XSettings.XMLSettings.create_XMLSettings(false, false, false, true, bn(2));
}

function asmText(s, hs = noHoles()) {
  const r = P.AssembleXml(ds(s), hs);
  assert.strictEqual(r.is_AsmOk, true, 'assemble ' + s);
  return h.dafnyStr(r.text);
}

function expectInit(s, hs, ns, opts) {
  const r = P.XmlInitialiser(ds(s), hs, ns, opts);
  assert.strictEqual(r.is_InitNode, true, 'init ' + s);
  return r.node;
}

function expectLexical(s, hs = noHoles(), ns = P.InitialXmlContext(), opts = defaults()) {
  const r = P.XmlInitialiser(ds(s), hs, ns, opts);
  assert.strictEqual(r.is_InitLexicalError, true, s);
}

function expectSyntax(s, hs = noHoles()) {
  const r = P.XmlInitialiser(ds(s), hs, P.InitialXmlContext(), defaults());
  assert.strictEqual(r.is_InitSyntaxError, true, s);
}

describe('§8.1 context keywords', () => {
  it('keeps each, xml, and namespace as identifiers', () => {
    assert.strictEqual(h.dafnyStr(P.ContextKeywordSpelling(CK.create_KwEach())), 'each');
    assert.strictEqual(h.dafnyStr(P.ContextKeywordSpelling(CK.create_KwXml())), 'xml');
    assert.strictEqual(h.dafnyStr(P.ContextKeywordSpelling(CK.create_KwNamespace())), 'namespace');
    assert.strictEqual(P.IsContextKeyword(ds('each')), true);
    assert.strictEqual(P.IsContextKeyword(ds('xml')), true);
    assert.strictEqual(P.IsContextKeyword(ds('namespace')), true);
    assert.strictEqual(P.IsContextKeyword(ds('for')), false);
    assert.strictEqual(P.IsContextKeyword(ds('xmln')), false);
    assert.strictEqual(P.IsContextKeyword(ds('')), false);
    assert.strictEqual(P.ContextKeywordIsIdentifier(CK.create_KwEach()), true);
    assert.strictEqual(P.ContextKeywordIsIdentifier(CK.create_KwXml()), true);
    assert.strictEqual(P.ContextKeywordIsIdentifier(CK.create_KwNamespace()), true);
  });
});

describe('§8.2 punctuators', () => {
  function punct(s) {
    return P.MatchE4XPunctuator(ds(s), bn(0));
  }

  it('matches .. before a single dot, :: as two characters, and @ as one', () => {
    const dots = punct('...');
    assert.strictEqual(dots.is_PunctSome, true);
    assert.strictEqual(dots.punct.is_PDotDot, true);
    assert.strictEqual(h.dafnyNat(dots.next), 2);

    const dot = punct('.a');
    assert.strictEqual(dot.is_PunctNone, true);

    const qual = punct(':::');
    assert.strictEqual(qual.is_PunctSome, true);
    assert.strictEqual(qual.punct.is_PColonColon, true);
    assert.strictEqual(h.dafnyNat(qual.next), 2);

    const colon = punct(':');
    assert.strictEqual(colon.is_PunctNone, true);

    const at = punct('@:');
    assert.strictEqual(at.is_PunctSome, true);
    assert.strictEqual(at.punct.is_PAt, true);
    assert.strictEqual(h.dafnyNat(at.next), 1);
  });
});

describe('§8.3 XML initialiser input elements', () => {
  it('uses the Fifth Edition Name for XMLName', () => {
    assert.strictEqual(P.XmlName(ds('a:b')), true);
    assert.strictEqual(P.XmlName(ds('a-b')), true);
    assert.strictEqual(P.XmlName(ds('1a')), false);
    assert.strictEqual(P.XmlName(ds('')), false);
  });

  it('reads tag tokens with /> before > and leaves a backslash unescaped in quotes', () => {
    const slash = P.ReadTagElement(ds('/>'), bn(0));
    assert.strictEqual(slash.is_TePunct, true);
    assert.strictEqual(slash.punct.is_TagSlashGt, true);

    const gt = P.ReadTagElement(ds('>'), bn(0));
    assert.strictEqual(gt.punct.is_TagGt, true);
    const eq = P.ReadTagElement(ds('='), bn(0));
    assert.strictEqual(eq.punct.is_TagEq, true);

    const brace = P.ReadTagElement(ds('{x}'), bn(0));
    assert.strictEqual(brace.is_TeBrace, true);
    assert.strictEqual(h.dafnyNat(brace.next), 1);

    const quoted = P.ReadTagElement(ds('"a\\"b"'), bn(0));
    assert.strictEqual(quoted.is_TeAttr, true);
    assert.strictEqual(h.dafnyStr(quoted.text), '"a\\"');
    assert.strictEqual(h.dafnyNat(quoted.next), 4);

    const ws = P.ReadTagElement(ds(' \t='), bn(0));
    assert.strictEqual(ws.is_TeWs, true);
    assert.strictEqual(h.dafnyStr(ws.text), ' \t');

    const chars = P.ReadTagElement(ds('abc?='), bn(0));
    assert.strictEqual(chars.is_TeChars, true);
    assert.strictEqual(h.dafnyStr(chars.text), 'abc?');
  });

  it('reads content markup, text, braces, and the two less-than tokens', () => {
    const comment = P.ReadContentElement(ds('<!-- {x} -->'), bn(0));
    assert.strictEqual(comment.is_CeMarkup, true);
    assert.strictEqual(h.dafnyStr(comment.text), '<!-- {x} -->');

    const cdata = P.ReadContentElement(ds('<![CDATA[a{b}]]>'), bn(0));
    assert.strictEqual(cdata.is_CeMarkup, true);
    assert.strictEqual(h.dafnyStr(cdata.text), '<![CDATA[a{b}]]>');

    const pi = P.ReadContentElement(ds('<?t d?>'), bn(0));
    assert.strictEqual(pi.is_CeMarkup, true);
    assert.strictEqual(h.dafnyStr(pi.text), '<?t d?>');

    const xmlPi = P.ReadContentElement(ds('<?xml?>'), bn(0));
    assert.strictEqual(xmlPi.is_CeNone, true);

    const text = P.ReadContentElement(ds('hello<'), bn(0));
    assert.strictEqual(text.is_CeText, true);
    assert.strictEqual(h.dafnyStr(text.text), 'hello');

    const brace = P.ReadContentElement(ds('{'), bn(0));
    assert.strictEqual(brace.is_CeBrace, true);
    const lt = P.ReadContentElement(ds('<a'), bn(0));
    assert.strictEqual(lt.is_CeLt, true);
    const end = P.ReadContentElement(ds('</a>'), bn(0));
    assert.strictEqual(end.is_CeEnd, true);
    const decl = P.ReadContentElement(ds('<!DOCTYPE'), bn(0));
    assert.strictEqual(decl.is_CeNone, true);
  });

  it('counts braces and does not treat a quote or a backslash as syntax', () => {
    const quoted = P.BalancedHoleEnd(ds('{"a}"}'), bn(0));
    assert.strictEqual(h.dafnyNat(h.dafnyOption(quoted)), 4);
    const escaped = P.BalancedHoleEnd(ds('{\\}}'), bn(0));
    assert.strictEqual(h.dafnyNat(h.dafnyOption(escaped)), 3);
    const open = P.BalancedHoleEnd(ds('{abc'), bn(0));
    assert.strictEqual(h.dafnyOption(open), null);
  });
});

describe('§11.1.4 and §11.1.5 initialisers', () => {
  const ns0 = () => P.InitialXmlContext();

  it('concatenates a literal element and drops whitespace before the tag end', () => {
    assert.strictEqual(asmText('<a />'), '<a/>');
    assert.strictEqual(asmText('<a id = "5" />'), '<a id="5"/>');
    assert.strictEqual(asmText('<a></a >'), '<a></a>');
    const node = expectInit('<a id="5"/>', noHoles(), ns0(), defaults());
    assert.strictEqual(kind(node), 'element');
    assert.strictEqual(localOf(node), 'a');
    assert.strictEqual(uriOf(node), null);
    assert.strictEqual(node.attributes.length, 1);
    assert.strictEqual(localOf(node.attributes[0]), 'id');
    assert.strictEqual(uriOf(node.attributes[0]), null);
    assert.strictEqual(valueOf(node.attributes[0]), '5');
  });

  it('quotes an attribute-value hole and leaves a literal attribute value quoted once', () => {
    assert.strictEqual(asmText('<a id={x}/>', holes(holeStr('5'))), '<a id="5"/>');
    assert.strictEqual(asmText('<a id={x}/>', holes(holeStr('a"b'))), '<a id="a&quot;b"/>');
    const quoted = expectInit('<a id={x}/>', holes(holeStr('a"b')), ns0(), defaults());
    assert.strictEqual(valueOf(quoted.attributes[0]), 'a"b');
    const literal = expectInit('<a id="{x}"/>', noHoles(), ns0(), defaults());
    assert.strictEqual(valueOf(literal.attributes[0]), '{x}');
    assert.strictEqual(
      asmText('<a id="1" v={x}/>', holes(holeStr('2'))),
      '<a id="1" v="2"/>'
    );
    const newline = expectInit('<a id={x}/>', holes(holeStr('a\nb')), ns0(), defaults());
    assert.strictEqual(valueOf(newline.attributes[0]), 'a\nb');
  });

  it('inserts a spread hole as one space plus ToString and does not invent an attribute-name hole', () => {
    assert.strictEqual(asmText('<a {x}/>', holes(holeStr('id="5"'))), '<a id="5"/>');
    expectLexical('<a {x} id="1"/>', holes(holeStr('id="9"')));
    expectLexical('<{a}={b}/>', holes(holeStr('id'), holeStr('5')));
  });

  it('substitutes tag-name holes and escapes string content', () => {
    assert.strictEqual(
      asmText('<{n} id={v}>{c}</{n}>', holes(holeStr('item'), holeStr('5'), holeStr('a<b'), holeStr('item'))),
      '<item id="5">a&lt;b</item>'
    );
    const node = expectInit(
      '<{n}>{c}</{n}>',
      holes(holeStr('item'), holeStr('a>b'), holeStr('item')),
      ns0(),
      defaults()
    );
    assert.strictEqual(localOf(node), 'item');
    assert.strictEqual(node.children.length, 1);
    assert.strictEqual(valueOf(node.children[0]), 'a>b');
    const fromText = expectInit(
      '<{n}/>',
      holes(holeXml(h.makeText(oracle, 'item'))),
      ns0(),
      defaults()
    );
    assert.strictEqual(localOf(fromText), 'item');
  });

  it('serialises an XML content hole with the subset ToXMLString and a list hole the same way', () => {
    const child = h.makeElement(oracle, 'b');
    assert.strictEqual(
      asmText('<p>{x}</p>', holes(holeXml(child))),
      '<p><b></b></p>'
    );
    const node = expectInit('<p>{x}</p>', holes(holeXml(child)), ns0(), defaults());
    assert.strictEqual(node.children.length, 1);
    assert.strictEqual(localOf(node.children[0]), 'b');

    const commentHole = holes(holeList(h.makeComment(oracle, 'c')));
    assert.strictEqual(asmText('<p>{x}</p>', commentHole), '<p><!--c--></p>');
    const kept = expectInit('<p>{x}</p>', commentHole, ns0(), keepAll());
    assert.strictEqual(kind(kept.children[0]), 'comment');
    assert.strictEqual(valueOf(kept.children[0]), 'c');
    const dropped = expectInit('<p>{x}</p>', commentHole, ns0(), defaults());
    assert.strictEqual(dropped.children.length, 0);
  });

  it('keeps literal braces inside markup and expands a character reference in text', () => {
    const comment = expectInit('<!-- {x} -->', noHoles(), ns0(), keepAll());
    assert.strictEqual(kind(comment), 'comment');
    assert.strictEqual(valueOf(comment), ' {x} ');
    const cdata = expectInit('<![CDATA[a{b}c]]>', noHoles(), ns0(), defaults());
    assert.strictEqual(kind(cdata), 'text');
    assert.strictEqual(valueOf(cdata), 'a{b}c');
    const pi = expectInit('<?t d?>', noHoles(), ns0(), keepAll());
    assert.strictEqual(kind(pi), 'processing-instruction');
    assert.strictEqual(localOf(pi), 't');
    assert.strictEqual(valueOf(pi), 'd');
    const brace = expectInit('<a>&#x7B;</a>', noHoles(), ns0(), defaults());
    assert.strictEqual(valueOf(brace.children[0]), '{');
    const slash = expectInit('<a>\\{x}</a>', holes(holeStr('Z')), ns0(), defaults());
    assert.strictEqual(valueOf(slash.children[0]), '\\Z');
  });

  it('fails on an unused hole, leftover source, a bad end tag, and an xml processing-instruction target', () => {
    expectLexical('<a/>', holes(holeStr('z')));
    expectLexical('<a/>junk');
    expectLexical('< a/>');
    expectLexical('<?xml?>');
    expectSyntax('<a></b>');
    const list = P.XmlListInitialiser(ds('<></>'), noHoles(), ns0(), defaults());
    assert.strictEqual(list.is_InitList, true);
    assert.strictEqual(list.nodes.length, 0);
    const two = P.XmlListInitialiser(ds('<><a/><b/></>'), noHoles(), ns0(), defaults());
    assert.strictEqual(two.is_InitList, true);
    assert.strictEqual(two.nodes.length, 2);
    assert.strictEqual(localOf(two.nodes[0]), 'a');
    assert.strictEqual(localOf(two.nodes[1]), 'b');
    const leftover = P.XmlListInitialiser(ds('<></>x'), noHoles(), ns0(), defaults());
    assert.strictEqual(leftover.is_InitLexicalError, true);
    const unused = P.XmlListInitialiser(ds('<></>'), holes(holeStr('z')), ns0(), defaults());
    assert.strictEqual(unused.is_InitLexicalError, true);
  });

  it('passes the context namespace string into the constructor', () => {
    const ns = P.DefaultXmlNamespace(ns0(), ds('http://example/ns'));
    const node = expectInit('<a><b/></a>', noHoles(), ns, defaults());
    assert.strictEqual(uriOf(node), 'http://example/ns');
    assert.strictEqual(uriOf(node.children[0]), 'http://example/ns');
    assert.strictEqual(localOf(node), 'a');
    const listed = P.XmlListInitialiser(ds('<><a/></>'), noHoles(), ns, defaults());
    assert.strictEqual(uriOf(listed.nodes[0]), 'http://example/ns');
  });
});

describe('§11.1.1 attribute identifiers', () => {
  it('builds @* from the characters "*", keeps a qualified uri, and dispatches a bracket value', () => {
    const star = P.AttributeFromSelector(ds('*'));
    assert.strictEqual(qUri(star), '');
    assert.strictEqual(qLocal(star), '*');
    const id = P.AttributeFromSelector(ds('id'));
    assert.strictEqual(qUri(id), '');
    assert.strictEqual(qLocal(id), 'id');

    const kept = P.AttributeFromQualified(qname('http://e', 'id'));
    assert.strictEqual(qUri(kept), 'http://e');
    assert.strictEqual(qLocal(kept), 'id');

    const any = P.AttributeFromExpression(NI.create_AnyName());
    assert.strictEqual(any.is_AttrValue, true);
    assert.strictEqual(qUri(any.name), '');
    assert.strictEqual(qLocal(any.name), '*');
    const fromString = P.AttributeFromExpression(NI.create_StringName(ds('id')));
    assert.strictEqual(qLocal(fromString.name), 'id');
    assert.strictEqual(P.AttributeFromExpression(NI.create_UndefinedName()).is_AttrTypeError, true);
  });
});

describe('§11.1.2 qualified identifiers and §11.1.3 wildcard', () => {
  it('returns anyname, a null namespace for anyname, and a Namespace uri', () => {
    assert.strictEqual(P.WildcardIdentifier().is_AnyName, true);

    const wild = P.QualifiedIdentifier(QN.create_QualAnyName(), ds('Body'));
    assert.strictEqual(wild.is_QualValue, true);
    assert.strictEqual(qUri(wild.q), null);
    assert.strictEqual(qLocal(wild.q), 'Body');

    const named = P.QualifiedIdentifier(
      QN.create_QualNamespace(namespace('http://e', 'soap')),
      ds('Body')
    );
    assert.strictEqual(qUri(named.q), 'http://e');
    assert.strictEqual(qLocal(named.q), 'Body');

    const fromQ = P.QualifiedIdentifier(
      QN.create_QualQName(qname('http://e', 'soap')),
      ds('Body')
    );
    assert.strictEqual(qUri(fromQ.q), 'http://e');
    assert.strictEqual(qLocal(fromQ.q), 'Body');

    assert.strictEqual(
      P.QualifiedIdentifier(QN.create_QualQName(qname(null, 'soap')), ds('Body')).is_QualUnresolved,
      true
    );
    assert.strictEqual(
      P.QualifiedIdentifier(QN.create_QualResidue(), ds('Body')).is_QualUnresolved,
      true
    );
  });
});

describe('§11.2.3 descendant accessor', () => {
  const textT = () => h.makeText(oracle, 't');
  const textS = () => h.makeText(oracle, 's');
  function tree() {
    const nameEl = element('name', null, [textT()]);
    return element('root', null, [nameEl, textS()], [
      attr('id', '', '1'),
      attr('id', 'http://e', '2')
    ]);
  }

  it('walks * and @id, and leaves a residue string unqueried', () => {
    const root = tree();
    const all = P.DescendantsByIdent(DX.create_DescXml(root), ds('*'));
    assert.strictEqual(all.is_DescNodes, true);
    assert.strictEqual(all.items.length, 3);
    assert.strictEqual(localOf(all.items[0]), 'name');
    assert.strictEqual(valueOf(all.items[1]), 't');
    assert.strictEqual(valueOf(all.items[2]), 's');

    const residue = P.DescendantsByIdent(DX.create_DescXml(root), ds('name'));
    assert.strictEqual(residue.is_DescResidue, true);
    const numeric = P.DescendantsByIdent(DX.create_DescXml(root), ds('0'));
    assert.strictEqual(numeric.is_DescTypeError, true);

    const at = P.DescendantsByIdent(DX.create_DescXml(root), ds('@id'));
    assert.strictEqual(at.items.length, 1);
    assert.strictEqual(valueOf(at.items[0]), '1');
    assert.strictEqual(uriOf(at.items[0]), '');
    const star = P.DescendantsByIdent(DX.create_DescXml(root), ds('@*'));
    assert.strictEqual(star.items.length, 1);
    assert.strictEqual(valueOf(star.items[0]), '1');
  });

  it('accepts a QName, an AttributeName, and anyname, and does not append list items', () => {
    const root = tree();
    const byName = P.DescendantsByProperty(
      DX.create_DescXml(root),
      NI.create_QNameName(qname(null, 'name'))
    );
    assert.strictEqual(byName.items.length, 1);
    assert.strictEqual(localOf(byName.items[0]), 'name');

    const byAny = P.DescendantsByProperty(DX.create_DescXml(root), NI.create_AnyName());
    assert.strictEqual(byAny.items.length, 3);

    const byAttr = P.DescendantsByProperty(
      DX.create_DescXml(root),
      NI.create_AttributeNameValue(qname('', 'id'))
    );
    assert.strictEqual(byAttr.items.length, 1);
    assert.strictEqual(valueOf(byAttr.items[0]), '1');

    const names = [element('name', null, []), element('name', null, [])];
    const skipped = P.DescendantsByProperty(
      DX.create_DescList(_dafny.Seq.of(...names)),
      NI.create_QNameName(qname(null, 'name'))
    );
    assert.strictEqual(skipped.is_DescNodes, true);
    assert.strictEqual(skipped.items.length, 0);

    assert.strictEqual(
      P.DescendantsByIdent(DX.create_DescOther(), ds('*')).is_DescTypeError,
      true
    );
    assert.strictEqual(
      P.DescendantsByIdent(DX.create_DescOther(), ds('name')).is_DescTypeError,
      true
    );
  });
});

describe('§11.2.4 filter', () => {
  it('appends matches in order and filters an XML value as a one-item list', () => {
    const a = element('a', null, []);
    const b = element('b', null, []);
    const text = h.makeText(oracle, 't');
    const list = FB.create_FilterList(_dafny.Seq.of(a, b, a, text));

    const named = P.FilterAccessor(list, FT.create_FilterLocalName(ds('a')));
    assert.strictEqual(named.is_FilterNodes, true);
    assert.strictEqual(named.items.length, 2);
    assert.strictEqual(localOf(named.items[0]), 'a');
    assert.strictEqual(localOf(named.items[1]), 'a');

    const texts = P.FilterAccessor(list, FT.create_FilterKind(E4XTypes.NodeKind.create_Text()));
    assert.strictEqual(texts.items.length, 1);
    assert.strictEqual(valueOf(texts.items[0]), 't');

    const noneKept = P.FilterAccessor(list, FT.create_FilterFalse());
    assert.strictEqual(noneKept.items.length, 0);
    const all = P.FilterAccessor(list, FT.create_FilterTrue());
    assert.strictEqual(all.items.length, 4);

    const self = P.FilterAccessor(FB.create_FilterXml(a), FT.create_FilterLocalName(ds('a')));
    assert.strictEqual(self.items.length, 1);
    assert.strictEqual(localOf(self.items[0]), 'a');
    const childName = element('p', null, [a]);
    const notChild = P.FilterAccessor(
      FB.create_FilterXml(childName),
      FT.create_FilterLocalName(ds('a'))
    );
    assert.strictEqual(notChild.items.length, 0);
    assert.strictEqual(P.FilterAccessor(FB.create_FilterOther(), FT.create_FilterTrue()).is_FilterTypeError, true);
  });
});

describe('§12.1 default xml namespace', () => {
  it('starts from no namespace and stores an empty prefix as None when the uri is not empty', () => {
    const initial = P.InitialXmlContext();
    assert.strictEqual(h.dafnyStr(initial.uri), '');
    assert.strictEqual(h.dafnyStringOption(initial.prefix), '');
    const cleared = P.DefaultXmlNamespace(initial, ds(''));
    assert.strictEqual(h.dafnyStr(cleared.uri), '');
    assert.strictEqual(h.dafnyStringOption(cleared.prefix), '');
    const set = P.DefaultXmlNamespace(cleared, ds('http://example/ns'));
    assert.strictEqual(h.dafnyStr(set.uri), 'http://example/ns');
    assert.strictEqual(h.dafnyStringOption(set.prefix), null);
  });
});

describe('§12.2 for-in and §12.3 for-each-in', () => {
  function nameList(outcome) {
    assert.strictEqual(outcome.is_EnumNames, true);
    return Array.from(outcome.names).map(s => h.dafnyStr(s));
  }

  it('enumerates an XML value as one item and an XMLList by numeric name and by value', () => {
    const root = element('root', null, [element('child', null, [])]);
    const names = nameList(P.ForIn(EB.create_EnumXml(root)));
    assert.deepStrictEqual(names, ['0']);
    const values = P.ForEach(EB.create_EnumXml(root));
    assert.strictEqual(values.is_EnumValues, true);
    assert.strictEqual(values.items.length, 1);
    assert.strictEqual(localOf(values.items[0]), 'root');

    const items = [];
    for (let i = 0; i < 10; i++) items.push(h.makeText(oracle, String(i)));
    const list = EB.create_EnumList(_dafny.Seq.of(...items));
    assert.deepStrictEqual(nameList(P.ForIn(list)), ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9']);
    const each = P.ForEach(list);
    assert.strictEqual(each.items.length, 10);
    assert.strictEqual(valueOf(each.items[9]), '9');

    const empty = EB.create_EnumList(_dafny.Seq.of());
    assert.deepStrictEqual(nameList(P.ForIn(empty)), []);
    assert.strictEqual(P.ForEach(empty).items.length, 0);

    assert.strictEqual(P.ForIn(EB.create_EnumOther()).is_EnumTypeError, true);
    assert.strictEqual(P.ForEach(EB.create_EnumOther()).is_EnumTypeError, true);
  });
});
