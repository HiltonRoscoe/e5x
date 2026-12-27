'use strict';

/**
 * ECMA-357 2nd Edition name, namespace, settings, and normalize clauses.
 *
 * @proof dafny/Types.dfy#QNamePrototypeToString
 * @proof dafny/Settings.dfy#DefaultSettings
 * @proof dafny/Settings.dfy#SetSettings
 * @proof dafny/Names.dfy#NamespaceFromUriString
 * @proof dafny/Names.dfy#NamespaceFromQName
 * @proof dafny/Names.dfy#ToStringNull
 * @proof dafny/Names.dfy#NamespaceFromNullUriQName
 * @proof dafny/Names.dfy#IsXmlName
 * @proof dafny/Names.dfy#NamespaceTwo
 * @proof dafny/Names.dfy#ToAttributeName
 * @proof dafny/Names.dfy#QNameConstruct
 * @proof dafny/Names.dfy#QNamesEqual
 * @proof dafny/Names.dfy#GetNamespace
 * @proof dafny/Names.dfy#InScopeNamespacesMethod
 * @proof dafny/Names.dfy#NamespaceQueryOmitted
 * @proof dafny/Names.dfy#NamespaceQueryPrefix
 * @proof dafny/Names.dfy#NamespaceDeclarations
 * @proof dafny/Names.dfy#AddInScopeNamespace
 * @proof dafny/Names.dfy#RemoveNamespace
 * @proof dafny/Names.dfy#SetLocalName
 * @proof dafny/Names.dfy#SetNamespace
 * @proof dafny/Internal.dfy#Normalize
 */

const { describe, it } = require('node:test');
const assert = require('node:assert/strict');
const BigNumber = require('bignumber.js');
const oracle = require('../e4x-core.js');
const h = require('./helpers');
const { QName } = require('../../packages/runtime/src/QName');
const { Namespace } = require('../../packages/runtime/src/Namespace');

const { _dafny, E4XTypes, E4XSettings, E4XNames, E4XInternal, E4XPrototype } = oracle;
const T = E4XTypes.__default;
const St = E4XSettings.__default;
const N = E4XNames.__default;
const I = E4XInternal.__default;
const Proto = E4XPrototype.__default;
const ds = s => _dafny.Seq.UnicodeFromString(s);
const none = () => E4XTypes.Option.create_None();
const some = v => E4XTypes.Option.create_Some(v);

function qname(uri, local) {
  const u = uri === null ? none() : some(ds(uri));
  return E4XTypes.QName.create_QName(u, ds(local));
}

function namespace(uri, prefix) {
  const p = prefix === null ? none() : some(ds(prefix));
  return E4XTypes.Namespace.create_Namespace(ds(uri), p);
}

function element(local, uri, children = [], attrs = [], nss = []) {
  return E4XTypes.XMLNode.create_XMLNode(
    E4XTypes.NodeKind.create_Element(),
    some(qname(uri, local)),
    ds(''),
    _dafny.Seq.of(...children),
    _dafny.Seq.of(...attrs),
    _dafny.Seq.of(...nss)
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

function nsUri(n) { return h.dafnyStr(n.uri); }
function nsPrefix(n) { return h.dafnyStringOption(n.prefix); }
function qUri(q) { return h.dafnyStringOption(q.uri); }
function qLocal(q) { return h.dafnyStr(q.localName); }
function nodeName(node) {
  return node.name['$tag'] === 0 ? null : node.name.value;
}
function indentOf(settings) {
  const n = settings.prettyIndent;
  return typeof n === 'number' ? n : n.toNumber();
}

describe('§13.3.4.2 QName.prototype.toString', () => {
  it('prints null as *::, empty uri as the local name, and any other uri with ::', () => {
    assert.strictEqual(h.dafnyStr(T.QNamePrototypeToString(qname(null, 'a'))), '*::a');
    assert.strictEqual(h.dafnyStr(T.QNamePrototypeToString(qname('', 'a'))), 'a');
    assert.strictEqual(h.dafnyStr(T.QNamePrototypeToString(qname('u', 'a'))), 'u::a');
  });
});

describe('§13.2.2 Namespace constructor and §13.2.4.2 toString', () => {
  it('uses the empty prefix and uri when called with no arguments', () => {
    const n = N.NamespaceZero();
    assert.strictEqual(nsUri(n), '');
    assert.strictEqual(nsPrefix(n), '');
    assert.strictEqual(h.dafnyStr(N.NamespacePrototypeToString(n)), '');
  });

  it('step 3.b copies a QName uri and leaves the prefix undefined', () => {
    const named = N.NamespaceFromQName(qname('http://e', 'a'));
    assert.strictEqual(nsUri(named), 'http://e');
    assert.strictEqual(nsPrefix(named), null);
    const emptyUri = N.NamespaceFromQName(qname('', 'a'));
    assert.strictEqual(nsUri(emptyUri), '');
    assert.strictEqual(nsPrefix(emptyUri), null);
  });

  it('step 3.c stringifies a null uri as "null" and leaves the prefix undefined', () => {
    assert.strictEqual(h.dafnyStr(N.ToStringNull()), 'null');
    const star = N.NamespaceFromNullUriQName(qname(null, '*'));
    assert.strictEqual(nsUri(star), 'null');
    assert.strictEqual(nsPrefix(star), null);
    const named = N.NamespaceFromNullUriQName(qname(null, 'x'));
    assert.strictEqual(nsUri(named), 'null');
    assert.strictEqual(nsPrefix(named), null);
  });

  it('sets an undefined prefix for a non-empty uri string and an empty prefix for ""', () => {
    const named = N.NamespaceFromUriString(ds('u'));
    assert.strictEqual(nsUri(named), 'u');
    assert.strictEqual(nsPrefix(named), null);
    const empty = N.NamespaceFromUriString(ds(''));
    assert.strictEqual(nsPrefix(empty), '');
  });

  it('accepts an undefined prefix, and rejects a non-empty prefix on the empty uri', () => {
    const open = N.NamespaceTwo(none(), ds('u'));
    assert.strictEqual(nsPrefix(open), null);
    assert.strictEqual(nsUri(open), 'u');
    const def = N.NamespaceTwo(some(ds('')), ds(''));
    assert.strictEqual(nsPrefix(def), '');
    assert.strictEqual(N.NamespacePrefixRejected(some(ds('p')), ds('')), true);
    assert.strictEqual(N.NamespacePrefixRejected(none(), ds('')), false);
  });

  it('keeps an NCName prefix and clears a prefix that is not an NCName', () => {
    const kept = N.NamespaceTwo(some(ds('p')), ds('http://e'));
    assert.strictEqual(nsPrefix(kept), 'p');
    assert.strictEqual(nsUri(kept), 'http://e');
    const colon = N.NamespaceTwo(some(ds('p:q')), ds('http://e'));
    assert.strictEqual(nsPrefix(colon), null);
    assert.strictEqual(nsUri(colon), 'http://e');
    const blank = N.NamespaceTwo(some(ds('')), ds('http://e'));
    assert.strictEqual(nsPrefix(blank), null);
  });
});

describe('§13.1.2.1 isXMLName', () => {
  it('accepts an NCName and rejects a colon, a star, an empty string, and a leading digit', () => {
    assert.strictEqual(N.IsXmlName(ds('a')), true);
    assert.strictEqual(N.IsXmlName(ds('_a.b')), true);
    assert.strictEqual(N.IsXmlName(ds('a:b')), false);
    assert.strictEqual(N.IsXmlName(ds('*')), false);
    assert.strictEqual(N.IsXmlName(ds('')), false);
    assert.strictEqual(N.IsXmlName(ds('1a')), false);
    assert.strictEqual(N.IsXmlNameQName(qname(null, 'a')), true);
    assert.strictEqual(N.IsXmlNameQName(qname('', '*')), false);
  });
});

describe('§10.5.1 ToAttributeName and §13.4.4.4 attribute', () => {
  it('stores the empty uri, which matches only attributes in no namespace', () => {
    const name = N.ToAttributeName(ds('id'));
    assert.strictEqual(qLocal(name), 'id');
    assert.strictEqual(qUri(name), '');
    const plain = E4XTypes.XMLNode.create_XMLNode(
      E4XTypes.NodeKind.create_Attribute(),
      some(qname('', 'id')),
      ds('v'),
      _dafny.Seq.of(), _dafny.Seq.of(), _dafny.Seq.of()
    );
    const other = E4XTypes.XMLNode.create_XMLNode(
      E4XTypes.NodeKind.create_Attribute(),
      some(qname('http://e', 'id')),
      ds('w'),
      _dafny.Seq.of(), _dafny.Seq.of(), _dafny.Seq.of()
    );
    const el = T.MakeElement(ds('a'), _dafny.Seq.of(), _dafny.Seq.of(plain, other));
    const found = Proto.attribute(el, ds('id'));
    assert.strictEqual(found.length, 1);
    assert.strictEqual(h.dafnyStr(found[0].value), 'v');
    assert.strictEqual(Proto.attributes(el).length, 2);
  });
});

describe('§11.5.1 step 3.b QName equality and step 3.c Namespace equality', () => {
  it('compares QNames by uri and local name', () => {
    assert.strictEqual(N.QNamesEqual(qname('u', 'a'), qname('u', 'a')), true);
    assert.strictEqual(N.QNamesEqual(qname('u', 'a'), qname('u', 'b')), false);
    assert.strictEqual(N.QNamesEqual(qname(null, 'a'), qname('', 'a')), false);
  });

  it('compares uri and ignores prefix', () => {
    assert.strictEqual(N.NamespacesEqual(namespace('u', 'a'), namespace('u', 'b')), true);
    assert.strictEqual(N.NamespacesEqual(namespace('u', 'a'), namespace('v', 'a')), false);
  });
});

describe('§13.3.2 QName constructor', () => {
  it('builds * with a null uri, a null namespace, and a Namespace uri', () => {
    const star = N.QNameConstruct(ds('*'), E4XNames.QNameNsArg.create_QnAbsent());
    assert.strictEqual(qLocal(star), '*');
    assert.strictEqual(qUri(star), null);

    const anyNs = N.QNameConstruct(ds('a'), E4XNames.QNameNsArg.create_QnNull());
    assert.strictEqual(qUri(anyNs), null);
    assert.strictEqual(qLocal(anyNs), 'a');

    const named = N.QNameConstruct(
      ds('a'),
      E4XNames.QNameNsArg.create_QnNamespace(namespace('u', 'p'))
    );
    assert.strictEqual(qUri(named), 'u');
    assert.strictEqual(qLocal(named), 'a');
    assert.deepStrictEqual(N.QNameCopy(named), named);
  });
});

describe('§13.3.5.4 [[GetNamespace]]', () => {
  it('builds a namespace from the uri when none is in scope', () => {
    const got = N.GetNamespace(qname('u', 'a'), _dafny.Seq.of());
    assert.strictEqual(nsUri(got), 'u');
    assert.strictEqual(nsPrefix(got), null);
    const empty = N.GetNamespace(qname('', 'a'), _dafny.Seq.of());
    assert.strictEqual(nsPrefix(empty), '');
  });

  it('returns the earliest in-scope namespace with that uri', () => {
    const found = N.GetNamespace(
      qname('u', 'a'),
      _dafny.Seq.of(namespace('u', 'a'), namespace('u', 'b'))
    );
    assert.strictEqual(nsPrefix(found), 'a');
  });
});

describe('§13.4.4.17 inScopeNamespaces, §13.4.4.23 namespace, §13.4.4.24 namespaceDeclarations', () => {
  function textNode(value) {
    return E4XTypes.XMLNode.create_XMLNode(
      E4XTypes.NodeKind.create_Text(),
      none(),
      ds(value),
      _dafny.Seq.of(), _dafny.Seq.of(), _dafny.Seq.of()
    );
  }

  it('keeps the first prefix, resolves the name uri, and lists every local declaration', () => {
    const earlier = namespace('http://a', 'p');
    const later = namespace('http://b', 'p');
    const other = namespace('http://c', 'q');
    const el = element('a', 'http://b', [], [], [earlier, later, other]);
    const visible = N.InScopeNamespacesMethod(el);
    assert.strictEqual(visible.length, 2);
    assert.strictEqual(nsUri(visible[0]), 'http://a');
    assert.strictEqual(nsPrefix(visible[0]), 'p');
    assert.strictEqual(nsPrefix(visible[1]), 'q');

    const byName = N.NamespaceQueryOmitted(el);
    assert.strictEqual(byName.is_NqNamespace, true);
    assert.strictEqual(nsUri(byName.ns), 'http://b');
    assert.strictEqual(nsPrefix(byName.ns), null);

    const byPrefix = N.NamespaceQueryPrefix(el, ds('p'));
    assert.strictEqual(byPrefix.is_NqNamespace, true);
    assert.strictEqual(nsUri(byPrefix.ns), 'http://a');
    assert.strictEqual(N.NamespaceQueryPrefix(el, ds('missing')).is_NqUndefined, true);
    assert.strictEqual(N.NamespaceQueryPrefix(el, ds('')).is_NqUndefined, true);

    const declared = N.NamespaceDeclarations(el);
    assert.strictEqual(declared.length, 3);
    assert.strictEqual(nsUri(declared[1]), 'http://b');
  });

  it('returns null for text, TypeError for a null uri, and the uri namespace for an attribute', () => {
    assert.strictEqual(N.NamespaceQueryOmitted(textNode('hi')).is_NqNull, true);
    assert.strictEqual(N.NamespaceDeclarations(textNode('hi')).length, 0);
    const bare = element('a', null);
    assert.strictEqual(N.NamespaceQueryOmitted(bare).is_NqTypeError, true);
    const named = N.NamespaceQueryOmitted(attr('id', 'http://e', 'v'));
    assert.strictEqual(named.is_NqNamespace, true);
    assert.strictEqual(nsUri(named.ns), 'http://e');
    assert.strictEqual(nsPrefix(named.ns), null);
    const emptyUri = N.NamespaceQueryOmitted(attr('id', '', 'v'));
    assert.strictEqual(emptyUri.is_NqNamespace, true);
    assert.strictEqual(nsPrefix(emptyUri.ns), '');
  });
});

describe('§13.4.4.2 addNamespace and §9.1.1.13 [[AddInScopeNamespace]]', () => {
  it('addNamespace is [[AddInScopeNamespace]] after Namespace()', () => {
    const el = element('a', 'u');
    const out = N.AddNamespace(el, namespace('http://e', 'p'));
    assert.strictEqual(out.inScopeNamespaces.length, 1);
    assert.strictEqual(nsUri(out.inScopeNamespaces[0]), 'http://e');
    assert.strictEqual(nsPrefix(out.inScopeNamespaces[0]), 'p');
  });

  it('does nothing for an undefined prefix, or for the empty prefix on an empty uri', () => {
    const el = element('a', 'u');
    assert.strictEqual(N.AddInScopeNamespace(el, namespace('n', null)).inScopeNamespaces.length, 0);
    const bare = element('a', '');
    assert.strictEqual(N.AddInScopeNamespace(bare, namespace('', '')).inScopeNamespaces.length, 0);
  });

  it('replaces only the last namespace with that prefix when the uri differs, then appends', () => {
    const el = element('a', 'u', [], [], [
      namespace('old', 'p'),
      namespace('keep', 'q'),
      namespace('older', 'p')
    ]);
    const out = N.AddInScopeNamespace(el, namespace('new', 'p'));
    assert.strictEqual(out.inScopeNamespaces.length, 3);
    assert.strictEqual(nsUri(out.inScopeNamespaces[0]), 'old');
    assert.strictEqual(nsPrefix(out.inScopeNamespaces[0]), 'p');
    assert.strictEqual(nsUri(out.inScopeNamespaces[1]), 'keep');
    assert.strictEqual(nsUri(out.inScopeNamespaces[2]), 'new');
  });

  it('keeps an equal uri and still appends the argument', () => {
    const el = element('a', 'u', [], [], [namespace('same', 'p')]);
    const out = N.AddInScopeNamespace(el, namespace('same', 'p'));
    assert.strictEqual(out.inScopeNamespaces.length, 2);
  });
});

describe('§13.4.4.31 removeNamespace', () => {
  const child = () => element('kid', 'w', [], [], [namespace('v', 'a')]);

  it('returns the same tree when the element uri is in use', () => {
    const parent = element('root', 'u', [child()], [], [
      namespace('u', 'p'),
      namespace('v', 'b')
    ]);
    const out = N.RemoveNamespace(parent, namespace('u', null));
    assert.strictEqual(out.inScopeNamespaces.length, 2);
    assert.strictEqual(out.children[0].inScopeNamespaces.length, 1);
  });

  it('returns the same tree when an attribute uri is in use', () => {
    const parent = element('root', 'u', [child()], [attr('id', 'v', '1')], [
      namespace('v', 'b')
    ]);
    const out = N.RemoveNamespace(parent, namespace('v', null));
    assert.strictEqual(out.inScopeNamespaces.length, 1);
    assert.strictEqual(out.children[0].inScopeNamespaces.length, 1);
  });

  it('removes one matching uri from this element and from element descendants', () => {
    const parent = element('root', 'u', [child()], [], [namespace('v', 'b')]);
    const out = N.RemoveNamespace(parent, namespace('v', null));
    assert.strictEqual(out.inScopeNamespaces.length, 0);
    assert.strictEqual(out.children[0].inScopeNamespaces.length, 0);
  });

  it('with a defined prefix removes only the earliest uri-and-prefix match', () => {
    const parent = element('root', 'u', [], [], [
      namespace('v', 'a'),
      namespace('v', 'b')
    ]);
    const out = N.RemoveNamespace(parent, namespace('v', 'a'));
    assert.strictEqual(out.inScopeNamespaces.length, 1);
    assert.strictEqual(nsPrefix(out.inScopeNamespaces[0]), 'b');
  });
});

describe('§13.4.4.34 setLocalName and §13.4.4.36 setNamespace', () => {
  it('replaces an element local name and leaves text unchanged', () => {
    const el = element('a', 'u');
    const byString = N.SetLocalName(el, E4XNames.LocalNameSource.create_LocalNameString(ds('b')));
    assert.strictEqual(qLocal(nodeName(byString)), 'b');
    assert.strictEqual(qUri(nodeName(byString)), 'u');
    const byQName = N.SetLocalName(
      el,
      E4XNames.LocalNameSource.create_LocalNameOfQName(qname('other', 'c'))
    );
    assert.strictEqual(qLocal(nodeName(byQName)), 'c');
    assert.strictEqual(qUri(nodeName(byQName)), 'u');
    const text = h.makeText(oracle, 'hi');
    const same = N.SetLocalName(text, E4XNames.LocalNameSource.create_LocalNameString(ds('b')));
    assert.strictEqual(h.dafnyStr(same.value), 'hi');
  });

  it('sets the element uri and adds a prefixed namespace', () => {
    const out = N.SetNamespace(element('a', 'old'), namespace('new', 'p'));
    assert.strictEqual(qLocal(nodeName(out)), 'a');
    assert.strictEqual(qUri(nodeName(out)), 'new');
    assert.strictEqual(out.inScopeNamespaces.length, 1);
    assert.strictEqual(nsPrefix(out.inScopeNamespaces[0]), 'p');
    assert.strictEqual(nsUri(out.inScopeNamespaces[0]), 'new');
  });

  it('does not add a namespace whose prefix is undefined', () => {
    const out = N.SetNamespace(element('a', 'old'), namespace('new', null));
    assert.strictEqual(qUri(nodeName(out)), 'new');
    assert.strictEqual(out.inScopeNamespaces.length, 0);
  });

  it('updates an attribute name and does not call [[AddInScopeNamespace]] on a parent', () => {
    const out = N.SetNamespace(attr('id', 'old', '1'), namespace('new', 'p'));
    assert.strictEqual(qUri(nodeName(out)), 'new');
    assert.strictEqual(qLocal(nodeName(out)), 'id');
    assert.strictEqual(out.inScopeNamespaces.length, 0);
  });
});

describe('§13.4.3.7–§13.4.3.9 XML settings', () => {
  it('starts from the five default values', () => {
    const d = St.DefaultSettings();
    assert.strictEqual(d.ignoreComments, true);
    assert.strictEqual(d.ignoreProcessingInstructions, true);
    assert.strictEqual(d.ignoreWhitespace, true);
    assert.strictEqual(d.prettyPrinting, true);
    assert.strictEqual(indentOf(d), 2);
    assert.deepStrictEqual(St.Settings(d), d);
  });

  it('restores defaults for an absent argument and ignores a non-object', () => {
    const current = E4XSettings.XMLSettings.create_XMLSettings(
      false, false, false, false, new BigNumber(4)
    );
    const restored = St.SetSettings(current, E4XSettings.SettingsArgument.create_SettingsAbsent());
    assert.strictEqual(restored.ignoreComments, true);
    assert.strictEqual(indentOf(restored), 2);
    const kept = St.SetSettings(current, E4XSettings.SettingsArgument.create_SettingsNonObject());
    assert.strictEqual(kept.ignoreComments, false);
    assert.strictEqual(indentOf(kept), 4);
  });

  it('copies only the properties whose types match', () => {
    const current = E4XSettings.XMLSettings.create_XMLSettings(
      false, false, false, false, new BigNumber(4)
    );
    const next = St.SetSettings(current, E4XSettings.SettingsArgument.create_SettingsObject(
      some(true), none(), none(), none(), some(new BigNumber(7))
    ));
    assert.strictEqual(next.ignoreComments, true);
    assert.strictEqual(next.ignoreProcessingInstructions, false);
    assert.strictEqual(next.ignoreWhitespace, false);
    assert.strictEqual(next.prettyPrinting, false);
    assert.strictEqual(indentOf(next), 7);
  });
});

describe('§13.4.4.26 normalize', () => {
  it('merges adjacent text, drops empty text, and normalizes element children', () => {
    const chapter = h.makeElement(oracle, 'chapter', [
      h.makeText(oracle, ''),
      h.makeText(oracle, 'e')
    ], []);
    const book = h.makeElement(oracle, 'book', [
      h.makeText(oracle, 'a'),
      h.makeText(oracle, 'b'),
      h.makeText(oracle, ''),
      h.makeComment(oracle, 'c'),
      h.makeText(oracle, 'd'),
      chapter
    ], []);
    const out = I.Normalize(book);
    assert.strictEqual(out.children.length, 4);
    assert.strictEqual(h.dafnyStr(out.children[0].value), 'ab');
    assert.strictEqual(out.children[1].kind['$tag'], 3);
    assert.strictEqual(h.dafnyStr(out.children[2].value), 'd');
    assert.strictEqual(out.children[3].children.length, 1);
    assert.strictEqual(h.dafnyStr(out.children[3].children[0].value), 'e');
  });

  it('leaves a text node unchanged', () => {
    const text = h.makeText(oracle, 'a');
    assert.strictEqual(h.dafnyStr(I.Normalize(text).value), 'a');
  });
});

describe('QName and Namespace refinement', () => {
  function runtimeQNameFields(runtimeQName) {
    return {
      uri: runtimeQName.uri,
      localName: runtimeQName.localName,
      text: runtimeQName.toString()
    };
  }

  function dafnyQNameFields(dafnyQName) {
    return {
      uri: qUri(dafnyQName),
      localName: qLocal(dafnyQName),
      text: h.dafnyStr(T.QNameToString(dafnyQName))
    };
  }

  it('Refinement: *, a null namespace, a Namespace, and a copy', () => {
    const dafnyStar = N.QNameConstruct(ds('*'), E4XNames.QNameNsArg.create_QnAbsent());
    const runtimeStar = new QName('*');
    assert.deepStrictEqual(runtimeQNameFields(runtimeStar), dafnyQNameFields(dafnyStar));

    const dafnyNull = N.QNameConstruct(ds('a'), E4XNames.QNameNsArg.create_QnNull());
    const runtimeNull = new QName(null, 'a');
    assert.deepStrictEqual(runtimeQNameFields(runtimeNull), dafnyQNameFields(dafnyNull));

    const dafnyNamed = N.QNameConstruct(
      ds('a'),
      E4XNames.QNameNsArg.create_QnNamespace(namespace('u', 'p'))
    );
    const runtimeNs = new Namespace('p', 'u');
    const runtimeNamed = new QName(runtimeNs, 'a');
    assert.deepStrictEqual(runtimeQNameFields(runtimeNamed), dafnyQNameFields(dafnyNamed));

    const dafnyCopied = N.QNameCopy(dafnyNamed);
    const runtimeCopied = new QName(new QName(runtimeNs, 'a'));
    assert.deepStrictEqual(runtimeQNameFields(runtimeCopied), dafnyQNameFields(dafnyCopied));
  });

  it('Refinement: a string namespace is NamespaceFromUriString', () => {
    const dafnyNamed = N.QNameConstruct(
      ds('item'),
      E4XNames.QNameNsArg.create_QnNamespace(N.NamespaceFromUriString(ds('urn:order')))
    );
    assert.deepStrictEqual(
      runtimeQNameFields(new QName('urn:order', 'item')),
      dafnyQNameFields(dafnyNamed)
    );

    const dafnyEmpty = N.QNameConstruct(
      ds('item'),
      E4XNames.QNameNsArg.create_QnNamespace(N.NamespaceFromUriString(ds('')))
    );
    const runtimeEmpty = new QName('', 'item');
    assert.deepStrictEqual(runtimeQNameFields(runtimeEmpty), dafnyQNameFields(dafnyEmpty));
    assert.strictEqual(runtimeEmpty.uri, '');
  });

  it('Refinement: empty uri still uses the brace encoding', () => {
    const dafnyNamed = N.QNameConstruct(
      ds('a'),
      E4XNames.QNameNsArg.create_QnNamespace(namespace('', null))
    );
    const runtimeNamed = new QName(new Namespace(''), 'a');
    assert.deepStrictEqual(runtimeQNameFields(runtimeNamed), dafnyQNameFields(dafnyNamed));
  });

  function runtimeNamespaceFields(runtimeNs) {
    return { uri: runtimeNs.uri, prefix: runtimeNs.prefix };
  }

  function dafnyNamespaceFields(dafnyNs) {
    return { uri: nsUri(dafnyNs), prefix: nsPrefix(dafnyNs) };
  }

  it('Refinement: Namespace zero, copy, QName, and two strings', () => {
    assert.deepStrictEqual(
      runtimeNamespaceFields(new Namespace()),
      dafnyNamespaceFields(N.NamespaceZero())
    );

    const dafnyFromUri = N.NamespaceFromUriString(ds('u'));
    const runtimeFromUri = new Namespace(new Namespace('u'));
    assert.deepStrictEqual(
      runtimeNamespaceFields(runtimeFromUri),
      dafnyNamespaceFields(N.NamespaceCopy(dafnyFromUri))
    );

    const dafnyFromQName = N.NamespaceFromQName(qname('http://e', 'a'));
    const runtimeQName = new QName(new Namespace('http://e'), 'a');
    const runtimeFromQName = new Namespace(runtimeQName);
    assert.deepStrictEqual(
      runtimeNamespaceFields(runtimeFromQName),
      dafnyNamespaceFields(dafnyFromQName)
    );

    const runtimePrefixed = new Namespace('p', 'http://e');
    const dafnyPrefixed = N.NamespaceTwo(some(ds('p')), ds('http://e'));
    assert.deepStrictEqual(
      runtimeNamespaceFields(runtimePrefixed),
      dafnyNamespaceFields(dafnyPrefixed)
    );

    const runtimeCleared = new Namespace('p:q', 'http://e');
    const dafnyCleared = N.NamespaceTwo(some(ds('p:q')), ds('http://e'));
    assert.deepStrictEqual(
      runtimeNamespaceFields(runtimeCleared),
      dafnyNamespaceFields(dafnyCleared)
    );

    const runtimeEmpty = new Namespace('', '');
    const dafnyEmpty = N.NamespaceTwo(some(ds('')), ds(''));
    assert.deepStrictEqual(
      runtimeNamespaceFields(runtimeEmpty),
      dafnyNamespaceFields(dafnyEmpty)
    );

    assert.deepStrictEqual(
      runtimeNamespaceFields(new Namespace(new QName(null, 'x'))),
      dafnyNamespaceFields(N.NamespaceFromNullUriQName(qname(null, 'x')))
    );
    assert.deepStrictEqual(
      runtimeNamespaceFields(new Namespace(new QName('*'))),
      dafnyNamespaceFields(N.NamespaceFromNullUriQName(qname(null, '*')))
    );
  });

  it('Refinement: an omitted namespace walks GetDefaultNamespace', () => {
    const {
      setDefaultNamespace, enterFunctionContainingDefault, popScopeFrame
    } = require('../../packages/runtime/src/settings');
    const Stmt = oracle.E4XStatements.__default;
    const absent = E4XNames.QNameNsArg.create_QnAbsent();

    setDefaultNamespace('');
    const zero = Stmt.InitialScopeChain();
    const dafnyEmpty = N.QNameConstruct(ds(''), absent, zero);
    const runtimeEmpty = new QName();
    assert.deepStrictEqual(runtimeQNameFields(runtimeEmpty), dafnyQNameFields(dafnyEmpty));
    assert.strictEqual(runtimeEmpty.uri, '');

    setDefaultNamespace('urn:order');
    const chain = Stmt.DefaultXmlNamespace(Stmt.InitialScopeChain(), ds('urn:order'));
    const dafnyLocal = N.QNameConstruct(ds('local'), absent, chain);
    assert.deepStrictEqual(runtimeQNameFields(new QName('local')), dafnyQNameFields(dafnyLocal));

    enterFunctionContainingDefault();
    try {
      const entered = Stmt.EnterFunctionContainingDefault(chain);
      const hidden = N.QNameConstruct(ds('local'), absent, entered);
      assert.strictEqual(new QName('local').uri, qUri(hidden));
      assert.strictEqual(new QName('local').uri, '');
      assert.strictEqual(new QName('*').uri, null);
    } finally {
      popScopeFrame();
      setDefaultNamespace('');
    }
    assert.strictEqual(new QName('local').uri, '');
  });

  it('Refinement: Namespace.prototype.toString() matches Names.dfy#NamespacePrototypeToString (§13.2.4.2)', () => {
    const cases = [
      [new Namespace(), N.NamespaceZero()],
      [new Namespace('urn:example'), N.NamespaceFromUriString(ds('urn:example'))],
      [new Namespace('p', 'urn:prefixed'), N.NamespaceTwo(some(ds('p')), ds('urn:prefixed'))],
      [new Namespace('', ''), N.NamespaceTwo(some(ds('')), ds(''))]
    ];
    for (const [rNs, dNs] of cases) {
      assert.strictEqual(rNs.toString(), h.dafnyStr(N.NamespacePrototypeToString(dNs)));
      assert.strictEqual(String(rNs), rNs.uri);
    }
  });
});
