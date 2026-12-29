'use strict';

/**
 * ECMA-357 2nd Edition §10.3.2.1, §10.3.1, and §10.4.1.
 *
 * MapInfoItemToXML is the information-item mapping. ToXMLFromString and
 * ToXMLListFromString are the string rows. The wrapper namespace is the
 * defaultNamespace argument. Boolean, Number, and Object rows are not here.
 *
 * @proof dafny/Infoset.dfy#MapInfoItemToXML
 * @proof dafny/ToXml.dfy#ToXMLFromString
 * @proof dafny/ToXml.dfy#ToXMLListFromString
 * @proof dafny/XmlParse.dfy#ParseElementString
 */

const { describe, it } = require('node:test');
const assert = require('node:assert/strict');
const BigNumber = require('bignumber.js');
const oracle = require('../e4x-core.js');
const h = require('./helpers');

const { _dafny, E4XTypes, E4XSettings, E4XInfoset, E4XToXml } = oracle;
const St = E4XSettings.__default;
const M = E4XInfoset.__default;
const X = E4XToXml.__default;
const Item = E4XInfoset.InfoItem;
const Ns = E4XInfoset.NsItem;
const ds = s => _dafny.Seq.UnicodeFromString(s);
const none = () => E4XTypes.Option.create_None();
const some = v => E4XTypes.Option.create_Some(v);
const bn = n => new BigNumber(n);
const seq = (...xs) => _dafny.Seq.of(...xs);

const KINDS = ['element', 'attribute', 'text', 'comment', 'processing-instruction'];

function settings(ignoreComments, ignorePIs, ignoreWhitespace) {
  return E4XSettings.XMLSettings.create_XMLSettings(
    ignoreComments, ignorePIs, ignoreWhitespace, true, bn(2)
  );
}

function defaults() {
  return St.DefaultSettings();
}

function keepAll() {
  return settings(false, false, false);
}

function nsItem(prefix, uri) {
  const p = prefix === null ? none() : some(ds(prefix));
  return Ns.create_NsItem(p, ds(uri));
}

function elementItem(local, uri, children, attrs, nss) {
  const u = uri === null ? none() : some(ds(uri));
  return Item.create_ElementItem(
    ds(local), u, none(), seq(...children), seq(...attrs), seq(...nss)
  );
}

function kind(node) {
  return KINDS[node.kind.$tag];
}

function localOf(node) {
  return node.name.$tag === 0 ? null : h.dafnyStr(node.name.value.localName);
}

function uriOf(node) {
  return node.name.$tag === 0 ? null : h.dafnyStringOption(node.name.value.uri);
}

function valueOf(node) {
  return h.dafnyStr(node.value);
}

function bindings(node) {
  return Array.from(node.inScopeNamespaces).map(n => ({
    uri: h.dafnyStr(n.uri),
    prefix: h.dafnyStringOption(n.prefix)
  }));
}

function toXml(s, namespace, opts = defaults()) {
  return X.ToXMLFromString(ds(s), ds(namespace), opts);
}

function toList(s, namespace, opts = defaults()) {
  return X.ToXMLListFromString(ds(s), ds(namespace), opts);
}

function expectNode(result) {
  assert.strictEqual(result.$tag, 0, 'expected a node');
  return result.node;
}

function expectSyntax(result) {
  assert.strictEqual(result.$tag, 1, 'expected SyntaxError');
}

function expectList(result) {
  assert.strictEqual(result.$tag, 0, 'expected a list');
  return result.nodes;
}

function expectListSyntax(result) {
  assert.strictEqual(result.$tag, 1, 'expected SyntaxError');
}

describe('§10.3.2.1 MapInfoItemToXML', () => {
  const book = elementItem(
    'book',
    'http://e',
    [
      Item.create_TextRun(ds('hi')),
      Item.create_TextRun(ds(' \t\n')),
      Item.create_CommentItem(ds('c')),
      Item.create_PiItem(ds('t'), ds('d'))
    ],
    [Item.create_AttributeItem(ds('id'), none(), ds('v'))],
    [
      nsItem('xml', 'http://www.w3.org/XML/1998/namespace'),
      nsItem(null, 'http://e'),
      nsItem('p', 'http://p')
    ]
  );

  function mapped(opts) {
    const result = M.MapInfoItemToXML(book, opts);
    assert.strictEqual(result.$tag, 0);
    return result.node;
  }

  it('maps an element, its text, comment, processing instruction, and attribute', () => {
    const node = mapped(keepAll());
    assert.strictEqual(kind(node), 'element');
    assert.strictEqual(localOf(node), 'book');
    assert.strictEqual(uriOf(node), 'http://e');
    assert.strictEqual(valueOf(node), '');
    assert.strictEqual(node.children.length, 4);
    assert.strictEqual(kind(node.children[0]), 'text');
    assert.strictEqual(valueOf(node.children[0]), 'hi');
    assert.strictEqual(kind(node.children[1]), 'text');
    assert.strictEqual(valueOf(node.children[1]), ' \t\n');
    assert.strictEqual(kind(node.children[2]), 'comment');
    assert.strictEqual(valueOf(node.children[2]), 'c');
    assert.strictEqual(kind(node.children[3]), 'processing-instruction');
    assert.strictEqual(localOf(node.children[3]), 't');
    assert.strictEqual(uriOf(node.children[3]), null);
    assert.strictEqual(valueOf(node.children[3]), 'd');
    assert.strictEqual(node.attributes.length, 1);
    assert.strictEqual(kind(node.attributes[0]), 'attribute');
    assert.strictEqual(localOf(node.attributes[0]), 'id');
    assert.strictEqual(uriOf(node.attributes[0]), '');
    assert.strictEqual(valueOf(node.attributes[0]), 'v');
    assert.deepStrictEqual(bindings(node), [
      { uri: 'http://e', prefix: '' },
      { uri: 'http://p', prefix: 'p' }
    ]);
  });

  it('drops only the kind selected by each ignore flag', () => {
    const noComments = mapped(settings(true, false, false));
    assert.deepStrictEqual(Array.from(noComments.children).map(kind),
      ['text', 'text', 'processing-instruction']);
    const noPIs = mapped(settings(false, true, false));
    assert.deepStrictEqual(Array.from(noPIs.children).map(kind),
      ['text', 'text', 'comment']);
    const noSpace = mapped(settings(false, false, true));
    assert.deepStrictEqual(Array.from(noSpace.children).map(kind),
      ['text', 'comment', 'processing-instruction']);
    assert.strictEqual(valueOf(noSpace.children[0]), 'hi');
  });

  it('maps a no-value namespace name to the empty string uri "" (§10.3.2.1 steps 5.b, 6.b)', () => {
    const absent = mapped(keepAll());
    assert.strictEqual(uriOf(absent.attributes[0]), '');
    const empty = M.MapInfoItemToXML(
      elementItem('a', '', [], [], []),
      defaults()
    );
    assert.strictEqual(empty.$tag, 0);
    assert.strictEqual(uriOf(empty.node), '');
    const absentElem = M.MapInfoItemToXML(
      elementItem('a', null, [], [], []),
      defaults()
    );
    assert.strictEqual(absentElem.$tag, 0);
    assert.strictEqual(uriOf(absentElem.node), '');
  });

  it('returns TypeError for an unexpanded entity and null for a document type', () => {
    const entity = M.MapInfoItemToXML(Item.create_UnexpandedEntityItem(), defaults());
    assert.strictEqual(entity.$tag, 2);
    const nested = M.MapInfoItemToXML(
      elementItem('a', null, [Item.create_UnexpandedEntityItem()], [], []),
      defaults()
    );
    assert.strictEqual(nested.$tag, 2);
    const doctype = M.MapInfoItemToXML(Item.create_DocumentTypeItem(), defaults());
    assert.strictEqual(doctype.$tag, 1);
  });
});

describe('§10.3.1 ToXML applied to a string', () => {
  it('returns an empty text node for an empty string', () => {
    const node = expectNode(toXml('', ''));
    assert.strictEqual(kind(node), 'text');
    assert.strictEqual(valueOf(node), '');
    assert.strictEqual(localOf(node), null);
  });

  it('returns one element with no namespace when the default namespace is empty', () => {
    const node = expectNode(toXml('<a/>', ''));
    assert.strictEqual(kind(node), 'element');
    assert.strictEqual(localOf(node), 'a');
    assert.strictEqual(uriOf(node), '');
    assert.strictEqual(node.children.length, 0);
    assert.strictEqual(node.attributes.length, 0);
    assert.deepStrictEqual(bindings(node), []);
  });

  it('rejects a string with more than one child', () => {
    expectSyntax(toXml('<a/><b/>', ''));
  });

  it('keeps a text child', () => {
    const node = expectNode(toXml('<a>hi</a>', ''));
    assert.strictEqual(localOf(node), 'a');
    assert.strictEqual(node.children.length, 1);
    assert.strictEqual(kind(node.children[0]), 'text');
    assert.strictEqual(valueOf(node.children[0]), 'hi');
  });

  it('expands a predefined entity, a character reference, and CDATA', () => {
    assert.strictEqual(valueOf(expectNode(toXml('&lt;', ''))), '<');
    assert.strictEqual(valueOf(expectNode(toXml('&#65;', ''))), 'A');
    assert.strictEqual(valueOf(expectNode(toXml('&#x3C;', ''))), '<');
    assert.strictEqual(valueOf(expectNode(toXml('<![CDATA[x<y]]>', ''))), 'x<y');
    assert.strictEqual(valueOf(expectNode(toXml('a<![CDATA[b]]>c', ''))), 'abc');
  });

  it('rejects an undeclared entity, a document type, a mismatched end tag, and an empty prefixed binding', () => {
    for (const s of ['&foo;', '<!DOCTYPE a>', '<a></b>', '<a xmlns:p=""/>', '&#X41;', '&#0;']) {
      expectSyntax(toXml(s, ''));
    }
  });

  it('applies the wrapper default namespace and lets a child declaration replace it', () => {
    const wrapped = expectNode(toXml('<a/>', 'http://e'));
    assert.strictEqual(uriOf(wrapped), 'http://e');
    assert.deepStrictEqual(bindings(wrapped), [{ uri: 'http://e', prefix: '' }]);
    const replaced = expectNode(toXml('<a xmlns="http://f"/>', 'http://e'));
    assert.strictEqual(uriOf(replaced), 'http://f');
    assert.deepStrictEqual(bindings(replaced), [{ uri: 'http://f', prefix: '' }]);
    const cleared = expectNode(toXml('<a xmlns=""/>', 'http://e'));
    assert.strictEqual(uriOf(cleared), '');
    assert.deepStrictEqual(bindings(cleared), []);
  });

  it('gives an unprefixed attribute no namespace and resolves a prefixed attribute', () => {
    const plain = expectNode(toXml('<a xmlns="http://e" id="v"/>', ''));
    assert.strictEqual(uriOf(plain), 'http://e');
    assert.strictEqual(uriOf(plain.attributes[0]), '');
    assert.strictEqual(valueOf(plain.attributes[0]), 'v');
    const prefixed = expectNode(toXml('<a p:id="v" xmlns:p="http://p"/>', ''));
    assert.strictEqual(localOf(prefixed.attributes[0]), 'id');
    assert.strictEqual(uriOf(prefixed.attributes[0]), 'http://p');
    assert.strictEqual(valueOf(prefixed.attributes[0]), 'v');
  });

  it('normalizes attribute whitespace and keeps a character reference to a line break', () => {
    const literal = expectNode(toXml('<a id="x\ny"/>', ''));
    assert.strictEqual(valueOf(literal.attributes[0]), 'x y');
    const referred = expectNode(toXml('<a id="x&#xA;y"/>', ''));
    assert.strictEqual(valueOf(referred.attributes[0]), 'x\ny');
  });

  it('normalizes a CR LF pair in element content to one line feed', () => {
    const node = expectNode(toXml('<a>a\r\nb</a>', ''));
    assert.strictEqual(valueOf(node.children[0]), 'a\nb');
  });

  it('reads processing-instruction content after the whitespace that follows the target', () => {
    const empty = expectNode(toXml('<?t?>', '', keepAll()));
    assert.strictEqual(kind(empty), 'processing-instruction');
    assert.strictEqual(localOf(empty), 't');
    assert.strictEqual(valueOf(empty), '');
    const spaced = expectNode(toXml('<?t  hi there?>', '', keepAll()));
    assert.strictEqual(valueOf(spaced), 'hi there');
  });
});

describe('§10.4.1 ToXMLList applied to a string', () => {
  it('returns every element child', () => {
    const nodes = expectList(toList('<a/><b/>', ''));
    assert.strictEqual(nodes.length, 2);
    assert.strictEqual(localOf(nodes[0]), 'a');
    assert.strictEqual(localOf(nodes[1]), 'b');
    assert.strictEqual(uriOf(nodes[0]), '');
    assert.strictEqual(uriOf(nodes[1]), '');
  });

  it('returns one text node for a text-only string and an empty list for an empty string', () => {
    const hi = expectList(toList('hi', ''));
    assert.strictEqual(hi.length, 1);
    assert.strictEqual(kind(hi[0]), 'text');
    assert.strictEqual(valueOf(hi[0]), 'hi');
    assert.strictEqual(expectList(toList('', '')).length, 0);
    assert.strictEqual(expectList(toList(' \n\t', '')).length, 0);
    const kept = expectList(toList(' \n\t', '', settings(true, true, false)));
    assert.strictEqual(kept.length, 1);
    assert.strictEqual(valueOf(kept[0]), ' \n\t');
  });

  it('rejects the same strings §10.3.1 rejects', () => {
    for (const s of ['&foo;', '<!DOCTYPE a>', '<a></b>', '<a xmlns:p=""/>', '&#X41;', '&#0;']) {
      expectListSyntax(toList(s, ''));
    }
  });

  it('applies the wrapper namespace to each unprefixed element', () => {
    const nodes = expectList(toList('<a/><b/>', 'http://e'));
    assert.strictEqual(uriOf(nodes[0]), 'http://e');
    assert.strictEqual(uriOf(nodes[1]), 'http://e');
  });
});

describe('Refinement: ToXMLFromString, ToXMLListFromString, templates, and XML names against @e5x/runtime', () => {
  const { XML, xml, xmlList, setDefaultNamespace } = require('../../packages/runtime/src/node');
  const { xmlNodeFromString, listNodesFromString } = require('../../packages/runtime/src/fromString');
  const { isNCName, isXMLName } = require('../../packages/runtime/src/xmlname');
  const { E4XXmlNames, E4XNames, E4XInitialiser } = oracle;
  const XN = E4XXmlNames.__default;
  const N = E4XNames.__default;
  const Init = E4XInitialiser.__default;
  const Hole = E4XInitialiser.HoleValue;

  function summarizeDafny(node) {
    return {
      kind: kind(node),
      localName: localOf(node),
      uri: uriOf(node),
      text: kind(node) === 'text' ? valueOf(node) : null
    };
  }

  function summarizeRuntime(x) {
    const k = x.nodeKind();
    const q = x.name();
    return {
      kind: k,
      localName: q ? q.localName : null,
      uri: q ? q.uri : null,
      text: k === 'text' ? x.toString() : null
    };
  }

  it('Refinement: xmlNodeFromString and listNodesFromString agree with ToXMLFromString / ToXMLListFromString', () => {
    const saved = XML.settings();
    setDefaultNamespace('http://ns');
    try {
      XML.setSettings({ ignoreComments: true, ignoreProcessingInstructions: true, ignoreWhitespace: true });
      const dNode = expectNode(toXml('<item id="1">hello</item>', 'http://ns'));
      const rDom = xmlNodeFromString('<item id="1">hello</item>');
      const rXml = new XML(rDom);
      assert.deepStrictEqual(summarizeRuntime(rXml), summarizeDafny(dNode));
      assert.strictEqual(rXml.toString(), 'hello');

      const dList = expectList(toList('<a/><b/>', 'http://ns'));
      const rNodes = listNodesFromString('<a/><b/>').map(n => new XML(n));
      assert.deepStrictEqual(rNodes.map(summarizeRuntime), Array.from(dList).map(summarizeDafny));

      // Malformed XML is rejected by both Dafny (ToXmlSyntaxError) and runtime (TypeError)
      setDefaultNamespace('');
      expectSyntax(toXml('<a>', ''));
      assert.throws(() => xmlNodeFromString('<a>'), TypeError);

      // XML 1.0 5th Ed. §3.1 (WFC: Unique Att Spec) / Namespaces in XML 1.0 3rd Ed. §3:
      // duplicate xmlns or xmlns:prefix on the same start tag is rejected by both sides,
      // while nested child redeclaration (shadowing) remains valid.
      for (const bad of [
        '<a xmlns="http://one" xmlns="http://two"/>',
        '<a xmlns:p="http://one" xmlns:p="http://two"/>',
        '<a xmlns:p="http://one" x="1" xmlns:p="http://one"/>'
      ]) {
        expectSyntax(toXml(bad, ''));
        assert.throws(() => xmlNodeFromString(bad), TypeError, `expected reject: ${bad}`);
      }

      const nestedXml = '<a xmlns:p="http://one"><b xmlns:p="http://two"/></a>';
      const dNested = expectNode(toXml(nestedXml, ''));
      const rNested = new XML(xmlNodeFromString(nestedXml));
      assert.deepStrictEqual(summarizeRuntime(rNested), summarizeDafny(dNested));
      assert.strictEqual(rNested.children().length(), dNested.children.length);
    } finally {
      XML.setSettings(saved);
      setDefaultNamespace('');
    }
  });

  it('Refinement: xml`` and xmlList`` tagged templates agree with Initialiser.dfy', () => {
    const saved = XML.settings();
    const noNs = E4XTypes.Namespace.create_Namespace(ds(''), some(ds('')));
    setDefaultNamespace('');
    try {
      XML.setSettings({ ignoreComments: true, ignoreProcessingInstructions: true, ignoreWhitespace: true });
      const dInit = Init.XmlInitialiser(
        ds('<item>{}</item>'),
        seq(Hole.create_HoleString(ds('a & b'))),
        noNs,
        defaults()
      );
      assert.strictEqual(dInit.is_InitNode, true);
      const rInit = xml`<item>${'a & b'}</item>`;
      assert.deepStrictEqual(summarizeRuntime(rInit), summarizeDafny(dInit.node));
      assert.strictEqual(rInit.toString(), 'a & b');

      const dListInit = Init.XmlListInitialiser(
        ds('<><a/><b>{}</b></>'),
        seq(Hole.create_HoleString(ds('2'))),
        noNs,
        defaults()
      );
      assert.strictEqual(dListInit.is_InitList, true);
      const rListInit = xmlList`<><a/><b>${'2'}</b></>`;
      assert.deepStrictEqual(
        rListInit.toArray().map(summarizeRuntime),
        Array.from(dListInit.nodes).map(summarizeDafny)
      );

      const { assembleXml, assembleXmlList } = require('../../packages/runtime/src/assemble');
      const dAsmXml = Init.AssembleXml(ds('<item>{}</item>'), seq(Hole.create_HoleString(ds('a & b'))));
      assert.strictEqual(dAsmXml.is_AsmOk, true);
      assert.strictEqual(
        assembleXml('<item>{}</item>', ['a & b']),
        h.dafnyStr(dAsmXml.text)
      );
      const dAsmList = Init.AssembleXmlList(ds('<><a/><b>{}</b></>'), seq(Hole.create_HoleString(ds('2'))));
      assert.strictEqual(dAsmList.is_AsmOk, true);
      assert.strictEqual(
        assembleXmlList('<><a/><b>{}</b></>', ['2']),
        h.dafnyStr(dAsmList.text)
      );

      // §11.1.4 content hole with a Serializable namespaced XML node uses compact ToXMLStringSpec
      const dInner = expectNode(toXml('<b xmlns="urn:h"/>', ''));
      const rInner = xml`<b xmlns="urn:h"/>`;
      const dAsmNested = Init.AssembleXml(ds('<a>{}</a>'), seq(Hole.create_HoleXml(dInner)));
      assert.strictEqual(dAsmNested.is_AsmOk, true);
      assert.strictEqual(
        assembleXml('<a>{}</a>', [rInner]),
        h.dafnyStr(dAsmNested.text)
      );
      assert.strictEqual(h.dafnyStr(dAsmNested.text), '<a><b xmlns="urn:h"/></a>');
    } finally {
      XML.setSettings(saved);
      setDefaultNamespace('');
    }
  });

  it('Refinement: isNCName and isXMLName agree with XmlNames.dfy#NCName and Names.dfy#IsXmlName', () => {
    for (const s of ['item', '_a', 'a-b.1', 'a:b', '1abc', '', 'xml', 'XmlName', 'a b']) {
      assert.strictEqual(isNCName(s), XN.NCName(ds(s)), `isNCName(${JSON.stringify(s)})`);
      assert.strictEqual(isXMLName(s), N.IsXmlName(ds(s)), `isXMLName(${JSON.stringify(s)})`);
    }
  });

  it('Refinement: xmlNodeFromString coalesces adjacent text nodes around entity references (#35)', () => {
    const S = oracle.E4XSerialise.__default;
    const saved = XML.settings();
    setDefaultNamespace('');
    try {
      XML.setSettings({
        ignoreComments: true,
        ignoreProcessingInstructions: true,
        ignoreWhitespace: true,
        prettyPrinting: true,
        prettyIndent: 2
      });

      const dOpts = E4XSettings.XMLSettings.create_XMLSettings(true, true, true, true, bn(2));
      for (const sample of [
        '<item><name>Item &amp; #0</name></item>',
        '<a>   &amp;   </a>',
        '<a>foo<!-- c -->bar</a>'
      ]) {
        const dNode = expectNode(toXml(sample, ''));
        const rXml = new XML(xmlNodeFromString(sample));
        assert.strictEqual(rXml.children().length(), dNode.children.length, `child count for ${sample}`);
        assert.strictEqual(
          rXml.toXMLString(),
          h.dafnyStr(S.ToXMLStringSpec(dNode, seq(), bn(0), dOpts)),
          `pretty toXMLString for ${sample}`
        );
      }
      const rEntity = new XML(xmlNodeFromString('<item><name>Item &amp; #0</name></item>'));
      assert.strictEqual(rEntity.child('name').item(0).children().length(), 1);
      assert.strictEqual(rEntity.child('name').item(0).toString(), 'Item & #0');
    } finally {
      XML.setSettings(saved);
    }
  });
});

