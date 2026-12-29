'use strict';

/**
 * ECMA-357 2nd Edition §10.2 ToXMLString.
 *
 * ToXMLStringSpec (§10.2.1) and ToXMLStringList (§10.2.2).
 * The subset ToXMLString stays in serialise.test.js.
 *
 * @proof dafny/Serialise.dfy#ToXMLStringSpec
 * @proof dafny/Serialise.dfy#ToXMLStringList
 */

const { describe, it } = require('node:test');
const assert = require('node:assert/strict');
const BigNumber = require('bignumber.js');
const oracle = require('../e4x-core.js');
const h = require('./helpers');

const { _dafny, E4XTypes, E4XSettings, E4XSerialise } = oracle;
const S = E4XSerialise.__default;
const ds = s => _dafny.Seq.UnicodeFromString(s);
const none = () => E4XTypes.Option.create_None();
const some = v => E4XTypes.Option.create_Some(v);
const bn = n => new BigNumber(n);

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

function text(value) {
  return E4XTypes.XMLNode.create_XMLNode(
    E4XTypes.NodeKind.create_Text(),
    none(),
    ds(value),
    _dafny.Seq.of(),
    _dafny.Seq.of(),
    _dafny.Seq.of()
  );
}

function comment(value) {
  return E4XTypes.XMLNode.create_XMLNode(
    E4XTypes.NodeKind.create_Comment(),
    none(),
    ds(value),
    _dafny.Seq.of(),
    _dafny.Seq.of(),
    _dafny.Seq.of()
  );
}

function pi(target, data) {
  return E4XTypes.XMLNode.create_XMLNode(
    E4XTypes.NodeKind.create_ProcessingInstruction(),
    some(qname(null, target)),
    ds(data),
    _dafny.Seq.of(),
    _dafny.Seq.of(),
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

function settings(pretty, indent) {
  return E4XSettings.XMLSettings.create_XMLSettings(
    true, true, true, pretty, bn(indent)
  );
}

function xml(node, { ancestors = [], indent = 0, pretty = false, prettyIndent = 2 } = {}) {
  return h.dafnyStr(S.ToXMLStringSpec(
    node,
    _dafny.Seq.of(...ancestors),
    bn(indent),
    settings(pretty, prettyIndent)
  ));
}

function listOf(nodes, { ancestors = [], pretty = false, prettyIndent = 2 } = {}) {
  return h.dafnyStr(S.ToXMLStringList(
    _dafny.Seq.of(...nodes),
    _dafny.Seq.of(...ancestors),
    settings(pretty, prettyIndent)
  ));
}

describe('§10.2.1 steps 4–7, node kinds', () => {
  it('escapes text with EscapeElementValue, and trims plus indents only when prettyPrinting is true', () => {
    assert.strictEqual(xml(text('  <&>  '), { indent: 4, pretty: false }), '  &lt;&amp;&gt;  ');
    assert.strictEqual(xml(text('  <&>  '), { indent: 4, pretty: true }), '    &lt;&amp;&gt;');
  });

  it('returns only EscapeAttributeValue for a standalone attribute', () => {
    assert.strictEqual(xml(attr('id', null, 'a>b"\n\r\t'), { pretty: false }), 'a>b&quot;&#xA;&#xD;&#x9;');
    assert.strictEqual(xml(attr('id', '', 'v'), { indent: 2, pretty: true }), '  v');
  });

  it('wraps a comment and always writes the PI space', () => {
    assert.strictEqual(xml(comment('c'), { indent: 1, pretty: true }), ' <!--c-->');
    assert.strictEqual(xml(pi('t', 'd')), '<?t d?>');
    assert.strictEqual(xml(pi('t', '')), '<?t ?>');
  });
});

describe('§10.2.1 steps 10–17, elements', () => {
  const empty = element('a', '');

  it('self-closes an empty element', () => {
    assert.strictEqual(xml(empty), '<a/>');
  });

  it('writes one text child between a start tag and an end tag', () => {
    assert.strictEqual(xml(element('a', '', [text('hi')])), '<a>hi</a>');
    assert.strictEqual(xml(element('a', '', [text('<&>')])), '<a>&lt;&amp;&gt;</a>');
  });

  it('keeps a single text child on one line when prettyPrinting is true', () => {
    assert.strictEqual(xml(element('a', '', [text('  hi  ')]), { pretty: true }), '<a>hi</a>');
  });

  it('uses an in-scope prefix and emits that declaration', () => {
    const node = element('a', 'http://e', [], [], [namespace('http://e', 'p')]);
    assert.strictEqual(xml(node), '<p:a xmlns:p="http://e"/>');
  });

  it('invents the empty prefix when the uri is not in scope', () => {
    assert.strictEqual(xml(element('a', 'http://e')), '<a xmlns="http://e"/>');
  });

  it('omits a declaration that an ancestor already has', () => {
    const node = element('a', 'http://e', [], [], [namespace('http://e', 'p')]);
    const ancestors = [namespace('http://e', 'p')];
    assert.strictEqual(xml(node, { ancestors }), '<p:a/>');
  });

  it('writes an attribute in no namespace as a local name', () => {
    assert.strictEqual(xml(element('a', '', [], [attr('id', '', 'v')])), '<a id="v"/>');
  });

  it('emits attributes in list order with non-empty prefixes, then declarations from steps 10 and 11', () => {
    const node = element(
      'a',
      'http://p',
      [],
      [attr('b', 'http://q', 'v')],
      [namespace('http://p', 'p'), namespace('http://q', 'q')]
    );
    assert.strictEqual(xml(node), '<p:a q:b="v" xmlns:p="http://p" xmlns:q="http://q"/>');
  });

  it('never binds a namespaced attribute to the default empty prefix (Namespaces in XML 1.0 §6.2)', () => {
    const node = element('a', '', [], [attr('id', 'http://a', 'v')]);
    assert.strictEqual(xml(node), '<a n0:id="v" xmlns:n0="http://a"/>');

    // Even when the element itself uses the default namespace with the same URI,
    // the attribute must receive a non-empty prefix declaration.
    const sameDefault = element('a', 'http://a', [], [attr('id', 'http://a', 'v')], [namespace('http://a', '')]);
    assert.strictEqual(xml(sameDefault), '<a n0:id="v" xmlns="http://a" xmlns:n0="http://a"/>');
  });

  it('numbers a fresh prefix after the empty string and n0', () => {
    const ancestors = [
      namespace('http://taken-empty', ''),
      namespace('http://taken-n0', 'n0')
    ];
    assert.strictEqual(
      xml(element('a', 'http://e'), { ancestors }),
      '<n1:a xmlns:n1="http://e"/>'
    );
  });

  it('keeps the in-scope declaration ahead of the prefix invented in step 11', () => {
    const node = element('a', 'http://e', [], [], [namespace('http://other', '')]);
    assert.strictEqual(xml(node), '<n0:a xmlns="http://other" xmlns:n0="http://e"/>');
  });

  it('escapes attribute values with EscapeAttributeValue', () => {
    const node = element('a', '', [], [attr('id', '', 'a>b"<\n')]);
    assert.strictEqual(xml(node), '<a id="a>b&quot;&lt;&#xA;"/>');
  });

  it('undeclares default namespace with xmlns="" on an unnamespaced child without repeating it', () => {
    const nested = element(
      'a',
      'http://e',
      [element('b', '', [element('c', '')])],
      [],
      [namespace('http://e', '')]
    );
    assert.strictEqual(
      xml(nested),
      '<a xmlns="http://e"><b xmlns=""><c/></b></a>'
    );
  });

  it('serialises an unqualified attribute on a namespaced element without emitting xmlns=""', () => {
    const node = element(
      'order',
      'urn:order',
      [],
      [attr('id', '', '1')],
      [namespace('urn:order', '')]
    );
    assert.strictEqual(xml(node), '<order id="1" xmlns="urn:order"/>');
  });
});

describe('§10.2.1 steps 19–26, pretty printing', () => {
  it('puts IndentLevel spaces before the start tag and IndentLevel + 1 spaces before the end tag', () => {
    const node = element('book', '', [text('a'), text('b')]);
    assert.strictEqual(
      xml(node, { pretty: true, prettyIndent: 2, indent: 0 }),
      '<book>\n  a\n  b\n </book>'
    );
  });

  it('indents a nested element and trims a text sibling', () => {
    const node = element('book', '', [text('  hi  '), element('c', '')]);
    assert.strictEqual(
      xml(node, { pretty: true, prettyIndent: 2 }),
      '<book>\n  hi\n  <c/>\n </book>'
    );
  });

  it('adds the caller indent to the opening line', () => {
    assert.strictEqual(
      xml(element('a', ''), { pretty: true, indent: 2 }),
      '  <a/>'
    );
  });

  it('accepts a negative indent and a negative prettyIndent', () => {
    const node = element('book', '', [text('a'), text('b')]);
    assert.strictEqual(
      xml(node, { pretty: true, prettyIndent: 2, indent: -1 }),
      '<book>\n a\n b\n</book>'
    );
    assert.strictEqual(
      xml(node, { pretty: true, prettyIndent: -1, indent: 0 }),
      '<book>\na\nb\n </book>'
    );
  });

  it('still emits a comment child when ignoreComments is true', () => {
    const opts = E4XSettings.XMLSettings.create_XMLSettings(
      true, true, true, false, bn(2)
    );
    const node = element('a', '', [comment('c')]);
    assert.strictEqual(
      h.dafnyStr(S.ToXMLStringSpec(node, _dafny.Seq.of(), bn(0), opts)),
      '<a><!--c--></a>'
    );
  });
});

describe('§10.2.2 ToXMLString on an XMLList', () => {
  const a = element('a', '');
  const b = element('b', '');

  it('joins items with a LineTerminator only when prettyPrinting is true and the index is not 0', () => {
    assert.strictEqual(listOf([a, b], { pretty: false }), '<a/><b/>');
    assert.strictEqual(listOf([a, b], { pretty: true }), '<a/>\n<b/>');
    assert.strictEqual(listOf([a, a, a], { pretty: true }), '<a/>\n<a/>\n<a/>');
  });

  it('serialises each item at indent level 0', () => {
    assert.strictEqual(listOf([a], { pretty: true }), '<a/>');
    assert.strictEqual(listOf([], { pretty: true }), '');
    assert.strictEqual(listOf([text('  hi  '), text('ho')], { pretty: true }), 'hi\nho');
  });
});

describe('Refinement: ToXMLStringSpec, ToXMLStringList, escapes, and settings against @e5x/runtime', () => {
  const { XML, XMLList, xml: xmlTag, xmlList: xmlListTag } = require('../../packages/runtime/src/node');
  const {
    escapeElementValue, escapeAttributeValue, toXMLStringSpec, toXMLStringList
  } = require('../../packages/runtime/src/specstring');
  const {
    defaultSettings, settings: readSettings, setSettings
  } = require('../../packages/runtime/src/settings');
  const St = E4XSettings.__default;

  it('Refinement: escapeElementValue and escapeAttributeValue match Dafny §10.2.1.1 / §10.2.1.2', () => {
    for (const sample of ['', 'plain', 'a < b & c > d', '"quoted"\t\n\r']) {
      assert.strictEqual(
        escapeElementValue(sample),
        h.dafnyStr(S.EscapeElementValue(ds(sample)))
      );
      assert.strictEqual(
        escapeAttributeValue(sample),
        h.dafnyStr(S.EscapeAttributeValue(ds(sample)))
      );
    }
  });

  it('Refinement: defaultSettings / settings / setSettings match Settings.dfy', () => {
    const dDef = St.DefaultSettings();
    const rDef = defaultSettings();
    assert.deepStrictEqual(rDef, {
      ignoreComments: dDef.ignoreComments,
      ignoreProcessingInstructions: dDef.ignoreProcessingInstructions,
      ignoreWhitespace: dDef.ignoreWhitespace,
      prettyPrinting: dDef.prettyPrinting,
      prettyIndent: h.dafnyNat(dDef.prettyIndent)
    });

    const saved = readSettings();
    try {
      setSettings({ prettyPrinting: false, prettyIndent: 4 });
      const cur = readSettings();
      const dCur = St.SetSettings(dDef, E4XSettings.SettingsArgument.create_SettingsObject(
        none(), none(), none(), some(false), some(bn(4))
      ));
      assert.strictEqual(cur.prettyPrinting, dCur.prettyPrinting);
      assert.strictEqual(cur.prettyIndent, h.dafnyNat(dCur.prettyIndent));
    } finally {
      setSettings(saved);
    }
  });

  it('Refinement: XML.toXMLString and toXMLStringSpec match Dafny across compact and pretty settings', () => {
    const { createElement } = require('../../packages/runtime/src/node');
    const saved = XML.settings();
    try {
      const dTree = element('book', '', [
        element('title', '', [text('A & B')]),
        element('empty', '')
      ], [attr('id', '', 'x"1')]);
      const rTree = createElement(
        'book',
        { id: 'x"1' },
        createElement('title', null, 'A & B'),
        createElement('empty', null)
      );

      XML.setSettings({ prettyPrinting: false, prettyIndent: 2 });
      assert.strictEqual(rTree.toXMLString(), xml(dTree, { pretty: false, prettyIndent: 2 }));
      assert.strictEqual(toXMLStringSpec(rTree.domNode, [], 0, XML.settings()), xml(dTree, { pretty: false, prettyIndent: 2 }));

      XML.setSettings({ prettyPrinting: true, prettyIndent: 2 });
      assert.strictEqual(rTree.toXMLString(), xml(dTree, { pretty: true, prettyIndent: 2 }));

      // Namespaced element with explicit prefix declaration
      const dNs = element('item', 'http://example.com/ns', [text('ok')], [], [namespace('http://example.com/ns', 'ex')]);
      const rNs = xmlTag`<ex:item xmlns:ex="http://example.com/ns">ok</ex:item>`;
      XML.setSettings({ prettyPrinting: false });
      assert.strictEqual(rNs.toXMLString(), xml(dNs, { pretty: false }));

      // Namespaces in XML 1.0 §6.2: namespaced attributes never use the default "" prefix
      const dAttrNs = element(
        'a',
        'http://p',
        [],
        [attr('b', 'http://q', 'v')],
        [namespace('http://p', 'p'), namespace('http://q', 'q')]
      );
      const rAttrNs = xmlTag`<p:a q:b="v" xmlns:p="http://p" xmlns:q="http://q"/>`;
      assert.strictEqual(rAttrNs.toXMLString(), xml(dAttrNs, { pretty: false }));

      const dAttrSameDefault = element(
        'a',
        'http://a',
        [],
        [attr('id', 'http://a', 'v')],
        [namespace('http://a', '')]
      );
      const rAttrSameDefault = xmlTag`<a xmlns="http://a"/>`;
      rAttrSameDefault.domNode.setAttribute('id', 'v');
      const { setNameUri } = require('../../packages/runtime/src/nameuri');
      setNameUri(rAttrSameDefault.domNode.getAttributeNode('id'), 'http://a');
      assert.strictEqual(rAttrSameDefault.toXMLString(), xml(dAttrSameDefault, { pretty: false }));
    } finally {
      XML.setSettings(saved);
    }
  });

  it('Refinement: XMLList.toXMLString and toXMLStringList match Dafny §10.2.2', () => {
    const saved = XML.settings();
    try {
      const dItems = [element('a', ''), element('b', '', [text('2')])];
      const rList = xmlListTag`<><a/><b>2</b></>`;

      XML.setSettings({ prettyPrinting: false });
      assert.strictEqual(rList.toXMLString(), listOf(dItems, { pretty: false }));
      assert.strictEqual(
        toXMLStringList(rList.toArray().map(x => x.domNode), [], XML.settings()),
        listOf(dItems, { pretty: false })
      );

      XML.setSettings({ prettyPrinting: true, prettyIndent: 2 });
      assert.strictEqual(rList.toXMLString(), listOf(dItems, { pretty: true }));
      assert.strictEqual(new XMLList([]).toXMLString(), listOf([], { pretty: true }));
    } finally {
      XML.setSettings(saved);
    }
  });

  it('Refinement: child element and filtered XMLList toXMLString preserve inherited ancestor namespaces (#36)', () => {
    const X = oracle.E4XToXml.__default;
    const saved = XML.settings();
    try {
      XML.setSettings({ prettyPrinting: false, prettyIndent: 2 });
      const dOpts = E4XSettings.XMLSettings.create_XMLSettings(true, true, true, false, bn(2));

      for (const sample of [
        '<catalog xmlns:m="urn:meta"><item id="1"><m:tag>t1</m:tag></item></catalog>',
        '<a xmlns="urn:outer"><b xmlns=""/></a>',
        '<a xmlns="urn:outer"><b xmlns=""><c/></b></a>',
        '<a xmlns:p="urn:1"><b xmlns:p="urn:2"><p:c/></b></a>',
        '<a xmlns="urn:d1" xmlns:m="urn:m1"><a xmlns="urn:d1"/></a>'
      ]) {
        const dRoot = X.ToXMLFromString(ds(sample), ds(''), dOpts).node;
        const rRoot = new XML(sample);
        assert.strictEqual(
          rRoot.toXMLString(),
          h.dafnyStr(S.ToXMLStringSpec(dRoot, _dafny.Seq.of(), bn(0), dOpts)),
          `root toXMLString for ${sample}`
        );
        const rChild = rRoot.children().item(0);
        assert.strictEqual(
          rChild.toXMLString(),
          h.dafnyStr(S.ToXMLStringSpec(dRoot.children[0], _dafny.Seq.of(), bn(0), dOpts)),
          `child toXMLString for ${sample}`
        );
        assert.strictEqual(
          rRoot.children().toXMLString(),
          h.dafnyStr(S.ToXMLStringList(dRoot.children, _dafny.Seq.of(), dOpts)),
          `children XMLList toXMLString for ${sample}`
        );
      }

      const catalog = new XML('<catalog xmlns:m="urn:meta"><item id="1"><m:tag>t1</m:tag></item></catalog>');
      assert.strictEqual(
        catalog.child('item').toXMLString(),
        '<item id="1" xmlns:m="urn:meta"><m:tag>t1</m:tag></item>'
      );
    } finally {
      XML.setSettings(saved);
    }
  });
});

