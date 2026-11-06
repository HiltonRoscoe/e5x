'use strict';

/**
 * createElement / createList against Construct.dfy and one Babel transform.
 *
 * @proof dafny/Construct.dfy#CreateElement
 * @proof dafny/Construct.dfy#CreateList
 */

const { assert } = require('chai');
const { parseHTML } = require('linkedom');
const { transformSync } = require('@babel/core');
const plugin = require('../../packages/babel-plugin/src/index');
const oracle = require('../e4x-core.js');
const h = require('./helpers');
const {
  createElement, createList, setOwnerDocument, XML, serialiseNode
} = require('../../packages/runtime/src/index');

const { _dafny, E4XTypes, E4XSerialise, E4XConstruct } = oracle;
const C = E4XConstruct.__default;
const S = E4XSerialise.__default;
const ds = s => _dafny.Seq.UnicodeFromString(s);

function oracleItem() {
  const attr = E4XTypes.__default.MakeAttribute(ds('id'), ds('a'));
  const text = E4XTypes.__default.MakeText(ds('hi'));
  return C.CreateElement(ds('item'), _dafny.Seq.of(attr), _dafny.Seq.of(text));
}

describe('createElement — Construct.dfy#CreateElement', () => {
  before(() => {
    const { document } = parseHTML('<!DOCTYPE html><html></html>');
    setOwnerDocument(document);
  });

  it('DOM toXMLString matches ToXMLString(CreateElement(...))', () => {
    const xml = createElement('item', { id: 'a' }, 'hi');
    const oracleString = h.dafnyStr(S.ToXMLString(oracleItem()));
    assert.strictEqual(serialiseNode(xml.domNode), oracleString);
    assert.strictEqual(xml.nodeKind(), 'element');
    assert.strictEqual(xml.attributes().length(), 1);
    assert.strictEqual(xml.attributes().item(0).localName(), 'id');
  });

  it('a non-string attribute throws', () => {
    assert.throws(() => createElement('item', { id: true }), TypeError);
  });

  it('an empty name throws', () => {
    assert.throws(() => createElement('', null), TypeError);
  });

  it('Babel <item id="a">hi</item> evaluates to the same serialisation', function () {
    // Cold @babel/core compile in the full oracle process can exceed Mocha's 2s default.
    this.timeout(10000);
    const { code } = transformSync('const x = <item id="a">hi</item>;', {
      ast: false,
      babelrc: false,
      configFile: false,
      plugins: [[plugin]],
      sourceType: 'script'
    });
    const produced = new Function('require', `${code}\nreturn x;`)(require);
    assert.strictEqual(serialiseNode(produced.domNode), '<item id="a">hi</item>');
    assert.ok(produced instanceof XML);
  });
});

describe('createList — Construct.dfy#CreateList', () => {
  it('strings become text nodes and XML items are kept in order', () => {
    const el = createElement('a', null);
    const list = createList('hi', el);
    assert.strictEqual(list.length(), 2);
    assert.strictEqual(list.item(0).nodeKind(), 'text');
    assert.strictEqual(list.item(0).toString(), 'hi');
    assert.strictEqual(list.item(1).domNode, el.domNode);
    const wrapped = C.CreateList(_dafny.Seq.of(
      E4XTypes.__default.MakeText(ds('hi')),
      E4XTypes.__default.MakeElement(ds('a'), _dafny.Seq.of(), _dafny.Seq.of())
    ));
    assert.strictEqual(wrapped.length, 2);
  });
});
