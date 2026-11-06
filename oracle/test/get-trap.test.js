'use strict';

/**
 * Property access is [[Get]] / [[HasProperty]].
 * Assignment and deletion are unproved and throw.
 *
 * @proof dafny/Core.dfy#Get
 * @proof dafny/E4XListPrototype.dfy#Get
 */

const { assert } = require('chai');
const { parseHTML } = require('linkedom');
const { XML, XMLList } = require('../../packages/runtime/src/index');

describe('XML property trap — Core.dfy#Get', () => {
  let xml;

  before(() => {
    const { document } = parseHTML('<!DOCTYPE html><html></html>');
    const book = document.createElement('book');
    book.setAttribute('id', 'isbn');
    const title = document.createElement('title');
    title.appendChild(document.createTextNode('E5X'));
    book.appendChild(title);
    xml = new XML(book);
  });

  for (const key of ['title', '*', '@id', '0']) {
    it(`xml[${JSON.stringify(key)}] agrees with _get`, () => {
      const viaTrap = xml[key];
      const viaGet = xml._get(key);
      assert.strictEqual(viaTrap.length(), viaGet.length());
      for (let i = 0; i < viaGet.length(); i++) {
        assert.strictEqual(viaTrap.item(i).domNode, viaGet.item(i).domNode);
      }
    });
  }

  it('proved methods are still methods and chain', () => {
    assert.strictEqual(typeof xml.children, 'function');
    assert.strictEqual(xml.nodeKind(), 'element');
    // elements() filters each item's element children. The <title> child
    // itself is xml.elements('title'), and its text is one more step.
    assert.strictEqual(xml.elements('title').length(), 1);
    assert.strictEqual(xml.elements('title').text().item(0).toString(), 'E5X');
  });

  it('assignment throws', () => {
    assert.throws(() => { xml.title = 'nope'; }, TypeError);
  });

  it('deletion throws', () => {
    assert.throws(() => { delete xml.title; }, TypeError);
  });
});

describe('XMLList property trap — E4XListPrototype.dfy#Get', () => {
  it('list["0"] agrees with _get and iteration still yields items', () => {
    const { document } = parseHTML('<!DOCTYPE html><html></html>');
    const a = new XML(document.createElement('a'));
    const b = new XML(document.createElement('b'));
    const list = new XMLList([a, b]);
    assert.strictEqual(list['0'].length(), list._get('0').length());
    assert.strictEqual(list['0'].item(0).domNode, a.domNode);
    assert.deepStrictEqual([...list].map(item => item.localName()), ['a', 'b']);
  });

  it('assignment throws', () => {
    const list = new XMLList([]);
    assert.throws(() => { list[0] = 'nope'; }, TypeError);
  });
});
