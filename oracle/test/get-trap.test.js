'use strict';

/**
 * Property access is [[Get]] / [[HasProperty]].
 * Assignment is [[Put]]. Deletion is [[Delete]].
 *
 * @proof dafny/Core.dfy#Get
 * @proof dafny/HeapMut.dfy#XmlPut
 * @proof dafny/HeapMut.dfy#XmlDelete
 * @proof dafny/HeapMut.dfy#ListPut
 * @proof dafny/E4XListPrototype.dfy#Get
 */

const { describe, it, before } = require('node:test');
const assert = require('node:assert/strict');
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

  it('assignment writes the child text, and a numeric or bad value throws', () => {
    xml.title = 'nope';
    assert.strictEqual(xml.title.toString(), 'nope');
    assert.throws(() => { xml.title = true; }, TypeError);
    assert.strictEqual(xml.title.toString(), 'nope');
    assert.throws(() => { xml[0] = 'x'; }, /numeric/);
  });

  it('deletion removes the named child, and a numeric delete throws', () => {
    assert.strictEqual(delete xml.title, true);
    assert.strictEqual(xml.title.length(), 0);
    assert.throws(() => { delete xml[0]; }, /numeric/);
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

  it('a past-the-end put on a target-free list leaves it empty', () => {
    const list = new XMLList([]);
    list[0] = 'nope';
    assert.strictEqual(list.length(), 0);
  });
});
