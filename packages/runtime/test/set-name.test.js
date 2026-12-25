'use strict';

/**
 * §13.4.4.35 setName. The property trap must resolve the method.
 * A string other than "*" takes the default-namespace uri, which is
 * new QName(name). A free setName() call is a ReferenceError.
 *
 * @proof dafny/Names.dfy#SetName
 */

const { describe, it, before, afterEach } = require('node:test');
const assert = require('node:assert/strict');
const { parseHTML, DOMParser } = require('linkedom');
const {
  xml, XML, XMLList, QName, Namespace, setDOMParser, setOwnerDocument
} = require('../src/index');

function bindings(node) {
  return node.inScopeNamespaces().map((ns) => [ns.prefix, ns.uri]);
}

describe('§13.4.4.35 setName', () => {
  before(() => {
    const { document } = parseHTML('<!DOCTYPE html><html></html>');
    setOwnerDocument(document);
    setDOMParser(DOMParser);
  });

  afterEach(() => {
    XML.setDefaultNamespace('');
    XML.setSettings();
  });

  it('is a method, so the name is not a child query', () => {
    XML.setDefaultNamespace('urn:order');
    const order = xml`<order><item>Tea</item><setName>hidden</setName></order>`;
    assert.strictEqual(typeof order.setName, 'function');
    assert.strictEqual(typeof order['setName'], 'function');
    assert.strictEqual(order.setName('cart'), order);
    assert.strictEqual(order.localName(), 'cart');
    assert.strictEqual(order.name().uri, 'urn:order');
    assert.strictEqual(order.item.toString(), 'Tea');
    const hidden = order.children().item(1);
    assert.strictEqual(hidden.localName(), 'setName');
    assert.strictEqual(hidden.toString(), 'hidden');
  });

  it('uses new QName(name) for a string other than "*"', () => {
    XML.setDefaultNamespace('');
    const element = xml`<a/>`;
    assert.strictEqual(element.name().uri, '');
    element.setName('item');
    assert.strictEqual(element.localName(), 'item');
    assert.strictEqual(element.name().uri, '');

    element.setNamespace(new Namespace('http://old'));
    XML.setDefaultNamespace('urn:next');
    element.setName('cart');
    assert.strictEqual(element.localName(), 'cart');
    assert.strictEqual(element.name().uri, 'urn:next');
    assert.deepStrictEqual(bindings(element), []);

    XML.setDefaultNamespace('urn:order');
    const named = xml`<a/>`;
    const before = bindings(named);
    XML.setDefaultNamespace('');
    named.setName('b');
    assert.strictEqual(named.localName(), 'b');
    assert.strictEqual(named.name().uri, '');
    assert.deepStrictEqual(bindings(named), before);
  });

  it('keeps "*" as a null uri and copies a QName that already has a uri', () => {
    XML.setDefaultNamespace('urn:order');
    const element = xml`<a><b>Tea</b></a>`;
    element.setName('*');
    assert.strictEqual(element.localName(), '*');
    assert.strictEqual(element.name().uri, null);
    assert.strictEqual(element.b.toString(), 'Tea');

    XML.setDefaultNamespace('urn:ignore');
    element.setName(new QName(new Namespace('http://kept'), 'kept'));
    assert.strictEqual(element.localName(), 'kept');
    assert.strictEqual(element.name().uri, 'http://kept');
    assert.strictEqual(element.b.toString(), 'Tea');

    element.setName(new QName(new Namespace(''), 'empty'));
    assert.strictEqual(element.localName(), 'empty');
    assert.strictEqual(element.name().uri, '');

    element.setName(new QName(null, 'item'));
    assert.strictEqual(element.localName(), 'item');
    assert.strictEqual(element.name().uri, 'urn:ignore');
  });

  it('leaves text and comment unchanged and rejects a non-name on an element', () => {
    const text = xml`<a>Tea</a>`.text().item(0);
    assert.strictEqual(text.nodeKind(), 'text');
    assert.strictEqual(text.setName(1), text);
    assert.strictEqual(text.toString(), 'Tea');

    XML.setSettings({ ignoreComments: false });
    const comment = new XMLList('<a/><!--c-->').item(1);
    assert.strictEqual(comment.nodeKind(), 'comment');
    assert.strictEqual(comment.setName(true), comment);
    assert.strictEqual(comment.domNode.data, 'c');

    assert.throws(() => xml`<a/>`.setName(true), TypeError);
    assert.throws(() => xml`<a/>`.setName(1), TypeError);
    assert.throws(() => xml`<a/>`.setName(null), TypeError);
  });

  it('renames an attribute and adds an empty-prefix namespace only on its parent', () => {
    XML.setDefaultNamespace('urn:order');
    const element = xml`<a id="1"/>`;
    const before = bindings(element);
    const attr = element.attributes().item(0);
    attr.setName('code');
    assert.strictEqual(attr.localName(), 'code');
    assert.strictEqual(attr.name().uri, 'urn:order');
    assert.strictEqual(attr.toString(), '1');
    assert.deepStrictEqual(bindings(element), before);

    XML.setDefaultNamespace('');
    attr.setName('code');
    assert.strictEqual(attr.localName(), 'code');
    assert.strictEqual(attr.name().uri, '');
    assert.deepStrictEqual(bindings(element), [['', '']]);
    assert.strictEqual(element.name().uri, 'urn:order');
    assert.strictEqual(element.localName(), 'a');
  });

  it('renames a processing-instruction target and leaves a free call unbound', () => {
    // linkedom does not implement createProcessingInstruction.
    const parent = {
      nodeType: 1,
      replaceChild(next, prev) {
        prev.parentNode = null;
        next.parentNode = parent;
      }
    };
    const doc = {
      createProcessingInstruction(target, data) {
        return { nodeType: 7, target, data, parentNode: null, ownerDocument: doc };
      }
    };
    const pi = new XML({
      nodeType: 7, target: 'target', data: 'hello', parentNode: parent, ownerDocument: doc
    });
    assert.strictEqual(pi.nodeKind(), 'processing-instruction');
    assert.strictEqual(pi.setName('other'), pi);
    assert.strictEqual(pi.localName(), 'other');
    assert.strictEqual(pi.domNode.data, 'hello');
    assert.strictEqual(pi.domNode.parentNode, parent);
    assert.throws(() => pi.setName(1), TypeError);
    assert.strictEqual(typeof globalThis.setName, 'undefined');
    assert.throws(() => {
      (0, eval)('setName()');
    }, ReferenceError);
  });
});
