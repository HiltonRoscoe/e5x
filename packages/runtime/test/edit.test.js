'use strict';

/**
 * Assignment, deletion, and the §13.4.4 editors.
 *
 * @proof dafny/HeapMut.dfy#XmlPut
 * @proof dafny/HeapMut.dfy#XmlDelete
 * @proof dafny/HeapMut.dfy#ListPut
 * @proof dafny/HeapMut.dfy#ListDelete
 * @proof dafny/HeapMut.dfy#ListResolve
 * @proof dafny/HeapMut.dfy#AppendChild
 * @proof dafny/HeapMut.dfy#PrependChild
 * @proof dafny/HeapMut.dfy#InsertChildAfter
 * @proof dafny/HeapMut.dfy#InsertChildBefore
 * @proof dafny/HeapMut.dfy#SetChildren
 * @proof dafny/HeapMut.dfy#ReplaceCall
 * @proof dafny/Internal.dfy#XmlAddition
 */

const { describe, it, before, afterEach } = require('node:test');
const assert = require('node:assert/strict');
const { parseHTML, DOMParser } = require('linkedom');
const {
  xml, XML, XMLList, QName, createList, addXml,
  setDOMParser, setOwnerDocument, serialiseNode
} = require('../src/index');
const { elementUri, attributeUri } = require('../src/nameuri');
const { listResolve } = require('../src/edit');

function textAt(xml, index) {
  const child = xml.children().item(index);
  assert.strictEqual(child.nodeKind(), 'text');
  return child.toString();
}

describe('assignment, deletion, and editors', () => {
  before(() => {
    const { document } = parseHTML('<!DOCTYPE html><html></html>');
    setOwnerDocument(document);
    setDOMParser(DOMParser);
    XML.setDefaultNamespace('');
    XML.setSettings();
  });

  afterEach(() => {
    XML.setDefaultNamespace('');
    XML.setSettings();
  });

  it('prepends without dropping the child that was already there', () => {
    const root = xml`<root><keep/></root>`;
    assert.strictEqual(root.prependChild(xml`<extra/>`), root);
    assert.strictEqual(root.children().length(), 2);
    assert.strictEqual(root.children().item(0).localName(), 'extra');
    assert.strictEqual(root.children().item(1).localName(), 'keep');
  });

  it('appends a string as one text child and moves an element', () => {
    const root = xml`<root/>`;
    assert.strictEqual(root.appendChild('hi'), root);
    assert.strictEqual(textAt(root, 0), 'hi');

    const child = xml`<child/>`;
    root.appendChild(child);
    assert.strictEqual(root.children().item(1).domNode, child.domNode);
    assert.strictEqual(child.parent().localName(), 'root');
  });

  it('rejects an ancestor insert and leaves the tree unchanged', () => {
    const employees = xml`<employees><employee><name>Ada</name></employee></employees>`;
    const before = serialiseNode(employees.domNode);
    try {
      employees.employee[0].appendChild(employees);
      assert.fail('cycle');
    } catch (err) {
      assert.ok(err instanceof DOMException);
      assert.strictEqual(err.name, 'HierarchyRequestError');
    }
    assert.strictEqual(serialiseNode(employees.domNode), before);
    try {
      employees.appendChild(employees);
      assert.fail('self');
    } catch (err) {
      assert.strictEqual(err.name, 'HierarchyRequestError');
    }
    assert.strictEqual(serialiseNode(employees.domNode), before);
  });

  it('inserts null after at the start and null before at the end', () => {
    const after = xml`<root><keep/></root>`;
    assert.strictEqual(after.insertChildAfter(null, xml`<extra/>`), after);
    assert.strictEqual(after.insertChildAfter(undefined, xml`<head/>`), after);
    assert.strictEqual(after.children().item(0).localName(), 'head');
    assert.strictEqual(after.children().item(2).localName(), 'keep');

    const before = xml`<root><keep/></root>`;
    assert.strictEqual(before.insertChildBefore(null, xml`<tail/>`), before);
    assert.strictEqual(before.children().item(0).localName(), 'keep');
    assert.strictEqual(before.children().item(1).localName(), 'tail');

    const placed = xml`<root><a/><c/></root>`;
    const c = placed.child('1').item(0);
    assert.strictEqual(placed.insertChildBefore(c, xml`<b/>`), placed);
    assert.strictEqual(placed.children().item(1).localName(), 'b');
    assert.strictEqual(placed.insertChildAfter(placed.children().item(0), xml`<z/>`), placed);
    assert.strictEqual(placed.children().item(1).localName(), 'z');
  });

  it('returns undefined when insert has no such child, and ignores a bad value then', () => {
    const root = xml`<root><a/></root>`;
    const before = serialiseNode(root.domNode);
    assert.strictEqual(root.insertChildAfter('nope', true), undefined);
    assert.strictEqual(root.insertChildBefore(xml`<other/>`, 1), undefined);
    assert.strictEqual(serialiseNode(root.domNode), before);

    const text = new XML('hi');
    assert.strictEqual(text.insertChildBefore(null, true), undefined);
    assert.strictEqual(text.insertChildAfter(null, {}), undefined);
    assert.strictEqual(text.prependChild(true), text);
    assert.strictEqual(text.appendChild(1), text);
    assert.strictEqual(text.setChildren(true), text);
    assert.strictEqual(text.replace('nope', true), text);
    assert.strictEqual(text.toString(), 'hi');
    text.foo = true;
    assert.strictEqual(text.toString(), 'hi');
  });

  it('throws when an element editor is given a Boolean, Number, or ordinary object', () => {
    const root = xml`<root><a/></root>`;
    assert.throws(() => root.appendChild(true), TypeError);
    assert.throws(() => root.prependChild(1), TypeError);
    assert.throws(() => root.insertChildBefore(null, {}), TypeError);
    assert.throws(() => root.insertChildAfter(null, null), TypeError);
    assert.throws(() => root.setChildren(true), TypeError);
    assert.strictEqual(root.children().item(0).localName(), 'a');
  });

  it('setChildren of a string is one text child', () => {
    const host = xml`<host><a/><b/></host>`;
    assert.strictEqual(host.setChildren('t'), host);
    assert.strictEqual(host.children().length(), 1);
    assert.strictEqual(textAt(host, 0), 't');
  });

  it('replace accepts an index, "*", a plain string (§13.4.4.32 step 5), or a QName', () => {
    const host = xml`<host><item>old</item></host>`;
    assert.strictEqual(host.replace(0, 'z'), host);
    assert.strictEqual(textAt(host, 0), 'z');

    const byName = xml`<host><item>old</item><keep/></host>`;
    assert.strictEqual(byName.replace('item', 'fresh'), byName);
    assert.strictEqual(textAt(byName, 0), 'fresh');
    assert.strictEqual(byName.children().item(1).localName(), 'keep');

    const missed = xml`<host><item>old</item></host>`;
    assert.strictEqual(missed.replace(new QName(null, 'missing'), 'nope'), missed);
    assert.strictEqual(missed.replace('nope', 'x'), missed);
    assert.strictEqual(missed.replace('01', 'x'), missed);
    assert.strictEqual(missed.children().item(0).localName(), 'item');
    assert.strictEqual(missed.item.toString(), 'old');

    const starred = xml`<host><a/>t</host>`;
    assert.strictEqual(starred.replace('*', '<a/>'), starred);
    assert.strictEqual(starred.replace(new QName('*'), 'star'), starred);
    assert.strictEqual(starred.children().length(), 1);
    assert.strictEqual(textAt(starred, 0), 'star');

    const indexed = xml`<host><item>old</item></host>`;
    assert.strictEqual(indexed.replace('0', 'n'), indexed);
    assert.strictEqual(textAt(indexed, 0), 'n');

    const stable = xml`<host><item>old</item></host>`;
    assert.throws(() => stable.replace(-1, 'x'), TypeError);
    assert.throws(() => stable.replace(0, true), TypeError);
    assert.throws(() => stable.replace('nope', true), TypeError);
    assert.strictEqual(stable.item.toString(), 'old');
  });

  it('copies an ancestor on replace and moves a node on append', () => {
    const root = xml`<root><child/></root>`;
    root.replace(0, root);
    assert.strictEqual(root.children().item(0).localName(), 'root');
    assert.notStrictEqual(root.children().item(0).domNode, root.domNode);

    const host = xml`<host/>`;
    const extra = xml`<extra/>`;
    host.appendChild(extra);
    assert.strictEqual(extra.parent().domNode, host.domNode);
  });

  it('writes a name through the one-item list from a numeric [[Get]]', () => {
    const employees = xml`<employees><employee><name>Ada</name></employee></employees>`;
    const one = employees.employee[0];
    assert.ok(one instanceof XMLList);
    assert.strictEqual(one.length(), 1);
    employees.employee[0].name = 'John';
    assert.strictEqual(employees.employee.name.toString(), 'John');
    assert.strictEqual(employees.employee[0].name.toString(), 'John');

    const many = xml`<employees><employee><name>A</name></employee><employee><name>B</name></employee></employees>`;
    many.employee.name = 'John';
    many.employee.name = true;
    assert.strictEqual(many.employee[0].name.toString(), 'A');
    assert.strictEqual(many.employee[1].name.toString(), 'B');
  });

  it('delegates appendChild on a one-item list and leaves a longer list unchanged', () => {
    const one = xml`<root><employee/></root>`;
    const child = xml`<title>Dev</title>`;
    const returned = one.employee.appendChild(child);
    assert.strictEqual(returned.domNode, one.employee.item(0).domNode);
    assert.strictEqual(returned.localName(), 'employee');
    assert.strictEqual(child.parent().localName(), 'employee');
    delete one.employee[0].title;
    assert.strictEqual(one.employee.title.length(), 0);
    assert.strictEqual(child.parent(), null);

    const two = xml`<root><a/><a/></root>`;
    const pair = two.a;
    const before = serialiseNode(two.domNode);
    assert.strictEqual(pair.appendChild(xml`<b/>`), pair);
    assert.strictEqual(pair.appendChild(true), pair);
    assert.strictEqual(serialiseNode(two.domNode), before);
  });

  it('does not create a child from a list that has no target', () => {
    const list = createList();
    list.item = 'z';
    list.item = true;
    assert.strictEqual(list.length(), 0);
    const text = createList(new XML('hi'));
    text.foo = true;
    assert.strictEqual(text.toString(), 'hi');
  });

  it('creates the chain root.a.b.c and stamps the default namespace', () => {
    const root = xml`<root/>`;
    assert.strictEqual(elementUri(root.domNode), '');
    XML.setDefaultNamespace('http://default');
    const held = root.a;
    const mid = held.b;
    mid.c = 'z';
    assert.strictEqual(held.length(), 0);
    assert.strictEqual(mid.length(), 1);
    assert.strictEqual(mid.item(0).localName(), 'b');
    assert.strictEqual(serialiseNode(root.domNode), '<root><a><b><c>z</c></b></a></root>');
    assert.strictEqual(elementUri(root.domNode), '');
    assert.strictEqual(elementUri(root.a.item(0).domNode), 'http://default');
    assert.strictEqual(elementUri(root.a.b.item(0).domNode), 'http://default');
    assert.strictEqual(elementUri(root.a.b.c.item(0).domNode), 'http://default');
    assert.strictEqual(root.a.b.c.toString(), 'z');
  });

  it('[[ResolveValue]] creates the named child, and a bare list is null', () => {
    XML.setDefaultNamespace('http://default');
    const root = xml`<root/>`;
    const resolved = listResolve(root.item, 2);
    assert.strictEqual(resolved.items.length, 1);
    assert.strictEqual(resolved.items[0].localName(), 'item');
    assert.strictEqual(elementUri(resolved.items[0].domNode), 'http://default');
    assert.strictEqual(listResolve(createList(), 2), null);
    const host = xml`<root/>`;
    const missing = host.item;
    assert.throws(() => { missing.extra = true; }, TypeError);
    assert.strictEqual(host.children().length(), 0);
    assert.strictEqual(missing.length(), 0);
  });

  it('puts a missing name in the default namespace, including the empty uri', () => {
    const root = xml`<root/>`;
    root.extra = 'z';
    assert.strictEqual(elementUri(root.domNode), '');
    assert.strictEqual(elementUri(root.extra.item(0).domNode), '');
    assert.strictEqual(root.extra.toString(), 'z');

    XML.setDefaultNamespace('urn:order');
    const named = xml`<root/>`;
    named.extra = 'z';
    assert.strictEqual(elementUri(named.extra.item(0).domNode), 'urn:order');
  });

  it('writes a past-the-end index as text, and a direct attribute as Some("")', () => {
    const root = xml`<root/>`;
    const items = root.item;
    items[0] = '<a/>';
    assert.strictEqual(items.length(), 1);
    assert.strictEqual(items.item(0).nodeKind(), 'text');
    assert.strictEqual(textAt(root, 0), '<a/>');

    const starred = xml`<root/>`;
    starred['*'][1] = 'star';
    assert.strictEqual(textAt(starred, 0), 'star');

    const host = xml`<host/>`;
    host['@id'] = 'v';
    assert.strictEqual(attributeUri(host.attributes().item(0).domNode), '');
    assert.strictEqual(host['@id'].toString(), 'v');

    const bare = xml`<host/>`;
    bare['@missing'][0] = 'v';
    const attr = bare.attributes().item(0);
    assert.strictEqual(attr.localName(), 'missing');
    assert.strictEqual(attributeUri(attr.domNode), null);
    assert.strictEqual(attr.toString(), 'v');
  });

  it('replaces an in-range list item with a text node and moves an element', () => {
    const root = xml`<root><item>old</item></root>`;
    root.item[0] = 'new';
    assert.strictEqual(root.item.length(), 0);
    assert.strictEqual(textAt(root, 0), 'new');

    const host = xml`<root><item/></root>`;
    const other = xml`<other/>`;
    host.item[0] = other;
    assert.strictEqual(host.children().item(0).domNode, other.domNode);
    assert.strictEqual(other.parent().localName(), 'root');

    const copied = xml`<root/>`;
    const item = xml`<item/>`;
    copied.item = item;
    assert.notStrictEqual(copied.item.item(0).domNode, item.domNode);
    assert.strictEqual(item.parent(), null);
    assert.strictEqual(copied.item.item(0).localName(), 'item');
  });

  it('throws TypeError for a numeric [[Put]] and for a bad value on an element', () => {
    const root = xml`<root/>`;
    assert.throws(() => { root[0] = 'x'; }, /numeric/);
    assert.throws(() => { root[0] = true; }, /numeric/);
    assert.throws(() => { root.item = true; }, TypeError);
    assert.throws(() => { root.item = 1; }, TypeError);
    assert.throws(() => { root.item = {}; }, TypeError);
    assert.throws(() => { root.item = null; }, TypeError);
    assert.strictEqual(root.children().length(), 0);
    const text = new XML('hi');
    assert.throws(() => { text[0] = true; }, /numeric/);
    assert.strictEqual(text.toString(), 'hi');
  });

  it('detaches a deleted child and shortens a list on a numeric delete', () => {
    const root = xml`<root><child/><keep/></root>`;
    const child = root['*'].item(0);
    delete root.child;
    assert.strictEqual(root.children().length(), 1);
    assert.strictEqual(root.children().item(0).localName(), 'keep');
    assert.strictEqual(child.parent(), null);
    assert.strictEqual(typeof root.child, 'function');

    assert.throws(() => { delete root[0]; }, /numeric/);
    const list = root['*'];
    assert.strictEqual(list.length(), 1);
    delete list[0];
    assert.strictEqual(list.length(), 0);
    assert.strictEqual(root.children().length(), 0);
    delete list[0];
    assert.strictEqual(list.length(), 0);
  });

  it('adds XML values into a new target-free list and rejects other operands', () => {
    const a = xml`<a/>`;
    const b = xml`<b/>`;
    const sum = addXml(a, b);
    assert.ok(sum instanceof XMLList);
    assert.strictEqual(sum.length(), 2);
    assert.strictEqual(sum.item(0), a);
    assert.strictEqual(sum.item(1), b);
    const longer = addXml(createList(a, b), xml`<c/>`);
    assert.strictEqual(longer.length(), 3);
    assert.strictEqual(longer.item(2).localName(), 'c');
    assert.throws(() => addXml(a, 'b'), TypeError);
    assert.throws(() => addXml(null, b), TypeError);
    assert.throws(() => addXml(a, 1), TypeError);
    assert.throws(() => addXml(true, b), TypeError);
    assert.throws(() => addXml(a, {}), TypeError);
    assert.throws(() => addXml(new String('a'), b), TypeError);
  });

  it('serialises the employees edit after the default namespace is set', () => {
    XML.setDefaultNamespace('urn:order');
    XML.setSettings({ prettyPrinting: true, prettyIndent: 2 });
    const employees = xml`<employees><employee><name>Ada</name></employee></employees>`;
    employees.employee[0].name = 'John';
    employees.employee.appendChild(xml`<title>Dev</title>`);
    delete employees.employee[0].title;
    const printed = employees.toXMLString();
    assert.ok(printed.includes('John'), printed);
    assert.ok(printed.includes('urn:order'), printed);
    assert.ok(!printed.includes('<title'), printed);
    const before = printed;
    try {
      employees.employee[0].appendChild(employees);
      assert.fail('cycle');
    } catch (err) {
      assert.strictEqual(err.name, 'HierarchyRequestError');
    }
    assert.strictEqual(employees.toXMLString(), before);
  });

  it('auto-vivifies chains deeper than 4 levels', () => {
    const root = xml`<root/>`;
    root.a.b.c.d.e.f = 'deep';
    assert.strictEqual(root.a.b.c.d.e.f.toString(), 'deep');
  });

  it('converts an attribute inside an XMLList into a text node on insert (§9.1.1.12 step 6)', () => {
    const src = xml`<src id="42"/>`;
    const dst = xml`<dst><keep/></dst>`;
    dst.appendChild(src.attribute('id'));
    assert.strictEqual(dst.attributes().length(), 0);
    assert.strictEqual(dst.children().length(), 2);
    assert.strictEqual(dst.children().item(1).nodeKind(), 'text');
    assert.strictEqual(dst.children().item(1).toString(), '42');
  });
});
