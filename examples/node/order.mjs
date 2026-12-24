import { createRequire } from 'node:module';
import { xml, setDOMParser, setOwnerDocument, QName, XML } from '@e5x/runtime';

const require = createRequire(import.meta.url);
const { DOMParser, parseHTML } = require('linkedom');

const { document } = parseHTML('<!DOCTYPE html><html></html>');
setOwnerDocument(document);
setDOMParser(DOMParser);

const name = 'Tea';
const order = xml`<order id="1"><item>${name}</item></order>`;

function fail(label) {
  console.error(label);
  process.exit(1);
}

const byName = order.descendants(new QName(null, 'item'));
if (byName.toString() !== 'Tea') fail('descendants');

const byFilter = order.children().filter({ localName: 'item' });
if (byFilter.toString() !== 'Tea') fail('filter');

if (order.attribute('id').toString() !== '1') fail('attribute');
if (order.attributes().toString() !== '1') fail('id');
if (order.child('0').toString() !== 'Tea') fail('child');

const item = order.child('0').item(0);
if (item.parent().localName() !== 'order') fail('parent');
if (item.childIndex() !== 0) fail('childIndex');
if (!item.contains('Tea')) fail('contains');
if (!order.item.contains(item)) fail('list contains');

let seen = 0;
for (const child of order.children()) {
  if (child.toString() !== 'Tea') fail('loop');
  seen += 1;
}
if (seen !== 1) fail('loop count');

const boxed = xml`<box>${item}</box>`;
if (item.parent().localName() !== 'order') fail('still parented');
if (boxed.child('0').toString() !== 'Tea') fail('copied');
if (boxed.child('0').item(0).domNode === item.domNode) fail('same node');

if (order.propertyNames().join(',') !== '0') fail('names');

XML.setDefaultNamespace('urn:order');
XML.setSettings({ prettyPrinting: true, prettyIndent: 2 });
const named = xml`<order><item>${name}</item></order>`;
if (named.namespace().uri !== 'urn:order') fail('namespace');
if (named.valueOf() !== named) fail('valueOf');
const printed = named.toXMLString();
if (!printed.includes('urn:order')) fail('xmlns');
if (!printed.includes('\n  <item>Tea</item>\n')) fail('indent');

console.log(byName.toString());
console.log(printed);

const employees = xml`<employees><employee><name>Ada</name></employee></employees>`;
employees.employee[0].name = 'John';
employees.employee.appendChild(xml`<title>Dev</title>`);
delete employees.employee[0].title;
let cycle = false;
try {
  employees.employee[0].appendChild(employees);
} catch (err) {
  cycle = err instanceof DOMException && err.name === 'HierarchyRequestError';
}
if (!cycle) fail('cycle');
const edited = employees.toXMLString();
if (!edited.includes('John')) fail('john');
if (edited.includes('<title')) fail('title');
console.log(edited);
