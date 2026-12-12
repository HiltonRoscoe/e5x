import { createRequire } from 'node:module';
import { setDOMParser, setOwnerDocument, QName, XML, Namespace } from '@e5x/runtime';

const require = createRequire(import.meta.url);
const { DOMParser, parseHTML } = require('linkedom');

const { document } = parseHTML('<!DOCTYPE html><html></html>');
setOwnerDocument(document);
setDOMParser(DOMParser);

const name = 'Tea';
const order = <order id="1"><item>{name}</item></order>;

function fail(label) {
  console.error(label);
  process.exit(1);
}

// A null-uri QName matches any namespace.
const byName = order.descendants(new QName(null, 'item'));
if (byName.toString() !== 'Tea') fail('descendants');

// A plain name is ToXMLNameString. The initial uri is "", Some(""), and
// this item's uri is null, so the walk does not include it.
if (order..item.length() !== 0) fail('descendant uri');

default xml namespace = 'urn:order';
const inNamespace = <order><item>{name}</item></order>;
if (inNamespace..item.toString() !== 'Tea') fail('descendant');
default xml namespace = '';

const starred = order..*;
const byFilter = starred.(localName == 'item');
if (byFilter.toString() !== 'Tea') fail('filter');

const named = order.item.(localName == 'item');
if (named.toString() !== 'Tea') fail('named');

const elements = order.children().(nodeKind == 'element');
if (elements.toString() !== 'Tea') fail('kind');

if (order.(true).length() !== 1) fail('true');
if (order.(false).length() !== 0) fail('false');

if (order.@id.length() !== 0) fail('attribute');
if (order.@*.toString() !== '1') fail('id');

const ns = new Namespace('urn:extra');
const qual = ns::item;
if (qual.localName !== 'item' || qual.uri !== 'urn:extra') fail('qual');

const list = <>{name}<b/></>;
if (list.length() !== 2) fail('list');
if (list[0].toString() !== 'Tea') fail('list text');

default xml namespace = 'urn:order';
XML.setSettings({ prettyPrinting: true, prettyIndent: 2 });
const printedOrder = <order><item>{name}</item></order>;
if (printedOrder.namespace().uri !== 'urn:order') fail('namespace');
if (printedOrder.valueOf() !== printedOrder) fail('valueOf');
const printed = printedOrder.toXMLString();
if (!printed.includes('urn:order')) fail('xmlns');
if (!printed.includes('\n  <item>Tea</item>\n')) fail('indent');

console.log(byName.toString());
console.log(printed);

const employees = <employees><employee><name>Ada</name></employee></employees>;
employees.employee[0].name = 'John';
employees.employee.appendChild(<title>Dev</title>);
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
