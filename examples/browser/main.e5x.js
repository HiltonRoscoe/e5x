import { QName, XML } from '@e5x/runtime';

const name = 'Tea';
const order = <order id="1"><item>{name}</item></order>;
const text = order.descendants(new QName(null, 'item')).toString();
const filtered = order.children().(localName == 'item').toString();
document.getElementById('out').textContent = text;
if (text !== 'Tea' || filtered !== 'Tea') {
  throw new Error('expected Tea, got ' + text + ' / ' + filtered);
}

default xml namespace = 'urn:order';
XML.setSettings({ prettyPrinting: true, prettyIndent: 2 });
const named = <order><item>{name}</item></order>;
const printed = named.toXMLString();
if (named.namespace().uri !== 'urn:order') throw new Error('namespace');
if (printed.indexOf('urn:order') < 0 || printed.indexOf('\n  <item>Tea</item>\n') < 0) {
  throw new Error(printed);
}
document.getElementById('doc').textContent = printed;
