/**
 * Curated E5X Fiddle presets and interactive syntax reference cards.
 *
 * Every preset is valid `*.e5x.js` that runs unchanged in browsers and Node
 * (with `@e5x/syntax/register`).
 */

export const PRESETS = [
  {
    id: 'quick-start',
    title: 'Quick Start: Tea Order',
    summary: 'XML literals, {expr} interpolation, attribute access (.@id), descendants (..), and pretty-printed output.',
    code: `import { XML } from '@e5x/runtime';

const drink = 'Assam Tea';
const qty = '2';

const order = <order id="ORD-42">
  <item>{drink}</item>
  <item>Stoneware Cup</item>
  <quantity>{qty}</quantity>
</order>;

console.log('Order ID:', order.@id.toString());
console.log('First item:', order.item[0].toString());
console.log('Quantity:', order.quantity.toString());

// Descendant walk (..) matches unnamespaced elements under the default no-namespace
const items = order..item;
console.log('Item count:', items.length());

XML.setSettings({ prettyPrinting: true, prettyIndent: 2 });
console.log(order);
`
  },
  {
    id: 'filters-descendants',
    title: 'Filtering & Descendants',
    summary: 'Descendant walks (..), compositional filter predicates (&&, ||, !, @attr, integer comparisons, length(), hasOwnProperty), and XMLList fragments (<>…</>).',
    code: `default xml namespace = 'urn:example:catalog';

const catalog = <catalog>
  <section name="tea">
    <product sku="T-01" inStock="yes">
      <name>Darjeeling</name>
      <origin>India</origin>
      <price>18</price>
      <meta grade="first-flush"/>
      <tag>black</tag>
    </product>
    <product sku="T-02" inStock="yes">
      <name>Sencha</name>
      <origin>Japan</origin>
      <price>24</price>
      <meta grade="ceremonial"/>
      <tag>green</tag>
      <tag>spring</tag>
    </product>
    <product sku="T-03" inStock="no" discontinued="true">
      <name>Gyokuro</name>
      <origin>Japan</origin>
      <price>42</price>
      <meta grade="ceremonial"/>
      <tag>green</tag>
      <tag>shade-grown</tag>
    </product>
  </section>
  <section name="teaware">
    <product sku="W-01" inStock="yes">
      <name>Kyusu Teapot</name>
      <origin>Japan</origin>
      <price>38</price>
      <meta grade="artisan"/>
    </product>
  </section>
</catalog>;

// Descendant accessor (..) walks the current default xml namespace
console.log('All names:', catalog..name);

// Combine attribute checks, signed integer comparisons, and boolean logic (&&, ||, !)
const affordableInStock = catalog..product.(@inStock == 'yes' && price <= 25);
console.log('In stock <= 25:', affordableInStock.name);

// Path length() comparisons and negated hasOwnProperty() checks
const multiTagActive = catalog..product.(tag.length() >= 2 && !hasOwnProperty('@discontinued'));
console.log('Multi-tag active:', multiTagActive.name);

// Nested path predicates with ||
const ceremonialOrIndia = catalog..product.(meta.@grade == 'ceremonial' || origin == 'India');
console.log('Ceremonial or India:', ceremonialOrIndia.name);

// Filter by localName and nodeKind
const onlySections = catalog.children().(localName == 'section' && nodeKind == 'element');
console.log('Section count:', onlySections.length());

// XMLList literal (<>...</>)
const pair = <>
  <tag>e4x</tag>
  <tag>ecma-357</tag>
</>;
console.log('XMLList fragment:', pair);
`
  },
  {
    id: 'namespaces',
    title: 'Namespaces & QName',
    summary: 'default xml namespace scoping, qualified accessors (.ns::, .@ns::, ..ns::, *::), qualified filters, null::, and QName constructors.',
    code: `import { Namespace, QName, XML } from '@e5x/runtime';

const SHIP = 'urn:example:shipping';
const shipNs = new Namespace('ship', SHIP);

default xml namespace = 'urn:example:order';

const order = <order xmlns:ship={SHIP}>
  <item>Oolong</item>
  <item>Matcha</item>
  <ship:note ship:priority="express">
    <ship:carrier>Post</ship:carrier>
    <ship:eta>2</ship:eta>
  </ship:note>
  <ship:note ship:priority="standard">
    <ship:carrier>Rail</ship:carrier>
    <ship:eta>5</ship:eta>
  </ship:note>
</order>;

console.log('Namespace URI:', order.namespace().uri);
console.log('Walked ..item:', order..item);

// Nested functions that declare default xml namespace restore the outer URI on return
function buildShippingNote() {
  default xml namespace = SHIP;
  return <note><carrier>Courier</carrier></note>;
}

const standalone = buildShippingNote();
console.log('Inner namespace:', standalone.namespace().uri);
console.log('Restored outer namespace:', XML.getDefaultNamespace().uri);

// Qualified child, attribute, and descendant accessors (.ns::, .@ns::, ..ns::, *::)
console.log('Qualified child (.ns::):', standalone.shipNs::carrier.toString());
console.log('Wildcard child (.*::):', standalone.*::carrier.toString());
console.log('Qualified descendants (..ns::):', order..shipNs::carrier);
console.log('Wildcard descendants (..*::):', order..*::eta);
console.log('Qualified attributes (.@ns::):', order.shipNs::note.@shipNs::priority);
console.log('Wildcard attributes (.@*::):', order.shipNs::note.@*::priority);

// Qualified paths inside a filter predicate
const express = order.shipNs::note.(@shipNs::priority == 'express' && shipNs::eta <= 3);
console.log('Express note:', express.shipNs::carrier.toString());

// Standalone qualifiers: null:: wildcard, QName::, and 2-arg new QName(qname, local)
const itemQName = new QName('item');
console.log('Wildcard null::carrier:', null::carrier);
console.log('Qualified via new QName():', new QName('item')::sku);
console.log('2-arg QName(qname, local):', new QName(itemQName, 'sku'));
`
  },
  {
    id: 'mutations',
    title: 'XML Editing & Mutation',
    summary: 'In-place assignment, appendChild, prependChild, delete, and copy().',
    code: `import { XML } from '@e5x/runtime';

default xml namespace = 'urn:example:team';
XML.setSettings({ prettyPrinting: true, prettyIndent: 2 });

const team = <team>
  <member>
    <name>Ada</name>
  </member>
</team>;

// Snapshot an independent deep copy before editing
const original = team.copy();

// Edit element content and add new children
team.member[0].name = 'Ada Lovelace';
const lead = team.member.item(0);
lead.appendChild(<location>London</location>);
lead.prependChild(<id>1</id>);
team.appendChild(<member><name>Grace</name></member>);

// Remove a child node with delete
delete team.member[0].location;

console.log('Original copy:', original);
console.log('Edited tree:', team);
`
  },
  {
    id: 'for-each',
    title: 'for each Iteration',
    summary: 'Iterate XMLList items with E4X for each (lhs in expr) and for each (lhs of expr).',
    code: `const invoice = <invoice currency="EUR">
  <line><item>Assam Tea</item><qty>4</qty><price>4.50</price></line>
  <line><item>Jasmine Pearls</item><qty>2</qty><price>8.00</price></line>
  <line><item>Stoneware Cup</item><qty>3</qty><price>6.25</price></line>
</invoice>;

let total = 0;

for each (const line in invoice.line) {
  const qty = Number(line.qty.toString());
  const price = Number(line.price.toString());
  const subtotal = qty * price;
  total += subtotal;
  console.log(\`\${line.item} — \${qty} × \${price.toFixed(2)} = \${subtotal.toFixed(2)}\`);
}

console.log(\`Total (\${invoice.@currency}): \${total.toFixed(2)}\`);
`
  },
  {
    id: 'ubl-invoice',
    title: 'UBL 2.1 Order → Invoice',
    summary: 'Illustrative UBL 2.1 Order → Invoice transform using qualified accessors (..cac::, .cbc::) and qualified filters across four namespaces; not schema-valid (required currencyID attributes are omitted).',
    code: `import { XML, Namespace } from '@e5x/runtime';

const ORDER = 'urn:oasis:names:specification:ubl:schema:xsd:Order-2';
const INVOICE = 'urn:oasis:names:specification:ubl:schema:xsd:Invoice-2';
const CAC = 'urn:oasis:names:specification:ubl:schema:xsd:CommonAggregateComponents-2';
const CBC = 'urn:oasis:names:specification:ubl:schema:xsd:CommonBasicComponents-2';

const cac = new Namespace('cac', CAC);
const cbc = new Namespace('cbc', CBC);

default xml namespace = ORDER;
XML.setSettings({ prettyPrinting: true, prettyIndent: 2 });

const order = <Order xmlns:cac={CAC} xmlns:cbc={CBC}>
  <cbc:UBLVersionID>2.1</cbc:UBLVersionID>
  <cbc:ID>PO-2026-014</cbc:ID>
  <cbc:IssueDate>2026-11-19</cbc:IssueDate>
  <cbc:DocumentCurrencyCode>EUR</cbc:DocumentCurrencyCode>
  <cac:BuyerCustomerParty>
    <cac:Party><cac:PartyName><cbc:Name>Northwind Traders</cbc:Name></cac:PartyName></cac:Party>
  </cac:BuyerCustomerParty>
  <cac:SellerSupplierParty>
    <cac:Party><cac:PartyName><cbc:Name>Foyle Tea</cbc:Name></cac:PartyName></cac:Party>
  </cac:SellerSupplierParty>
  <cac:OrderLine>
    <cac:LineItem>
      <cbc:ID>1</cbc:ID>
      <cbc:Quantity>10</cbc:Quantity>
      <cac:Price><cbc:PriceAmount>4.50</cbc:PriceAmount></cac:Price>
      <cac:Item><cbc:Name>Assam tea</cbc:Name></cac:Item>
    </cac:LineItem>
  </cac:OrderLine>
  <cac:OrderLine>
    <cac:LineItem>
      <cbc:ID>2</cbc:ID>
      <cbc:Quantity>3</cbc:Quantity>
      <cac:Price><cbc:PriceAmount>2.25</cbc:PriceAmount></cac:Price>
      <cac:Item><cbc:Name>Stoneware cup</cbc:Name></cac:Item>
    </cac:LineItem>
  </cac:OrderLine>
</Order>;

// Filter line items with a namespace-qualified integer predicate
const bulkLines = order..cac::LineItem.(cbc::Quantity >= 5);
console.log('Bulk items (qty >= 5):', bulkLines.cac::Item.cbc::Name.toString());

const priced = [];
let sum = 0;

for each (const line in order..cac::LineItem) {
  const qty = Number(line.cbc::Quantity.toString());
  const price = Number(line.cac::Price.cbc::PriceAmount.toString());
  const ext = (qty * price).toFixed(2);
  sum += Number(ext);
  priced.push({
    id: line.cbc::ID.toString(),
    name: line.cac::Item.cbc::Name.toString(),
    qty: String(qty),
    price: price.toFixed(2),
    ext
  });
}

const payable = sum.toFixed(2);
default xml namespace = INVOICE;

const invoice = <Invoice xmlns:cac={CAC} xmlns:cbc={CBC}>
  <cbc:UBLVersionID>2.1</cbc:UBLVersionID>
  <cbc:ID>{'INV-' + order.cbc::ID.toString().slice(3)}</cbc:ID>
  <cbc:IssueDate>{order.cbc::IssueDate.toString()}</cbc:IssueDate>
  <cbc:InvoiceTypeCode>380</cbc:InvoiceTypeCode>
  <cbc:DocumentCurrencyCode>{order.cbc::DocumentCurrencyCode.toString()}</cbc:DocumentCurrencyCode>
  <cac:AccountingSupplierParty>
    <cac:Party><cac:PartyName><cbc:Name>{order.cac::SellerSupplierParty.cac::Party.cac::PartyName.cbc::Name.toString()}</cbc:Name></cac:PartyName></cac:Party>
  </cac:AccountingSupplierParty>
  <cac:AccountingCustomerParty>
    <cac:Party><cac:PartyName><cbc:Name>{order.cac::BuyerCustomerParty.cac::Party.cac::PartyName.cbc::Name.toString()}</cbc:Name></cac:PartyName></cac:Party>
  </cac:AccountingCustomerParty>
</Invoice>;

// UBL-Invoice-2.1.xsd, InvoiceType sequence: LegalMonetaryTotal precedes InvoiceLine.
invoice.appendChild(<cac:LegalMonetaryTotal xmlns:cac={CAC} xmlns:cbc={CBC}>
  <cbc:LineExtensionAmount>{payable}</cbc:LineExtensionAmount>
  <cbc:TaxExclusiveAmount>{payable}</cbc:TaxExclusiveAmount>
  <cbc:PayableAmount>{payable}</cbc:PayableAmount>
</cac:LegalMonetaryTotal>);

for (const line of priced) {
  invoice.appendChild(<cac:InvoiceLine xmlns:cac={CAC} xmlns:cbc={CBC}>
    <cbc:ID>{line.id}</cbc:ID>
    <cbc:InvoicedQuantity>{line.qty}</cbc:InvoicedQuantity>
    <cbc:LineExtensionAmount>{line.ext}</cbc:LineExtensionAmount>
    <cac:Item><cbc:Name>{line.name}</cbc:Name></cac:Item>
    <cac:Price><cbc:PriceAmount>{line.price}</cbc:PriceAmount></cac:Price>
  </cac:InvoiceLine>);
}

console.log(\`Converted \${order.cbc::ID} → \${invoice.cbc::ID} (\${payable} \${invoice.cbc::DocumentCurrencyCode})\`);
console.log(invoice);
`
  }
];

export const SYNTAX_REFERENCE = [
  {
    category: 'Literals',
    items: [
      { form: '<order id="1"><item>{name}</item></order>', desc: 'XML element literal with {expr} string/XML holes' },
      { form: '<><a/><b/></>', desc: 'XMLList fragment literal' }
    ]
  },
  {
    category: 'Attributes & Descendants',
    items: [
      { form: 'order.@* / order.@id', desc: 'Read all attributes or a named attribute' },
      { form: 'order..item / order..*', desc: 'Walk matching descendants (uses default xml namespace)' },
      { form: 'order.ns::item / order.*::item', desc: 'Qualified or wildcard-namespace child access' },
      { form: 'order.@ns::id / order.@*::id', desc: 'Qualified or wildcard-namespace attribute access' },
      { form: 'order..ns::item / order..*::item', desc: 'Qualified or wildcard-namespace descendant walk' }
    ]
  },
  {
    category: 'Namespaces',
    items: [
      { form: 'default xml namespace = "urn:order";', desc: 'Set default namespace (restored on nested function exit)' },
      { form: 'ns::item / "urn:x"::item / *::item / null::item', desc: 'Qualified name expression (lowers to new QName)' },
      { form: 'new QName("item")::sku / new QName(qn, "sku")', desc: 'Derive a QName from another QName or default namespace' }
    ]
  },
  {
    category: 'Filter Predicates',
    items: [
      { form: 'list.(@inStock == "yes" && price <= 25)', desc: 'Attribute/child string & signed integer comparisons with &&, ||, !' },
      { form: 'list.(meta.@grade == "ceremonial" && ns::qty > 1)', desc: 'Nested and namespace-qualified filter paths' },
      { form: 'list.(tag.length() >= 2 || !hasOwnProperty("@hidden"))', desc: 'Path length() comparisons and hasOwnProperty() checks' },
      { form: 'list.(localName == "item" && nodeKind == "element")', desc: 'Filter by localName or nodeKind' },
      { form: 'list.(true) / list.(false)', desc: 'Constant boolean filter predicates' }
    ]
  },
  {
    category: 'Iteration & Mutation',
    items: [
      { form: 'for each (const x in list) { … }', desc: 'Iterate items of an XML or XMLList value' },
      { form: 'catalog.product += <product a="b"/>', desc: 'Append XML/XMLList literal via addXml (§11.6.3)' },
      { form: 'node.appendChild(child) / delete node.item', desc: 'In-place XML tree mutations' }
    ]
  }
];
