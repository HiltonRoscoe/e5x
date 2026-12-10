/**
 * UBL 2.1 Order → Invoice.
 *
 * OASIS Universal Business Language Version 2.1, 04 November 2013.
 * http://docs.oasis-open.org/ubl/os-UBL-2.1/UBL-2.1.html
 *   Order:    xsd/maindoc/UBL-Order-2.1.xsd
 *   Invoice:  xsd/maindoc/UBL-Invoice-2.1.xsd
 *   Library:  xsd/common/UBL-CommonAggregateComponents-2.1.xsd
 *             xsd/common/UBL-CommonBasicComponents-2.1.xsd
 *
 * The namespace URIs are the ones those schemas declare. The URN has no
 * minor version. cac:LineItem (Price, then Item) becomes cac:InvoiceLine
 * (Item, then Price). cbc:LineExtensionAmount is quantity times
 * cbc:PriceAmount. cac:SellerSupplierParty becomes
 * cac:AccountingSupplierParty, and cac:BuyerCustomerParty becomes
 * cac:AccountingCustomerParty. InvoiceTypeCode 380 is a commercial invoice
 * (UNCL 1001). This subset has no tax, so the tax-exclusive amount equals
 * the sum of the line amounts.
 *
 * UBL amounts carry a required currencyID attribute, and quantities carry
 * unitCode. toXMLString rejects an attribute whose namespace uri is null,
 * so currency is cbc:DocumentCurrencyCode and the quantity is element text.
 * This file does not run the UBL schema.
 */
import { createRequire } from 'node:module';
import { setDOMParser, setOwnerDocument, XML, Namespace } from '@e5x/runtime';

const require = createRequire(import.meta.url);
const { DOMParser, parseHTML } = require('linkedom');
const { document } = parseHTML('<!DOCTYPE html><html></html>');
setOwnerDocument(document);
setDOMParser(DOMParser);

const ORDER = 'urn:oasis:names:specification:ubl:schema:xsd:Order-2';
const INVOICE = 'urn:oasis:names:specification:ubl:schema:xsd:Invoice-2';
const CAC = 'urn:oasis:names:specification:ubl:schema:xsd:CommonAggregateComponents-2';
const CBC = 'urn:oasis:names:specification:ubl:schema:xsd:CommonBasicComponents-2';
const cac = new Namespace('cac', CAC);
const cbc = new Namespace('cbc', CBC);

function fail(label) {
  console.error(label);
  process.exit(1);
}

function amount(quantity, price) {
  return (Number(quantity) * Number(price)).toFixed(2);
}

function textOf(node, label) {
  const text = node.toString().trim();
  if (!text) fail(label);
  return text;
}

default xml namespace = ORDER;
XML.setSettings({ prettyPrinting: true, prettyIndent: 2 });

const order = <Order xmlns:cac={CAC} xmlns:cbc={CBC}>
  <cbc:UBLVersionID>2.1</cbc:UBLVersionID>
  <cbc:ID>PO-2026-014</cbc:ID>
  <cbc:IssueDate>2026-11-19</cbc:IssueDate>
  <cbc:DocumentCurrencyCode>EUR</cbc:DocumentCurrencyCode>
  <cac:BuyerCustomerParty>
    <cac:Party>
      <cac:PartyName><cbc:Name>Northwind Traders</cbc:Name></cac:PartyName>
    </cac:Party>
  </cac:BuyerCustomerParty>
  <cac:SellerSupplierParty>
    <cac:Party>
      <cac:PartyName><cbc:Name>Foyle Tea</cbc:Name></cac:PartyName>
    </cac:Party>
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

if (order.namespace().uri !== ORDER) fail('order namespace');
const orderId = textOf(order.ID, 'order id');
const issueDate = textOf(order.IssueDate, 'issue date');
const currency = textOf(order.DocumentCurrencyCode, 'currency');
const buyer = textOf(order.BuyerCustomerParty.Party.PartyName.Name, 'buyer');
const seller = textOf(order.SellerSupplierParty.Party.PartyName.Name, 'seller');

const lineName = cac::LineItem;
const orderLines = order.descendants(lineName);
if (orderLines.length() !== 2) fail('order lines');

const priced = [];
for (const line of orderLines) {
  if (line.localName() !== lineName.localName || line.namespace().uri !== lineName.uri) {
    fail('line name');
  }
  const quantity = textOf(line.Quantity, 'quantity');
  const price = textOf(line.Price.PriceAmount, 'price');
  priced.push({
    id: textOf(line.ID, 'line id'),
    name: textOf(line.Item.Name, 'item'),
    quantity,
    price,
    extension: amount(quantity, price)
  });
}
if (priced[0].extension !== '45.00' || priced[1].extension !== '6.75') fail('extensions');

let sum = 0;
for (const line of priced) sum += Number(line.extension);
const payable = sum.toFixed(2);
if (payable !== '51.75') fail('payable');

default xml namespace = INVOICE;

function invoiceLine(line) {
  return <cac:InvoiceLine xmlns:cac={CAC} xmlns:cbc={CBC}>
    <cbc:ID>{line.id}</cbc:ID>
    <cbc:InvoicedQuantity>{line.quantity}</cbc:InvoicedQuantity>
    <cbc:LineExtensionAmount>{line.extension}</cbc:LineExtensionAmount>
    <cac:Item><cbc:Name>{line.name}</cbc:Name></cac:Item>
    <cac:Price><cbc:PriceAmount>{line.price}</cbc:PriceAmount></cac:Price>
  </cac:InvoiceLine>;
}

function monetaryTotal(value) {
  return <cac:LegalMonetaryTotal xmlns:cac={CAC} xmlns:cbc={CBC}>
    <cbc:LineExtensionAmount>{value}</cbc:LineExtensionAmount>
    <cbc:TaxExclusiveAmount>{value}</cbc:TaxExclusiveAmount>
    <cbc:PayableAmount>{value}</cbc:PayableAmount>
  </cac:LegalMonetaryTotal>;
}

const invoiceId = 'INV-' + orderId.slice('PO-'.length);
const invoice = <Invoice xmlns:cac={CAC} xmlns:cbc={CBC}>
  <cbc:UBLVersionID>2.1</cbc:UBLVersionID>
  <cbc:ID>{invoiceId}</cbc:ID>
  <cbc:IssueDate>{issueDate}</cbc:IssueDate>
  <cbc:InvoiceTypeCode>380</cbc:InvoiceTypeCode>
  <cbc:DocumentCurrencyCode>{currency}</cbc:DocumentCurrencyCode>
  <cac:AccountingSupplierParty>
    <cac:Party>
      <cac:PartyName><cbc:Name>{seller}</cbc:Name></cac:PartyName>
    </cac:Party>
  </cac:AccountingSupplierParty>
  <cac:AccountingCustomerParty>
    <cac:Party>
      <cac:PartyName><cbc:Name>{buyer}</cbc:Name></cac:PartyName>
    </cac:Party>
  </cac:AccountingCustomerParty>
</Invoice>;

for (const line of priced) invoice.appendChild(invoiceLine(line));
invoice.appendChild(monetaryTotal(payable));

if (invoice.namespace().uri !== INVOICE) fail('invoice namespace');
if (invoice.ID.toString() !== 'INV-2026-014') fail('invoice id');
if (invoice.InvoiceTypeCode.toString() !== '380') fail('type code');
const invoiceLines = invoice.descendants(cac::InvoiceLine);
if (invoiceLines.length() !== 2) fail('invoice lines');
if (invoice.AccountingSupplierParty.Party.PartyName.Name.toString() !== seller) fail('supplier');
if (invoice.AccountingCustomerParty.Party.PartyName.Name.toString() !== buyer) fail('customer');
const extensions = invoiceLines.descendants(cbc::LineExtensionAmount);
if (extensions.length() !== 2) fail('line amounts');
if (extensions.item(0).toString() !== '45.00') fail('first amount');
if (extensions.item(1).toString() !== '6.75') fail('second amount');
if (invoice.LegalMonetaryTotal.PayableAmount.toString() !== payable) fail('total');

const printedOrder = order.toXMLString();
const printedInvoice = invoice.toXMLString();
if (!printedOrder.includes('xmlns="' + ORDER + '"')) fail('order xmlns');
if (!printedInvoice.includes('xmlns="' + INVOICE + '"')) fail('invoice xmlns');
if (!printedInvoice.includes('<cac:InvoiceLine>')) fail('printed line');
if (!printedInvoice.includes('>' + payable + '<')) fail('printed total');

console.log(printedOrder);
console.log(printedInvoice);
