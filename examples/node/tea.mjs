import { xml } from '@e5x/runtime/node';

const name = 'Tea';
const order = xml`<order id="1"><item>${name}</item></order>`;
console.log(order.child('0').toString());
