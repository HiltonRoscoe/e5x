'use strict';

// Node entry for `@e5x/runtime/node`.
// The main entry stays free of a DOM host so browsers use the global
// DOMParser and document. This file is not evaluated by the browser IIFE:
// scripts/bundle-browser-example.mjs only loads index.js.

const { DOMParser, parseHTML } = require('linkedom');
const api = require('./index.js');

const { document } = parseHTML('<!DOCTYPE html><html></html>');
api.setOwnerDocument(document);
api.setDOMParser(DOMParser);

module.exports = api;
