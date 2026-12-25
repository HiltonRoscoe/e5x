/**
 * Output console renderer for E5X Fiddle.
 *
 * Formats serialized sandbox values (XML, XMLList, QName, Namespace, primitives,
 * objects, errors) and manages console entry counts and empty states.
 */
import { escapeHtml, highlightXml } from './highlight.js';

function renderSerializedArg(arg) {
  if (arg.kind === 'xml' || arg.kind === 'xmllist') {
    const wrap = document.createElement('div');
    wrap.className = 'log-xml-block';

    const header = document.createElement('div');
    header.className = 'log-xml-header';
    const label = arg.kind === 'xml'
      ? `XML · ${arg.nodeKind || 'node'}`
      : `XMLList · ${arg.length} ${arg.length === 1 ? 'item' : 'items'}`;
    header.innerHTML = `<span class="log-tag-badge">${escapeHtml(label)}</span>`;

    const pre = document.createElement('pre');
    pre.className = 'log-xml-pre';
    pre.innerHTML = arg.xml
      ? highlightXml(arg.xml)
      : '<span class="tok-comment">(empty)</span>';

    wrap.append(header, pre);
    return wrap;
  }

  if (arg.kind === 'qname' || arg.kind === 'namespace') {
    const span = document.createElement('span');
    span.className = 'log-item-inline';
    const badge = arg.kind === 'qname' ? 'QName' : 'Namespace';
    const detail = arg.kind === 'qname'
      ? (arg.text || `{${arg.uri ?? ''}}${arg.localName ?? ''}`)
      : `${arg.prefix ? arg.prefix + ' = ' : ''}${arg.uri ?? ''}`;
    span.innerHTML = `<span class="log-tag-badge">${badge}</span> <span class="log-str">${escapeHtml(detail)}</span>`;
    return span;
  }

  const span = document.createElement('span');
  span.className = 'log-item-inline';
  if (arg.kind === 'number' || arg.kind === 'bigint') {
    span.classList.add('log-num');
  } else if (arg.kind === 'boolean' || arg.kind === 'null' || arg.kind === 'undefined') {
    span.classList.add('log-bool');
  } else if (arg.kind === 'object' || arg.kind === 'function' || arg.kind === 'symbol') {
    span.classList.add('log-obj');
  } else {
    span.classList.add('log-str');
  }
  span.textContent = arg.kind === 'error'
    ? `${arg.name}: ${arg.message}`
    : String(arg.text ?? '');
  return span;
}

/**
 * @param {{ consoleOutput: HTMLElement, outputCount: HTMLElement }} opts
 */
export function createConsoleView({ consoleOutput, outputCount }) {
  let entryCount = 0;

  function incrementCount() {
    entryCount += 1;
    outputCount.textContent = String(entryCount);
    outputCount.classList.remove('hidden');
  }

  return {
    getEntryCount() {
      return entryCount;
    },
    clear(showPlaceholder = false) {
      entryCount = 0;
      outputCount.textContent = '0';
      outputCount.classList.add('hidden');
      consoleOutput.innerHTML = showPlaceholder
        ? '<p class="console-empty">Press Run (or edit code with Auto enabled) to execute E5X in the sandbox.</p>'
        : '';
    },
    removeEmptyPlaceholder() {
      consoleOutput.querySelector('.console-empty')?.remove();
    },
    showEmptyCompleted() {
      consoleOutput.innerHTML =
        '<p class="console-empty">Script finished with no console output. Use <code>console.log(...)</code> to inspect values.</p>';
    },
    appendEntry(level, args) {
      const entry = document.createElement('div');
      entry.className = 'log-entry';
      if (level === 'warn') entry.classList.add('log-entry-warn');
      if (level === 'error') entry.classList.add('log-entry-error');

      const row = document.createElement('div');
      row.className = 'log-row';
      for (const arg of args) {
        row.appendChild(renderSerializedArg(arg));
      }
      entry.appendChild(row);
      consoleOutput.appendChild(entry);
      incrementCount();
    },
    appendError({ title, message, line, hint }) {
      const entry = document.createElement('div');
      entry.className = 'log-entry log-entry-error';

      const heading = document.createElement('div');
      heading.className = 'error-card-title';
      heading.textContent = line ? `${title} (line ${line})` : title;

      const body = document.createElement('div');
      body.className = 'error-card-msg';
      body.textContent = message;

      entry.append(heading, body);

      if (hint) {
        const hintEl = document.createElement('div');
        hintEl.className = 'error-card-hint';
        hintEl.textContent = hint;
        entry.appendChild(hintEl);
      }

      consoleOutput.appendChild(entry);
      incrementCount();
    }
  };
}
