import { transform } from '@e5x/syntax/transform';
import runtimeEsmSource from 'virtual:e5x-runtime-esm';
import { PRESETS, SYNTAX_REFERENCE } from './presets.js';
import {
  MESSAGE_SOURCE,
  buildSandboxSrcdoc,
  computeInjectedLineOffset,
  hintForRuntimeError,
  prettyPrintXml
} from './runner.js';
import { decodeSourceFromHash, encodeSourceToHash } from './share.js';
import { escapeHtml, highlightE5x, highlightJs, highlightXml } from './highlight.js';

const THEME_STORAGE_KEY = 'e5x-fiddle-theme';
const AUTORUN_DELAY_MS = 380;

const els = {
  presetSelect: document.getElementById('preset-select'),
  presetSummary: document.getElementById('preset-summary'),
  runBtn: document.getElementById('run-btn'),
  runKbd: document.getElementById('run-kbd'),
  autorunToggle: document.getElementById('autorun-toggle'),
  shareBtn: document.getElementById('share-btn'),
  themeBtn: document.getElementById('theme-btn'),
  themeIconMoon: document.getElementById('theme-icon-moon'),
  themeIconSun: document.getElementById('theme-icon-sun'),
  resetBtn: document.getElementById('reset-btn'),
  workbench: document.getElementById('workbench'),
  splitHandle: document.getElementById('split-handle'),
  editorGutter: document.getElementById('editor-gutter'),
  editorHighlight: document.getElementById('editor-highlight'),
  editorHighlightCode: document.getElementById('editor-highlight-code'),
  editorInput: document.getElementById('editor-input'),
  cursorPos: document.getElementById('cursor-pos'),
  compileStatus: document.getElementById('compile-status'),
  tabOutput: document.getElementById('tab-output'),
  tabCompiled: document.getElementById('tab-compiled'),
  tabReference: document.getElementById('tab-reference'),
  outputCount: document.getElementById('output-count'),
  panelOutput: document.getElementById('panel-output'),
  panelCompiled: document.getElementById('panel-compiled'),
  panelReference: document.getElementById('panel-reference'),
  clearOutputBtn: document.getElementById('clear-output-btn'),
  copyCompiledBtn: document.getElementById('copy-compiled-btn'),
  consoleOutput: document.getElementById('console-output'),
  runStatus: document.getElementById('run-status'),
  compiledGutter: document.getElementById('compiled-gutter'),
  compiledCode: document.getElementById('compiled-code'),
  compiledMeta: document.getElementById('compiled-meta'),
  referenceContent: document.getElementById('reference-content'),
  sandboxHost: document.getElementById('sandbox-host'),
  toast: document.getElementById('toast')
};

const state = {
  presetId: PRESETS[0].id,
  activeTab: 'output',
  runId: 0,
  entryCount: 0,
  errorLine: null,
  lastCompiled: '',
  lastInjectedOffset: 0,
  autorunTimer: null,
  toastTimer: null
};

// ---------------------------------------------------------------------------
// Theme
// ---------------------------------------------------------------------------

function applyTheme(theme) {
  document.documentElement.dataset.theme = theme;
  const isDark = theme === 'dark';
  els.themeIconMoon.classList.toggle('hidden', isDark);
  els.themeIconSun.classList.toggle('hidden', !isDark);
  try {
    localStorage.setItem(THEME_STORAGE_KEY, theme);
  } catch {
    // Ignore storage failures in restricted contexts.
  }
}

function initTheme() {
  let saved = null;
  try {
    saved = localStorage.getItem(THEME_STORAGE_KEY);
  } catch {
    saved = null;
  }
  if (saved === 'dark' || saved === 'light') {
    applyTheme(saved);
    return;
  }
  const prefersDark =
    typeof window.matchMedia === 'function' &&
    window.matchMedia('(prefers-color-scheme: dark)').matches;
  applyTheme(prefersDark ? 'dark' : 'light');
}

// ---------------------------------------------------------------------------
// Toast notification
// ---------------------------------------------------------------------------

function showToast(message) {
  els.toast.textContent = message;
  els.toast.classList.add('is-visible');
  clearTimeout(state.toastTimer);
  state.toastTimer = setTimeout(() => {
    els.toast.classList.remove('is-visible');
  }, 2200);
}

// ---------------------------------------------------------------------------
// Editor rendering & ergonomics
// ---------------------------------------------------------------------------

function getCursorLocation() {
  const pos = els.editorInput.selectionStart || 0;
  const before = els.editorInput.value.slice(0, pos);
  const lines = before.split('\n');
  return { line: lines.length, col: lines[lines.length - 1].length + 1 };
}

function renderGutter() {
  const totalLines = els.editorInput.value.split('\n').length;
  const { line: activeLine } = getCursorLocation();
  let html = '';
  for (let n = 1; n <= totalLines; n++) {
    let cls = 'gutter-line';
    if (state.errorLine === n) cls += ' is-error';
    else if (n === activeLine) cls += ' is-active';
    html += `<span class="${cls}">${n}</span>`;
  }
  els.editorGutter.innerHTML = html;
}

function renderEditorHighlight() {
  const code = els.editorInput.value;
  // Append a trailing space when ending in newline so final empty line keeps height.
  const padded = code.endsWith('\n') ? code + ' ' : code;
  els.editorHighlightCode.innerHTML = highlightE5x(padded);
  renderGutter();
  updateCursorStatus();
}

function syncEditorScroll() {
  els.editorHighlight.scrollTop = els.editorInput.scrollTop;
  els.editorHighlight.scrollLeft = els.editorInput.scrollLeft;
  els.editorGutter.scrollTop = els.editorInput.scrollTop;
}

function updateCursorStatus() {
  const { line, col } = getCursorLocation();
  els.cursorPos.textContent = `Ln ${line}, Col ${col}`;
  renderGutter();
}

function jumpToLine(lineNumber) {
  const lines = els.editorInput.value.split('\n');
  const clamped = Math.max(1, Math.min(lineNumber, lines.length));
  let offset = 0;
  for (let i = 0; i < clamped - 1; i++) {
    offset += lines[i].length + 1;
  }
  els.editorInput.focus();
  els.editorInput.setSelectionRange(offset, offset + lines[clamped - 1].length);
  updateCursorStatus();
}

// Edits via execCommand keep the textarea's native undo history; the
// setRangeText fallback (no undo) is used only where it is unsupported.
function replaceEditorRange(start, end, text, selStart, selEnd) {
  const el = els.editorInput;
  el.focus();
  el.setSelectionRange(start, end);
  let ok = false;
  try {
    ok = document.execCommand('insertText', false, text);
  } catch {
    ok = false;
  }
  if (!ok) {
    el.setRangeText(text, start, end, 'end');
    onCodeChanged();
  }
  el.setSelectionRange(selStart, selEnd);
}

let tabEscapes = false;

function handleEditorKeydown(event) {
  if (event.key === 'Escape') {
    tabEscapes = true;
    return;
  }
  if (event.key !== 'Tab' && event.key !== 'Shift') {
    tabEscapes = false;
  }

  if ((event.metaKey || event.ctrlKey) && event.key === 'Enter') {
    event.preventDefault();
    runCurrentCode();
    return;
  }

  if (event.key === 'Tab') {
    if (tabEscapes) {
      tabEscapes = false;
      return;
    }
    event.preventDefault();
    const el = els.editorInput;
    const start = el.selectionStart;
    const end = el.selectionEnd;
    const val = el.value;

    if (start === end && !event.shiftKey) {
      replaceEditorRange(start, end, '  ', start + 2, start + 2);
    } else {
      const lineStart = val.lastIndexOf('\n', start - 1) + 1;
      const selected = val.slice(lineStart, end);
      const lines = selected.split('\n');
      let deltaFirst = 0;
      let deltaTotal = 0;
      const updated = lines.map((line, idx) => {
        if (event.shiftKey) {
          const removed = line.startsWith('  ') ? 2 : line.startsWith(' ') ? 1 : 0;
          if (idx === 0) deltaFirst = -removed;
          deltaTotal -= removed;
          return line.slice(removed);
        }
        if (idx === 0) deltaFirst = 2;
        deltaTotal += 2;
        return '  ' + line;
      });
      replaceEditorRange(
        lineStart,
        end,
        updated.join('\n'),
        Math.max(lineStart, start + deltaFirst),
        Math.max(lineStart, end + deltaTotal)
      );
    }
    return;
  }

  if (event.key === 'Enter') {
    const el = els.editorInput;
    const start = el.selectionStart;
    const end = el.selectionEnd;
    if (start === end) {
      const val = el.value;
      const lineStart = val.lastIndexOf('\n', start - 1) + 1;
      const currentLine = val.slice(lineStart, start);
      const indentMatch = currentLine.match(/^[ \t]*/);
      const indent = indentMatch ? indentMatch[0] : '';
      event.preventDefault();
      const nextPos = start + 1 + indent.length;
      replaceEditorRange(start, end, '\n' + indent, nextPos, nextPos);
    }
  }
}

// ---------------------------------------------------------------------------
// Compilation (@e5x/syntax) & Compiled JS View
// ---------------------------------------------------------------------------

function renderCompiledPane(compiledCode, durationMs) {
  state.lastCompiled = compiledCode;
  const lineCount = compiledCode.split('\n').length;
  let gutterHtml = '';
  for (let n = 1; n <= lineCount; n++) {
    gutterHtml += `<span class="gutter-line">${n}</span>`;
  }
  els.compiledGutter.innerHTML = gutterHtml;
  els.compiledCode.innerHTML = highlightJs(compiledCode);
  els.compiledMeta.textContent = `${lineCount} lines · lowered in ${durationMs.toFixed(1)} ms`;
}

function compileSource(source) {
  const t0 = performance.now();
  try {
    const compiled = transform(source, 'fiddle.e5x.js');
    const ms = performance.now() - t0;
    state.errorLine = null;
    state.lastInjectedOffset = computeInjectedLineOffset(source, compiled);
    els.compileStatus.className = 'status-pill status-ok';
    els.compileStatus.textContent = `Compiled in ${ms.toFixed(1)} ms`;
    els.compileStatus.disabled = true;
    els.compileStatus.onclick = null;
    renderCompiledPane(compiled, ms);
    renderGutter();
    return { ok: true, compiled, ms };
  } catch (err) {
    const ms = performance.now() - t0;
    const line = typeof err.line === 'number' ? err.line : null;
    state.errorLine = line;
    els.compileStatus.className = 'status-pill status-err';
    els.compileStatus.textContent = line
      ? `Syntax error (line ${line})`
      : 'Syntax error';
    els.compileStatus.disabled = !line;
    els.compileStatus.onclick = line ? () => jumpToLine(line) : null;
    els.compiledGutter.innerHTML = '';
    els.compiledCode.textContent = `// Transform failed:\n// ${err.message || String(err)}`;
    els.compiledMeta.textContent = `Syntax error · ${ms.toFixed(1)} ms`;
    renderGutter();
    return { ok: false, error: err };
  }
}

// ---------------------------------------------------------------------------
// Output Console Rendering
// ---------------------------------------------------------------------------

function clearConsole(showPlaceholder = false) {
  state.entryCount = 0;
  els.outputCount.textContent = '0';
  els.outputCount.classList.add('hidden');
  els.consoleOutput.innerHTML = showPlaceholder
    ? '<p class="console-empty">Press Run (or edit code with Auto enabled) to execute E5X in the sandbox.</p>'
    : '';
}

function incrementOutputCount() {
  state.entryCount += 1;
  els.outputCount.textContent = String(state.entryCount);
  els.outputCount.classList.remove('hidden');
}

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
    const xmlText = arg.xml && arg.needsPretty
      ? prettyPrintXml(arg.xml, arg.prettyIndent)
      : arg.xml;
    pre.innerHTML = xmlText
      ? highlightXml(xmlText)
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
    : arg.text;
  return span;
}

function appendConsoleEntry(level, args) {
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
  els.consoleOutput.appendChild(entry);
  incrementOutputCount();
}

function appendErrorCard({ title, message, line, hint }) {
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

  els.consoleOutput.appendChild(entry);
  incrementOutputCount();
}

// ---------------------------------------------------------------------------
// Sandboxed Execution
// ---------------------------------------------------------------------------

function mountSandbox(compiledCode, runId) {
  els.sandboxHost.innerHTML = '';
  const iframe = document.createElement('iframe');
  iframe.setAttribute('sandbox', 'allow-scripts');
  iframe.title = 'E5X execution sandbox';
  iframe.srcdoc = buildSandboxSrcdoc({
    compiledCode,
    runtimeEsmSource,
    runId
  });
  els.sandboxHost.appendChild(iframe);
}

function runCurrentCode() {
  clearTimeout(state.autorunTimer);
  clearConsole(false);

  const source = els.editorInput.value;
  const result = compileSource(source);
  if (!result.ok) {
    state.runId += 1;
    els.sandboxHost.innerHTML = '';
    const err = result.error;
    appendErrorCard({
      title: 'E5X Syntax Error',
      message: err.message || String(err),
      line: typeof err.line === 'number' ? err.line : null
    });
    els.runStatus.textContent = 'Transform failed';
    return;
  }

  state.runId += 1;
  els.runStatus.textContent = 'Running…';
  mountSandbox(result.compiled, state.runId);
}

window.addEventListener('message', (event) => {
  const data = event.data;
  const sandboxFrame = els.sandboxHost.querySelector('iframe');
  if (!sandboxFrame || event.source !== sandboxFrame.contentWindow) return;
  if (!data || data.source !== MESSAGE_SOURCE || data.runId !== state.runId) {
    return;
  }

  if (data.type === 'clear') {
    clearConsole(false);
    return;
  }

  if (data.type === 'console' || data.type === 'runtime-error') {
    els.consoleOutput.querySelector('.console-empty')?.remove();
    if (data.type === 'runtime-error') {
      els.runStatus.textContent = 'Failed';
    } else if (state.entryCount === 0) {
      els.runStatus.textContent = 'Output received';
    }
  }

  if (data.type === 'console') {
    appendConsoleEntry(data.level, data.args || []);
    return;
  }

  if (data.type === 'runtime-error') {
    const rawLine = typeof data.line === 'number' ? data.line : null;
    const adjustedLine = rawLine ? Math.max(1, rawLine - state.lastInjectedOffset) : null;
    appendErrorCard({
      title: data.name || 'Runtime Error',
      message: data.message || 'Unknown error',
      line: adjustedLine,
      hint: hintForRuntimeError(data.message)
    });
    return;
  }

  if (data.type === 'done') {
    const ms = typeof data.durationMs === 'number' ? data.durationMs.toFixed(1) : '0.0';
    if (data.failed) {
      els.runStatus.textContent = `Failed (${ms} ms)`;
    } else if (state.entryCount === 0) {
      els.runStatus.textContent = `Completed with no output (${ms} ms)`;
      els.consoleOutput.innerHTML =
        '<p class="console-empty">Script finished with no console output. Use <code>console.log(...)</code> to inspect values.</p>';
    } else {
      els.runStatus.textContent = `Ran in ${ms} ms`;
    }
  }
});

// ---------------------------------------------------------------------------
// Tabs, Reference Panel, Presets, Sharing, and Split Dragging
// ---------------------------------------------------------------------------

function setActiveTab(name) {
  state.activeTab = name;
  const tabs = [
    ['output', els.tabOutput, els.panelOutput],
    ['compiled', els.tabCompiled, els.panelCompiled],
    ['reference', els.tabReference, els.panelReference]
  ];
  for (const [id, tabBtn, panel] of tabs) {
    const active = id === name;
    tabBtn.classList.toggle('is-active', active);
    tabBtn.setAttribute('aria-selected', String(active));
    panel.classList.toggle('hidden', !active);
  }
  els.clearOutputBtn.classList.toggle('hidden', name !== 'output');
  els.copyCompiledBtn.classList.toggle('hidden', name !== 'compiled');
}

function renderReferencePanel() {
  els.referenceContent.innerHTML = '';

  for (const group of SYNTAX_REFERENCE) {
    const card = document.createElement('section');
    card.className = 'ref-group';

    const title = document.createElement('h2');
    title.className = 'ref-group-title';
    title.textContent = group.category;

    const list = document.createElement('ul');
    list.className = 'ref-list';

    for (const item of group.items) {
      const li = document.createElement('li');
      li.className = 'ref-item';

      const body = document.createElement('div');
      body.className = 'ref-item-body';
      body.innerHTML = `<code class="ref-code">${highlightE5x(item.form)}</code><span class="ref-desc">${escapeHtml(item.desc)}</span>`;

      const copyBtn = document.createElement('button');
      copyBtn.type = 'button';
      copyBtn.className = 'btn btn-ghost btn-sm';
      copyBtn.textContent = 'Copy';
      copyBtn.addEventListener('click', () => copyText(item.form, 'Snippet copied'));

      li.append(body, copyBtn);
      list.appendChild(li);
    }

    card.append(title, list);
    els.referenceContent.appendChild(card);
  }

  const note = document.createElement('div');
  note.className = 'ref-note';
  note.innerHTML = `
    <strong>Intentional ECMA-357 subset notes:</strong>
    Arbitrary filter predicates such as <code>order.(x &gt; 1)</code> are a syntax error (use <code>for...of</code>).
    Descendant walks (<code>order..item</code>) match against the current <code>default xml namespace</code>;
    for unnamespaced elements, use <code>order.descendants(new QName(null, 'item'))</code> or set a default namespace first.
    Template holes <code>{expr}</code> accept strings, <code>XML</code>, or <code>XMLList</code> values.
  `;
  els.referenceContent.appendChild(note);
}

function loadPreset(presetId, { run = true } = {}) {
  const preset = PRESETS.find((p) => p.id === presetId) || PRESETS[0];
  state.presetId = preset.id;
  els.presetSelect.value = preset.id;
  els.presetSummary.textContent = preset.summary;
  els.editorInput.value = preset.code;
  els.editorInput.scrollTop = 0;
  els.editorInput.scrollLeft = 0;
  renderEditorHighlight();
  syncEditorScroll();
  if (run) runCurrentCode();
}

function onCodeChanged() {
  renderEditorHighlight();
  const source = els.editorInput.value;
  compileSource(source);
  if (els.autorunToggle.checked) {
    clearTimeout(state.autorunTimer);
    state.autorunTimer = setTimeout(() => {
      if (els.autorunToggle.checked) runCurrentCode();
    }, AUTORUN_DELAY_MS);
  }
}

async function copyText(text, successLabel) {
  try {
    await navigator.clipboard.writeText(text);
    showToast(successLabel);
  } catch {
    showToast('Clipboard unavailable — copy manually');
  }
}

async function shareCurrentCode() {
  const hash = await encodeSourceToHash(els.editorInput.value);
  const url = `${window.location.origin}${window.location.pathname}${window.location.search}${hash}`;
  try {
    window.history.replaceState(null, '', hash);
  } catch {
    // Ignore history updates in sandboxed previews.
  }
  await copyText(url, 'Shareable link copied to clipboard');
}

function initSplitter() {
  let dragging = false;

  function setSplitPercent(pct) {
    const clamped = Math.max(25, Math.min(75, Math.round(pct)));
    els.workbench.style.setProperty('--split-pct', `${clamped}%`);
    els.splitHandle.setAttribute('aria-valuenow', String(clamped));
  }

  els.splitHandle.addEventListener('pointerdown', (event) => {
    dragging = true;
    els.splitHandle.classList.add('is-dragging');
    els.splitHandle.setPointerCapture(event.pointerId);
  });

  els.splitHandle.addEventListener('pointermove', (event) => {
    if (!dragging) return;
    const rect = els.workbench.getBoundingClientRect();
    const pct = ((event.clientX - rect.left) / rect.width) * 100;
    setSplitPercent(pct);
  });

  const endDrag = () => {
    if (!dragging) return;
    dragging = false;
    els.splitHandle.classList.remove('is-dragging');
  };

  els.splitHandle.addEventListener('pointerup', endDrag);
  els.splitHandle.addEventListener('pointercancel', endDrag);

  els.splitHandle.addEventListener('keydown', (event) => {
    const current = Number(els.splitHandle.getAttribute('aria-valuenow')) || 52;
    if (event.key === 'ArrowLeft') {
      event.preventDefault();
      setSplitPercent(current - 4);
    } else if (event.key === 'ArrowRight') {
      event.preventDefault();
      setSplitPercent(current + 4);
    }
  });
}

// ---------------------------------------------------------------------------
// Initialization
// ---------------------------------------------------------------------------

async function init() {
  initTheme();
  initSplitter();
  renderReferencePanel();

  const isMac = /Mac|iPhone|iPad/i.test(navigator.platform || navigator.userAgent);
  els.runKbd.textContent = isMac ? '⌘↵' : 'Ctrl↵';

  for (const preset of PRESETS) {
    const option = document.createElement('option');
    option.value = preset.id;
    option.textContent = preset.title;
    els.presetSelect.appendChild(option);
  }

  els.presetSelect.addEventListener('change', () => {
    loadPreset(els.presetSelect.value);
    try {
      if (window.location.hash) {
        window.history.replaceState(null, '', window.location.pathname + window.location.search);
      }
    } catch {
      // Ignore history errors.
    }
  });

  els.runBtn.addEventListener('click', runCurrentCode);
  els.shareBtn.addEventListener('click', shareCurrentCode);
  els.resetBtn.addEventListener('click', () => {
    loadPreset(state.presetId);
    showToast('Reset to example');
  });
  els.themeBtn.addEventListener('click', () => {
    const next = document.documentElement.dataset.theme === 'dark' ? 'light' : 'dark';
    applyTheme(next);
  });

  els.tabOutput.addEventListener('click', () => setActiveTab('output'));
  els.tabCompiled.addEventListener('click', () => setActiveTab('compiled'));
  els.tabReference.addEventListener('click', () => setActiveTab('reference'));

  els.clearOutputBtn.addEventListener('click', () => {
    clearConsole(true);
    els.runStatus.textContent = 'Cleared';
  });
  els.copyCompiledBtn.addEventListener('click', () => {
    copyText(state.lastCompiled, 'Compiled JS copied');
  });

  els.editorInput.addEventListener('input', onCodeChanged);
  els.editorInput.addEventListener('scroll', syncEditorScroll);
  els.editorInput.addEventListener('keydown', handleEditorKeydown);
  els.editorInput.addEventListener('blur', () => {
    tabEscapes = false;
  });
  els.editorInput.addEventListener('click', updateCursorStatus);
  els.editorInput.addEventListener('keyup', updateCursorStatus);

  const sharedSource = await decodeSourceFromHash(window.location.hash);
  if (sharedSource !== null) {
    els.presetSummary.textContent = 'Loaded from shared URL';
    els.autorunToggle.checked = false;
    els.editorInput.value = sharedSource;
    renderEditorHighlight();
    syncEditorScroll();
    compileSource(sharedSource);
    els.runStatus.textContent = 'Shared code loaded — review it, then press Run';
  } else {
    loadPreset(PRESETS[0].id);
  }
}

init();
