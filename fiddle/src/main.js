import { transformWithMap } from '@e5x/syntax/transform';
import runtimeEsmSource from 'virtual:e5x-runtime-esm';
import { PRESETS, SYNTAX_REFERENCE } from './presets.js';
import {
  DEFAULT_TIMEOUT_MS,
  hintForRuntimeError,
  mapGeneratedLineToSource
} from './runner.js';
import { decodeSourceFromHash, encodeSourceToHash } from './share.js';
import { escapeHtml, highlightE5x, highlightJs } from './highlight.js';
import { createEditorController } from './editor.js';
import { createConsoleView } from './console-view.js';
import { createSandboxHost } from './sandbox-host.js';

const THEME_STORAGE_KEY = 'e5x-fiddle-theme';
const AUTORUN_DELAY_MS = 380;

const els = {
  presetSelect: document.getElementById('preset-select'),
  presetSummary: document.getElementById('preset-summary'),
  runBtn: document.getElementById('run-btn'),
  stopBtn: document.getElementById('stop-btn'),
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
  lastCompile: null,
  autorunTimer: null,
  toastTimer: null
};

// ---------------------------------------------------------------------------
// Theme & Toast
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
  let saved;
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

function showToast(message) {
  els.toast.textContent = message;
  els.toast.classList.add('is-visible');
  clearTimeout(state.toastTimer);
  state.toastTimer = setTimeout(() => {
    els.toast.classList.remove('is-visible');
  }, 2200);
}

// ---------------------------------------------------------------------------
// Controllers (Editor, Console, Sandbox)
// ---------------------------------------------------------------------------

const consoleView = createConsoleView({
  consoleOutput: els.consoleOutput,
  outputCount: els.outputCount
});

const editor = createEditorController({
  editorInput: els.editorInput,
  editorHighlight: els.editorHighlight,
  editorHighlightCode: els.editorHighlightCode,
  editorGutter: els.editorGutter,
  cursorPos: els.cursorPos,
  onCodeChanged: handleCodeChanged,
  onRunShortcut: () => runCurrentCode()
});

const sandbox = createSandboxHost({
  sandboxHost: els.sandboxHost,
  runtimeEsmSource,
  timeoutMs: DEFAULT_TIMEOUT_MS,
  onRunningChange(isRunning) {
    if (els.stopBtn) {
      els.stopBtn.classList.toggle('hidden', !isRunning);
    }
  },
  onClear() {
    consoleView.clear(false);
  },
  onConsole(msg) {
    consoleView.removeEmptyPlaceholder();
    if (consoleView.getEntryCount() === 0) {
      els.runStatus.textContent = 'Output received';
    }
    consoleView.appendEntry(msg.level, msg.args);
  },
  onRuntimeError(msg) {
    consoleView.removeEmptyPlaceholder();
    els.runStatus.textContent = 'Failed';
    const mappedLine = mapGeneratedLineToSource(state.lastCompile?.map, msg.line, msg.column);
    consoleView.appendError({
      title: msg.name,
      message: msg.message,
      line: mappedLine ?? msg.line,
      hint: hintForRuntimeError(msg.message)
    });
  },
  onDone(msg) {
    const ms = msg.durationMs.toFixed(1);
    if (msg.failed) {
      els.runStatus.textContent = `Failed (${ms} ms)`;
    } else if (consoleView.getEntryCount() === 0) {
      els.runStatus.textContent = `Completed with no output (${ms} ms)`;
      consoleView.showEmptyCompleted();
    } else {
      els.runStatus.textContent = `Ran in ${ms} ms`;
    }
  },
  onTimeout(ms) {
    consoleView.removeEmptyPlaceholder();
    consoleView.appendError({
      title: 'Execution Timed Out',
      message: `Script did not finish within ${(ms / 1000).toFixed(1)}s and was stopped.`,
      line: null,
      hint: 'Check for infinite loops or unresolved top-level promises.'
    });
    els.runStatus.textContent = `Timed out (${(ms / 1000).toFixed(1)}s)`;
  }
});

// ---------------------------------------------------------------------------
// Compilation (@e5x/syntax) & Execution
// ---------------------------------------------------------------------------

function renderCompiledPane(compiledCode, durationMs) {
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
  if (state.lastCompile && state.lastCompile.source === source) {
    return state.lastCompile;
  }

  const t0 = performance.now();
  try {
    const { code: compiled, map } = transformWithMap(source, 'fiddle.e5x.js');
    const ms = performance.now() - t0;
    editor.setErrorLine(null);
    els.compileStatus.className = 'status-pill status-ok';
    els.compileStatus.textContent = `Compiled in ${ms.toFixed(1)} ms`;
    els.compileStatus.disabled = true;
    els.compileStatus.onclick = null;
    renderCompiledPane(compiled, ms);
    const result = { ok: true, source, compiled, map, ms };
    state.lastCompile = result;
    return result;
  } catch (err) {
    const ms = performance.now() - t0;
    const line = typeof err.line === 'number' ? err.line : null;
    editor.setErrorLine(line);
    els.compileStatus.className = 'status-pill status-err';
    els.compileStatus.textContent = line
      ? `Syntax error (line ${line})`
      : 'Syntax error';
    els.compileStatus.disabled = !line;
    els.compileStatus.onclick = line ? () => editor.jumpToLine(line) : null;
    els.compiledGutter.innerHTML = '';
    els.compiledCode.textContent = `// Transform failed:\n// ${err.message || String(err)}`;
    els.compiledMeta.textContent = `Syntax error · ${ms.toFixed(1)} ms`;
    const result = { ok: false, source, error: err, map: null };
    state.lastCompile = result;
    return result;
  }
}

function runCurrentCode() {
  clearTimeout(state.autorunTimer);
  consoleView.clear(false);

  const source = editor.getValue();
  const result = compileSource(source);
  if (!result.ok) {
    sandbox.cancel();
    const err = result.error;
    consoleView.appendError({
      title: 'E5X Syntax Error',
      message: err.message || String(err),
      line: typeof err.line === 'number' ? err.line : null
    });
    els.runStatus.textContent = 'Transform failed';
    return;
  }

  els.runStatus.textContent = 'Running…';
  sandbox.run(result.compiled);
}

function handleCodeChanged() {
  editor.renderHighlight();
  const source = editor.getValue();
  compileSource(source);
  if (els.autorunToggle.checked) {
    clearTimeout(state.autorunTimer);
    state.autorunTimer = setTimeout(() => {
      if (els.autorunToggle.checked) runCurrentCode();
    }, AUTORUN_DELAY_MS);
  }
}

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
    Filter predicates support compositional paths, attributes, namespace qualifiers,
    <code>==</code>/<code>!=</code>, signed integer comparisons, <code>length()</code>,
    <code>hasOwnProperty()</code>, <code>localName</code>/<code>nodeKind</code>, and
    <code>&amp;&amp;</code>/<code>||</code>/<code>!</code>; arbitrary JS predicates such as
    <code>order.(fn(x))</code> or non-integer floats like <code>order.(price &gt; 1.5)</code>
    are a syntax error (use <code>for...of</code>).
    Descendant walks (<code>order..item</code>) match against the current <code>default xml namespace</code>
    (which starts as the no-namespace URI <code>""</code>, matching unnamespaced elements).
    Template holes <code>{expr}</code> accept strings, <code>XML</code>, or <code>XMLList</code> values.
  `;
  els.referenceContent.appendChild(note);
}

function loadPreset(presetId, { run = true } = {}) {
  const preset = PRESETS.find((p) => p.id === presetId) || PRESETS[0];
  state.presetId = preset.id;
  els.presetSelect.value = preset.id;
  els.presetSummary.textContent = preset.summary;
  editor.setValue(preset.code);
  if (run) runCurrentCode();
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
  const hash = await encodeSourceToHash(editor.getValue());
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

function detectMacPlatform() {
  const platform = navigator.userAgentData?.platform || navigator.userAgent || '';
  return /mac|iphone|ipad|ipod/i.test(platform);
}

// ---------------------------------------------------------------------------
// Initialization
// ---------------------------------------------------------------------------

async function init() {
  initTheme();
  initSplitter();
  renderReferencePanel();

  els.runKbd.textContent = detectMacPlatform() ? '⌘↵' : 'Ctrl↵';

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
  if (els.stopBtn) {
    els.stopBtn.addEventListener('click', () => {
      sandbox.cancel();
      els.runStatus.textContent = 'Stopped';
    });
  }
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
    consoleView.clear(true);
    els.runStatus.textContent = 'Cleared';
  });
  els.copyCompiledBtn.addEventListener('click', () => {
    copyText(state.lastCompile?.compiled || '', 'Compiled JS copied');
  });

  const sharedSource = await decodeSourceFromHash(window.location.hash);
  if (sharedSource !== null) {
    els.presetSummary.textContent = 'Loaded from shared URL';
    els.autorunToggle.checked = false;
    editor.setValue(sharedSource);
    compileSource(sharedSource);
    els.runStatus.textContent = 'Shared code loaded — review it, then press Run';
  } else {
    loadPreset(PRESETS[0].id);
  }
}

init();
