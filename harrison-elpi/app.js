// app.js: the page. Elpi runs in a Web Worker (worker.js); a query that takes
// longer than the time limit, or the Stop button, terminates the worker, and a
// fresh one is started (it reloads the Elpi files, about a second).
// The query boxes are Monaco editors (monaco/monaco.js, loaded after the page:
// until then they are plain text areas), checked by Elpi's language server (lsp.js).
import { highlight, withLines } from './hl.js?v=c6210f3731';
import { buildTrees, stepper } from './draw.js?v=c6210f3731';
import * as lsp from './lsp.js?v=c6210f3731';

const $ = (s, el = document) => el.querySelector(s);
const $$ = (s, el = document) => [...el.querySelectorAll(s)];
const LIMIT = 30000;                         // ms per query
const LONG_LIMIT = 600000;                   // ms for an example run anyway (see SLOW)
const SLOW = 5;                              // s: gallery examples slower than this natively are not run by default
const esc = s => String(s).replace(/[&<>]/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;' }[c]));

// ------------------------------------------------------------------ theme
const root = document.documentElement;
const saved = localStorage.getItem('theme');
if (saved) root.dataset.theme = saved;
else if (matchMedia('(prefers-color-scheme: dark)').matches) root.dataset.theme = 'dark';
$('#theme').onclick = () => {
  root.dataset.theme = root.dataset.theme === 'dark' ? 'light' : 'dark';
  localStorage.setItem('theme', root.dataset.theme);
  monacoTheme();
};

// ----------------------------------------------------------------- worker
const statusEls = $$('.elpi-status');
function setStatus(text, cls) {
  for (const el of statusEls) el.innerHTML = `<span class="dot ${cls}"></span>${text}`;
}
let worker, ready, nextId = 1, current = null;
const queue = [];
function startWorker() {
  worker = new Worker('worker.js?v=c6210f3731');
  setStatus('Starting Elpi (WebAssembly)…', 'busy');
  ready = new Promise((res, rej) => {
    worker.onmessage = ev => {
      if (ev.data.ready) { setStatus(`Elpi ready in your browser (${ev.data.backend === 'wasm' ? 'WebAssembly' : 'JavaScript'}, started in ${(ev.data.ms / 1000).toFixed(1)} s)`, 'ok'); res(ev.data.backend); }
      else { setStatus('Elpi failed to start: ' + ev.data.error, 'err'); rej(new Error(ev.data.error)); }
      worker.onmessage = onResult;
    };
  });
}
function onResult(ev) {
  if (!current || ev.data.id !== current.id) return;
  clearTimeout(current.timer);
  const job = current; current = null;
  job.resolve(ev.data);
  pump();
}
function pump() {
  if (current || !queue.length) return;
  current = queue.shift();
  current.onstart?.();
  const limit = current.limit || LIMIT;
  current.timer = setTimeout(() => restart(`stopped after the time limit of ${limit / 1000} s`), limit);
  ready.then(() => worker.postMessage({ id: current.id, main: current.main, goal: current.goal }));
}
function restart(reason) {
  worker.terminate();
  const jobs = current ? [current, ...queue.splice(0)] : queue.splice(0);
  if (current) clearTimeout(current.timer);
  current = null;
  for (const j of jobs) j.resolve({ stopped: true, msg: reason });
  startWorker();
}
function query(main, goal, onstart, limit) {
  return new Promise(resolve => { queue.push({ id: nextId++, main, goal, resolve, onstart, limit }); pump(); });
}
startWorker();

// --------------------------------------------------------------- runners
// The result panel: what the query printed comes first, then the answer (the
// values of its variables), then a small status line. For a test example
// (check = true) the printed lines are the result, the answer is folded, and
// the status says whether the result is the expected one written in the goal.
// The status is also in data-status (success, failure, error, stopped).
function showResult(box, r, check) {
  let status, cls, mark;
  if (r.stopped) { status = 'stopped'; cls = 'err'; mark = r.msg || 'stopped'; }
  else if (r.msg && !r.ok) { status = 'error'; cls = 'err'; mark = 'error'; }
  else if (r.ok) { status = 'success'; cls = 'ok'; mark = '✓ success'; }
  else { status = 'failure'; cls = 'no'; mark = check ? '✗ not the expected result' : 'no solution'; }
  let h = '';
  if (r.out) h += `<pre class="out">${esc(r.out.trimEnd())}</pre>`;
  if (!r.stopped && !r.msg && !r.ok && !check) h += `<div class="note">The query has no solution: Elpi tried every possibility.</div>`;
  if (r.answer) h += check ? `<details class="ansd"><summary>values of the goal's variables</summary><pre class="ans">${esc(r.answer.trimEnd())}</pre></details>`
                           : `<pre class="ans">${esc(r.answer.trimEnd())}</pre>`;
  if (r.msg && !r.stopped) h += `<pre class="msg">${esc(r.msg)}</pre>`;
  if (r.err && !r.ok) h += `<pre class="msg">${esc(r.err.trimEnd())}</pre>`;
  h += `<div class="head"><span class="chip ${cls}">${esc(mark)}</span>`;
  if (!r.stopped) h += `<span class="time">${r.ms < 1000 ? r.ms.toFixed(1) + ' ms' : (r.ms / 1000).toFixed(2) + ' s'}</span>`;
  h += '</div>';
  box.innerHTML = h;
  box.dataset.status = status;
  box.classList.add('show');
}

function makeRunner(el) {
  const main = el.dataset.main, ta = $('textarea', el) || document.createElement('textarea');
  // a test example of a chapter gallery: its expected result is written in the goal
  const check = el.dataset.title === "Example";
  // the page's own queries print formulas with symbols (pp-unicode, see formulas.elpi); the test
  // examples keep Harrison's ASCII, since their expected results are those of his OCaml code
  const unicode = main !== "tour.elpi" && !check;
  ta.spellcheck = false;
  ta.value = ta.value.trim();
  const fit = () => { ta.style.height = 'auto'; ta.style.height = ta.scrollHeight + 4 + 'px'; };
  const bar = document.createElement('div');
  bar.className = 'bar';
  bar.innerHTML = `<span class="pen" title="editable: change the query, then Run (or Ctrl+Enter)" aria-hidden="true">✎</span><span class="title">${el.dataset.title || 'Try it'}</span><span class="prog">${main.replace(/^.*\//, "")}</span><span class="sp"></span>` +
    `<button class="btn stop" disabled><span class="sq"></span>Stop</button><button class="btn run"><span class="tri"></span>Run</button>`;
  el.prepend(bar);
  if (!ta.parentNode) el.append(ta);
  const box = document.createElement('div'); box.className = 'result'; el.append(box);
  const runB = $('.run', bar), stopB = $('.stop', bar);
  let busy = false, editor = null;
  const value = () => editor ? editor.getValue() : ta.value;
  async function run(limit) {
    if (busy) return null;
    if (typeof limit !== "number") limit = undefined;
    busy = true; runB.disabled = true; stopB.disabled = false;
    box.innerHTML = `<div class="head"><span class="chip wait">waiting</span></div>`; box.classList.add('show');
    const goal = value().trim().replace(/\.$/, '');
    const r = await query(main, unicode ? `pp-unicode => (${goal})` : goal, () => { box.innerHTML = `<div class="head"><span class="chip wait">running…</span></div>`; }, limit);
    showResult(box, r, check);
    busy = false; runB.disabled = false; stopB.disabled = true;
    return r;
  }
  runB.onclick = run;
  stopB.onclick = () => { if (busy) restart('stopped'); };
  ta.addEventListener('keydown', e => { if (e.key === 'Enter' && (e.ctrlKey || e.metaKey)) { e.preventDefault(); run(); } });
  ta.addEventListener('input', fit);
  requestAnimationFrame(fit);
  // the language server's diagnostics become the editor's markers
  const checker = lsp.box(main, unicode, ds => editor && M.editor.setModelMarkers(editor.getModel(), 'elpi', ds.map(d => ({
    severity: d.severity === 1 ? M.MarkerSeverity.Error : d.severity === 2 ? M.MarkerSeverity.Warning : M.MarkerSeverity.Info,
    message: d.message, startLineNumber: d.range.start.line + 1, startColumn: d.range.start.character + 1,
    endLineNumber: d.range.end.line + 1, endColumn: d.range.end.character + 1 }))));
  // the text area becomes a Monaco editor when Monaco is loaded
  monacoReady.then(() => {
    const host = document.createElement('div'); host.className = 'editor';
    ta.replaceWith(host);
    editor = M.editor.create(host, { ...EDITOR_OPTIONS, value: ta.value, ariaLabel: `${el.dataset.title || 'Try it'}: a query on ${main}` });
    checkers.set(editor.getModel().uri.toString(), checker);
    const height = () => { host.style.height = Math.max(editor.getContentHeight() + 2, 42) + 'px'; };
    editor.onDidContentSizeChange(height); height();
    // line numbers only when the query has several lines
    const numbers = () => editor.updateOptions({ lineNumbers: editor.getModel().getLineCount() > 1 ? 'on' : 'off' });
    editor.onDidChangeModelContent(numbers); numbers();
    // the types are shown once the box has been on the screen (this starts the language server)
    host._checker = checker;
    visible.observe(host);
    // an action, not addCommand: a command would run in the last editor created
    editor.addAction({ id: 'elpi-run', label: 'Run the query', keybindings: [M.KeyMod.CtrlCmd | M.KeyCode.Enter], run });
    // the text is checked again at each change
    editor.onDidChangeModelContent(() => checker.update(editor.getValue()));
    editor.onDidFocusEditorText(() => checker.update(editor.getValue()));
  });
  const set = g => { if (editor) editor.setValue(g); else { ta.value = g; fit(); } };
  el._runner = { run, set, value, box };
  return el._runner;
}

// ---------------------------------------------------------------- Monaco
// Loaded after the page; the query boxes switch to it when it is there.
let M = null;
const checkers = new Map();    // model uri -> the box's checker (lsp.js)
let typesChanged = null;        // fires when a box gets its types (Monaco's Emitter)
const visible = new IntersectionObserver(es => {
  for (const e of es) if (e.isIntersecting) {
    visible.unobserve(e.target);
    e.target._checker.shown = true;
    typesChanged?.fire();
  }
}, { rootMargin: '200px 0px' });
const EDITOR_OPTIONS = {
  language: 'elpi', fontFamily: '"Mono", ui-monospace, monospace', fontSize: 13.5, lineHeight: 21,
  minimap: { enabled: false }, lineNumbers: 'off', lineNumbersMinChars: 2, glyphMargin: false, folding: false, lineDecorationsWidth: 12,
  scrollBeyondLastLine: false, wordWrap: 'on', wrappingIndent: 'indent', renderLineHighlight: 'none',
  overviewRulerLanes: 0, hideCursorInOverviewRuler: true, overviewRulerBorder: false,
  scrollbar: { vertical: 'hidden', horizontal: 'hidden', alwaysConsumeMouseWheel: false, handleMouseWheel: false },
  padding: { top: 10, bottom: 10 }, fixedOverflowWidgets: true, automaticLayout: true, contextmenu: false,
  occurrencesHighlight: 'singleFile', selectionHighlight: false, matchBrackets: 'near', tabSize: 2,
  unicodeHighlight: { ambiguousCharacters: false, invisibleCharacters: false, nonBasicASCII: false },
  inlayHints: { enabled: 'on', fontSize: 11.5, fontFamily: '"Mono", ui-monospace, monospace', padding: false },
  quickSuggestions: false, suggestOnTriggerCharacters: false, wordBasedSuggestions: 'off',
};
// the colours of hl.js (style.css, --hl-*); muted (--muted) for the types shown inline and the
// line numbers, hl (--accent) for the other occurrences of a name
const COLOURS = {
  light: { kw: 'a4317e', str: '2e7d32', com: '8a8f9c', var: '7a3fe0', num: 'c2560c', op: '3b4cca', attr: 'b26a00', ink: '26303f', bg: 'fbfaf7', muted: '7a8396', hl: '3b4cca' },
  dark:  { kw: 'f28fce', str: '9fdc8f', com: '6c7593', var: 'c3a6ff', num: 'ffb37a', op: '93a6ff', attr: 'f2c14e', ink: 'dfe3f0', bg: '12152a', muted: '8790a8', hl: '8c9bff' },
};
function monacoTheme() { M?.editor.setTheme(root.dataset.theme === 'dark' ? 'elpi-dark' : 'elpi-light'); }
const monacoReady = (async () => {
  try {
    const css = document.createElement('link'); css.rel = 'stylesheet'; css.href = 'monaco/monaco.css';
    document.head.append(css);
    M = await import('./monaco/monaco.js');
  } catch (e) { console.warn('Monaco not loaded: the query boxes stay plain text areas', e); return new Promise(() => {}); }
  M.languages.register({ id: 'elpi' });
  // the tokens of hl.js
  M.languages.setMonarchTokensProvider('elpi', {
    keywords: ['pred', 'func', 'data', 'symb', 'kind', 'type', 'typeabbrev', 'pi', 'sigma', 'accumulate', 'namespace',
      'mode', 'macro', 'is', 'not', 'if', 'std.findall', 'std.map', 'std.forall', 'std.mem', 'std.fold', 'fail', 'true'],
    tokenizer: { root: [
      [/%.*$/, 'comment'],
      [/"(?:[^"\\]|\\.)*"/, 'string'],
      [/:[a-z][a-z-]*\b/, 'attribute'],
      [/\b[A-Z_][A-Za-z0-9_']*/, 'variable'],
      [/\b\d+(?:\.\d+)?\b/, 'number'],
      [/:-|=!=>|==>|=>|\\|\|\||&&|-->|<-->|\{|\}|!/, 'operator'],
      [/[a-z][A-Za-z0-9_.'-]*[A-Za-z0-9_']|[a-z]/, { cases: { '@keywords': 'keyword', '@default': 'identifier' } }],
    ] },
  });
  M.languages.setLanguageConfiguration('elpi', { comments: { lineComment: '%' },
    wordPattern: /[A-Za-z_][A-Za-z0-9_.'?-]*[A-Za-z0-9_'?]|[A-Za-z_]|-?\d+(?:\.\d+)?/,
    brackets: [['(', ')'], ['[', ']'], ['{', '}']],
    autoClosingPairs: [{ open: '(', close: ')' }, { open: '[', close: ']' }, { open: '{', close: '}' }, { open: '"', close: '"' }] });
  for (const [name, c] of Object.entries(COLOURS))
    M.editor.defineTheme('elpi-' + name, { base: name === 'dark' ? 'vs-dark' : 'vs', inherit: true,
      rules: [{ token: '', foreground: c.ink }, { token: 'keyword', foreground: c.kw, fontStyle: 'bold' },
        { token: 'string', foreground: c.str }, { token: 'comment', foreground: c.com, fontStyle: 'italic' },
        { token: 'variable', foreground: c.var }, { token: 'number', foreground: c.num },
        { token: 'operator', foreground: c.op, fontStyle: 'bold' }, { token: 'attribute', foreground: c.attr, fontStyle: 'bold' }],
      colors: { 'editor.background': '#' + c.bg, 'editor.foreground': '#' + c.ink, 'focusBorder': '#00000000',
        'editorInlayHint.foreground': '#' + c.muted, 'editorInlayHint.background': '#00000000',
        'editorLineNumber.foreground': '#' + c.muted + '99', 'editorLineNumber.activeForeground': '#' + c.muted,
        'editor.wordHighlightBackground': '#' + c.hl + '24', 'editor.wordHighlightStrongBackground': '#' + c.hl + '38',
        'editor.wordHighlightBorder': '#00000000', 'editor.wordHighlightStrongBorder': '#00000000' } });
  monacoTheme();
  // hover: the type of a name and where it is defined, from the language server
  M.languages.registerHoverProvider('elpi', { async provideHover(model, pos) {
    const checker = checkers.get(model.uri.toString());
    if (!checker) return null;
    try {
      const h = await checker.hover(model.getValue(), pos.lineNumber - 1, pos.column - 1);
      if (!h || !h.value) return null;
      return { contents: [{ value: h.value }], range: h.range && new M.Range(h.range.start.line + 1, h.range.start.character + 1,
        h.range.end.line + 1, h.range.end.character + 1) };
    } catch { return null; }
  } });
  // the types shown inline (lsp.js: the hover's type of each variable and of the predicate of each goal)
  typesChanged = new M.Emitter();
  M.languages.registerInlayHintsProvider('elpi', { onDidChangeInlayHints: typesChanged.event,
    async provideInlayHints(model, range, token) {
      const checker = checkers.get(model.uri.toString());
      if (!checker?.shown) return { hints: [], dispose() {} };
      try {
        const ts = await checker.types(model.getValue(), () => token.isCancellationRequested);
        return { hints: (ts || []).map(t => ({ label: ': ' + t.label, kind: M.languages.InlayHintKind.Type,
          position: { lineNumber: t.line + 1, column: t.character + 1 } })), dispose() {} };
      } catch { return { hints: [], dispose() {} }; }
    } });
  // the other occurrences of the name under the cursor
  M.languages.registerDocumentHighlightProvider('elpi', { async provideDocumentHighlights(model, pos) {
    const checker = checkers.get(model.uri.toString());
    if (!checker) return [];
    try {
      const hs = await checker.highlights(model.getValue(), pos.lineNumber - 1, pos.column - 1);
      return hs.map(h => ({ kind: h.kind === 3 ? M.languages.DocumentHighlightKind.Write : M.languages.DocumentHighlightKind.Read,
        range: new M.Range(h.range.start.line + 1, h.range.start.character + 1, h.range.end.line + 1, h.range.end.character + 1) }));
    } catch { return []; }
  } });
  // the full code of a file: go to the definition of a name (Ctrl/Cmd+click, F12), in
  // this file (Monaco moves there) or in another (the opener below shows that file)
  M.languages.registerDefinitionProvider('elpi', { async provideDefinition(model, pos) {
    const view = checkers.get(model.uri.toString());
    if (!view?.definition) return null;
    try {
      const d = await view.definition(pos.lineNumber - 1, pos.column - 1);
      if (!d || d.builtin || !sources.has(d.file)) return null;
      fileModel(d.file, await fileText(d.file));   // Monaco needs the model of the place it goes to
      const r = d.range;
      return { uri: M.Uri.parse('file:///elpi/' + d.file), range: new M.Range(r.start.line + 1, r.start.character + 1, r.end.line + 1, r.end.character + 1) };
    } catch { return null; }
  } });
  M.editor.registerEditorOpener({ openCodeEditor(from, uri, sel) {
    const p = linkPlace(uri.with({ fragment: '1' }));
    if (!p || !sel) return false;
    const r = sel.startLineNumber !== undefined ? sel : { startLineNumber: sel.lineNumber, startColumn: sel.column, endLineNumber: sel.lineNumber, endColumn: sel.column };
    return goTo(p.file, r.startLineNumber, { start: { line: r.startLineNumber - 1, character: r.startColumn - 1 }, end: { line: r.endLineNumber - 1, character: r.endColumn - 1 } },
      excerptOf.get(from)?.() ?? from.getModel()?.uri.path.slice(6));
  } });
  M.editor.registerLinkOpener({ open(uri) {
    const p = linkPlace(uri);
    return p ? goTo(p.file, p.line, null, lastViewer) : false;
  } });
  document.fonts?.ready.then(() => M.editor.remeasureFonts());
})();

// ------------------------------------------------------------- examples
let EXAMPLES;
const secs = t => t < 10 ? t.toFixed(1) + " s" : t < 120 ? Math.round(t) + " s" : (t / 60).toFixed(1) + " min";
// What a run computed, for the line of a test example: its printed lines without
// those that only repeat the question (the input, the problem, the rules, the
// timings, the progress of the searches; after a header that ends with ":", the
// indented lines that follow it), and without the label of "LABEL : VALUE" (tt
// and ff become true and false); if it
// printed nothing, the values of its variables, or "yes" when it succeeded. The
// expected result of Harrison's programs is in the query, never shown here.
const echo = /^\s*(time\b|time of\b|\*\*\* |Input( equations)?:|Problem |Formula:|Clause:|Symbol |Equations assumed:|Goal:|Rules\b|Term:|Unify:|[pq]: |Order of the symbols:|\d+ basis elements and \d+ pairs$)/;
function computed(r) {
  if (r.stopped) return r.msg || "stopped";
  if (r.msg && !r.ok) return r.msg;
  const lines = [];
  let block = false;
  for (const l of (r.out || "").split("\n")) {
    if (!l.trim() || block && /^\s/.test(l)) continue;
    block = echo.test(l) && /:\s*$/.test(l);
    if (!echo.test(l) && !/^[^:]* :$/.test(l.trim())) lines.push(l.trim().replace(/^[^:]* : /, ""));
  }
  if (lines.length === 1 && /^(tt|ff)$/.test(lines[0])) return lines[0] === "tt" ? "true" : "false";
  return lines.length ? lines.join("\n") : (r.answer || "").trim() || (r.ok ? "yes" : "no solution");
}
// The gallery of the test examples of a file: one line per example, with its
// question in plain words (q, from assets/questions.json; why, a sentence on what
// it shows, for some) and, once it has run, what the run computed, then its mark:
// ✓ success when the result is the one of Harrison's programs, which the query
// checks. A click on a line runs it in the box under the list, which shows the
// whole output and the Elpi query (it can be changed and run again); the box is
// hidden until then, since the query contains the expected result. An example that
// takes more than SLOW seconds natively (Elpi compiled, data/examples.json from the
// logs of the tests) is shown in red with that time, and Run all leaves it out: in
// the browser it is several times slower. A click shows a warning and a "Run
// anyway" button (time limit LONG_LIMIT). The examples named in the attribute
// data-nobrowser="NAME|NAME" of the gallery give a wrong result or an error in the
// browser only (data-why says why), and those of data-nojs (data-why-js) in the
// JavaScript build of Elpi only: they are shown the same way, with that reason.
async function examples(el) {
  EXAMPLES ??= await fetch("data/examples.json").then(r => r.json());
  const js = await ready.then(b => b === "js", () => false);
  const names = a => (a || "").split("|").filter(Boolean);
  const { main, examples: list } = EXAMPLES[el.dataset.file];
  const nojs = new Set(js ? names(el.dataset.nojs) : []), nob = new Set([...names(el.dataset.nobrowser), ...nojs]);
  const why = e => nojs.has(e.name) ? el.dataset.whyJs : el.dataset.why;
  const isNob = e => nob.has(e.name), isSlow = e => e.native > SLOW && !isNob(e), left = e => isSlow(e) || isNob(e);
  const slow = list.filter(isSlow).length, notRun = slow + nob.size;
  el.innerHTML = `<div class="eh"><h4>All ${list.length} test examples</h4><span class="score"></span><span class="sp"></span>` +
    `<button class="iconbtn runall">Run all</button></div>` +
    `<p class="explain">${el.dataset.intro} Each line asks a question; run it (click it, or <b>Run all</b>) to see what Elpi computes. ✓ success means that it is the result of Harrison\x27s programs, which the query checks. A click also opens the example in a box under the list, with its whole output and its query, which you can change and run again.` +
    (slow ? ` <span class="slowrule">${slow === 1 ? "One example, in red, takes" : `${slow} examples, in red, take`} more than ${SLOW} s natively (compiled Elpi; the time is on the line). In the browser they would take several times longer, so <b>Run all</b> leaves them out; click one, then run it anyway if you wish.</span>` : "") +
    [...new Set(list.filter(isNob).map(why))].map(w => { const k = list.filter(e => isNob(e) && why(e) === w).length;
      return ` <span class="slowrule">${k === 1 ? "One example, in red, does" : `${k} examples, in red, do`} not run here: ${w} <b>Run all</b> leaves ${k === 1 ? "it" : "them"} out.</span>`; }).join("") +
    `</p><div class="exlist ${list.length > 12 ? "long" : ""}"></div>` +
    `<div class="runner" data-main="${main}" data-title="Example" hidden><textarea></textarea></div>`;
  const lines = $(".exlist", el), rb = $(".runner", el), r = makeRunner(rb), score = $(".score", el);
  r.set(list[0].goal);
  function warn(e) {
    r.box.innerHTML = isNob(e) ? `<div class="note slownote">This example does not run here: ${why(e)} <button class="iconbtn anyway">Run anyway</button></div>` :
      `<div class="note slownote">This example takes ${secs(e.native)} natively (compiled Elpi). In the browser it is several times slower: it may take minutes, and the page waits for it (up to ${LONG_LIMIT / 60000} minutes; Stop ends it). <button class="iconbtn anyway">Run anyway</button></div>`;
    r.box.dataset.status = "slow"; r.box.classList.add("show");
    return $(".anyway", r.box);
  }
  const rows = list.map(e => {
    const row = document.createElement("div");
    row.className = "ex" + (left(e) ? " slow" : ""); row.dataset.name = e.name;
    row.innerHTML = `<span class="exq"></span><span class="exr"></span><span class="exm"></span>` + (e.why ? `<span class="exwhy"></span>` : "");
    $(".exq", row).textContent = e.q || e.name;
    if (e.why) $(".exwhy", row).textContent = e.why;
    row.title = `${e.name}: click to run it`;
    if (isSlow(e)) $(".exm", row).innerHTML = `<span class="nt">${secs(e.native)} natively</span>`;
    if (isNob(e)) $(".exm", row).innerHTML = `<span class="nt">not run here</span>`;
    row.onclick = async () => {
      rows.forEach(x => x.classList.remove("sel")); row.classList.add("sel");
      rb.hidden = false; r.set(e.goal);
      if (left(e)) warn(e).onclick = async () => { running(row); fill(row, await r.run(isSlow(e) ? LONG_LIMIT : undefined)); };
      else { running(row); fill(row, await r.run()); }
    };
    lines.append(row);
    return row;
  });
  const running = row => { row.classList.add("running"); $(".exr", row).textContent = "running…"; };
  // the line of an example after a run: what it computed, the mark, the time
  function fill(row, res) {
    row.classList.remove("running");
    if (!res) return;
    row.classList.remove("pass", "fail"); row.classList.add(res.ok ? "pass" : "fail");
    const got = computed(res), exr = $(".exr", row);
    exr.textContent = got.replace(/\n/g, "  ·  "); exr.title = got;
    $(".exm", row).innerHTML = `<span class="chip ${res.ok ? "ok" : "err"}">${res.ok ? "✓ success" : res.stopped ? "stopped" : res.msg ? "error" : "✗ not the expected result"}</span>` +
      (res.stopped ? "" : `<span class="time">${res.ms < 1000 ? res.ms.toFixed(0) + " ms" : (res.ms / 1000).toFixed(1) + " s"}</span>`);
  }
  let stopAll = false;
  const runAll = $(".runall", el);
  runAll.onclick = async () => {
    if (runAll.dataset.on) { stopAll = true; restart("stopped"); return; }
    runAll.dataset.on = 1; runAll.textContent = "Stop"; stopAll = false;
    let pass = 0, done = 0;
    for (const [i, e] of list.entries()) {
      if (stopAll) break;
      if (left(e)) continue;
      running(rows[i]);
      const res = await query(main, e.goal);
      if (res.stopped && stopAll) { rows[i].classList.remove("running"); $(".exr", rows[i]).textContent = ""; break; }
      fill(rows[i], res); done++; if (res.ok) pass++;
      score.textContent = `${pass}/${done} passed` + (notRun ? `, ${notRun} not run` : "");
    }
    delete runAll.dataset.on; runAll.textContent = "Run all";
  };
}

// --------------------------------------------------------------- sources
// The full code of a file: a read-only Monaco editor (a highlighted <pre> until
// Monaco is loaded), connected to the language server (lsp.file): pointing at a
// name shows its type, its documentation and where it is defined; a click on a
// name (or Ctrl/Cmd+click, or F12) goes to its definition, in this file or in the
// full code of another chapter. Each jump is a step of the browser's history
// (#code/FILE/LINE), so Back returns, as does the "← back" link above the code.
let lastViewer = null;         // the code the mouse is over (the links of its hovers come back there): a file
                               // (its full code) or an excerpt ({excerpt: true, el, file, line})
const texts = new Map();       // file -> the promise of its text
const fileText = f => { if (!texts.has(f)) texts.set(f, fetch('elpi/' + f).then(r => r.text())); return texts.get(f); };
// the model of the full code of a file (made by the first one that needs it: the full code, or a jump to it)
const fileModel = (f, text) => { const uri = M.Uri.parse('file:///elpi/' + f); return M.editor.getModel(uri) ?? M.editor.createModel(text.replace(/\n$/, ''), 'elpi', uri); };
const sources = new Map();     // file -> {el, open(): Promise<editor>, back}
function source(el) {
  const f = el.dataset.file;
  el.innerHTML = `<summary>Full source <code>${f}</code><span class="meta">loading…</span></summary>`;
  const back = document.createElement('a');
  back.className = 'code-back'; back.href = '#'; back.hidden = true;
  back.onclick = e => { e.preventDefault(); history.back(); };
  let text, editor = null, made = null;
  const meta = () => { if (text) $('.meta', el).textContent = `${text.split('\n').length - 1} lines${el.open ? '' : ' · click to open'}`; };
  const loaded = fileText(f).then(t => {
    text = t;
    meta();
    if (el.open) fill();
  });
  const fill = () => {
    if (!text || made) return made;
    const pre = document.createElement('pre');
    pre.className = 'code lines';
    pre.innerHTML = withLines(highlight(text.replace(/\n$/, '')));
    el.append(back, pre);
    made = monacoReady.then(() => {
      const host = document.createElement('div'); host.className = 'code-view';
      pre.replaceWith(host);
      const model = fileModel(f, text);
      const view = lsp.file(f);
      view.ready;              // the server checks the file now: the first hover comes sooner
      checkers.set(model.uri.toString(), view);
      editor = M.editor.create(host, { ...EDITOR_OPTIONS, model, readOnly: true, domReadOnly: true,
        lineNumbers: 'on', lineNumbersMinChars: 3, wordWrap: 'off', inlayHints: { enabled: 'off' }, padding: { top: 8, bottom: 8 },
        scrollbar: { vertical: 'auto', horizontal: 'auto', alwaysConsumeMouseWheel: false },
        ariaLabel: `The full code of ${f}, read only` });
      const height = () => { host.style.height = Math.min(editor.getContentHeight() + 2, 640) + 'px'; };
      editor.onDidContentSizeChange(height); height();
      host.addEventListener('mouseenter', () => { lastViewer = f; });
      // a click on a name (not a variable) defined elsewhere goes to its definition
      editor.onMouseUp(async e => {
        const ev = e.event, pos = e.target.position;
        if (!ev.leftButton || ev.ctrlKey || ev.metaKey || ev.shiftKey || ev.altKey || !pos) return;
        if (e.target.type !== M.editor.MouseTargetType.CONTENT_TEXT || !editor.getSelection().isEmpty()) return;
        const w = model.getWordAtPosition(pos);
        if (!w || /^[A-Z_]/.test(w.word)) return;
        const d = await view.definition(pos.lineNumber - 1, pos.column - 1).catch(() => null);
        if (!d || d.builtin) return;
        const r = d.range;
        if (d.file === f && r.start.line === pos.lineNumber - 1 && r.start.character <= pos.column - 1 && pos.column - 1 <= r.end.character) return;
        goTo(d.file, d.line, r, f);
      });
      return editor;
    });
    return made;
  };
  el.addEventListener('toggle', () => { if (el.open) fill(); meta(); });
  sources.set(f, { el, back, async open() { el.open = true; await loaded; return fill(); }, top: () => editor ? editor.getVisibleRanges()[0]?.startLineNumber ?? 1 : 1 });
}
// shows LINE of FILE, marked (range: the name to select, in the server's coordinates);
// from: the place to go back to, for the "← back" link
let marked = null;
async function show(file, line, range, from) {
  const s = sources.get(file);
  if (!s) return null;
  const editor = await s.open();
  for (const x of sources.values()) x.back.hidden = true;
  if (from) { s.back.hidden = false; s.back.textContent = from.text ? '← back to the text' : from.excerpt ? `← back to the excerpt (${from.file}, line ${from.line})` : `← back to ${from.file}, line ${from.line}`; }
  s.el.scrollIntoView({ block: 'start', behavior: 'instant' });   // a jump (the page's smooth scrolling would still run at Back)
  editor.revealLineInCenter(line);
  const r = range ? new M.Range(range.start.line + 1, range.start.character + 1, range.end.line + 1, range.end.character + 1)
                  : new M.Range(line, 1, line, 1);
  editor.setSelection(r);
  marked?.clear();
  marked = editor.createDecorationsCollection([{ range: new M.Range(line, 1, line, 1), options: { isWholeLine: true, className: 'code-target' } }]);
  return editor;
}
// a jump from FROM: the full code of a file (its name) or an excerpt or a name in the
// text ({excerpt: true, el, file, line}, text: true for a name): a new step of the history; the current step remembers where the
// reader was (the first line shown, the page's scroll; for an excerpt, its place on
// the screen, since opening a full code above it moves it on the page)
const BACK_TO = '.excerpt, code.named';   // the places of the text a jump comes back to
function goTo(file, line, range, fromWhere) {
  if (!sources.has(file)) return false;
  let from = null;
  if (fromWhere?.excerpt) {
    from = { excerpt: true, text: fromWhere.text, file: fromWhere.file, line: fromWhere.line };
    history.replaceState({ code: { excerpt: $$(BACK_TO).indexOf(fromWhere.el), y: fromWhere.el.getBoundingClientRect().top } }, '');
  } else if (sources.has(fromWhere)) {
    from = { file: fromWhere, line: sources.get(fromWhere).top() };
    history.replaceState({ code: { ...history.state?.code, file: fromWhere, top: from.line, scroll: scrollY } }, '');
  }
  history.pushState({ code: { file, line, range, from } }, '', `#code/${file}/${line}`);
  show(file, line, range, from);
  return true;
}
// the page's scroll after Back is the one remembered here, not the browser's
history.scrollRestoration = 'manual';
addEventListener('popstate', async e => {
  const c = e.state?.code;
  // back to an excerpt: the page where it was
  if (c?.excerpt !== undefined) {
    for (const x of sources.values()) x.back.hidden = true;
    marked?.clear();
    const el = $$(BACK_TO)[c.excerpt];
    if (el) scrollBy({ top: el.getBoundingClientRect().top - c.y, behavior: 'instant' });
    return;
  }
  if (!c) { for (const x of sources.values()) x.back.hidden = true; marked?.clear(); return; }
  const editor = c.line ? await show(c.file, c.line, c.range, c.from) : await sources.get(c.file)?.open();
  if (!c.line) { for (const x of sources.values()) x.back.hidden = true; marked?.clear(); }
  if (editor && c.top) { editor.setScrollTop(editor.getTopForLineNumber(c.top)); scrollTo({ top: c.scroll, behavior: 'instant' }); }
});
// #code/FILE/LINE: the place of a definition (links of the hovers, the address of a jump)
const codePlace = s => { const m = /^#code\/(.+)\/(\d+)$/.exec(s); return m && { file: m[1], line: +m[2] }; };
// the links of the hovers are file:///elpi/FILE#LINE
const linkPlace = uri => uri.scheme === 'file' && uri.path.startsWith('/elpi/') && /^\d+$/.test(uri.fragment)
  ? { file: uri.path.slice(6), line: +uri.fragment } : null;

// -------------------------------------------------------------- excerpts
// A piece of a source file, data-src="FILE:RANGES" (e.g. prop.elpi:169,175-177):
// its text is taken from the file itself when the page loads, so that it is
// always the file's, with the file's line numbers ('⋮' where lines are left out).
// It is a highlighted <pre> first, and becomes a read-only Monaco editor when it
// comes near the screen: the hovers, the other occurrences of a name and the
// jumps to a definition are those of the full code of the file (the same document
// of the language server, positions moved to the file's lines); a click on a name
// defined elsewhere shows it in the full code of its file, with Back.
const excerptOf = new WeakMap();   // editor -> () => {excerpt: true, el, file, line}, for the jumps
let nextExcerpt = 1;
const near = new IntersectionObserver(es => {
  for (const e of es) if (e.isIntersecting && e.target._make) { near.unobserve(e.target); e.target._make(); }
}, { rootMargin: '600px 0px' });
function excerpt(pre) {
  const [file, ranges] = pre.dataset.src.split(':');
  const numbers = [];          // the file's line (from 1) of each line of the excerpt, null for a gap
  for (const r of ranges.split(',')) {
    const [a, b = a] = r.split('-').map(Number);
    if (numbers.length) numbers.push(null);
    for (let n = a; n <= b; n++) numbers.push(n);
  }
  const wrap = document.createElement('div');
  wrap.className = 'excerpt';
  wrap.innerHTML = `<a class="cap" href="#code/${file}/${numbers[0]}" title="Show it in the full code of ${file}">${file}</a>`;
  pre.replaceWith(wrap);
  pre.className = 'code lines';
  wrap.append(pre);
  const here = () => ({ excerpt: true, el: wrap, file, line: numbers[0] });
  $('.cap', wrap).onclick = e => { e.preventDefault(); goTo(file, numbers[0], null, here()); };
  fileText(file).then(t => {
    const lines = t.split('\n');
    const text = numbers.map(n => n ? lines[n - 1] : '').join('\n');
    pre.innerHTML = withLines(highlight(text), numbers.map(n => n ?? '⋮'));
    wrap._make = () => monacoReady.then(() => make(text));
    near.observe(wrap);
  });
  // the file's line (from 0) of the excerpt's line I (from 0), and back
  const real = i => numbers[i] ? numbers[i] - 1 : null;
  const mine = l => { const i = numbers.indexOf(l + 1); return i < 0 ? null : i; };
  const moveRange = r => r && mine(r.start.line) !== null && mine(r.end.line) !== null
    ? { start: { ...r.start, line: mine(r.start.line) }, end: { ...r.end, line: mine(r.end.line) } } : null;
  function make(text) {
    const base = lsp.file(file);
    const view = {
      async hover(_t, line, character) {
        if (real(line) === null) return null;
        const h = await base.hover(null, real(line), character);
        return h && { value: h.value, range: moveRange(h.range) };
      },
      async highlights(_t, line, character) {
        if (real(line) === null) return [];
        return (await base.highlights(null, real(line), character)).map(h => ({ ...h, range: moveRange(h.range) })).filter(h => h.range);
      },
      definition: (line, character) => real(line) === null ? Promise.resolve(null) : base.definition(real(line), character),
    };
    const host = document.createElement('div'); host.className = 'code-view';
    const model = M.editor.createModel(text, 'elpi', M.Uri.parse(`file:///elpi/${file}?excerpt=${nextExcerpt++}`));
    checkers.set(model.uri.toString(), view);
    const editor = M.editor.create(host, { ...EDITOR_OPTIONS, model, readOnly: true, domReadOnly: true,
      lineNumbers: n => String(numbers[n - 1] ?? '⋮'), lineNumbersMinChars: 3, wordWrap: 'off', inlayHints: { enabled: 'off' },
      padding: { top: 10, bottom: 10 }, scrollbar: { vertical: 'hidden', horizontal: 'auto', horizontalScrollbarSize: 8, alwaysConsumeMouseWheel: false },
      ariaLabel: `${file}, lines ${ranges}, read only` });
    excerptOf.set(editor, here);
    editor.createDecorationsCollection(numbers.flatMap((n, i) => n ? [] : [{ range: new M.Range(i + 1, 1, i + 1, 1), options: { isWholeLine: true, className: 'excerpt-gap' } }]));
    pre.replaceWith(host);
    const height = () => { host.style.height = editor.getContentHeight() + 'px'; };
    editor.onDidContentSizeChange(height); height();
    host.addEventListener('mouseenter', () => { lastViewer = here(); });
    // a click on a name (not a variable) defined elsewhere goes to its definition
    editor.onMouseUp(async e => {
      const ev = e.event, pos = e.target.position;
      if (!ev.leftButton || ev.ctrlKey || ev.metaKey || ev.shiftKey || ev.altKey || !pos) return;
      if (e.target.type !== M.editor.MouseTargetType.CONTENT_TEXT || !editor.getSelection().isEmpty()) return;
      const w = model.getWordAtPosition(pos);
      if (!w || /^[A-Z_]/.test(w.word) || real(pos.lineNumber - 1) === null) return;
      const d = await view.definition(pos.lineNumber - 1, pos.column - 1).catch(() => null);
      if (!d || d.builtin) return;
      const r = d.range;
      if (d.file === file && r.start.line === real(pos.lineNumber - 1) && r.start.character <= pos.column - 1 && pos.column - 1 <= r.end.character) return;
      goTo(d.file, d.line, r, { ...here(), line: numbers[pos.lineNumber - 1] });
    });
    return editor;
  }
}

// --------------------------------------------------------- names in the text
// The code written in the text (<code>…</code>) is too short to be checked by the
// language server; when it starts with a name declared in the sources
// (data/decls.json, made by tools/extract.mjs: symb, data, typeabbrev, pred, func,
// declared in one file only), pointing at it shows the declaration, its comment
// and a link to it in the full code of its file.
async function namesInText() {
  const decls = await fetch('data/decls.json').then(r => r.json()).catch(() => ({}));
  for (const c of $$('section.chapter code')) {
    if (c.closest('pre, .runner, .examples, a')) continue;
    const m = /^\(?([a-z][A-Za-z0-9_.'?-]*[A-Za-z0-9_'?]|[a-z]|&&|\|\||-->|<-->)\)?(?=\s|$|\()/.exec(c.textContent.trim());
    if (m && decls[m[1]]) { c.classList.add('named'); c.dataset.name = m[1]; }
  }
  const tip = document.createElement('div');
  tip.className = 'name-tip'; tip.hidden = true; tip.setAttribute('role', 'tooltip');
  document.body.append(tip);
  let timer = null, current = null;
  const hide = () => { clearTimeout(timer); timer = setTimeout(() => { tip.hidden = true; current = null; }, 250); };
  const show = c => {
    clearTimeout(timer);
    if (current === c) return;
    current = c;
    const d = decls[c.dataset.name];
    tip.innerHTML = `<pre>${highlight(d.sig)}</pre>${d.doc ? `<p>${esc(d.doc)}</p>` : ''}` +
      `<p class="where">Declared in <a href="#code/${d.file}/${d.line}">${d.file}, line ${d.line}</a></p>`;
    $('a', tip).onclick = e => { e.preventDefault(); tip.hidden = true; current = null; goTo(d.file, d.line, null, { excerpt: true, text: true, el: c, file: d.file, line: d.line }); };
    tip.hidden = false;
    const r = c.getBoundingClientRect(), w = tip.offsetWidth;
    tip.style.left = Math.max(8, Math.min(scrollX + r.left, scrollX + document.documentElement.clientWidth - w - 8)) + 'px';
    tip.style.top = scrollY + r.bottom + 6 + 'px';
  };
  document.addEventListener('mouseover', e => {
    const c = e.target.closest?.('code.named');
    if (c) show(c);
    else if (e.target.closest?.('.name-tip')) clearTimeout(timer);
    else if (current) hide();
  });
}

// ------------------------------------------------------------------- TOC
function toc() {
  const links = $$('nav.toc a[href^="#"]');
  const map = new Map(links.map(a => [a.getAttribute('href').slice(1), a]));
  const io = new IntersectionObserver(es => {
    for (const e of es) if (e.isIntersecting) { links.forEach(a => a.classList.remove('active')); map.get(e.target.id)?.classList.add('active'); }
  }, { rootMargin: '-30% 0px -60% 0px' });
  for (const id of map.keys()) { const s = document.getElementById(id); if (s) io.observe(s); }
  // narrow screens: the button opens and closes the contents drawer; a click on a link closes it
  const btn = $(".toc-button");
  const setOpen = o => { document.body.classList.toggle("toc-open", o); btn?.setAttribute("aria-expanded", String(o)); };
  btn?.addEventListener("click", () => setOpen(!document.body.classList.contains("toc-open")));
  links.forEach(a => a.addEventListener("click", () => setOpen(false)));
}

// ------------------------------------------------------------------ boot
$$('pre.elpi[data-src]').forEach(excerpt);
buildTrees();
for (const f of $$('figure.stepper')) stepper(f);
const hero = $('.hero-art');
if (hero) stepper(hero, { auto: true, loop: true, delay: 2200, capEl: $('.cap', hero), dim: true });
$$('.runner').forEach(makeRunner);
$$('.examples').forEach(examples);
$$('details.src').forEach(source);
toc();
namesInText();
// an address #code/FILE/LINE shows that line of the full code of FILE
{ const p = codePlace(location.hash); if (p && sources.has(p.file)) { history.replaceState({ code: p }, ''); show(p.file, p.line); } }
