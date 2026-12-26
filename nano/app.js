// app.js: the page's behaviour.
//  - Elpi runs in a Web Worker (worker.js); one query at a time, in order.
//    Each query has a time guard (GUARD_S seconds; RED_GUARD_S for the red
//    examples run anyway): past it the worker is stopped and restarted and
//    the query is reported as stopped, not as failed.
//  - Excerpts (<pre class="code" data-src="FILE:RANGES">) are filled from
//    data/excerpts.json, with their line numbers.
//  - Boxes (<div class="runner" data-main="FILE"><textarea>QUERY</textarea>)
//    get Run and Stop buttons and show the values of the query's variables,
//    then what the run printed. data-expect: a regular expression that the
//    tests (not the page) match against that text (resultText).
//  - Galleries (<div class="gallery" data-gallery="ID">) show the problems of
//    data/galleries.json one at a time, chosen in a list (query, answer, mark).
//  - A box whose query binds Draw (the query `draw F Draw`) shows, instead of
//    that value, the drawings of draw.js built from it; the pipeline figure
//    is built from its JSON in the page.
import { proofFigure, pipelineFigure } from './draw.js';
const GUARD_S = 60, RED_GUARD_S = 600, RED_NATIVE_S = 5;
const useJs = new URLSearchParams(location.search).has('js');
// warm-up: once Elpi has started, the worker compiles the page's programs (no
// query is run), so that the reader's first Run does not wait for that;
// ?nowarm leaves it out (to measure its effect, README)
const WARM = ['demo-nano.elpi', 'demo-nanoi.elpi', 'demo-rocq.elpi'];
const warm = !new URLSearchParams(location.search).has('nowarm');
const $ = (sel, el = document) => el.querySelector(sel);
const $$ = (sel, el = document) => [...el.querySelectorAll(sel)];
const h = (tag, attrs = {}, ...kids) => {
  const e = document.createElement(tag);
  for (const [k, v] of Object.entries(attrs)) {
    if (k === 'class') e.className = v; else if (k.startsWith('on')) e.addEventListener(k.slice(2), v); else e.setAttribute(k, v);
  }
  for (const k of kids.flat()) if (k != null) e.append(k);
  return e;
};

// ------------------------------------------------------------------ worker
let worker = null, ready = null, nextId = 1, backend = '';
const pending = new Map();
const queue = [];
let busy = false;

function startWorker() {
  worker = new Worker('worker.js' + (useJs ? '?js' : ''));
  ready = new Promise((res, rej) => {
    worker.onmessage = ev => {
      const d = ev.data;
      if ('warm' in d) { window.warmMs = d.ms; return; }   // read by the measurement (README)
      if ('ready' in d) {
        if (d.ready) { backend = d.backend; setStatus(`Elpi ready (${d.backend === 'wasm' ? 'WebAssembly' : 'JavaScript'} build, started in ${(d.ms / 1000).toFixed(1)} s)`, 'ok'); if (warm) worker.postMessage({ warm: WARM }); res(); }
        else { setStatus('Elpi did not start: ' + d.error, 'bad'); rej(new Error(d.error)); }
        return;
      }
      const p = pending.get(d.id);
      if (p) { pending.delete(d.id); p.resolve(d); }
    };
  });
}
function setStatus(text, kind) {
  for (const s of $$('.elpi-status')) { s.textContent = text; s.dataset.kind = kind; }
}

// [elpiRun main goal guard] -> result; queued, one at a time
function elpiRun(main, goal, guard = GUARD_S) {
  return new Promise(resolve => { queue.push({ main, goal, guard, resolve }); pump(); });
}
let current = null;
async function pump() {
  if (busy || !queue.length) return;
  busy = true;
  const job = queue.shift();
  current = job;
  try { await ready; } catch (e) { job.resolve({ ok: false, msg: String(e.message || e), bindings: [], out: '', ms: 0 }); busy = false; current = null; pump(); return; }
  const id = nextId++;
  const t0 = performance.now();
  const r = await new Promise(resolve => {
    pending.set(id, { resolve });
    job.stop = why => { pending.delete(id); worker.terminate(); startWorker(); resolve({ ok: false, stopped: why, bindings: [], out: '', msg: '', ms: performance.now() - t0 }); };
    job.timer = setTimeout(() => job.stop('guard'), job.guard * 1000);
    worker.postMessage({ id, main: job.main, goal: job.goal });
  });
  clearTimeout(job.timer);
  busy = false; current = null;
  job.resolve(r);
  pump();
}
function stopCurrent() { if (current?.stop) current.stop('button'); }

// ---------------------------------------------------------------- excerpts
const hlElpi = s => esc(s)
  .replace(/(%.*)$/, '<span class="c">$1</span>')
  .replace(/^(\s*)(pred|func|symb|data|type|kind|typeabbrev|accumulate|namespace|shorten|:index|:nooc|:name|:untyped)\b/, '$1<span class="k">$2</span>');
const hlProlog = s => esc(s).replace(/(%.*)$/, '<span class="c">$1</span>');
const hlRocq = s => esc(s).replace(/(\(\*.*?\*\)|\(\*.*$|^.*\*\))/g, '<span class="c">$1</span>')
  .replace(/\b(Theorem|Corollary|Lemma|Proof|Qed|forall|exists|fun|Definition|Fixpoint|Inductive)\b/g, '<span class="k">$1</span>');
function esc(s) { return s.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;'); }

async function fillExcerpts() {
  const data = await (await fetch('data/excerpts.json')).json();
  for (const pre of $$('pre.code[data-src]')) {
    const src = pre.dataset.src, lines = data[src];
    if (!lines) { pre.textContent = `(no excerpt ${src})`; continue; }
    const file = src.replace(/:.*/, '');
    const hl = /\.pl$/.test(file) ? hlProlog : /\.v$/.test(file) ? hlRocq : hlElpi;
    pre.innerHTML = lines.map(([n, t]) => `<span class="line"><span class="ln">${n || ''}</span><span class="tx">${n ? hl(t) : '<span class="c">' + t + '</span>'}</span></span>`).join('');
    const where = file.replace(/^elpi\//, '').replace(/^otten\//, "Otten's ").replace(/^meson\//, 'meson/');
    const cap = h('div', { class: 'excerpt-cap' }, where + ', lines ' + src.replace(/^.*:/, '').replace(/,/g, ', '));
    if (/^elpi\//.test(file)) cap.append(' · ', h('a', { href: file, target: '_blank' }, 'whole file'));
    pre.before(cap);
  }
}

// ------------------------------------------------------------------ boxes
// [resultText r]: the values (X = value, one per line), then what was printed
export const resultText = r => r.bindings.map(([x, v]) => `${x} = ${v}`).join("\n") + "\n" + (r.out || "");
window.resultText = resultText;
// the values of the variables, one per line; a long or multi-line value in
// a scrolling block
function showBindings(bs) {
  return h('div', { class: 'bindings' }, bs.map(([x, v]) =>
    /\n/.test(v) || v.length > 100
      ? h('div', { class: 'binding' }, h('span', { class: 'var' }, x + ' ='), h('pre', { class: 'value long' }, v))
      : h('div', { class: 'binding' }, h('span', { class: 'var' }, x + ' ='), ' ', h('code', { class: 'value' }, v))));
}
// r.goal: the query run; a box whose query has a fixed figure in the text
// (data/figures.json) does not draw it again
function showResult(panel, r) {
  panel.replaceChildren();
  const t = `${(r.ms / 1000).toFixed(2)} s, in your browser`;
  if (r.stopped) panel.append(h('div', { class: 'mark stop' }, r.stopped === 'guard'
    ? `stopped by the page after ${(r.ms / 1000).toFixed(0)} s (the page's time guard; the query did not finish)`
    : 'stopped'));
  else if (r.ok) {
    const d = r.bindings.find(([x]) => x === 'Draw');
    panel.append(showBindings(r.bindings.filter(([x]) => x !== 'Draw')), h('div', { class: 'mark good' }, `✓ succeeds  (${t})`));
    if (d && FIGS?.[r.goal]) panel.append(h('div', { class: 'outlabel' }, 'Draw: the drawing is the figure above this box.'));
    else if (d) {
      const box = panel.closest('.runner');
      const fig = proofFigure(JSON.parse(d[1]), box.dataset.main.includes('nanoi') ? 'nanoi' : 'nano', box.dataset.focus);
      panel.append(fig, h('details', { class: 'drawdata' }, h('summary', {}, 'Draw = the data of the drawing (JSON)'), h('pre', { class: 'value long' }, d[1])));
    }
  }
  else panel.append(h('div', { class: 'mark bad' }, `✗ fails  (${t})`), r.msg ? h('pre', { class: 'msg' }, r.msg) : null);
  if (r.out && r.out.trim()) panel.append(h('div', { class: 'outlabel' }, 'printed:'), h('pre', { class: 'out' }, r.out));
  if (r.err && r.err.trim()) panel.append(h('pre', { class: 'err' }, r.err));
}
function makeBox(div) {
  const ta = $('textarea', div), main = div.dataset.main;
  // as many rows as the query takes, wrapped lines included
  const fit = () => { ta.style.height = 'auto'; ta.style.height = ta.scrollHeight + 2 + 'px'; };
  ta.rows = 1; ta.addEventListener('input', fit); requestAnimationFrame(fit);
  addEventListener('resize', fit);
  ta.spellcheck = false;
  const panel = h('div', { class: 'result' });
  const run = h('button', { class: 'run', type: 'button' }, 'Run');
  const stop = h('button', { class: 'stop', type: 'button', hidden: '' }, 'Stop');   // shown only while the query runs
  const go = async () => {
    run.disabled = true; stop.hidden = false;
    panel.replaceChildren(h('div', { class: 'mark wait' }, busy ? 'waiting for the query before it' : 'running'));
    const r = await elpiRun(main, ta.value);
    r.goal = ta.value.trim().replace(/\.$/, '');
    showResult(panel, r);
    div.lastResult = r;   // read by test/browser.mjs
    run.disabled = false; stop.hidden = true;
  };
  run.addEventListener('click', go);
  stop.addEventListener('click', stopCurrent);
  ta.addEventListener('keydown', e => { if (e.key === 'Enter' && (e.ctrlKey || e.metaKey)) { e.preventDefault(); go(); } });
  div.append(h('div', { class: 'bar' }, h('span', { class: 'file' }, main), run, stop), panel);
  div.runBox = go;
}

// -------------------------------------------------------------- galleries
// A gallery shows one problem at a time, the current one, chosen in a
// pull-down list of all of them (or with Previous and Next, disabled at the
// ends). Each entry of the list is the problem's number, name and formula
// (the part that changes from one query to the next), in full: the list is
// built here, its entries wrap (a <select> would cut a long formula). Above
// the current problem, its place and name ("Example 12 / 58: p12"). Then the
// problem appears once: a line saying what running it shows, one
// box with its query (it can be edited) and a Run button, and one answer
// area, empty until Run: nothing runs by itself and no answer is shown
// before. Run computes the answer in the browser: the values of the
// variables (but Formula, already in the list's entry), then the mark in
// words; then one or two sentences (p.note: what the formula says, which
// steps the proof uses) appear under the label, in place of that line.
// What all the problems share (the query's form, the kinds of answers) is
// said once, in the page, above the galleries. A query changed by the reader
// is run as it is, without the comparison with the expected answer. Stop is shown only while
// a query runs. Run all runs every problem but the red ones; the entries of
// the list then start with their mark (✓ or ✗), and a summary is shown. The
// address #ex/GALLERY/NAME shows a problem (it becomes the page's address
// when the reader chooses one).
const isRed = t => t.startsWith('>') || Number(t) > RED_NATIVE_S;
const nativeText = t => t.startsWith('>') ? `no answer natively within ${t.slice(1)} s` : `${Number(t).toFixed(2)} s natively`;
const secsText = ms => `${(ms / 1000).toFixed(2)} s`;
function galleryQuery(p) { return `run "${p.name}" Formula Answer Connections`; }
const galleries = new Map();   // gallery id -> choose(name): shows that problem
function makeGallery(div, data) {
  const id = div.dataset.gallery, g = data[id], n = g.problems.length;
  // per problem: red, its last live result (null: not run here), running, and its entry in the list
  const items = g.problems.map((p, i) => ({ p, i, red: isRed(p.native), result: null, running: false,
    opt: h('li', { class: 'gopt', role: 'option', 'data-name': p.name, 'data-i': String(i) }) }));
  const list = h('ul', { class: 'glistbox', role: 'listbox', 'aria-label': 'The problems of the gallery', hidden: '' }, items.map(it => it.opt));
  const sel = h('button', { class: 'gsel', type: 'button', 'aria-haspopup': 'listbox', 'aria-expanded': 'false', title: 'Choose a problem' });
  const prev = h('button', { class: 'stop gprev', type: 'button', 'aria-label': 'Previous problem' }, '‹ Previous');
  const next = h('button', { class: 'stop gnext', type: 'button', 'aria-label': 'Next problem' }, 'Next ›');
  const pos = h('div', { class: 'gpos' });
  const note = h('p', { class: 'gnote' }), nudge = h('p', { class: 'nudge gnudge' });
  const prover = div.dataset.prover;
  const ta = h('textarea', { class: 'gta', 'aria-label': 'The query of the problem', spellcheck: 'false' });
  const fit = () => { ta.style.height = 'auto'; ta.style.height = ta.scrollHeight + 2 + 'px'; };
  ta.rows = 1; ta.addEventListener('input', fit); addEventListener('resize', fit);
  const run = h('button', { class: 'run', type: 'button' });
  const stop = h('button', { class: 'stop', type: 'button', hidden: '', onclick: stopCurrent }, 'Stop');
  const exp = h('div', { class: 'gexp' });
  const res = h('div', { class: 'gres' });
  const cur = h('div', { class: 'gitem' }, ta, h('div', { class: 'bar' }, run, stop), exp, res);
  let at = 0, edited = null;   // edited: the run of a changed query, shown in the answer area
  // the text of the entry of problem IT: its mark (running, ✓, ✗), number, name, formula; a red one its native time
  const entry = it => {
    const s = it.result?.state;
    return `${it.running ? '(running) ' : s === 'correct' ? '✓ ' : s ? '✗ ' : ''}${it.i + 1}. ${it.p.name}: ${it.p.formula}` +
      (it.red ? ` (${nativeText(it.p.native)})` : '');
  };
  function label(it) {
    const s = it.result?.state;
    it.opt.dataset.state = it.running ? 'running' : s || '';
    it.opt.className = 'gopt' + (it.red ? ' red' : '') + (s === 'correct' ? ' pass' : s ? ' fail' : '') + (it.i === at ? ' cur' : '');
    it.opt.setAttribute('aria-selected', String(it.i === at));
    it.opt.textContent = entry(it);
    if (it.i === at) sel.textContent = entry(it);
  }
  const open = o => { list.hidden = !o; sel.setAttribute('aria-expanded', String(o)); if (o) items[at].opt.scrollIntoView({ block: 'nearest' }); };
  // the answer of the gallery's query R (live or recorded) as nodes: the values, then the mark
  function answerView(p, r, when) {
    const t = `(${secsText(r.ms)}${when})`;
    if (r.stopped) return [h('div', { class: 'mark stop' }, r.stopped === 'guard'
      ? `stopped by the page's time guard after ${(r.ms / 1000).toFixed(0)} s (no answer)` : 'stopped')];
    if (r.ok) return [showBindings(r.bindings.filter(([x]) => x !== 'Formula')), r.verdict === 'correct'
      ? h('div', { class: 'mark good' }, `✓ succeeds, the answer is correct  ${t}`)
      : h('div', { class: 'mark bad' }, `✗ wrong answer, expected ${p.expect === 'valid' ? 'proved' : 'no proof'}  ${t}`)];
    return [h('div', { class: 'mark bad' }, `✗ fails  ${t}`), ...(r.msg ? [h('pre', { class: 'msg' }, r.msg)] : [])];
  }
  // the answer area of the current problem: running, the live answer, or nothing
  function answer() {
    const it = items[at], { p } = it;
    if (it.running || edited?.running) return [h('div', { class: 'mark wait' }, busy ? 'waiting for the query before it' : 'running')];
    if (edited) { const e = h('div'); showResult(e, { ...edited.r, bindings: edited.r.bindings.filter(([x]) => x !== 'Draw') }); return [h('div', { class: 'grec' }, 'Your query, run in your browser (not compared with the expected answer):'), ...e.childNodes]; }
    if (it.result) return it.result.view;
    return [];
  }
  // the current problem: place and name, note, query, what is expected, its answer
  function show() {
    const it = items[at], { p, red } = it;
    items.forEach(label);
    prev.disabled = at === 0; next.disabled = at === n - 1;
    sel.classList.toggle('red', red);
    pos.textContent = `Example ${at + 1} / ${n}: ${p.name}`;
    // before a run: the line saying what running it shows; after it: the note
    note.textContent = p.note; note.hidden = !it.result;
    nudge.textContent = red ? `Running it shows whether ${prover} finds a proof; natively: ${nativeText(p.native)}, so the page waits up to 10 minutes.`
      : `Running it shows whether ${prover} finds a proof.`;
    nudge.hidden = !!it.result;
    cur.className = 'gitem' + (red ? ' red' : ''); cur.dataset.name = p.name;
    cur.dataset.state = it.running ? 'running' : it.result?.state || '';
    const running = it.running || !!edited?.running;
    run.textContent = red ? 'Run anyway' : 'Run'; run.disabled = running; stop.hidden = !running;
    exp.textContent = red ? `expected: ${p.expect === 'valid' ? 'proved' : 'no proof'} · ${nativeText(p.native)}: not in Run all` : '';
    exp.hidden = !red;
    res.replaceChildren(...answer());
  }
  // runs problem IT's gallery query (queued after the query in progress, if any); returns its state
  async function go(it) {
    if (it.running) return null;
    it.running = true; if (it.i === at) edited = null;
    label(it); if (it.i === at) show();
    const { p } = it;
    const r = await elpiRun(g.main, `${galleryQuery(p)}, judge "${p.name}" Answer`, it.red ? RED_GUARD_S : GUARD_S);
    const state = r.stopped ? 'stopped' : r.ok && r.verdict === 'correct' ? 'correct' : 'wrong';
    it.result = { state, view: answerView(p, r, ', in your browser') };
    it.running = false; label(it); if (it.i === at) show();
    return state;
  }
  // Run: the gallery's query as shown, or the query as the reader changed it
  run.addEventListener('click', async () => {
    const it = items[at], q = ta.value.trim().replace(/\.$/, '');
    if (q === galleryQuery(it.p)) return go(it);
    const e = edited = { running: true };
    show();
    e.r = await elpiRun(g.main, q, it.red ? RED_GUARD_S : GUARD_S);
    e.running = false;
    if (edited === e) show();
  });
  ta.addEventListener('keydown', e => { if (e.key === 'Enter' && (e.ctrlKey || e.metaKey)) { e.preventDefault(); run.click(); } });
  // shows problem I: its query in the box, its answer if it ran here
  function choose(i) {
    at = i; edited = null;
    ta.value = galleryQuery(items[i].p); requestAnimationFrame(fit);
    show();
  }
  const pick = i => { choose(i); history.replaceState(history.state, '', `#ex/${id}/${encodeURIComponent(items[i].p.name)}`); };
  // the list: opened and closed by its button (Escape or a click elsewhere closes it);
  // a click on an entry shows that problem; the arrow keys on the button go to the previous or next one
  sel.addEventListener('click', () => open(list.hidden));
  list.addEventListener('click', e => { const o = e.target.closest('.gopt'); if (o) { open(false); pick(Number(o.dataset.i)); sel.focus(); } });
  sel.addEventListener('keydown', e => {
    if (e.key === 'ArrowDown' && at < n - 1) { e.preventDefault(); pick(at + 1); }
    else if (e.key === 'ArrowUp' && at > 0) { e.preventDefault(); pick(at - 1); }
    else if (e.key === 'Escape') open(false);
  });
  document.addEventListener('click', e => { if (!list.hidden && !div.contains(e.target)) open(false); });
  prev.addEventListener('click', () => at > 0 && pick(at - 1));
  next.addEventListener('click', () => at < n - 1 && pick(at + 1));
  choose(0);
  galleries.set(id, name => { const i = items.findIndex(it => it.p.name === name); if (i >= 0) choose(i); return i >= 0; });
  const summary = h('span', { class: 'gsum' });
  const all = h('button', { class: 'run', type: 'button' }, 'Run all');
  const stopAll = h('button', { class: 'stop', type: 'button', hidden: '' }, 'Stop');
  let stopping = false;
  stopAll.addEventListener('click', () => { stopping = true; stopCurrent(); });
  all.addEventListener('click', async () => {
    all.disabled = true; stopAll.hidden = false; stopping = false;
    const todo = items.filter(i => !i.red);
    let ok = 0, k = 0;
    for (const it of todo) {
      if (stopping) break;
      if ((await go(it)) === 'correct') ok++;
      k++; summary.textContent = `${ok} of ${k} correct (${todo.length} to run, ${n - todo.length} red left out)`;
    }
    all.disabled = false; stopAll.hidden = true;
    div.dataset.done = 'yes';
  });
  div.append(h('div', { class: 'bar' }, h('span', { class: 'file' }, `${g.main}, ${n} problems`), all, stopAll, summary),
    h('div', { class: 'gpick' }, prev, sel, next), list, h('div', { class: 'gcur' }, pos, note, nudge, cur));
  div.runAll = () => all.click();
}

// ------------------------------------------------------------------- start
startWorker();
fillExcerpts();
for (const sc of $$('script.pipeline')) sc.insertAdjacentHTML('afterend', pipelineFigure(JSON.parse(sc.textContent)));
for (const div of $$('.runner')) makeBox(div);
// the boxes with drawings run at once, so that the drawings are there
// the fixed figures: drawn at load from data/figures.json (computed at build
// time by tools/figures.cjs, with the same Elpi code), before the line that
// says what running the box shows (p.nudge) and the box; nothing is run
let FIGS = null;
fetch('data/figures.json').then(r => r.json()).then(figs => {
  FIGS = figs;
  for (const div of $$('.runner[data-figure]')) {
    const q = $('textarea', div).value.trim().replace(/\.$/, ''), d = figs[q];
    if (!d) continue;
    const fig = proofFigure(d, div.dataset.main.includes('nanoi') ? 'nanoi' : 'nano', div.dataset.focus);
    fig.classList.add('fixed'); fig._draw = d;   // read by test/browser.mjs
    const before = div.previousElementSibling?.classList.contains('nudge') ? div.previousElementSibling : div;
    before.before(fig);
  }
  document.body.dataset.figures = 'ready';
});
fetch('data/galleries.json').then(r => r.json()).then(data => {
  for (const div of $$('.gallery')) makeGallery(div, data);
  document.body.dataset.galleries = 'ready';
  // an address #ex/GALLERY/NAME shows that problem of that gallery
  const m = /^#ex\/([^/]+)\/(.+)$/.exec(location.hash);
  if (m && galleries.get(m[1])?.(decodeURIComponent(m[2]))) $(`.gallery[data-gallery="${m[1]}"]`).scrollIntoView({ block: 'start' });
});
