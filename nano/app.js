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
      if ('ready' in d) {
        if (d.ready) { backend = d.backend; setStatus(`Elpi ready (${d.backend === 'wasm' ? 'WebAssembly' : 'JavaScript'} build, started in ${(d.ms / 1000).toFixed(1)} s)`, 'ok'); res(); }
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
function showResult(panel, r) {
  panel.replaceChildren();
  const t = `${(r.ms / 1000).toFixed(2)} s`;
  if (r.stopped) panel.append(h('div', { class: 'mark stop' }, r.stopped === 'guard'
    ? `stopped by the page after ${(r.ms / 1000).toFixed(0)} s (the page's time guard; the query did not finish)`
    : 'stopped'));
  else if (r.ok) {
    const d = r.bindings.find(([x]) => x === 'Draw');
    panel.append(h('div', { class: 'mark good' }, `✓ succeeds  (${t})`), showBindings(r.bindings.filter(([x]) => x !== 'Draw')));
    if (d) {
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
  const stop = h('button', { class: 'stop', type: 'button', disabled: '' }, 'Stop');
  const go = async () => {
    run.disabled = true; stop.disabled = false;
    panel.replaceChildren(h('div', { class: 'mark wait' }, busy ? 'waiting for the query before…' : 'running…'));
    const r = await elpiRun(main, ta.value);
    showResult(panel, r);
    div.lastResult = r;   // read by test/browser.mjs
    run.disabled = false; stop.disabled = true;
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
// ends). Above it, its place and name ("Example 12 / 58: p12"); then its
// query, whole, with its Run button; once it has run, the values of its
// variables (the answer), then the mark in words. Choosing a problem runs it
// (a red one: only with its "Run anyway" button); a problem that has already
// run shows its last result. Run all runs every problem but the red ones; the
// entries of the list then start with their mark (✓ or ✗), and a summary is
// shown. The address #ex/GALLERY/NAME shows a problem (it becomes the page's
// address when the reader chooses one).
const isRed = t => t.startsWith('>') || Number(t) > RED_NATIVE_S;
const nativeText = t => t.startsWith('>') ? `no answer natively within ${t.slice(1)} s` : `${Number(t).toFixed(2)} s natively`;
function galleryQuery(p) { return `run "${p.name}" Formula Answer Connections`; }
const galleries = new Map();   // gallery id -> choose(name): shows that problem
function makeGallery(div, data) {
  const id = div.dataset.gallery, g = data[id], n = g.problems.length;
  // per problem: red, its last result (null: not run), running, and its entry in the list
  const items = g.problems.map((p, i) => ({ p, i, red: isRed(p.native), result: null, running: false,
    opt: h('option', { value: String(i), 'data-name': p.name }) }));
  const sel = h('select', { class: 'gsel', 'aria-label': 'The problem shown' }, items.map(it => it.opt));
  const prev = h('button', { class: 'stop gprev', type: 'button', 'aria-label': 'Previous problem' }, '‹ Previous');
  const next = h('button', { class: 'stop gnext', type: 'button', 'aria-label': 'Next problem' }, 'Next ›');
  const pos = h('div', { class: 'gpos' });
  const code = h('code', {});
  const run = h('button', { class: 'run small', type: 'button' });
  const exp = h('div', { class: 'gexp' });
  const res = h('div', { class: 'gres' });
  const cur = h('div', { class: 'gitem' }, h('div', { class: 'gq' }, code, ' ', run), exp, res);
  let at = 0;
  // the entry of problem IT in the list: its mark (… while it runs), number, name; a red one its native time
  function label(it) {
    const s = it.result?.state;
    it.opt.dataset.state = it.running ? 'running' : s || '';
    it.opt.className = (it.red ? 'red' : '') + (s === 'correct' ? ' pass' : s ? ' fail' : '');
    it.opt.textContent = `${it.running ? '… ' : s === 'correct' ? '✓ ' : s ? '✗ ' : ''}${it.i + 1}. ${it.p.name}` +
      (it.red ? ` (${nativeText(it.p.native)})` : '');
  }
  // the current problem: place and name, query, what is expected, its last result
  function show() {
    const it = items[at], { p, red } = it;
    sel.value = String(at); prev.disabled = at === 0; next.disabled = at === n - 1;
    sel.classList.toggle('red', red);
    pos.textContent = `Example ${at + 1} / ${n}: ${p.name}`;
    cur.className = 'gitem' + (red ? ' red' : ''); cur.dataset.name = p.name;
    cur.dataset.state = it.running ? 'running' : it.result?.state || '';
    code.textContent = galleryQuery(p);
    run.textContent = red ? 'Run anyway' : 'Run'; run.disabled = it.running;
    exp.textContent = `expected: ${p.expect === 'valid' ? 'proved' : 'no proof'}` + (red ? ` · ${nativeText(p.native)}: not in Run all` : '');
    res.replaceChildren(...(it.running ? [h('div', { class: 'mark wait' }, busy ? 'waiting for the query before…' : 'running…')] : it.result ? it.result.view : []));
  }
  // runs problem IT (queued after the query in progress, if any); returns its state
  async function go(it) {
    if (it.running) return null;
    it.running = true; label(it); if (it.i === at) show();
    const { p } = it;
    const r = await elpiRun(g.main, `${galleryQuery(p)}, judge "${p.name}" Answer`, it.red ? RED_GUARD_S : GUARD_S);
    const t = `(${(r.ms / 1000).toFixed(2)} s)`, view = [];
    if (r.stopped) view.push(h('div', { class: 'mark stop' }, r.stopped === 'guard'
      ? `stopped by the page's time guard after ${(r.ms / 1000).toFixed(0)} s (no answer)` : 'stopped'));
    else if (r.ok) view.push(showBindings(r.bindings), r.verdict === 'correct'
      ? h('div', { class: 'mark good' }, `✓ succeeds, the answer is correct  ${t}`)
      : h('div', { class: 'mark bad' }, `✗ wrong answer, expected ${p.expect === 'valid' ? 'proved' : 'no proof'}  ${t}`));
    else { view.push(h('div', { class: 'mark bad' }, `✗ fails  ${t}`)); if (r.msg) view.push(h('pre', { class: 'msg' }, r.msg)); }
    const state = r.stopped ? 'stopped' : r.ok && r.verdict === 'correct' ? 'correct' : 'wrong';
    it.result = { state, view };
    it.running = false; label(it); if (it.i === at) show();
    return state;
  }
  run.addEventListener('click', () => go(items[at]));
  // shows problem I and runs it if it has not run yet (not a red one)
  function choose(i) {
    at = i; show();
    const it = items[i];
    if (!it.result && !it.running && !it.red) go(it);
  }
  const pick = i => { choose(i); history.replaceState(history.state, '', `#ex/${id}/${encodeURIComponent(items[i].p.name)}`); };
  sel.addEventListener('change', () => pick(Number(sel.value)));
  prev.addEventListener('click', () => at > 0 && pick(at - 1));
  next.addEventListener('click', () => at < n - 1 && pick(at + 1));
  items.forEach(label);
  show();   // the first problem, not run until the reader asks
  galleries.set(id, name => { const i = items.findIndex(it => it.p.name === name); if (i >= 0) choose(i); return i >= 0; });
  const summary = h('span', { class: 'gsum' });
  const all = h('button', { class: 'run', type: 'button' }, 'Run all');
  all.addEventListener('click', async () => {
    all.disabled = true;
    const todo = items.filter(i => !i.red);
    let ok = 0, k = 0;
    for (const it of todo) { if ((await go(it)) === 'correct') ok++; k++; summary.textContent = `${ok} of ${k} correct (${todo.length} run, ${n - todo.length} red left out)`; }
    all.disabled = false;
    div.dataset.done = 'yes';
  });
  div.append(h('div', { class: 'bar' }, h('span', { class: 'file' }, g.main), all, h('button', { class: 'stop', type: 'button', onclick: stopCurrent }, 'Stop'), summary),
    h('div', { class: 'gpick' }, prev, sel, next), h('div', { class: 'gcur' }, pos, cur));
  div.runAll = () => all.click();
}

// ------------------------------------------------------------------- start
startWorker();
fillExcerpts();
for (const sc of $$('script.pipeline')) sc.insertAdjacentHTML('afterend', pipelineFigure(JSON.parse(sc.textContent)));
for (const div of $$('.runner')) makeBox(div);
// the boxes with drawings run at once, so that the drawings are there
ready.then(() => { for (const div of $$(".runner[data-auto]")) div.runBox(); });
fetch('data/galleries.json').then(r => r.json()).then(data => {
  for (const div of $$('.gallery')) makeGallery(div, data);
  document.body.dataset.galleries = 'ready';
  // an address #ex/GALLERY/NAME shows that problem of that gallery
  const m = /^#ex\/([^/]+)\/(.+)$/.exec(location.hash);
  if (m && galleries.get(m[1])?.(decodeURIComponent(m[2]))) $(`.gallery[data-gallery="${m[1]}"]`).scrollIntoView({ block: 'start' });
});
