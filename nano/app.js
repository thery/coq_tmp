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
//  - Galleries (<div class="gallery" data-gallery="ID">) list the problems of
//    data/galleries.json: query, answer, mark, time, one under the other.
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
const isRed = t => t.startsWith('>') || Number(t) > RED_NATIVE_S;
const nativeText = t => t.startsWith('>') ? `no answer natively within ${t.slice(1)} s` : `${Number(t).toFixed(2)} s natively`;
function galleryQuery(p) { return `run "${p.name}" Formula Answer Connections`; }
async function makeGallery(div, data) {
  const g = data[div.dataset.gallery];
  const items = [];
  const list = h('ol', { class: 'glist' });
  for (const p of g.problems) {
    const red = isRed(p.native);
    const res = h('div', { class: 'gres' });
    const run = h('button', { class: 'run small', type: 'button' }, red ? 'Run anyway' : 'Run');
    const li = h('li', { class: 'gitem' + (red ? ' red' : ''), 'data-name': p.name },
      h('div', { class: 'gq' }, h('code', {}, galleryQuery(p)), ' ', run),
      h('div', { class: 'gexp' }, `expected: ${p.expect === 'valid' ? 'proved' : 'no proof'}` +
        (red ? ` · ${nativeText(p.native)}: not in Run all` : '')),
      res);
    const go = async () => {
      run.disabled = true;
      res.replaceChildren(h('div', { class: 'mark wait' }, 'running…'));
      const r = await elpiRun(g.main, `${galleryQuery(p)}, judge "${p.name}" Answer`, red ? RED_GUARD_S : GUARD_S);
      res.replaceChildren();
      if (r.stopped) res.append(h('div', { class: 'mark stop' }, r.stopped === 'guard'
        ? `stopped by the page's time guard after ${(r.ms / 1000).toFixed(0)} s (no answer)` : 'stopped'));
      else if (r.ok) {
        res.append(showBindings(r.bindings));
        res.append(r.verdict === 'correct'
          ? h('div', { class: 'mark good' }, `✓ succeeds, the answer is correct  (${(r.ms / 1000).toFixed(2)} s)`)
          : h('div', { class: 'mark bad' }, `✗ wrong answer, expected ${p.expect === 'valid' ? 'proved' : 'no proof'}  (${(r.ms / 1000).toFixed(2)} s)`));
      } else res.append(h('div', { class: 'mark bad' }, `✗ fails  (${(r.ms / 1000).toFixed(2)} s)`), r.msg ? h('pre', { class: 'msg' }, r.msg) : null);
      li.dataset.state = r.stopped ? 'stopped' : r.ok && r.verdict === 'correct' ? 'correct' : 'wrong';
      run.disabled = false;
      return li.dataset.state;
    };
    run.addEventListener('click', go);
    items.push({ p, red, go });
    list.append(li);
  }
  const summary = h('span', { class: 'gsum' });
  const all = h('button', { class: 'run', type: 'button' }, 'Run all');
  all.addEventListener('click', async () => {
    all.disabled = true;
    const todo = items.filter(i => !i.red);
    let ok = 0, n = 0;
    for (const i of todo) { if ((await i.go()) === 'correct') ok++; n++; summary.textContent = `${ok} of ${n} correct (${todo.length} run, ${items.length - todo.length} red left out)`; }
    all.disabled = false;
    div.dataset.done = 'yes';
  });
  div.append(h('div', { class: 'bar' }, h('span', { class: 'file' }, g.main), all, h('button', { class: 'stop', type: 'button', onclick: stopCurrent }, 'Stop'), summary), list);
  div.runAll = () => all.click();
}

// ------------------------------------------------------------------- start
startWorker();
fillExcerpts();
for (const sc of $$('script.pipeline')) sc.insertAdjacentHTML('afterend', pipelineFigure(JSON.parse(sc.textContent)));
for (const div of $$('.runner')) makeBox(div);
// the boxes with drawings run at once, so that the drawings are there
ready.then(() => { for (const div of $$(".runner[data-auto]")) div.runBox(); });
fetch('data/galleries.json').then(r => r.json()).then(data => { for (const div of $$('.gallery')) makeGallery(div, data); document.body.dataset.galleries = 'ready'; });
