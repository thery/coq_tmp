// app.js: the page. Elpi runs in a Web Worker (worker.js); a query that takes
// longer than the time limit, or the Stop button, terminates the worker, and a
// fresh one is started (it reloads the Elpi files, about a second).
import { highlight, withLines } from './hl.js';
import { buildTrees, stepper } from './draw.js';

const $ = (s, el = document) => el.querySelector(s);
const $$ = (s, el = document) => [...el.querySelectorAll(s)];
const LIMIT = 30000;                         // ms per query
const esc = s => String(s).replace(/[&<>]/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;' }[c]));

// ------------------------------------------------------------------ theme
const root = document.documentElement;
const saved = localStorage.getItem('theme');
if (saved) root.dataset.theme = saved;
else if (matchMedia('(prefers-color-scheme: dark)').matches) root.dataset.theme = 'dark';
$('#theme').onclick = () => {
  root.dataset.theme = root.dataset.theme === 'dark' ? 'light' : 'dark';
  localStorage.setItem('theme', root.dataset.theme);
};

// ----------------------------------------------------------------- worker
const statusEls = $$('.elpi-status');
function setStatus(text, cls) {
  for (const el of statusEls) el.innerHTML = `<span class="dot ${cls}"></span>${text}`;
}
let worker, ready, nextId = 1, current = null;
const queue = [];
function startWorker() {
  worker = new Worker('worker.js');
  setStatus('Starting Elpi (WebAssembly)…', 'busy');
  ready = new Promise((res, rej) => {
    worker.onmessage = ev => {
      if (ev.data.ready) { setStatus(`Elpi ready in your browser (started in ${(ev.data.ms / 1000).toFixed(1)} s)`, 'ok'); res(); }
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
  current.timer = setTimeout(() => restart(`stopped after the time limit of ${LIMIT / 1000} s`), LIMIT);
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
function query(main, goal, onstart) {
  return new Promise(resolve => { queue.push({ id: nextId++, main, goal, resolve, onstart }); pump(); });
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
  else if (r.ok) { status = 'success'; cls = 'ok'; mark = check ? '✓ the expected result' : '✓ success'; }
  else { status = 'failure'; cls = 'no'; mark = check ? '✗ not the expected result' : 'no solution'; }
  let h = '';
  if (r.out) h += `<pre class="out">${esc(r.out.trimEnd())}</pre>`;
  if (!r.stopped && !r.msg && !r.ok && !check) h += `<div class="note">The query has no solution: Elpi tried every possibility.</div>`;
  if (r.answer) h += check ? `<details class="ansd"><summary>values of the goal's variables</summary><pre class="ans">${esc(r.answer.trimEnd())}</pre></details>`
                           : `<pre class="ans">${esc(r.answer.trimEnd())}</pre>`;
  if (r.msg && !r.stopped) h += `<pre class="msg">${esc(r.msg)}</pre>`;
  if (r.err && !r.ok) h += `<pre class="msg">${esc(r.err.trimEnd())}</pre>`;
  h += `<div class="head"><span class="chip ${cls}">${esc(mark)}</span>`;
  if (!r.stopped) h += `<span class="time">${r.ms < 1000 ? r.ms.toFixed(1) + ' ms' : (r.ms / 1000).toFixed(2) + ' s'}${r.loadMs > 5 ? ` · program compiled in ${(r.loadMs / 1000).toFixed(2)} s` : ''}</span>`;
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
  const unicode = main !== "intro.elpi" && !check;
  ta.spellcheck = false;
  ta.value = ta.value.trim();
  const fit = () => { ta.style.height = 'auto'; ta.style.height = ta.scrollHeight + 4 + 'px'; };
  const bar = document.createElement('div');
  bar.className = 'bar';
  bar.innerHTML = `<span class="pen" title="editable: change the query, then Run (or Ctrl+Enter)" aria-hidden="true">✎</span><span class="title">${el.dataset.title || 'Try it'}</span><span class="prog">${main}</span><span class="sp"></span>` +
    `<button class="btn stop" disabled><span class="sq"></span>Stop</button><button class="btn run"><span class="tri"></span>Run</button>`;
  el.prepend(bar);
  if (!ta.parentNode) el.append(ta);
  const box = document.createElement('div'); box.className = 'result'; el.append(box);
  const runB = $('.run', bar), stopB = $('.stop', bar);
  let busy = false;
  async function run() {
    if (busy) return null;
    busy = true; runB.disabled = true; stopB.disabled = false;
    box.innerHTML = `<div class="head"><span class="chip wait">waiting</span></div>`; box.classList.add('show');
    const r = await query(main, unicode ? `pp-unicode => (${ta.value})` : ta.value, () => { box.innerHTML = `<div class="head"><span class="chip wait">running…</span></div>`; });
    showResult(box, r, check);
    busy = false; runB.disabled = false; stopB.disabled = true;
    return r;
  }
  runB.onclick = run;
  stopB.onclick = () => { if (busy) restart('stopped'); };
  ta.addEventListener('keydown', e => { if (e.key === 'Enter' && (e.ctrlKey || e.metaKey)) { e.preventDefault(); run(); } });
  ta.addEventListener('input', fit);
  requestAnimationFrame(fit);
  return { run, set: g => { ta.value = g; fit(); }, ta };
}

// ------------------------------------------------------------- examples
let EXAMPLES;
async function examples(el) {
  EXAMPLES ??= await fetch('data/examples.json').then(r => r.json());
  const { main, examples: list } = EXAMPLES[el.dataset.file];
  el.innerHTML = `<div class="eh"><h4>All ${list.length} test examples</h4><span class="score"></span><span class="sp"></span>` +
    `<button class="iconbtn runall">Run all</button></div>` +
    `<p class="explain">${el.dataset.intro} Click an example to load it into the box below and run it. A mark under its output says whether the result is the expected one. The expected result is written in the query: it is the result of Harrison\'s programs, and where ours differs, the output says so.</p>` +
    `<div class="chips ${list.length <= 30 ? 'all' : ''}"></div>` +
    `<div class="runner" data-main="${main}" data-title="Example"><textarea></textarea></div>`;
  const chips = $('.chips', el), r = makeRunner($('.runner', el)), score = $('.score', el);
  r.set(list[0].goal);
  const bs = list.map((e, i) => {
    const b = document.createElement('button');
    b.className = 'ex'; b.textContent = e.name; b.title = e.goal;
    b.onclick = async () => { bs.forEach(x => x.classList.remove('sel')); b.classList.add('sel'); r.set(e.goal); mark(b, await r.run()); };
    chips.append(b);
    return b;
  });
  const mark = (b, res) => { if (!res) return; b.classList.remove('pass', 'fail'); b.classList.add(res.ok ? 'pass' : 'fail'); };
  let stopAll = false;
  const runAll = $('.runall', el);
  runAll.onclick = async () => {
    if (runAll.dataset.on) { stopAll = true; restart('stopped'); return; }
    runAll.dataset.on = 1; runAll.textContent = 'Stop'; stopAll = false;
    let pass = 0, done = 0;
    for (const [i, e] of list.entries()) {
      if (stopAll) break;
      bs[i].classList.add('running');
      const res = await query(main, e.goal);
      bs[i].classList.remove('running');
      if (res.stopped && stopAll) break;
      mark(bs[i], res); done++; if (res.ok) pass++;
      score.textContent = `${pass}/${done} passed`;
    }
    delete runAll.dataset.on; runAll.textContent = 'Run all';
  };
}

// --------------------------------------------------------------- sources
function source(el) {
  const f = el.dataset.file;
  el.innerHTML = `<summary>Full source <code>${f}</code><span class="meta">loading…</span></summary>`;
  let text;
  fetch('elpi/' + f).then(r => r.text()).then(t => {
    text = t;
    $('.meta', el).textContent = `${t.split('\n').length - 1} lines · click to ${el.open ? 'close' : 'open'}`;
    if (el.open) fill();
  });
  const fill = () => {
    if (!text || $('pre', el)) return;
    const pre = document.createElement('pre');
    pre.className = 'code lines';
    pre.innerHTML = withLines(highlight(text.replace(/\n$/, '')));
    el.append(pre);
  };
  el.addEventListener('toggle', () => { fill(); if (text) $('.meta', el).textContent = `${text.split('\n').length - 1} lines`; });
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
for (const pre of $$('pre.elpi')) { pre.innerHTML = highlight(pre.textContent.replace(/^\n|\n\s*$/g, '')); pre.classList.add('code'); }
buildTrees();
for (const f of $$('figure.stepper')) stepper(f);
const hero = $('.hero-art');
if (hero) stepper(hero, { auto: true, loop: true, delay: 2200, capEl: $('.cap', hero), dim: true });
$$('.runner').forEach(makeRunner);
$$('.examples').forEach(examples);
$$('details.src').forEach(source);
toc();
