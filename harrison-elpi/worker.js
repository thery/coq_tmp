// worker.js: runs Elpi queries off the main thread. The page terminates the
// worker to stop a query (time limit or Stop button) and starts a new one.
// Messages in: {id, main, goal}; out: {ready, ms, backend} once, then {id, ...result}.
// {id, main, compile: true} only compiles main (a warm-up, so that the first Run is faster); out: {id, ok, ms}.
// Elpi is the API of the npm package elpi-webrunner (elpi-webrunner/elpi-api.js,
// WebAssembly inlined, or web_api.bc.js next to it when WebAssembly cannot be used).
self.elpiApiUrl = new URL('elpi-webrunner/elpi-api.js', self.location.href).href;
importScripts('elpi-webrunner/elpi-api.js', 'runner.js?v=a28440386e');
const get = f => fetch('elpi/' + f).then(r => { if (!r.ok) throw new Error('cannot load elpi/' + f); return r.text(); });
const t0 = performance.now();
const ready = HRunner.init(elpiApi.load, get).then(
  backend => postMessage({ ready: true, ms: performance.now() - t0, backend }),
  e => postMessage({ ready: false, error: String(e.message || e) }));
onmessage = async ev => {
  await ready;
  const { id, main, goal, compile } = ev.data;
  if (compile) { const t = performance.now(); try { HRunner.program(main); postMessage({ id, ok: true, ms: performance.now() - t }); } catch (e) { postMessage({ id, ok: false, msg: String(e.message || e), ms: 0 }); } return; }
  try { postMessage({ id, ...HRunner.judge(HRunner.run(main, goal)) }); }
  catch (e) { postMessage({ id, ok: false, out: '', err: '', msg: String(e.message || e), answer: '', ms: 0, bindings: [], verdict: null, correct: false }); }
};
