// worker.js: runs Elpi queries off the main thread. The page terminates the
// worker to stop a query (time limit or Stop button) and starts a new one.
// Messages in: {id, main, goal}; out: {ready, ms} once, then {id, ...result}.
importScripts('elpijs.bc.wasm.js', 'runner.js');   // the wasm assets are fetched next to this file
const get = f => fetch('elpi/' + f).then(r => { if (!r.ok) throw new Error('cannot load elpi/' + f); return r.text(); });
const t0 = performance.now();
const ready = HRunner.init(get).then(() => postMessage({ ready: true, ms: performance.now() - t0 }),
                                     e => postMessage({ ready: false, error: String(e) }));
onmessage = async ev => {
  await ready;
  const { id, main, goal } = ev.data;
  try { postMessage({ id, ...HRunner.run(main, goal) }); }
  catch (e) { postMessage({ id, ok: false, out: '', err: '', msg: String(e.message || e), answer: '', ms: 0 }); }
};
