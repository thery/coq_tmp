// worker.js: runs Elpi queries off the main thread. The page terminates the
// worker to stop a query (its time guard or the Stop button) and starts a
// new one. Messages in: {id, main, goal}; out: {ready, ms, backend} once,
// then {id, ...result}. worker.js?js starts Elpi's JavaScript build.
self.elpiApiUrl = new URL('elpi-webrunner/elpi-api.js', self.location.href).href;
importScripts('elpi-webrunner/elpi-api.js', 'runner.js');
const js = self.location.search.includes('js');
const get = f => fetch('elpi/' + f).then(r => { if (!r.ok) throw new Error('cannot load elpi/' + f); return r.text(); });
const t0 = performance.now();
const ready = NRunner.init(() => elpiApi.load(js ? { backend: 'js' } : {}), get).then(
  backend => postMessage({ ready: true, ms: performance.now() - t0, backend }),
  e => postMessage({ ready: false, error: String(e.message || e) }));
onmessage = async ev => {
  await ready;
  const { id, main, goal } = ev.data;
  try { postMessage({ id, ...NRunner.run(main, goal) }); }
  catch (e) { postMessage({ id, ok: false, out: '', err: '', msg: String(e.message || e), bindings: [], verdict: null, ms: 0 }); }
};
