// runner.js: Elpi (wasm, globalThis.elpi) behind a tiny API, shared by the
// page's Web Worker (worker.js) and the Node test (test/run-all.cjs).
//   HRunner.init(getText)   loads every file of files.json into Elpi's file system
//   HRunner.run(main, goal) compiles main (once) and runs goal against it
//     -> {ok, out, err, msg, answer, ms, loadMs}
(function () {
  let E = null, progs = {};
  const now = () => performance.now();
  async function init(getText) {
    while (!globalThis.elpi) await new Promise(r => setTimeout(r, 5));
    E = globalThis.elpi;
    const files = JSON.parse(await getText('files.json'));
    const texts = await Promise.all(files.map(getText));
    files.forEach((f, i) => E.addFile(f, texts[i]));
  }
  function program(main) {
    if (!(main in progs)) {
      const r = E.load(main);
      if (!r.ok) throw new Error('compiling ' + main + ' failed: ' + r.msg);
      progs[main] = r.id;
    }
    return progs[main];
  }
  function run(main, goal) {
    const t0 = now();
    const id = program(main);
    const t1 = now();
    const r = E.query(id, goal);
    const t2 = now();
    return { ok: !!r.ok, out: r.out, err: r.err, msg: r.msg, answer: r.ok ? E.answer() : '',
             ms: t2 - t1, loadMs: t1 - t0 };
  }
  const api = { init, run, program };
  globalThis.HRunner = api;
  if (typeof module !== 'undefined') module.exports = api;
})();
