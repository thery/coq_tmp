// rocq.js: Rocq in the browser for the boxes of the page.
// It talks to the Web Worker of rocq-web (Rocq 9.2 and coq-lsp compiled to WebAssembly,
// served at /rocq/worker.js) in the language server protocol, as rocq-web's own app does:
// JSON-RPC messages, plus the worker's file messages (rocqWebFs) to write files into its
// file system. The RADCAN files are written into /workspace/radcan with a _RocqProject,
// then each is either compiled in the browser (opened, checked, saved as .vo by coq/saveVo)
// or, when the page ships its .vo, copied in as it is.

const DIR = "/workspace/radcan";
const uri = (name) => `file://${DIR}/${name}`;

export class Rocq {
  constructor(onStatus = () => {}) {
    this.onStatus = onStatus;
    this.id = 1; this.ver = 1;
    this.pending = new Map(); this.diags = new Map();
    this.status = ""; this.idleWaiters = [];
    this.fetched = { n: 0, bytes: 0 };
    this.aborted = null;
    this.boxOpen = false;
  }

  start() {
    const w = this.worker = new Worker("rocq/worker.js?build=full");
    this.flag = new Int32Array(new SharedArrayBuffer(4));
    w.postMessage({ interrupt: this.flag });
    let gotVersion;
    this.version = new Promise((ok) => (gotVersion = ok));
    w.onmessage = (e) => {
      const d = e.data;
      if (typeof d === "string") {
        const m = JSON.parse(d);
        if (m.id !== undefined && !m.method) {
          const p = this.pending.get(m.id); this.pending.delete(m.id);
          if (m.error) p?.fail(new Error(m.error.message)); else p?.ok(m.result);
        } else if (m.method === "textDocument/publishDiagnostics") this.diags.set(m.params.uri, m.params);
        else if (m.method === "$/coq/serverStatus") {
          this.status = m.params.status;
          if (this.status === "Idle") { const ws = this.idleWaiters; this.idleWaiters = []; ws.forEach((f) => f()); }
        }
      } else if (d?.rocqWebFsReply) {
        const { id, result, error } = d.rocqWebFsReply;
        const p = this.pending.get(id); this.pending.delete(id);
        if (error !== undefined) p?.fail(new Error(error)); else p?.ok(result);
      } else if (d?.rocqWebVersion !== undefined) gotVersion(String(d.rocqWebVersion));
      else if (d?.rocqWebAbort) { this.aborted = d.rocqWebAbort; this.onStatus("Rocq stopped: " + d.rocqWebAbort, "bad"); }
      else if (d?.rocqWebFetch) { this.fetched.n++; this.fetched.bytes += d.size; }
    };
    w.onerror = (e) => { this.aborted = e.message; this.onStatus("Rocq stopped: " + e.message, "bad"); };
    return this.version;
  }

  send(o) { this.worker.postMessage(JSON.stringify({ jsonrpc: "2.0", ...o })); }
  req(method, params) {
    return new Promise((ok, fail) => { const i = this.id++; this.pending.set(i, { ok, fail }); this.send({ id: i, method, params }); });
  }
  note(method, params) { this.send({ method, params }); }
  fs(op, path, data) {
    return new Promise((ok, fail) => {
      const i = this.id++; this.pending.set(i, { ok, fail });
      this.worker.postMessage({ rocqWebFs: { id: i, op, path, data } });
    });
  }
  idle() { return this.status === "Idle" ? Promise.resolve() : new Promise((ok) => this.idleWaiters.push(ok)); }

  async init() {
    await this.req("initialize", {
      processId: null, rootUri: null, capabilities: {},
      workspaceFolders: [{ uri: `file://${DIR}`, name: DIR }],
      initializationOptions: { check_only_on_request: false, pp_type: 0,
        show_notices_as_diagnostics: true, show_coq_info_messages: true },
    });
    this.note("initialized", {});
  }

  // check TEXT as the document NAME; returns its version once the whole text is checked
  async check(name, text, first) {
    const v = this.ver++;
    if (first) this.note("textDocument/didOpen", { textDocument: { uri: uri(name), languageId: "rocq", version: v, text } });
    else {
      Atomics.store(this.flag, 0, 1);
      this.note("textDocument/didChange", { textDocument: { uri: uri(name), version: v }, contentChanges: [{ text }] });
    }
    const end = { line: text.split("\n").length + 1, character: 0 };
    await this.req("proof/goals", { textDocument: { uri: uri(name), version: v }, position: end, pp_format: "Str", mode: "After" });
    await this.idle();
    return v;
  }

  // project: {files: [[path, text]], order: [modules as paths without .v], vo: url prefix or null}
  // Compiling in the browser: the memory of the worker grows with each file compiled (about
  // 350 MB a file, measured), so the worker is started afresh every EVERY files, with the
  // project files and the .vo compiled so far.
  async loadProject(project, progress = () => {}, every = 3) {
    const times = {}, vos = this.vos = new Map();
    const fill = async () => {
      for (const [path, text] of project.files) await this.fs("write", `${DIR}/${path}`, text);
      for (const [m, buf] of vos) await this.fs("write", `${DIR}/${m}.vo`, buf);
      await this.init();
    };
    await fill();
    let since = 0;
    for (const m of project.order) {
      const t0 = performance.now();
      if (project.vo) {
        const buf = new Uint8Array(await (await fetch(`${project.vo}${m}.vo`)).arrayBuffer());
        await this.fs("write", `${DIR}/${m}.vo`, buf);
      } else {
        // ?compile&resume: a .vo already in vo/ (from an earlier, interrupted compilation) is used
        const old = project.resume && await fetch(`vo/${m}.vo`).then((r) => r.ok ? r.arrayBuffer() : null);
        if (old) {
          const buf = new Uint8Array(old); vos.set(m, buf);
          await this.fs("write", `${DIR}/${m}.vo`, buf);
          times[m] = 0; progress(m, 0); continue;
        }
        if (since === every) {
          this.worker.terminate();
          this.pending.clear(); this.diags.clear(); this.status = ""; this.idleWaiters = [];
          await this.start(); await fill(); since = 0;
        }
        const text = project.files.find(([p]) => p === m + ".v")[1];
        const v = await this.check(m + ".v", text, true);
        const d = this.diags.get(uri(m + ".v"));
        const errs = (d?.diagnostics ?? []).filter((x) => x.severity === 1);
        if (errs.length) throw new Error(`${m}.v: ${errs[0].message}`);
        await this.req("coq/saveVo", { textDocument: { uri: uri(m + ".v"), version: v } });
        this.note("textDocument/didClose", { textDocument: { uri: uri(m + ".v") } });
        vos.set(m, await this.readVo(m)); since++;
      }
      times[m] = performance.now() - t0;
      progress(m, times[m]);
    }
    this.note("coq/workspace_update", {});
    return times;
  }

  readVo(m) { return this.fs("read", `${DIR}/${m}.vo`); }

  // run a script in the box document; returns the diagnostics, and the goals and messages
  // after the position AT ({line, character}) if given
  async run(text, at) {
    const t0 = performance.now();
    const v = await this.check("Box.v", text, !this.boxOpen);
    this.boxOpen = true;
    const ms = performance.now() - t0;
    const d = this.diags.get(uri("Box.v"));
    const diags = (d && d.version === v ? d.diagnostics : []).map((x) => ({
      severity: ["", "Error", "Warning", "Info", "Hint"][x.severity], line: x.range.start.line, message: x.message }));
    let goals = null;
    if (at) goals = await this.req("proof/goals", { textDocument: { uri: uri("Box.v"), version: v }, position: at, pp_format: "Str", mode: "After" });
    return { ms, diags, goals };
  }
}
