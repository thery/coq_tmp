// app.js: the lesson page.
//  - excerpts <pre class="code" data-src="rocq/F.v:a-b"> are filled with those lines of the
//    RADCAN sources (site/src/, a copy of the development), with their line numbers;
//  - examples <div class="ex" data-id="ID"> are drawn from data/examples.json (the lines of the
//    tutorial file, built by tools/extract.mjs) and data/recorded.json (what native Rocq answered,
//    tools/record.mjs); with Rocq running in the page, Run checks them again here;
//  - the "Try it" box runs any text.
import { Rocq } from "./rocq.js";

const $ = (s, r = document) => r.querySelector(s);
const $$ = (s, r = document) => [...r.querySelectorAll(s)];
const el = (tag, cls, text) => { const e = document.createElement(tag); if (cls) e.className = cls; if (text !== undefined) e.textContent = text; return e; };
const norm = (s) => s.replace(/\s+/g, " ").trim();

const KW = /\b(Lemma|Theorem|Definition|Fixpoint|Inductive|Record|Proof|Qed|Abort|Goal|Section|End|Variables?|Hypothes[ie]s|Local|Notation|From|Require|Import|Export|Open|Scope|Ltac|match|with|end|let|in|fun|forall|exists|if|then|else|Lemma|Fail|Time|Show|Print|Assumptions|Set|Unset)\b/g;
function highlight(pre, text) {
  // comments, keywords; everything else as text
  const parts = text.split(/(\(\*[\s\S]*?\*\))/);
  for (const p of parts) {
    if (p.startsWith("(*")) { pre.append(el("span", "cm", p)); continue; }
    let last = 0;
    for (const m of p.matchAll(KW)) { pre.append(p.slice(last, m.index)); pre.append(el("span", "kw", m[0])); last = m.index + m[0].length; }
    pre.append(p.slice(last));
  }
}
const ranges = (spec) => spec.split(",").flatMap((r) => { const [a, b] = r.split("-").map(Number); const out = []; for (let i = a; i <= (b || a); i++) out.push(i); return out; });

// ---------------------------------------------------------------- excerpts
const srcCache = new Map();
const src = (path) => { if (!srcCache.has(path)) srcCache.set(path, fetch(`src/${path}`).then((r) => r.ok ? r.text() : Promise.reject(new Error(path)))); return srcCache.get(path); };

async function excerpt(pre) {
  const [path, spec] = pre.dataset.src.split(":");
  const lines = (await src(path)).split("\n");
  const ns = ranges(spec);
  const box = el("div", "excerpt");
  const cap = el("div", "cap"); cap.append(el("code", "", `${path}:${spec.replace("-", "–")}`)); box.append(cap);
  const body = el("pre", "code-body");
  ns.forEach((n, i) => {
    if (i && n !== ns[i - 1] + 1) body.append(el("span", "gap", "\n"));
    body.append(el("span", "ln", String(n).padStart(4) + "  "));
    highlight(body, lines[n - 1] + "\n");
  });
  box.append(body);
  pre.replaceWith(box);
}

// ---------------------------------------------------------------- examples
let EX = {}, REC = {}, RECINFO = "";
const shownCtx = new Map(); // section id -> set of ctx keys shown

function goalsView(goals) {
  const d = el("div", "goals");
  if (!goals.length) d.append(el("div", "goal none", "No more goals."));
  else goals.forEach((g, i) => { const row = el("div", "goal"); row.append(el("span", "gn", goals.length > 1 ? `goal ${i + 1}:` : "goal:")); row.append(el("code", "", g)); d.append(row); });
  return d;
}

function answerView(e, r, live) {
  const a = el("div", "answer");
  if (!r) { a.append(el("div", "pending", "not recorded")); return a; }
  if (e.kind === "refused") {
    const row = el("div", "refused");
    row.append(el("span", "lbl", `${e.tactic.replace(/^Fail /, "")} fails:`));
    row.append(el("code", "", r.message ?? "(no message)"));
    a.append(row);
  } else {
    a.append(el("div", "lbl", `after ${e.tactic}`));
    a.append(goalsView(r.goals));
  }
  return a;
}

function verdict(e, r, live, expected) {
  const v = el("div", "verdict");
  if (!r) return v;
  if (!r.ok) { v.className = "verdict bad"; v.textContent = live ? `✗ fails: ${r.error}` : "✗ fails"; return v; }
  if (live && expected) {
    const same = e.kind === "refused"
      ? norm(r.message ?? "").includes(norm(expected.message ?? "@@"))
      : JSON.stringify(r.goals.map(norm)) === JSON.stringify(expected.goals.map(norm));
    if (!same) { v.className = "verdict bad"; v.textContent = "✗ wrong answer, expected the recorded one: " + (e.kind === "refused" ? expected.message : (expected.goals.join(" ; ") || "No more goals.")); return v; }
  }
  v.className = "verdict ok";
  v.textContent = e.kind === "refused" ? "✓ refused, as expected" : "✓ succeeds, the answer is correct";
  return v;
}

function drawExample(div) {
  const e = EX[div.dataset.id];
  if (!e) { div.textContent = `missing example ${div.dataset.id}`; return; }
  const sec = div.closest("section").id;
  const key = e.file + ":" + e.ctx;
  if (!shownCtx.has(sec)) shownCtx.set(sec, new Set());
  if (!shownCtx.get(sec).has(key)) {
    shownCtx.get(sec).add(key);
    const c = el("div", "ctx");
    const cap = el("div", "cap"); cap.append(el("span", "", "the start of the file: ")); cap.append(el("code", "", `${e.file}:${e.ctx.replace(/-/g, "–")}`));
    if (e.endText) cap.append(el("span", "", `, closed after the examples by ${e.endText}`));
    c.append(cap);
    const pre = el("pre", "code-body"); highlight(pre, e.ctxText); c.append(pre);
    div.before(c);
  } else {
    const c = el("div", "ctx-ref"); c.append(el("span", "", "context: ")); c.append(el("code", "", `${e.file}:${e.ctx.replace(/-/g, "–")}`)); c.append(el("span", "", ", shown above in this section"));
    div.before(c);
  }
  div.innerHTML = "";
  const head = el("div", "ex-head");
  head.append(el("code", "where", `${e.file}:${e.lines.replace(/-/g, "–")}`));
  const run = el("button", "run", "Run"); run.disabled = !rocqReady; run.title = "check this example with Rocq in this page";
  head.append(run);
  div.append(head);
  const q = el("pre", "query"); highlight(q, e.text); div.append(q);
  const ans = el("div", "ans");
  const r = REC[e.id];
  ans.append(answerView(e, r, false));
  ans.append(verdict(e, r, false));
  const note = el("div", "note", RECINFO + (r ? ", the file compiled with its Qed" : ""));
  ans.append(note);
  div.append(ans);
  run.onclick = () => runExample(e, div, run);
}

async function runExample(e, div, button) {
  button.disabled = true; button.textContent = "Running";
  const ans = $(".ans", div);
  ans.innerHTML = ""; ans.append(el("div", "pending", "Rocq is checking this example"));
  try {
    const res = await rocq.run(e.script, e.tac);
    const errs = res.diags.filter((d) => d.severity === "Error");
    const g = res.goals;
    const goals = (g?.goals?.goals ?? []).map((x) => x.ty);
    const msgs = [...res.diags.filter((d) => d.line === e.tac.line).map((d) => d.message), ...(g?.messages ?? []).map((m) => typeof m === "string" ? m : m.text)];
    const failMsg = msgs.map((m) => /The command has indeed failed with message:\s*([\s\S]*)/.exec(m)).find(Boolean);
    const r = { ok: errs.length === 0, error: errs.map((d) => `line ${d.line + 1}: ${d.message}`).join("; "), goals, message: failMsg ? failMsg[1].trim() : null };
    ans.innerHTML = "";
    ans.append(answerView(e, r, true));
    ans.append(verdict(e, r, true, REC[e.id]));
    ans.append(el("div", "note", `checked now by Rocq 9.2 in this page, ${(res.ms / 1000).toFixed(1)} s`));
    div.dataset.live = r.ok ? "ok" : "bad";
  } catch (err) {
    ans.innerHTML = ""; ans.append(el("div", "verdict bad", "✗ " + err.message));
  }
  button.disabled = false; button.textContent = "Run";
}

// ---------------------------------------------------------------- Rocq
let rocq = null, rocqReady = false;
const status = (txt, kind = "busy") => { const s = $("#rocq-status"); s.querySelector(".txt").textContent = txt; s.querySelector(".dot").className = "dot " + kind; };

async function startRocq(project) {
  status("Rocq: starting (WebAssembly, about 38 MB)");
  rocq = new Rocq((t, k) => status(t, k));
  window.rocqTimes = { t0: performance.now() };
  await rocq.start();
  window.rocqTimes.worker = performance.now() - window.rocqTimes.t0;
  let n = 0;
  const times = await rocq.loadProject(project, (m, ms) => { n++; status(`Rocq: loading RADCAN, ${n}/${project.order.length} files (${m})`); });
  window.rocqTimes.files = times;
  window.rocqTimes.ready = performance.now() - window.rocqTimes.t0;
  rocqReady = true;
  $$("button.run").forEach((b) => (b.disabled = false));
  $("#try-run").disabled = false;
  status(`Rocq 9.2 is ready in this page (${(window.rocqTimes.ready / 1000).toFixed(1)} s).`, "ok");
}

async function main() {
  $$("pre.code").forEach((p) => excerpt(p).catch((e) => (p.textContent = "missing excerpt: " + e.message)));
  const [ex, rec, info, ass, live] = await Promise.all(["data/examples.json", "data/recorded.json", "data/recorded-info.json", "data/assumptions.json", "data/live.json"]
    .map((f) => fetch(f).then((r) => (r.ok ? r.json() : null))));
  for (const e of ex) EX[e.id] = e;
  REC = rec ?? {};
  RECINFO = info?.text ?? "";
  $$(".ex").forEach(drawExample);
  // Print Assumptions
  const box = $("#assumptions");
  for (const a of ass ?? []) {
    const d = el("div", "assume");
    const cap = el("div", "cap"); cap.append(el("code", "", `${a.file}:${a.line}`)); d.append(cap);
    const q = el("pre", "query"); highlight(q, a.command); d.append(q);
    d.append(el("pre", "out", a.output));
    box.append(d);
  }
  $("#live-text").innerHTML = live?.html ?? "";
  if (live?.project) $("#static-text")?.remove();
  // Try it box
  const first = EX["cond-f1"];
  $("#try-src").value = first ? first.script : "";
  $("#try-run").onclick = async () => {
    const b = $("#try-run"); b.disabled = true; b.textContent = "Running";
    const out = $("#try-out"); out.textContent = "";
    const text = $("#try-src").value;
    const res = await rocq.run(text, null);
    const lines = res.diags.filter((d) => d.severity !== "Hint" && !/^\[Loading ML file|^Fetching opaque/.test(d.message)).map((d) => `${d.severity}, line ${d.line + 1}: ${d.message}`);
    // the goals at the end of each "Show." sentence
    const tl = text.split("\n");
    for (let i = 0; i < tl.length; i++) {
      let j = tl[i].indexOf("Show.");
      while (j >= 0) {
        const g = await rocq.req("proof/goals", { textDocument: { uri: "file:///workspace/radcan/Box.v", version: rocq.ver - 1 }, position: { line: i, character: j + 5 }, pp_format: "Str", mode: "After" });
        const gs = (g?.goals?.goals ?? []).map((x) => x.ty);
        lines.push(`Show at line ${i + 1}: ` + (gs.length ? gs.map((s, k) => `\n  goal ${k + 1}: ${s}`).join("") : "No more goals."));
        j = tl[i].indexOf("Show.", j + 1);
      }
    }
    out.textContent = `${(res.ms / 1000).toFixed(1)} s\n` + (lines.join("\n") || "No error: Rocq accepted the whole text.");
    b.disabled = false; b.textContent = "Run";
  };
  if (live?.project) {
    const project = await fetch(live.project).then((r) => r.json());
    const params = new URLSearchParams(location.search);
    if (params.has("compile")) { project.vo = null; project.resume = params.has("resume"); } // compile the RADCAN files in the browser
    if (!crossOriginIsolated) { status("Rocq cannot start: the page is not cross-origin isolated.", "bad"); return; }
    startRocq(project).catch((e) => status("Rocq: " + e.message, "bad"));
  } else {
    status("Answers recorded with native Rocq 9.1.1 (see section 13).", "off");
    document.querySelectorAll(".ex button.run, #tryit").forEach((e) => e.remove());
  }
}
window.appReady = main().then(() => true);
window.getRocq = () => rocq;
