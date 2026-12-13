/*
 * Blind Studio v4.3 — Offline Local Frontend (ES2020, strict, zero external libs, XSS-safe DOM).
 *
 * === HTTP ASSET & JSON API CONTRACT (for `crates/blind-cli/src/ui_studio.rs`) ===
 * GET / | /index.html -> ui_studio.html | GET /ui_studio.css -> ui_studio.css | GET /ui_studio.js -> ui_studio.js
 * GET /api/health     -> { ok:true, version?, backend:"rust-cli"|"pyo3"|"ctypes", has_discover?:bool }
 * POST errors         -> 4xx/5xx + { ok:false, error:string }
 * 1. POST /api/prime-sieve
 *    Req:  { pid:string, include_asymptotic?:bool }
 *    Resp: { ok:true, pid:string, width:number, raw_op_count:number, raw_ops?:(string|Op)[],
 *            strict:{ strict_hash:string, canonical_pid?:string|null, op_count:number, ops?:(string|Op)[],
 *                     removed_dead_ops:number, removed_dead_targets:number, commuted_swaps:number, fixpoint_iters:number },
 *            factorization:{ is_irreducible_prime:bool,
 *              factors:[{ index?:number, vars:number[], op_count:number, strict_hash:string, canonical_pid?:string|null, ops?:(string|Op)[] }],
 *              passive_sinks:number[], const_guards:[{ var:number,
 *                branch_if_zero:{ op_count:number, strict_hash:string, canonical_pid?:string|null },
 *                branch_if_pos:{ op_count:number, strict_hash:string, canonical_pid?:string|null } }] },
 *            asymptotic?:{ asymptotic_min_rotation_hash:string|null, warning?:string } }
 * 2. POST /api/prove
 *    Req:  { pid:string, mode:"l0"|"d0"|"full", initial:number[], stop_variable:number, smt2?:bool, lean4?:bool }
 *    Resp: { ok:true, proven:bool, mode:string, axiom?:string, summary?:string, certificate?:object, smt2?:string|null, lean4?:string|null, reason?:string|null }
 * 3. POST /api/its
 *    Req:  { spec:object, smt2?:bool, lean4?:bool }  (MultiLocSpec or NondetIts JSON)
 *    Resp: { ok:true, status:string, axiom?:string, summary?:string, certificate?:object,
 *            counterexample?:{ trace:[number,(number|string)[]][], rule_names?:string[] }|null, smt2?:string|null, lean4?:string|null }
 * 4. POST /api/circuit
 *    Req:  { matrix:number[][], max_depth?:number|null, num_trials?:number|null, lean4?:bool }
 *    Resp: { ok:true, rows:number, cols:number, op_count:number, depth?:number|null, proved_optimal:bool, verified:bool,
 *            ops:[{ dst:number, lhs:number, rhs:number, mask?:number|string }], outputs:[{ row?:number, reg:number|null }], lean4?:string|null }
 * 5. POST /api/ehrhart
 *    Req:  { birkhoff_n?:number, magic_n?:number, normaliz_in?:string, eval_r?:string|null }
 *    Resp: { ok:true, dim:number, period:number, coeffs:string[][], volume:string, orbits:number,
 *            unimodular_cones:number, reciprocity_ok:bool, eval_value?:string|null }
 * 6. Legacy /api/synth-matrix, /api/synth-signed, /api/synth-leaf, /api/reverse-lookup (unchanged from ui.rs)
 * 7. POST /api/discover (Python `studio_api.handle_discover`, with direct Rust endpoint fallback on 404)
 *    Req:  { source:string|number|number[]|object, format?:"auto"|..., smt2?:bool, lean4?:bool }
 *    Resp: { ok:true, format:string, engine:string, verdict:string, smt2?:string|null, lean4?:string|null, details:any }
 * 8. POST /api/phase_atlas (Studio v4.3 global zero-float N^W PhaseAtlas + O(1) classify + Lean 4 / QF_LIA)
 * 9. POST /api/past_age (Studio v4.3 exact backward age up to 10^18 + primordial ancestor)
 */
(() => {
  "use strict";

  const $ = (id) => document.getElementById(id);
  const el = (tag, cls, text) => {
    const n = document.createElement(tag);
    if (cls) n.className = cls;
    if (text !== undefined && text !== null) n.textContent = String(text);
    return n;
  };
  const badge = (text, kind = "muted") => el("span", `badge badge-${kind}`, text);
  const mkBtn = (label, cls, fn) => { const b = el("button", cls, label); b.type = "button"; b.addEventListener("click", fn); return b; };
  const mkKv = (items) => {
    const grid = el("div", "kv-grid");
    items.forEach(([k, v]) => { const b = el("div", "kv-item"); b.append(el("div", "kv-k", k), el("div", "kv-v", v ?? "-")); grid.appendChild(b); });
    return grid;
  };
  const fmtHex = (v) => (v === null || v === undefined ? "none"
    : typeof v === "string" ? v
    : Array.isArray(v) ? v.map((b) => Number(b).toString(16).padStart(2, "0")).join("") : String(v));
  const fmtOps = (ops) => (!Array.isArray(ops) || !ops.length ? "(empty)"
    : ops.map((op) => (typeof op === "string" ? op
      : Array.isArray(op) ? `(${op.map((g) => (Array.isArray(g) ? g.join(",") : String(g))).join(" | ")})` : JSON.stringify(op))).join("\n"));
  const fmtPoly = (coeffs) => (!Array.isArray(coeffs) || !coeffs.length ? "-"
    : coeffs.map((row, idx) => {
      const terms = row.map((c, d) => {
        const s = String(c);
        return (s === "0" || s === "0/1") ? null : (d === 0 ? s : d === 1 ? `${s}*r` : `${s}*r^${d}`);
      }).filter(Boolean);
      const expr = terms.length ? terms.join(" + ") : "0";
      return coeffs.length > 1 ? `[r mod ${coeffs.length} = ${idx}]: ${expr}` : `E(r) = ${expr}`;
    }).join("\n"));
  const parseCsvInts = (str) => {
    const parts = str.split(/[\s,]+/).map((s) => s.trim()).filter(Boolean);
    if (!parts.length) throw new Error("Expected at least one integer");
    return parts.map((s) => { if (!/^\d+$/.test(s)) throw new Error(`Invalid nonnegative integer: ${s}`); return Number(s); });
  };
  const parseCsvDecs = (str) => {
    const parts = str.split(/[\s,]+/).map((s) => s.trim()).filter(Boolean);
    if (!parts.length) throw new Error("Expected at least one nonnegative integer");
    return parts.map((s) => { if (!/^\d+$/.test(s)) throw new Error(`Invalid nonnegative integer: ${s}`); return s; });
  };
  const fmtRat = (r) => (r && r.num !== undefined && r.den !== undefined ? `${r.num}/${r.den}` : "-");
  const copyText = async (text, btn) => {
    if (!text) return;
    try {
      if (navigator.clipboard && navigator.clipboard.writeText) await navigator.clipboard.writeText(text);
      if (btn) { const prev = btn.textContent; btn.textContent = "Copied"; setTimeout(() => { btn.textContent = prev; }, 1200); }
    } catch (_) { /* clipboard restricted */ }
  };
  const downloadFile = (name, content) => {
    const url = URL.createObjectURL(new Blob([content], { type: "text/plain;charset=utf-8" }));
    const a = el("a"); a.href = url; a.download = name; document.body.appendChild(a); a.click(); a.remove();
    setTimeout(() => URL.revokeObjectURL(url), 1000);
  };
  const mkCodeViewer = (title, kind, code, name) => {
    const box = el("div", "code-box"), head = el("div", "code-head"), left = el("div", "badge-group"), acts = el("div", "badge-group");
    left.append(badge(title, kind), el("span", "preset-label", `${code.split("\n").length} lines`));
    const cp = mkBtn("Copy", "btn-sm", () => copyText(code, cp));
    acts.append(cp, mkBtn(`Download ${name.slice(name.lastIndexOf("."))}`, "btn-sm", () => downloadFile(name, code)));
    head.append(left, acts);
    box.append(head, el("pre", "code-pre", code));
    return box;
  };
  const renderCodePair = (container, smt2, lean4, stem) => {
    if (!smt2 && !lean4) return;
    const grid = el("div", "code-grid");
    if (smt2) grid.appendChild(mkCodeViewer("Z3 · SMT-LIB2", "z3", smt2, `${stem}.smt2`));
    if (lean4) grid.appendChild(mkCodeViewer("Lean 4.36.0", "lean", lean4, `${stem}.lean`));
    container.appendChild(grid);
  };
  const showBusy = (out, msg) => { const c = el("div", "result-card"); c.appendChild(el("div", "preset-label", msg)); out.replaceChildren(c); };
  const showErr = (out, err) => out.replaceChildren(el("div", "err-banner", `Error: ${err && err.message ? err.message : String(err)}`));

  async function postJson(url, payload) {
    const resp = await fetch(url, { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify(payload) });
    const text = await resp.text();
    let data = {};
    try { data = text ? JSON.parse(text) : {}; } catch (_) { data = { error: text || `HTTP ${resp.status}` }; }
    if (!resp.ok || data.ok === false) { const e = new Error(data.error || `HTTP ${resp.status}`); e.status = resp.status; throw e; }
    return data;
  }

  // === Presets ===
  const PRIME_PRESETS = [
    ["16777232 -> PID 8", "16777232"], ["12315829 (Sink+Guard)", "12315829"], ["7354741 (Cryptid)", "7354741"],
    ["1908943 (Prime)", "1908943"], ["8 (Farkas Core)", "8"], ["1861 (L1 != L3)", "1861"],
  ];
  const PROVE_PRESETS = [
    ["PID 8 · Farkas", "8", "l0", "10, 4, 0", 0], ["PID 1223239 · Divisibility", "1223239", "l0", "1, 10, 3", 2],
    ["PID 1000000000023 · Depth 1", "1000000000023", "full", "1, 1, 1, 1", 0], ["PID 8 · Halting Ctrl", "8", "l0", "2, 10, 0", 0],
  ];
  const ATLAS_PRESETS = [
    ["PID 2 · 2-Var Delta", "2", "l0", 0, "5, 3"],
    ["PID 8 · Farkas", "8", "l0", 0, "10, 4, 0"],
    ["PID 6399 · 10^18 Spine", "6399", "l0", 0, "3, 5, 0"],
    ["PID 1771 · Prime", "1771", "l0", 0, "4, 2, 1"],
  ];
  const AGE_PRESETS = [
    ["PID 6399 · 10^18 Leap", "6399", "l0", "3, 1000000000000000000, 0", 64],
    ["PID 6399 · Fixed Cycle", "6399", "l0", "3, 0, 0", 64],
    ["PID 7303 · 10^18 Spine", "7303", "l0", "1000000000000000000, 3, 0", 64],
    ["CAN PID 415 · Depth-2 CALL", "415", "canonical", "0, 0, 0", 64],
  ];
  const ITS_PRESETS = [
    ["Outer/InCall 2-Loc Safe", {
      its: {
        num_locs: 2, num_vars: 2, init_loc: 0,
        init_constraints: { ineqs: [{ coeffs: [-1, 0], rhs: -1 }, { coeffs: [0, -1], rhs: 0 }] },
        rules: [
          { name: "enter_call", from_loc: 0, to_loc: 1, guard: { ineqs: [{ coeffs: [-1, 0], rhs: -1 }] }, mod_guards: [], update: [{ coeffs: [0, 0], constant: 0 }, { coeffs: [1, 0], constant: 0 }] },
          { name: "return_outer", from_loc: 1, to_loc: 0, guard: { ineqs: [{ coeffs: [0, -1], rhs: -1 }] }, mod_guards: [], update: [{ coeffs: [0, 1], constant: 0 }, { coeffs: [0, 0], constant: 0 }] },
        ],
      },
      mode: { Safety: { bad_loc: 0, bad_guard: { ineqs: [{ coeffs: [1, 0], rhs: 0 }] }, bad_mod_guards: [] } },
    }],
    ["2-Loc Ranking Term", {
      its: {
        num_locs: 2, num_vars: 1, init_loc: 0, init_constraints: { ineqs: [{ coeffs: [-1], rhs: -1 }] },
        rules: [
          { name: "dec_step", from_loc: 0, to_loc: 1, guard: { ineqs: [{ coeffs: [-1], rhs: -1 }] }, mod_guards: [], update: [{ coeffs: [1], constant: -1 }] },
          { name: "back", from_loc: 1, to_loc: 0, guard: { ineqs: [{ coeffs: [-1], rhs: 0 }] }, mod_guards: [], update: [{ coeffs: [1], constant: 0 }] },
        ],
      },
      mode: "Termination",
    }],
    ["NondetIts Safety (x>=1)", {
      vars: ["x"], init: { ineqs: [{ coeffs: [-1], rhs: -1 }], mods: [] },
      rules: [{ name: "inc", guard: { ineqs: [], mods: [] }, update: [{ coeffs: [1], constant: 1 }] }],
      query: { kind: "safety", unsafe_disjuncts: [{ ineqs: [{ coeffs: [1], rhs: 0 }], mods: [] }] },
    }],
  ];
  const SKINNY_4 = [[1, 0, 1, 1], [1, 0, 0, 0], [0, 1, 1, 0], [1, 0, 1, 0]];
  const MIDORI_4 = [[0, 1, 1, 1], [1, 0, 1, 1], [1, 1, 0, 1], [1, 1, 1, 0]];
  function buildAes32() {
    const m02 = Array.from({ length: 8 }, () => Array(8).fill(0));
    for (let r = 1; r < 8; r += 1) m02[r][r - 1] = 1;
    [0, 1, 3, 4].forEach((r) => { m02[r][7] = 1; });
    const m01 = Array.from({ length: 8 }, (_, r) => Array.from({ length: 8 }, (__, c) => (r === c ? 1 : 0)));
    const m03 = m02.map((row, r) => row.map((v, c) => v ^ m01[r][c]));
    const blk = [[m02, m03, m01, m01], [m01, m02, m03, m01], [m01, m01, m02, m03], [m03, m01, m01, m02]];
    return Array.from({ length: 32 }, (_, i) => Array.from({ length: 32 }, (__, j) => blk[i >> 3][j >> 3][i & 7][j & 7]));
  }
  const NORM_3D = "amb_space 4\ninequalities 4\n 1  0  0  0\n 0  1  0  0\n 0  0  1  0\n-1 -1 -1  1\ngrading\n 0  0  0  1\n";
  const MATRIX_PRESETS = [
    ["Fibonacci 2x2", [[0, 1], [1, 1]], false], ["Signed Diff 2x2", [[1, -1], [-1, 1]], true],
    ["Cyclic Shift 3x3", [[0, 1, 0], [0, 0, 1], [1, 0, 0]], false],
  ];
  const DISCOVER_PRESETS = [
    ["PID 8", "auto", "8"],
    ["Fibonacci Seq", "auto", "1, 1, 2, 3, 5, 8, 13, 21, 34, 55"],
    ["Normaliz 3-Simplex", "auto", NORM_3D],
    ["bbchallenge TM", "auto", "1RB0LC_1RC1RB_1RD0LB_1RE1LA_1RA0RZ"],
    ["ITS JSON", "auto", JSON.stringify(ITS_PRESETS[2][1], null, 2)],
    ["Petri Net JSON", "auto", JSON.stringify({
      places: [["ProdReady", 10], ["Buffer", 2], ["ConsReady", 10], ["Done", 1]],
      transitions: [
        ["Produce", [["ProdReady", 1]], [["Buffer", 1], ["ProdReady", 1]]],
        ["Consume", [["Buffer", 1], ["ConsReady", 1]], [["Done", 1], ["ConsReady", 1]]],
      ],
      stop_place: "Done",
    }, null, 2)],
    ["QDQ INT8 JSON", "auto", JSON.stringify({
      input_bounds: [[-10, 10], [-10, 10]],
      layers: [
        { weights: [[1, -1], [-1, 1], [1, -1], [0, 0]], bias: [0, 0, 20, 20], shift: 0, round_half_up: false, apply_relu: true, clamp_min: -128, clamp_max: 127 },
        { weights: [[1, -1, -1, 1]], bias: [0], shift: 0, round_half_up: false, apply_relu: false, clamp_min: -128, clamp_max: 127 },
      ],
      unsafe_property: { clauses: [{ coeffs: [1], rhs: -1 }] },
    }, null, 2)],
  ];

  // === Navigation & Theme ===
  function setTheme(theme) {
    document.documentElement.dataset.theme = theme;
    $("themeToggle").textContent = theme === "dark" ? "Light Theme" : "Dark Theme";
    try { localStorage.setItem("blind-studio-theme", theme); } catch (_) { /* ignore */ }
  }
  function switchTab(name) {
    document.querySelectorAll(".tab").forEach((b) => {
      const on = b.dataset.tab === name;
      b.classList.toggle("active", on);
      b.setAttribute("aria-selected", on ? "true" : "false");
    });
    document.querySelectorAll(".panel").forEach((p) => p.classList.toggle("active", p.id === `panel-${name}` || p.id === `tab-${name}`));
    document.dispatchEvent(new CustomEvent("blind:tab-change", { detail: { tab: name } }));
  }
  function switchSubtab(group, name) {
    document.querySelectorAll(`.subtab[data-subgroup="${group}"]`).forEach((b) => b.classList.toggle("active", b.dataset.subtab === name));
    document.querySelectorAll(`[id^="${group}-sub-"]`).forEach((p) => p.classList.toggle("active", p.id === `${group}-sub-${name}`));
  }

  // === Tab 1: Prime PID Explorer ===
  async function runPrimeSieve() {
    const out = $("primeOut"), pid = $("primePidInput").value.trim();
    if (!/^\d+$/.test(pid) || pid === "0") { showErr(out, "Enter a positive decimal PID"); return; }
    showBusy(out, `Running Prime PID Sieve on PID ${pid}...`);
    try {
      const d = await postJson("/api/prime-sieve", { pid, include_asymptotic: $("primeAsympChk").checked });
      const strict = d.strict || d.strict_normal_form || {};
      const fac = d.factorization || d.prime_factorization || {};
      const asymp = d.asymptotic || {};
      const card = el("div", "result-card"), top = el("div", "panel-head"), bg = el("div", "badge-group");
      bg.append(badge(`PID ${d.pid ?? pid}`, "muted"), badge("StrictEq", "strict"),
        badge(fac.is_irreducible_prime ? "CorePrime" : "Composite / Reducible", fac.is_irreducible_prime ? "prime" : "warn"));
      if (strict.canonical_pid) bg.append(badge(`Canonical -> PID ${strict.canonical_pid}`, "strict"));
      top.append(bg, mkBtn("Send to Proof Lab ->", "btn-sm", () => {
        $("provePidInput").value = String(strict.canonical_pid || d.pid || pid);
        $("proveModeSelect").value = "l0"; switchTab("proof"); switchSubtab("proof", "pid");
      }));
      card.appendChild(top);

      const pipe = el("div", "pipeline"), s0 = el("div", "stage-card"), s1 = el("div", "stage-card stage-strict");
      const s2 = el("div", "stage-card stage-prime"), s3 = el("div", "stage-card stage-asymp");
      s0.append(el("div", "stage-title", "Stage 0 · Raw Ops"), mkKv([["Width", d.width ?? "-"], ["Raw Ops", d.raw_op_count ?? (d.raw_ops ? d.raw_ops.length : "-")]]));
      if (d.raw_ops) s0.appendChild(el("pre", "code-pre", fmtOps(d.raw_ops)));
      s1.append(el("div", "stage-title", "Level 1 · Strict Eq (Exact N^W)"), mkKv([
        ["Strict Hash", fmtHex(strict.strict_hash)], ["Ops After", strict.op_count ?? (strict.ops ? strict.ops.length : "-")],
        ["Dead Ops / Tgts", `${strict.removed_dead_ops ?? 0} / ${strict.removed_dead_targets ?? 0}`],
        ["Swaps / Iters", `${strict.commuted_swaps ?? 0} / ${strict.fixpoint_iters ?? 0}`],
      ]));
      if (strict.ops) s1.appendChild(el("pre", "code-pre", fmtOps(strict.ops)));

      const factors = fac.factors || [], sinks = fac.passive_sinks || [], guards = fac.const_guards || [];
      s2.append(el("div", "stage-title", `Level 2 · Prime Factors (${factors.length || 1})`), mkKv([
        ["Decomposition", factors.length > 1 ? factors.map((_, i) => `P${i + 1}`).join(" \u2297 ") : (fac.is_irreducible_prime ? "Irreducible P1" : "Reduced")],
        ["Passive Sinks", sinks.length ? sinks.map((v) => `x${v}`).join(", ") : "none"],
        ["Const Guards", guards.length ? guards.map((g) => `x${g.var}`).join(", ") : "none"],
      ]));
      const aHash = asymp.asymptotic_min_rotation_hash ?? d.asymptotic_min_rotation_hash ?? null;
      s3.append(el("div", "stage-title", "Level 3 · Asymptotic Tag"), mkKv([["Min-Rotation Hash", fmtHex(aHash)]]),
        el("div", "note-banner", asymp.warning || "Asymptotic conjugacy only — never valid for direct STOP queries."));
      pipe.append(s0, s1, s2, s3);
      card.appendChild(pipe);

      if (factors.length) {
        const fg = el("div", "factor-grid");
        factors.forEach((f, i) => {
          const mc = el("div", "mini-card highlight");
          mc.append(el("strong", "", `P${(f.index ?? i) + 1}${f.canonical_pid ? ` (PID ${f.canonical_pid})` : ""}`),
            el("div", "", `vars: [${(f.vars || []).map((v) => `x${v}`).join(", ")}] · ops: ${f.op_count ?? "-"}`),
            el("div", "", `hash: ${fmtHex(f.strict_hash)}`));
          if (f.ops) mc.appendChild(el("pre", "code-pre", fmtOps(f.ops)));
          fg.appendChild(mc);
        });
        card.append(el("div", "preset-label", "Tensor Prime Factors (P1 \u2297 P2 ...)"), fg);
      }
      if (guards.length) {
        const bgGrid = el("div", "branch-grid");
        guards.forEach((g) => {
          const mc = el("div", "mini-card"), b0 = g.branch_if_zero || {}, b1 = g.branch_if_pos || {};
          mc.append(el("strong", "", `Const Guard x${g.var}`),
            el("div", "", `x${g.var} = 0 -> ops=${b0.op_count ?? "-"}, hash=${fmtHex(b0.strict_hash)}${b0.canonical_pid ? `, PID ${b0.canonical_pid}` : ""}`),
            el("div", "", `x${g.var} > 0 -> ops=${b1.op_count ?? "-"}, hash=${fmtHex(b1.strict_hash)}${b1.canonical_pid ? `, PID ${b1.canonical_pid}` : ""}`));
          bgGrid.appendChild(mc);
        });
        card.append(el("div", "preset-label", "Const-Guard Static Bifurcations (Preserved — Never Discarded)"), bgGrid);
      }
      out.replaceChildren(card);
    } catch (err) { showErr(out, err); }
  }

  // === Tab 2: Proof & Verification Lab ===
  function renderVerificationResult(out, d, stem) {
    const card = el("div", "result-card"), status = String(d.status || (d.proven ? "PROVEN" : "NOT PROVEN"));
    const okStatus = /^(proven|safe|terminating|never_zero|neverzero)$/i.test(status);
    const cert = d.certificate || {}, axiom = d.axiom || cert.axiom || cert.kind || null, bg = el("div", "badge-group");
    bg.append(badge(status.toUpperCase(), okStatus ? "strict" : (/counterexample/i.test(status) ? "err" : "warn")));
    if (axiom) bg.append(badge(String(axiom), "prime"));
    if (d.smt2) bg.append(badge("Z3 · SMT-LIB2", "z3"));
    if (d.lean4) bg.append(badge("Lean 4.36.0", "lean"));
    card.appendChild(bg);
    const kvs = [d.pid && ["PID", d.pid], d.mode && ["Mode", d.mode], axiom && ["Axiom / Cert", String(axiom)],
      d.summary && ["Invariant Summary", d.summary], d.reason && ["Note", d.reason]].filter(Boolean);
    if (kvs.length) card.appendChild(mkKv(kvs));
    if (d.counterexample) card.append(el("div", "preset-label", "Counterexample Trace"), el("pre", "code-pre", JSON.stringify(d.counterexample, null, 2)));
    else if (cert && Object.keys(cert).length) card.append(el("div", "preset-label", "Certificate Details"), el("pre", "code-pre", JSON.stringify(cert, null, 2)));
    renderCodePair(card, d.smt2, d.lean4, stem);
    out.replaceChildren(card);
  }

  async function runProvePid() {
    const out = $("proofOut"), pid = $("provePidInput").value.trim();
    showBusy(out, `Proving Never-Stop for PID ${pid}...`);
    try {
      const d = await postJson("/api/prove", {
        pid, mode: $("proveModeSelect").value, initial: parseCsvInts($("proveInitInput").value),
        stop_variable: Math.max(0, Number($("proveStopInput").value) || 0),
        smt2: $("proveSmt2Chk").checked, lean4: $("proveLean4Chk").checked,
      });
      renderVerificationResult(out, d, `blind_pid_${pid}`);
    } catch (err) { showErr(out, err); }
  }

  async function runVerifyIts() {
    const out = $("proofOut");
    showBusy(out, "Verifying Multi-Location ITS...");
    try {
      const d = await postJson("/api/its", { spec: JSON.parse($("itsJsonInput").value), smt2: $("itsSmt2Chk").checked, lean4: $("itsLean4Chk").checked });
      renderVerificationResult(out, d, "blind_its_proof");
    } catch (err) { showErr(out, err); }
  }

  async function runPhaseAtlas() {
    const out = $("proofOut"), pid = $("atlasPidInput").value.trim();
    if (!/^\d+$/.test(pid) || pid === "0") { showErr(out, "Enter a positive decimal PID"); return; }
    showBusy(out, `Building global PhaseAtlas for PID ${pid}...`);
    try {
      const stRaw = $("atlasStateInput").value.trim();
      const payload = {
        pid,
        limits: $("atlasLimitsSelect").value,
        stop_variable: Math.max(0, Number($("atlasStopInput").value) || 0),
        smt2: $("atlasSmt2Chk").checked,
        lean4: $("atlasLean4Chk").checked,
      };
      if (stRaw) payload.state = parseCsvDecs(stRaw);
      const d = await postJson("/api/phase_atlas", payload);
      const card = el("div", "result-card"), bg = el("div", "badge-group");
      bg.append(badge(`PID ${d.pid ?? pid}`, "muted"),
        badge(d.supported ? "PhaseAtlas Built" : "Unsupported", d.supported ? "strict" : "warn"));
      if (d.supported) {
        bg.append(badge(`Regions: ${d.region_count}`, "prime"),
          badge(d.has_backward_basin ? "BackwardBasin Ready" : "Cone Partition", "gf2"));
      }
      if (d.smt2) bg.append(badge("QF_LIA SMT2", "z3"));
      if (d.lean4) bg.append(badge("Lean 4.36.0", "lean"));
      card.appendChild(bg);
      if (!d.supported) {
        card.appendChild(el("div", "note-banner", d.reason || "PhaseAtlas unsupported for this PID."));
        out.replaceChildren(card);
        return;
      }
      card.appendChild(mkKv([
        ["Width / Stop Var", `${d.width} / x${d.stop_variable}`],
        ["Halts Density", fmtRat(d.halt_density)],
        ["Periodic Density", fmtRat(d.cycle_density)],
        ["Diverges Density", fmtRat(d.div_density)],
        ["NeverHalt Density", fmtRat(d.never_density)],
        ["Open Density", fmtRat(d.open_density)],
        ["Footprint", `${d.approx_bytes ?? "-"} B`],
      ]));
      if (d.classification) {
        const c = d.classification, cBox = el("div", "mini-card highlight");
        cBox.append(
          el("strong", "", `O(1) State Classification: [${(c.state || []).join(", ")}]`),
          el("div", "", `Phase: ${c.phase} (${c.cert_kind}) · Region: ${c.region_index ?? "basin"} · ProvenNever: ${String(Boolean(c.proven_never))}`)
        );
        card.appendChild(cBox);
      }
      const regs = Array.isArray(d.regions) ? d.regions : [];
      if (regs.length) {
        const rg = el("div", "factor-grid");
        regs.slice(0, 24).forEach((r) => {
          const mc = el("div", "mini-card");
          const cone = r.cone || {};
          const zTxt = (cone.zero_vars || []).map((v) => `x${v}=0`).join(", ");
          const pTxt = (cone.pos_vars || []).map((v) => `x${v}>0`).join(", ");
          const iqTxt = (cone.ineqs || []).join(" & ");
          mc.append(
            el("strong", "", `Region #${r.index} · ${r.phase}`),
            el("div", "", `Cert: ${r.cert_kind} · Density: ${fmtRat(r.density)}`),
            el("div", "", [zTxt, pTxt, iqTxt].filter(Boolean).join(" ; ") || "N^W")
          );
          rg.appendChild(mc);
        });
        card.append(el("div", "preset-label", `Homogeneous Phase Cones (${regs.length})`), rg);
      }
      renderCodePair(card, d.smt2, d.lean4, `blind_phase_atlas_${pid}`);
      out.replaceChildren(card);
    } catch (err) { showErr(out, err); }
  }

  async function runPastAge() {
    const out = $("proofOut"), pid = $("agePidInput").value.trim();
    if (!/^\d+$/.test(pid) || pid === "0") { showErr(out, "Enter a positive decimal PID"); return; }
    showBusy(out, `Computing exact backward age for PID ${pid}...`);
    try {
      const d = await postJson("/api/past_age", {
        pid,
        limits: $("ageLimitsSelect").value,
        state: parseCsvDecs($("ageStateInput").value),
        max_steps: Math.min(4096, Math.max(1, Number($("ageMaxStepsInput").value) || 64)),
      });
      const card = el("div", "result-card"), bg = el("div", "badge-group");
      const k = String(d.kind || "Unknown");
      const cls = k === "ExactFinite" ? "lean" : k === "GardenOfEden" ? "strict" : k === "InfiniteCycle" ? "prime" : k === "InfiniteRay" ? "barvinok" : "warn";
      bg.append(badge(`PID ${d.pid ?? pid}`, "muted"), badge(k, cls));
      if (d.has_calls) bg.append(badge(`CALL depth ${d.depth}`, "gf2"));
      card.append(bg, mkKv([
        ["Target State y", `[${(d.state || []).join(", ")}]`],
        ["Exact Age", d.age ?? "infinite / unknown"],
        ["Primordial Ancestor", d.primordial ? `[${d.primordial.join(", ")}]` : "-"],
        ["Accelerated Leap Steps", d.accelerated_steps ?? "0"],
        ["Spine Steps", String(d.spine_steps ?? 0)],
        ["Cycle Period", d.cycle_period !== null && d.cycle_period !== undefined ? String(d.cycle_period) : "-"],
      ]));
      out.replaceChildren(card);
    } catch (err) { showErr(out, err); }
  }

  // === Tab 3: Circuit & Polytope Studio ===
  async function runCircuit() {
    const out = $("studioOut");
    showBusy(out, "Synthesizing GF(2) XOR Straight-Line Program...");
    try {
      const maxD = $("circuitDepthInput").value.trim(), trials = $("circuitTrialsInput").value.trim();
      const d = await postJson("/api/circuit", {
        matrix: JSON.parse($("circuitMatrixInput").value), max_depth: maxD ? Number(maxD) : null,
        num_trials: trials ? Number(trials) : null, lean4: $("circuitLean4Chk").checked,
      });
      const card = el("div", "result-card"), bg = el("div", "badge-group");
      bg.append(badge("GF(2)", "gf2"), badge(d.verified ? "Bit-Exact Verified" : "Unverified", d.verified ? "strict" : "err"));
      if (d.proved_optimal) bg.append(badge("Proved Optimal", "prime"));
      if (d.lean4) bg.append(badge("Lean 4", "lean"));
      const slp = (d.ops || []).map((o) => `t[${o.dst}] = t[${o.lhs}] ^ t[${o.rhs}]`).join("\n");
      card.append(bg, mkKv([["Dimensions", `${d.rows} x ${d.cols}`], ["XOR Gate Count", d.op_count], ["Max Depth", d.depth ?? "-"],
        ["Proved Optimal", String(Boolean(d.proved_optimal))]]), el("div", "preset-label", `XOR Operations (${(d.ops || []).length})`), el("pre", "code-pre", slp || "(zero XORs)"));
      renderCodePair(card, null, d.lean4, `blind_gf2_${d.rows}x${d.cols}`);
      out.replaceChildren(card);
    } catch (err) { showErr(out, err); }
  }

  async function runEhrhart() {
    const out = $("studioOut");
    showBusy(out, "Computing Exact Brion-Barvinok Ehrhart Polynomial...");
    try {
      const kind = $("ehrhartKindSelect").value, evalR = $("ehrhartEvalRInput").value.trim(), body = evalR ? { eval_r: evalR } : {};
      if (kind === "birkhoff_3") body.birkhoff_n = 3;
      else if (kind === "birkhoff_4") body.birkhoff_n = 4;
      else if (kind === "magic_3") body.magic_n = 3;
      else body.normaliz_in = $("ehrhartNormInput").value;
      const d = await postJson("/api/ehrhart", body);
      const card = el("div", "result-card"), bg = el("div", "badge-group");
      bg.append(badge("Barvinok", "barvinok"), badge(d.reciprocity_ok ? "Reciprocity OK" : "Reciprocity Unchecked", d.reciprocity_ok ? "strict" : "warn"));
      const kvs = [["Intrinsic Dim", d.dim], ["Period", d.period], ["Exact Volume", d.volume], ["Orbits / Cones", `${d.orbits} / ${d.unimodular_cones}`]];
      if (d.eval_value !== undefined && d.eval_value !== null) kvs.push([`E(${evalR || "r"})`, d.eval_value]);
      card.append(bg, mkKv(kvs), el("div", "preset-label", "Exact Rational Ehrhart Polynomial"), el("pre", "code-pre", fmtPoly(d.coeffs)));
      out.replaceChildren(card);
    } catch (err) { showErr(out, err); }
  }

  function jumpToLookup(kind, hashHex) {
    switchTab("studio"); switchSubtab("studio", "lookup");
    $("lookupKindSelect").value = kind; $("lookupHashInput").value = hashHex; runLookup();
  }

  async function runMatrixSynth() {
    const out = $("studioOut");
    showBusy(out, "Synthesizing Matrix -> TIPL PID...");
    try {
      const mode = $("matrixModeSelect").value;
      const d = await postJson($("matrixSignedChk").checked ? "/api/synth-signed" : "/api/synth-matrix", {
        matrix: JSON.parse($("matrixJsonInput").value), shortest: mode === "shortest", canonical: mode === "canonical",
      });
      const card = el("div", "result-card"), top = el("div", "panel-head"), bg = el("div", "badge-group");
      bg.append(badge(`Limits: ${d.limits}`, "strict"), badge(`Proved: ${d.proved}`, "prime"));
      top.appendChild(bg);
      if (d.matrix_hash) top.appendChild(mkBtn("Reverse Lookup Hash", "btn-sm", () => jumpToLookup("matrix", d.matrix_hash)));
      card.append(top, mkKv([["PID", d.pid], ["Width / Aux", `${d.width} (${d.auxiliaries} aux)`],
        ["IndexMap", `[${(d.indexmap || []).join(", ")}]`], ["MatrixHash", d.matrix_hash || "signed-l0"]]),
      el("div", "preset-label", `Decoded TIPL Program (${(d.ops || []).length} ops)`), el("pre", "code-pre", d.program || fmtOps(d.ops)));
      out.replaceChildren(card);
    } catch (err) { showErr(out, err); }
  }

  async function runLeafSynth() {
    const out = $("studioOut");
    showBusy(out, "Compiling LeafMatrix ROBDD...");
    try {
      const payload = $("leafModeSelect").value === "pid" ? { pid: $("leafPidInput").value.trim(), d0: $("leafD0Chk").checked } : { expr: $("leafExprInput").value };
      const d = await postJson("/api/synth-leaf", payload);
      const card = el("div", "result-card"), top = el("div", "panel-head"), bg = el("div", "badge-group");
      bg.append(badge(`ROBDD ${d.node_count} nodes`, "strict"), badge(`Root #${d.root}`, "prime"));
      top.append(bg, mkBtn("Lookup LeafHash", "btn-sm", () => jumpToLookup("leaf", d.hash_hex)));
      card.append(top, mkKv([["LeafMatrixHash", d.hash_hex], ["Synthesized PID", d.pid],
        ["Synth Width / Aux", `${d.synth_width} (${d.auxiliaries} aux)`], ["IndexMap", `[${(d.indexmap || []).join(", ")}]`]]));
      if (d.formatted) card.append(el("div", "preset-label", "Canonical Closed Language"), el("pre", "code-pre", d.formatted));
      const nodes = (d.robdd && d.robdd.nodes) || [];
      if (nodes.length) {
        const bddGrid = el("div", "bdd-grid");
        nodes.forEach((n) => {
          const mc = el("div", n.id === d.root ? "mini-card highlight" : "mini-card");
          mc.appendChild(el("strong", "", `#${n.id} ${n.kind === "branch" ? "BRANCH" : "LEAF"}${n.id === d.root ? " (root)" : ""}`));
          if (n.kind === "branch") mc.append(el("div", "", `if v${n.var} > 0 -> #${n.if_pos}`), el("div", "", `else (=0) -> #${n.if_zero}`));
          else mc.append(el("div", "", `hash: ${String(n.matrix_hash || "").slice(0, 12)}...`), el("div", "", JSON.stringify(n.matrix)));
          bddGrid.appendChild(mc);
        });
        card.appendChild(bddGrid);
      }
      card.append(el("div", "preset-label", `Synthesized Program (${(d.ops || []).length} ops)`), el("pre", "code-pre", d.program || fmtOps(d.ops)));
      out.replaceChildren(card);
    } catch (err) { showErr(out, err); }
  }

  async function runLookup() {
    const out = $("studioOut");
    showBusy(out, "Querying local DB reverse index...");
    try {
      const d = await postJson("/api/reverse-lookup", { kind: $("lookupKindSelect").value, hash_hex: $("lookupHashInput").value.trim() });
      const card = el("div", "result-card");
      card.append(badge(d.found ? "FOUND" : "NOT FOUND", d.found ? "strict" : "err"),
        mkKv([["Hash", d.hash_hex], ["Minimum Canonical PID", d.pid ?? "null"], ["Kind", d.kind], ["DB Configured", String(d.db_configured)]]));
      out.replaceChildren(card);
    } catch (err) { showErr(out, err); }
  }

  // === Tab 4: Universal Discover ===
  async function discoverDirectFallback(raw, smt2, lean4) {
    const s = raw.trim();
    if (/^\d+$/.test(s) && s !== "0") {
      const r = await postJson("/api/prime-sieve", { pid: s, include_asymptotic: true });
      return { format: "pid", engine: "rust-cli:/api/prime-sieve", verdict: (r.factorization && r.factorization.is_irreducible_prime) ? "core_prime" : "reduced", details: r };
    }
    if (s.includes("amb_space")) {
      const r = await postJson("/api/ehrhart", { normaliz_in: s });
      return { format: "normaliz", engine: "rust-cli:/api/ehrhart", verdict: r.reciprocity_ok ? "computed" : "unverified", details: r };
    }
    if (s.startsWith("{")) {
      const obj = JSON.parse(s);
      if (obj.its || (obj.vars && obj.rules && obj.query)) {
        const r = await postJson("/api/its", { spec: obj, smt2, lean4 });
        return { format: "its", engine: "rust-cli:/api/its", verdict: r.status || "checked", smt2: r.smt2, lean4: r.lean4, details: r };
      }
    }
    throw new Error("Python Observatory /api/discover is not mounted; direct Rust fallback handles PIDs, Normaliz .in, and ITS JSON.");
  }

  async function runDiscover() {
    const out = $("discoverOut"), raw = $("discoverInput").value.trim();
    if (!raw) { showErr(out, "Paste an artifact first"); return; }
    showBusy(out, "Auto-detecting artifact and running Blind discovery...");
    const fmt = $("discoverFormatSelect").value, smt2 = $("discoverSmt2Chk").checked, lean4 = $("discoverLean4Chk").checked;
    try {
      let d;
      try { d = await postJson("/api/discover", { source: raw, format: fmt, smt2, lean4 }); }
      catch (err) { if (err && err.status === 404) d = await discoverDirectFallback(raw, smt2, lean4); else throw err; }
      const card = el("div", "result-card"), bg = el("div", "badge-group");
      bg.append(badge(`Format: ${d.format}`, "prime"), badge(`Engine: ${d.engine}`, "gf2"), badge(`Verdict: ${d.verdict}`, "strict"));
      if (d.smt2) bg.append(badge("Z3 · SMT-LIB2", "z3"));
      if (d.lean4) bg.append(badge("Lean 4.36.0", "lean"));
      card.append(bg, el("div", "preset-label", "Discovery Details"), el("pre", "code-pre", JSON.stringify(d.details ?? {}, null, 2)));
      renderCodePair(card, d.smt2, d.lean4, `blind_discover_${d.format || "artifact"}`);
      out.replaceChildren(card);
    } catch (err) { showErr(out, err); }
  }

  async function probeServerMode() {
    const pill = $("serverModePill");
    try {
      const r = await fetch("/api/health");
      if (!r.ok) throw new Error("no health");
      const h = await r.json();
      pill.textContent = `${h.has_discover ? `Python Observatory (${h.backend || "native"})` : `Rust CLI Studio (${h.backend || "rust-cli"})`} · 100% Offline`;
      pill.className = "badge badge-strict";
    } catch (_) { pill.textContent = "Blind CLI Local Loopback · 100% Offline"; }
  }

  function init() {
    let saved = "dark";
    try { saved = localStorage.getItem("blind-studio-theme") || "dark"; } catch (_) { /* ignore */ }
    setTheme(saved === "light" ? "light" : "dark");
    $("themeToggle").addEventListener("click", () => setTheme(document.documentElement.dataset.theme === "dark" ? "light" : "dark"));
    document.querySelectorAll(".tab").forEach((b) => b.addEventListener("click", () => switchTab(b.dataset.tab)));
    document.querySelectorAll(".subtab").forEach((b) => b.addEventListener("click", () => switchSubtab(b.dataset.subgroup, b.dataset.subtab)));

    PRIME_PRESETS.forEach(([lbl, pid]) => $("primePresets").appendChild(mkBtn(lbl, "chip", () => { $("primePidInput").value = pid; runPrimeSieve(); })));
    PROVE_PRESETS.forEach(([lbl, pid, mode, initS, sv]) => $("provePresets").appendChild(mkBtn(lbl, "chip", () => {
      $("provePidInput").value = pid; $("proveModeSelect").value = mode; $("proveInitInput").value = initS; $("proveStopInput").value = String(sv); runProvePid();
    })));
    ITS_PRESETS.forEach(([lbl, spec]) => $("itsPresets").appendChild(mkBtn(lbl, "chip", () => { $("itsJsonInput").value = JSON.stringify(spec, null, 2); })));
    $("itsJsonInput").value = JSON.stringify(ITS_PRESETS[0][1], null, 2);
    ATLAS_PRESETS.forEach(([lbl, pid, lim, sv, st]) => $("atlasPresets").appendChild(mkBtn(lbl, "chip", () => {
      $("atlasPidInput").value = pid; $("atlasLimitsSelect").value = lim; $("atlasStopInput").value = String(sv); $("atlasStateInput").value = st; runPhaseAtlas();
    })));
    AGE_PRESETS.forEach(([lbl, pid, lim, st, ms]) => $("agePresets").appendChild(mkBtn(lbl, "chip", () => {
      $("agePidInput").value = pid; $("ageLimitsSelect").value = lim; $("ageStateInput").value = st; $("ageMaxStepsInput").value = String(ms); runPastAge();
    })));

    [["SKINNY 4x4", SKINNY_4], ["Midori 4x4", MIDORI_4], ["AES 32x32 MixColumns", null]].forEach(([lbl, mat]) => {
      $("circuitPresets").appendChild(mkBtn(lbl, "chip", () => { $("circuitMatrixInput").value = JSON.stringify(mat || buildAes32()); }));
    });
    $("circuitMatrixInput").value = JSON.stringify(SKINNY_4);

    [["Birkhoff B_3", "birkhoff_3", "10"], ["Birkhoff B_4", "birkhoff_4", "10"], ["Magic Squares M_3", "magic_3", "5"], ["Custom Normaliz .in", "normaliz", "4"]].forEach(([lbl, kind, r]) => {
      $("ehrhartPresets").appendChild(mkBtn(lbl, "chip", () => {
        $("ehrhartKindSelect").value = kind; $("ehrhartEvalRInput").value = r;
        $("ehrhartNormWrap").classList.toggle("hidden", kind !== "normaliz");
        if (kind === "normaliz" && !$("ehrhartNormInput").value.trim()) $("ehrhartNormInput").value = NORM_3D;
      }));
    });
    $("ehrhartNormInput").value = NORM_3D;
    $("ehrhartKindSelect").addEventListener("change", () => $("ehrhartNormWrap").classList.toggle("hidden", $("ehrhartKindSelect").value !== "normaliz"));
    MATRIX_PRESETS.forEach(([lbl, mat, signed]) => $("matrixPresets").appendChild(mkBtn(lbl, "chip", () => {
      $("matrixJsonInput").value = JSON.stringify(mat); $("matrixSignedChk").checked = signed;
    })));
    $("leafModeSelect").addEventListener("change", () => {
      const isPid = $("leafModeSelect").value === "pid";
      $("leafExprWrap").classList.toggle("hidden", isPid); $("leafPidWrap").classList.toggle("hidden", !isPid); $("leafD0Wrap").classList.toggle("hidden", !isPid);
    });
    DISCOVER_PRESETS.forEach(([lbl, fmt, text]) => $("discoverPresets").appendChild(mkBtn(lbl, "chip", () => {
      $("discoverInput").value = text; $("discoverFormatSelect").value = fmt;
    })));
    $("discoverInput").value = DISCOVER_PRESETS[1][2];

    [["primeRunBtn", runPrimeSieve], ["proveRunBtn", runProvePid], ["itsRunBtn", runVerifyIts],
      ["atlasRunBtn", runPhaseAtlas], ["ageRunBtn", runPastAge],
      ["circuitRunBtn", runCircuit], ["ehrhartRunBtn", runEhrhart], ["matrixRunBtn", runMatrixSynth],
      ["leafRunBtn", runLeafSynth], ["lookupRunBtn", runLookup], ["discoverRunBtn", runDiscover],
    ].forEach(([id, fn]) => $(id).addEventListener("click", fn));
    probeServerMode();
  }

  init();
})();
