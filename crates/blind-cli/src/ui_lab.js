/*
 * Blind Studio v5 — Lab & Specimens Frontend (ES2020, strict, 100% offline, XSS-safe DOM).
 * Endpoints: GET /api/specimens, POST /api/inverse-hier, POST /api/compile-tipl, POST /api/genealogy
 */
(() => {
  "use strict";

  const el = (tag, cls, text) => {
    const n = document.createElement(tag);
    if (cls) n.className = cls;
    if (text !== undefined && text !== null) n.textContent = String(text);
    return n;
  };
  const badge = (text, kind = "muted") => el("span", `badge badge-${kind}`, text);
  const mkBtn = (label, cls, fn) => { const b = el("button", cls, label); b.type = "button"; b.addEventListener("click", fn); return b; };
  const mkField = (label, input, cls = "field") => { const w = el("label", cls); w.append(el("span", "", label), input); return w; };
  const mkKv = (items) => {
    const grid = el("div", "kv-grid");
    items.forEach(([k, v]) => { const b = el("div", "kv-item"); b.append(el("div", "kv-k", k), el("div", "kv-v", v ?? "-")); grid.appendChild(b); });
    return grid;
  };
  const shortStr = (s, lim = 28) => { const t = String(s ?? ""); return t.length <= lim ? t : `${t.slice(0, 12)}\u2026${t.slice(-8)} (${t.length}d)`; };
  const fmtRat = (pair) => (Array.isArray(pair) && pair.length === 2 ? `${pair[0]}/${pair[1]}` : "-");
  const parseCsvDecs = (str) => {
    const parts = String(str ?? "").split(/[\s,]+/).map((s) => s.trim()).filter(Boolean);
    if (!parts.length) throw new Error("Enter at least one nonnegative integer");
    return parts.map((s) => { if (!/^\d+$/.test(s)) throw new Error(`Invalid nonnegative integer: ${s}`); return s; });
  };
  const showBusy = (out, msg) => { const c = el("div", "result-card"); c.appendChild(el("div", "preset-label", msg)); out.replaceChildren(c); };
  const showErr = (out, err) => out.replaceChildren(el("div", "err-banner", `Error: ${err && err.message ? err.message : String(err)}`));
  const mkSelect = (opts) => { const s = el("select"); opts.forEach(([v, l]) => { const o = el("option", "", l); o.value = v; s.appendChild(o); }); return s; };

  async function reqJson(url, payload) {
    const opts = payload === undefined ? {} : { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify(payload) };
    const resp = await fetch(url, opts);
    const text = await resp.text();
    let data = {};
    try { data = text ? JSON.parse(text) : {}; } catch (_) { data = { error: text || `HTTP ${resp.status}` }; }
    if (!resp.ok || data.ok === false) throw new Error(data.error || `HTTP ${resp.status}`);
    return data;
  }
  const postJson = (url, payload) => reqJson(url, payload);
  const getJson = (url) => reqJson(url);

  const INVERSE_PRESETS = [
    ["2^k * x (L1 MatrixPowerLift)", "hier", "1", 500, 16, true, [
      [[2, 3, 0, 0], [0, 12, null, null]],
      [[3, 5, 0, 0], [0, 40, null, null]],
      [[5, 2, 0, 0], [0, 64, null, null]],
    ]],
    ["Multiply a*b (L1 PrimeBodyLift)", "hier", "1", 2000, 16, true, [
      [[2, 3, 0, 0], [0, 3, 6, null]],
      [[3, 5, 1, 0], [0, 5, 16, null]],
      [[4, 2, 0, 0], [0, 2, 8, null]],
    ]],
    ["Flat L0 Swap/Add (PrimeAtlas)", "l0", "1", 500, 16, true, [
      [[2, 3], [0, 5]],
      [[4, 1], [0, 5]],
    ]],
  ];

  const TIPL_PRESETS = [
    ["PID 19 · CALL", "canonical", true, "CALL (0) {\n  (1) -> ()\n}"],
    ["PID 415 · Depth-2 CALL", "canonical", false, "CALL (0) {\n  CALL (1) {\n    (2) -> ()\n  }\n}"],
    ["Guarded L0 Delta", "l0", false, "# Guarded L0 delta op\n(0, 1) | (2) -> (3)\n(3) -> (0)"],
    ["2^k * x CALL", "canonical", false, "CALL (0) {\n  (1) -> (2, 3)\n  (2) -> (1)\n  (3) -> (1)\n}"],
  ];

  function drawGenealogyCanvas(canvas, data) {
    const nodes = Array.isArray(data.nodes) ? data.nodes : [];
    const edges = Array.isArray(data.edges) ? data.edges : [];
    const dpr = Math.min(2, window.devicePixelRatio || 1);
    const width = Math.max(520, canvas.clientWidth || 720);
    const height = 270;
    canvas.width = Math.round(width * dpr);
    canvas.height = Math.round(height * dpr);
    canvas.style.width = `${width}px`;
    canvas.style.height = `${height}px`;
    const ctx = canvas.getContext("2d");
    if (!ctx) return;
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);

    const light = document.documentElement.dataset.theme === "light";
    ctx.fillStyle = light ? "#f8fafc" : "#0b1120";
    ctx.fillRect(0, 0, width, height);
    ctx.strokeStyle = light ? "#cbd5e1" : "#1e293b";
    ctx.strokeRect(0.5, 0.5, width - 1, height - 1);

    if (!nodes.length) {
      ctx.fillStyle = light ? "#475569" : "#94a3b8";
      ctx.font = "13px monospace";
      ctx.fillText("No genealogy nodes returned.", 16, 32);
      return;
    }

    const parseBigOffset = (raw) => {
      try { return BigInt(String(raw ?? "0").trim()); } catch (_) { return 0n; }
    };
    const colBuckets = new Map();
    nodes.forEach((n) => {
      const colKey = n.role === "primordial" ? "primordial" : parseBigOffset(n.offset).toString();
      if (!colBuckets.has(colKey)) colBuckets.set(colKey, []);
      colBuckets.get(colKey).push(n);
    });
    const sortedKeys = Array.from(colBuckets.keys()).sort((a, b) => {
      if (a === b) return 0;
      if (a === "primordial") return -1;
      if (b === "primordial") return 1;
      const ba = BigInt(a), bb = BigInt(b);
      return ba < bb ? -1 : (ba > bb ? 1 : 0);
    });
    const padX = 56, padY = 44;
    const stepX = sortedKeys.length > 1 ? (width - padX * 2) / (sortedKeys.length - 1) : 0;
    const pos = new Map();
    sortedKeys.forEach((k, ci) => {
      const bucket = colBuckets.get(k);
      const x = sortedKeys.length > 1 ? padX + ci * stepX : width / 2;
      const stepY = (height - padY * 2) / Math.max(1, bucket.length);
      bucket.forEach((n, ri) => {
        pos.set(n.id, { x, y: padY + stepY * (ri + 0.5), node: n });
      });
    });

    const roleColor = {
      primordial: light ? "#059669" : "#10b981",
      past: light ? "#2563eb" : "#3b82f6",
      root: light ? "#d97706" : "#f59e0b",
      future: light ? "#9333ea" : "#a855f7",
    };

    ctx.lineWidth = 1.6;
    ctx.font = "10px monospace";
    edges.forEach((e) => {
      const a = pos.get(e.from), b = pos.get(e.to);
      if (!a || !b) return;
      ctx.strokeStyle = light ? "#64748b" : "#475569";
      ctx.beginPath();
      if (e.from === e.to) {
        ctx.arc(a.x, a.y - 18, 12, 0, Math.PI * 2);
      } else {
        ctx.moveTo(a.x, a.y);
        ctx.lineTo(b.x, b.y);
      }
      ctx.stroke();
      if (e.from !== e.to) {
        const ang = Math.atan2(b.y - a.y, b.x - a.x);
        const ax = b.x - Math.cos(ang) * 14, ay = b.y - Math.sin(ang) * 14;
        ctx.beginPath();
        ctx.moveTo(ax, ay);
        ctx.lineTo(ax - Math.cos(ang - 0.4) * 7, ay - Math.sin(ang - 0.4) * 7);
        ctx.lineTo(ax - Math.cos(ang + 0.4) * 7, ay - Math.sin(ang + 0.4) * 7);
        ctx.closePath();
        ctx.fillStyle = light ? "#64748b" : "#64748b";
        ctx.fill();
      }
      if (e.label) {
        ctx.fillStyle = light ? "#475569" : "#94a3b8";
        ctx.fillText(shortStr(e.label, 14), (a.x + b.x) / 2 - 14, (a.y + b.y) / 2 - 5);
      }
    });

    pos.forEach(({ x, y, node }) => {
      const col = roleColor[node.role] || "#64748b";
      const r = node.role === "root" ? 13 : 10;
      ctx.beginPath();
      ctx.arc(x, y, r, 0, Math.PI * 2);
      ctx.fillStyle = col;
      ctx.fill();
      ctx.strokeStyle = light ? "#ffffff" : "#0f172a";
      ctx.lineWidth = 2;
      ctx.stroke();

      ctx.fillStyle = light ? "#0f172a" : "#e2e8f0";
      ctx.font = "11px monospace";
      const vec = Array.isArray(node.state) ? `[${node.state.map((v) => shortStr(v, 10)).join(",")}]` : "";
      ctx.textAlign = "center";
      ctx.fillText(vec, x, y + r + 13);
      ctx.fillStyle = light ? "#475569" : "#94a3b8";
      ctx.font = "10px monospace";
      ctx.fillText(`${node.role} (${node.offset})`, x, y - r - 5);
    });
    ctx.textAlign = "left";
  }

  function initLab() {
    const root = document.getElementById("tab-lab");
    if (!root) return;

    const head = el("div", "panel-head");
    const hLeft = el("div");
    hLeft.append(
      el("h1", "", "Blind Studio v5 \u00b7 Lab & Specimens"),
      el("p", "subtitle", "1-Click Specimen Gallery, L0/L1 CALL-Lift Inverse Synthesis, Readable TIPL Compiler, and Visual Causal Genealogy & PhaseAtlas DAG.")
    );
    const hBadges = el("div", "badge-group");
    hBadges.append(badge("STUDIO v5", "strict"), badge("785b Universal CTS", "prime"), badge("Zero-InnerHTML", "lean"));
    head.append(hLeft, hBadges);

    const subtabs = el("div", "subtabs");
    subtabs.setAttribute("role", "tablist");
    const panels = {};
    const tabBtns = {};
    const switchLabSub = (name) => {
      Object.entries(tabBtns).forEach(([k, b]) => b.classList.toggle("active", k === name));
      Object.entries(panels).forEach(([k, p]) => p.classList.toggle("active", k === name));
    };
    [
      ["specimens", "1-Click Specimens"],
      ["inverse", "Inverse Synthesis (L0 + L1)"],
      ["tipl", "TIPL -> PID Compiler"],
      ["genealogy", "Visual Genealogy & PhaseAtlas"],
    ].forEach(([k, lbl], idx) => {
      const b = mkBtn(lbl, idx === 0 ? "subtab active" : "subtab", () => switchLabSub(k));
      tabBtns[k] = b;
      subtabs.appendChild(b);
      const p = el("div", idx === 0 ? "subpanel active" : "subpanel");
      panels[k] = p;
    });

    // === 1. Specimen Gallery ===
    const specList = el("div", "output-area");
    const specRefresh = mkBtn("Reload Specimens", "btn-sm", () => loadSpecimens());
    const specBar = el("div", "control-card");
    specBar.append(el("div", "preset-label", "Curated Blind v2.4.0 landmarks loaded live from GET /api/specimens"), specRefresh);
    panels.specimens.append(specBar, specList);

    // === 2. Inverse Synthesis (L0 + L1 CALL-Lift) ===
    const invCard = el("div", "control-card");
    const invPresetRow = el("div", "chip-row");
    const invModeSel = mkSelect([["hier", "L1 CALL-Lift (PrimeBodyLift / K1Mitm / MatrixPower)"], ["l0", "Flat L0 PrimeAtlas MITM"]]);
    const invP0 = el("input"); invP0.type = "text"; invP0.value = "1";
    const invCount = el("input"); invCount.type = "number"; invCount.min = "10"; invCount.max = "100000"; invCount.value = "500";
    const invTimer = el("input"); invTimer.type = "number"; invTimer.min = "1"; invTimer.max = "256"; invTimer.value = "16";
    const invGuarded = el("input"); invGuarded.type = "checkbox"; invGuarded.checked = true;
    const invGuardLbl = el("label", "check-field"); invGuardLbl.append(invGuarded, el("span", "", "Allow Guarded CALL"));
    const invPairs = el("textarea"); invPairs.rows = 6; invPairs.spellcheck = false;
    invPairs.value = JSON.stringify(INVERSE_PRESETS[0][6], null, 2);
    const invOut = el("div", "output-area");

    async function runInverse() {
      showBusy(invOut, "Synthesizing Blind program from I/O pairs...");
      try {
        const pairs = JSON.parse(invPairs.value);
        const payload = {
          mode: invModeSel.value,
          p0: invP0.value.trim() || "1",
          count: Number(invCount.value) || 500,
          max_timer: Number(invTimer.value) || 16,
          allow_guarded: invGuarded.checked,
          pairs,
        };
        const d = await postJson("/api/inverse-hier", payload);
        const card = el("div", "result-card");
        const found = Boolean(d.found || (d.inverse && d.inverse.found));
        const pid = d.pid || (d.inverse && d.inverse.pid) || "-";
        const kind = d.kind || (d.inverse && d.inverse.kind) || payload.mode;
        const bg = el("div", "badge-group");
        bg.append(badge(found ? "SYNTHESIZED" : "NO MATCH", found ? "strict" : "warn"), badge(String(kind), "prime"));
        card.append(bg, mkKv([
          ["Canonical PID", shortStr(pid, 48)],
          ["Mode", payload.mode],
          ["Verified Pairs", d.verified_pairs ?? (d.inverse && d.inverse.verified_pairs) ?? "-"],
          ["Atlas Count", d.atlas_count ?? payload.count],
        ]), el("pre", "code-pre", JSON.stringify(d, null, 2)));
        invOut.replaceChildren(card);
      } catch (err) { showErr(invOut, err); }
    }

    INVERSE_PRESETS.forEach(([lbl, mode, p0, cnt, tmr, grd, pairs]) => {
      invPresetRow.appendChild(mkBtn(lbl, "chip", () => {
        invModeSel.value = mode; invP0.value = p0; invCount.value = String(cnt);
        invTimer.value = String(tmr); invGuarded.checked = grd;
        invPairs.value = JSON.stringify(pairs, null, 2);
      }));
    });
    const invRow1 = el("div", "form-row");
    invRow1.append(mkField("Mode", invModeSel), mkField("p0", invP0, "field field-sm"),
      mkField("Count", invCount, "field field-sm"), mkField("Max Timer", invTimer, "field field-sm"), invGuardLbl,
      mkBtn("Synthesize PID", "btn-primary", runInverse));
    const invPBar = el("div", "preset-bar");
    invPBar.append(el("span", "preset-label", "Presets:"), invPresetRow);
    invCard.append(invPBar, invRow1, mkField("I/O Pairs JSON (use null for output wildcards)", invPairs));
    panels.inverse.append(invCard, invOut);

    // === 3. Readable TIPL -> Canonical PID Compiler ===
    const tiplCard = el("div", "control-card");
    const tiplPresetRow = el("div", "chip-row");
    const tiplSrc = el("textarea"); tiplSrc.rows = 6; tiplSrc.spellcheck = false;
    tiplSrc.value = TIPL_PRESETS[0][3];
    const tiplLim = mkSelect([["canonical", "Canonical (Full)"], ["l0", "L0 (Flat)"], ["d0", "D0 (Delta-Free)"]]);
    const tiplRed = el("input"); tiplRed.type = "checkbox"; tiplRed.checked = true;
    const tiplRedLbl = el("label", "check-field"); tiplRedLbl.append(tiplRed, el("span", "", "Run Live L1 -> L0 Reduction"));
    const tiplOut = el("div", "output-area");

    async function runCompileTipl() {
      showBusy(tiplOut, "Compiling readable TIPL to canonical pid-tree-v1...");
      try {
        const d = await postJson("/api/compile-tipl", {
          source: tiplSrc.value,
          limits: tiplLim.value,
          reduce_l1: tiplRed.checked,
        });
        const card = el("div", "result-card");
        const bg = el("div", "badge-group");
        bg.append(badge(`PID ${shortStr(d.pid, 32)}`, "strict"), badge(`${d.pid_bits} bits`, "prime"), badge(`depth=${d.depth}`, "gf2"));
        if (d.l1_reduction) bg.append(badge(`L1->L0: ${d.l1_reduction.regime}`, "lean"));
        const kv = mkKv([
          ["Canonical PID", d.pid],
          ["Width / Ops", `${d.width} vars / ${d.ops_count} ops`],
          ["Limits", d.limits],
          ["L1 -> L0 Flat PID", d.l1_reduction ? (d.l1_reduction.pid || "(inline)") : "not reduced"],
        ]);
        const traceBtn = mkBtn("Trace Genealogy ->", "btn-sm", () => {
          genPid.value = String(d.pid);
          genLim.value = d.limits === "l0" || d.limits === "d0" ? d.limits : "canonical";
          genState.value = Array.from({ length: Math.max(1, Number(d.width) || 2) }, (_, i) => (i === 0 ? "3" : "1")).join(", ");
          switchLabSub("genealogy");
          runGenealogy();
        });
        card.append(bg, kv, traceBtn, el("div", "preset-label", "Canonical Formatted TIPL"), el("pre", "code-pre", d.pretty || ""));
        if (d.l1_reduction) {
          card.append(el("div", "preset-label", "L1 -> L0 Symbolic Reduction"), el("pre", "code-pre", JSON.stringify(d.l1_reduction, null, 2)));
        }
        tiplOut.replaceChildren(card);
      } catch (err) { showErr(tiplOut, err); }
    }

    TIPL_PRESETS.forEach(([lbl, lim, red, src]) => {
      tiplPresetRow.appendChild(mkBtn(lbl, "chip", () => {
        tiplLim.value = lim; tiplRed.checked = red; tiplSrc.value = src;
      }));
    });
    const tiplPBar = el("div", "preset-bar");
    tiplPBar.append(el("span", "preset-label", "Examples:"), tiplPresetRow);
    const tiplRow = el("div", "form-row");
    tiplRow.append(mkField("Limits", tiplLim), tiplRedLbl, mkBtn("Compile TIPL -> PID", "btn-primary", runCompileTipl));
    tiplCard.append(tiplPBar, mkField("Readable TIPL Source", tiplSrc), tiplRow);
    panels.tipl.append(tiplCard, tiplOut);

    // === 4. Visual Genealogy & PhaseAtlas Graph ===
    const genCard = el("div", "control-card");
    const genPid = el("input"); genPid.type = "text"; genPid.value = "6399";
    const genLim = mkSelect([["l0", "L0 (Flat)"], ["d0", "D0 (Delta-Free)"], ["canonical", "Canonical"]]);
    const genState = el("input"); genState.type = "text"; genState.value = "3, 1000000000000000000, 0";
    const genStop = el("input"); genStop.type = "number"; genStop.min = "0"; genStop.value = "0";
    const genPast = el("input"); genPast.type = "number"; genPast.min = "0"; genPast.max = "6"; genPast.value = "4";
    const genFut = el("input"); genFut.type = "number"; genFut.min = "0"; genFut.max = "16"; genFut.value = "6";
    const genOut = el("div", "output-area");
    let lastGenData = null, lastGenCanvas = null;

    const parseIntClamped = (raw, minV, maxV, fallback) => {
      const t = String(raw ?? "").trim();
      if (!t) return fallback;
      const n = Number(t);
      if (!Number.isFinite(n)) return fallback;
      return Math.min(maxV, Math.max(minV, Math.trunc(n)));
    };

    async function runGenealogy() {
      showBusy(genOut, "Tracing causal genealogy, exact age, and PhaseAtlas densities...");
      try {
        const d = await postJson("/api/genealogy", {
          pid: genPid.value.trim(),
          limits: genLim.value,
          state: parseCsvDecs(genState.value),
          stop_var: parseIntClamped(genStop.value, 0, 64, 0),
          past_depth: parseIntClamped(genPast.value, 0, 6, 4),
          future_steps: parseIntClamped(genFut.value, 0, 16, 6),
        });
        lastGenData = d;
        const card = el("div", "result-card");
        const bg = el("div", "badge-group");
        bg.append(
          badge(`Age: ${d.age_kind}`, "prime"),
          badge(`Fate: ${d.fate}`, d.proven_never ? "strict" : "warn"),
          badge(`Phase: ${d.phase || "-"}`, "gf2")
        );
        const canvas = el("canvas");
        canvas.style.display = "block";
        canvas.style.width = "100%";
        canvas.style.borderRadius = "8px";
        canvas.style.margin = "8px 0";
        lastGenCanvas = canvas;

        const kv = mkKv([
          ["Exact Age", d.exact_age ?? d.age_kind],
          ["Accelerated Steps", d.accelerated_steps ?? "0"],
          ["Primordial", Array.isArray(d.primordial) ? `[${d.primordial.join(", ")}]` : "-"],
          ["Halt / Never Density", `${fmtRat(d.halt_density)} / ${fmtRat(d.never_density)}`],
        ]);
        const nodeLines = (d.nodes || []).map((n) => `#${n.id} [${n.role}, t=${n.offset}] = [${(n.state || []).join(", ")}]`).join("\n");
        const edgeLines = (d.edges || []).map((e) => `#${e.from} -> #${e.to}${e.label ? ` (${e.label})` : ""}`).join("\n");
        card.append(bg, kv, canvas,
          el("div", "preset-label", `Nodes (${(d.nodes || []).length}) & Edges (${(d.edges || []).length})`),
          el("pre", "code-pre", `${nodeLines}\n---\n${edgeLines || "(no edges)"}`));
        genOut.replaceChildren(card);
        requestAnimationFrame(() => drawGenealogyCanvas(canvas, d));
      } catch (err) { showErr(genOut, err); }
    }

    const genRow1 = el("div", "form-row");
    genRow1.append(mkField("PID", genPid), mkField("Limits", genLim),
      mkField("State (comma \u2115)", genState, "field field-grow"), mkField("Stop", genStop, "field field-sm"));
    const genRow2 = el("div", "form-row");
    genRow2.append(mkField("Past Depth", genPast, "field field-sm"), mkField("Future Steps", genFut, "field field-sm"),
      mkBtn("Trace Genealogy", "btn-primary", runGenealogy));
    genCard.append(genRow1, genRow2);
    panels.genealogy.append(genCard, genOut);

    // === Specimen Loader ===
    let specLoaded = false;
    async function loadSpecimens() {
      showBusy(specList, "Loading Blind v2.4.0 specimen gallery...");
      try {
        const d = await getJson("/api/specimens");
        const grid = el("div", "factor-grid");
        (d.specimens || []).forEach((sp) => {
          const c = el("div", "result-card");
          const top = el("div", "badge-group");
          top.append(badge(sp.badge || "Specimen", "prime"), badge(`PID ${shortStr(sp.pid, 20)}`, "strict"));
          c.append(top, el("div", "stage-title", sp.title), el("p", "subtitle", sp.summary));
          if (sp.pid_bits) {
            c.appendChild(mkKv([["Bits", `${sp.pid_bits}b`], ["Ops / Vars", `${sp.ops_count} / ${sp.width}`], ["Guards", sp.guard_count]]));
          }
          const acts = el("div", "badge-group");
          if (sp.id !== "universal_cts_l0") {
            acts.appendChild(mkBtn("Trace Genealogy", "btn-sm", () => {
              genPid.value = String(sp.pid);
              genLim.value = sp.limits || "l0";
              genState.value = (sp.state || ["1", "1"]).join(", ");
              genStop.value = String(sp.stop_var ?? 0);
              switchLabSub("genealogy");
              runGenealogy();
            }));
          }
          if (sp.tipl_source) {
            acts.appendChild(mkBtn("Open in TIPL Compiler", "btn-sm", () => {
              tiplSrc.value = sp.tipl_source;
              tiplLim.value = sp.limits || "canonical";
              tiplRed.checked = (sp.limits === "canonical");
              switchLabSub("tipl");
              runCompileTipl();
            }));
          }
          if (Array.isArray(sp.inverse_pairs)) {
            acts.appendChild(mkBtn("Load Inverse Pairs", "btn-sm", () => {
              invModeSel.value = sp.inverse_mode || "hier";
              invPairs.value = JSON.stringify(sp.inverse_pairs, null, 2);
              switchLabSub("inverse");
            }));
          }
          c.appendChild(acts);
          grid.appendChild(c);
        });
        specList.replaceChildren(grid);
        specLoaded = true;
      } catch (err) { showErr(specList, err); }
    }

    root.replaceChildren(head, subtabs, panels.specimens, panels.inverse, panels.tipl, panels.genealogy);

    document.addEventListener("blind:tab-change", (ev) => {
      if (ev && ev.detail && ev.detail.tab === "lab" && !specLoaded) loadSpecimens();
    });
    if (typeof MutationObserver !== "undefined") {
      new MutationObserver(() => {
        if (lastGenData && lastGenCanvas) drawGenealogyCanvas(lastGenCanvas, lastGenData);
      }).observe(document.documentElement, { attributes: true, attributeFilter: ["data-theme"] });
    }
    if (root.classList.contains("active")) loadSpecimens();
  }

  if (document.readyState === "loading") document.addEventListener("DOMContentLoaded", initLab);
  else initLab();
})();
