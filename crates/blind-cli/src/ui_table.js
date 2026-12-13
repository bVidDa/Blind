/*
 * Blind Studio v5 — Grand Table Atlas Frontend (ES2020, strict, 100% offline, XSS-safe DOM).
 * Endpoints: POST /api/table-window, POST /api/table-cell, POST /api/past_tree, POST /api/past_age, POST /api/phase_atlas, POST /api/prove, POST /api/macro-pyramid, POST /api/query-programs
 */
(() => {
  "use strict";

  const GRID_SIZES = [32, 64, 128, 256];
  const PRESETS = [
    { id: "origin", name: "Origin (1 \u00d7 1)", sub: "p0=1, s0=1 \u00b7 G\u00f6del \u00b7 1-Step",
      p0: "1", s0: "1", coord: "godel", mode: "one_step", prime_only: false },
    { id: "cryptids28", name: "L0 28-bit Cryptids", sub: "p0=2^28, s0=1 \u00b7 G\u00f6del \u00b7 Fate \u00b7 Primes",
      p0: "268435456", s0: "1", coord: "godel", mode: "fate", prime_only: true },
    { id: "deep48", name: "Deep 48-bit \u00d7 10^30", sub: "p0=2^48, s0=10^30 \u00b7 G\u00f6del \u00b7 1-Step",
      p0: "281474976710656", s0: "1000000000000000000000000000000", coord: "godel", mode: "one_step", prime_only: false },
    { id: "morton48", name: "Morton Hypercube", sub: "p0=2^48, s0=10^30 \u00b7 Morton \u00b7 1-Step",
      p0: "281474976710656", s0: "1000000000000000000000000000000", coord: "morton", mode: "one_step", prime_only: false },
    { id: "past_forest", name: "Past Forest (Primes)", sub: "p0=1, s0=1 \u00b7 G\u00f6del \u00b7 Past P\u207b\u00b9 \u00b7 Primes",
      p0: "1", s0: "1", rows: 64, cols: 64, coord: "godel", mode: "past", prime_only: true },
    { id: "age_primes", name: "Exact Age (Primes)", sub: "p0=1, s0=1 \u00b7 G\u00f6del \u00b7 Age P\u207b\u221e \u00b7 Primes",
      p0: "1", s0: "1", rows: 64, cols: 64, coord: "godel", mode: "age", prime_only: true },
  ];

  // Accessible high-contrast palettes: [label, darkRgb, lightRgb]
  const STEP_PALETTE = [
    ["Identity", [43, 54, 72], [203, 213, 225]],
    ["Grow", [16, 185, 129], [5, 150, 105]],
    ["Shrink", [245, 158, 11], [217, 119, 6]],
    ["BalancedShift", [59, 130, 246], [37, 99, 235]],
    ["Halt/Zero", [239, 68, 68], [220, 38, 38]],
  ];
  const FATE_PALETTE = [
    ["Fixed", [100, 116, 139], [148, 163, 184]],
    ["Periodic", [168, 85, 247], [147, 51, 234]],
    ["Halts", [239, 68, 68], [220, 38, 38]],
    ["ProvedNever", [16, 185, 129], [5, 150, 105]],
    ["Diverges", [249, 115, 22], [234, 88, 12]],
    ["Open", [6, 182, 212], [8, 145, 178]],
  ];
  const PAST_PALETTE = [
    ["Garden of Eden (deg\u207b=0)", [16, 185, 129], [5, 150, 105]],
    ["Unique Past (deg\u207b=1)", [59, 130, 246], [37, 99, 235]],
    ["Finite Funnel (deg\u207b\u22652)", [245, 158, 11], [217, 119, 6]],
    ["Infinite Ray (deg\u207b=\u221e)", [217, 70, 239], [162, 28, 175]],
    ["Unknown (CALL)", [100, 116, 139], [148, 163, 184]],
  ];
  const AGE_PALETTE = [
    ["GoE", [16, 185, 129], [5, 150, 105]],
    ["Finite Age", [14, 165, 233], [2, 132, 199]],
    ["Cycle", [168, 85, 247], [147, 51, 234]],
    ["InfRay", [244, 63, 94], [225, 29, 72]],
    ["Unknown", [100, 116, 139], [148, 163, 184]],
  ];

  const el = (tag, cls, text) => {
    const n = document.createElement(tag);
    if (cls) n.className = cls;
    if (text !== undefined && text !== null) n.textContent = String(text);
    return n;
  };
  const badge = (text, kind = "muted") => el("span", `badge badge-${kind}`, text);
  const mkBtn = (label, cls, fn) => { const b = el("button", cls, label); b.type = "button"; b.addEventListener("click", fn); return b; };
  const mkField = (label, input, cls = "field") => { const w = el("label", cls); w.append(el("span", "", label), input); return w; };
  const mkSelect = (id, opts, val, onChange) => {
    const s = el("select"); if (id) s.id = id;
    opts.forEach(([v, lbl]) => { const o = el("option", "", lbl); o.value = String(v); s.appendChild(o); });
    s.value = String(val); s.addEventListener("change", onChange); return s;
  };
  const rgbCss = (rgb) => `rgb(${rgb[0]}, ${rgb[1]}, ${rgb[2]})`;
  const isLight = () => document.documentElement.dataset.theme === "light";
  const clamp1 = (v) => (v < 1n ? 1n : v);
  const parseBigPos = (str, fb = 1n) => { const s = String(str ?? "").trim(); return /^\d+$/.test(s) ? clamp1(BigInt(s)) : fb; };
  const shortBig = (s) => { const t = String(s ?? ""); return t.length <= 16 ? t : `${t.slice(0, 7)}\u2026${t.slice(-5)} (${t.length}d)`; };
  const fmtVec = (v) => (v === null || v === undefined ? "-" : Array.isArray(v) ? `[${v.map(String).join(", ")}]` : String(v));
  const fmtUs = (us) => {
    if (us === null || us === undefined) return "-";
    const n = Number(us); if (!Number.isFinite(n)) return String(us);
    if (n >= 1e6) return `${(n / 1e6).toFixed(2)} s`;
    return n >= 1e3 ? `${(n / 1e3).toFixed(2)} ms (${n} \u00b5s)` : `${n} \u00b5s`;
  };
  const fmtRate = (cps) => {
    if (cps === null || cps === undefined) return "-";
    const n = Number(cps); if (!Number.isFinite(n)) return String(cps);
    return n >= 1e6 ? `${(n / 1e6).toFixed(2)}M /s` : n >= 1e3 ? `${(n / 1e3).toFixed(1)}k /s` : `${n} /s`;
  };
  const fmtX100 = (v) => (v === null || v === undefined ? "-"
    : !Number.isFinite(Number(v)) ? String(v)
    : `${(Number(v) / 100).toFixed(2)}\u00d7`);
  const fmtPermille = (v) => (v === null || v === undefined ? "\u2014"
    : !Number.isFinite(Number(v)) ? String(v)
    : `${(Number(v) / 10).toFixed(1)}%`);
  const normStateIn = (raw) => {
    if (Array.isArray(raw)) return raw.map((x) => String(x).trim());
    if (typeof raw === "number") return [String(Math.max(0, Math.trunc(raw)))];
    if (typeof raw === "string") {
      const t = raw.trim().replace(/^\[|\]$/g, "");
      return t ? t.split(/[\s,]+/).filter(Boolean) : ["0"];
    }
    return ["0"];
  };

  async function postJson(url, payload, signal) {
    const resp = await fetch(url, { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify(payload), signal });
    const text = await resp.text();
    let data = {};
    try { data = text ? JSON.parse(text) : {}; } catch (_) { data = { error: text || `HTTP ${resp.status}` }; }
    if (!resp.ok || data.ok === false) { const e = new Error(data.error || `HTTP ${resp.status}`); e.status = resp.status; throw e; }
    return data;
  }

  async function copyText(text, btn) {
    if (!text) return;
    try {
      if (navigator.clipboard && navigator.clipboard.writeText) await navigator.clipboard.writeText(text);
      if (btn) { const prev = btn.textContent; btn.textContent = "Copied"; setTimeout(() => { btn.textContent = prev; }, 1200); }
    } catch (_) { /* clipboard unavailable */ }
  }
  function downloadFile(name, content) {
    const url = URL.createObjectURL(new Blob([content], { type: "text/plain;charset=utf-8" }));
    const a = el("a"); a.href = url; a.download = name; document.body.appendChild(a); a.click(); a.remove();
    setTimeout(() => URL.revokeObjectURL(url), 1000);
  }
  function mkCodeBox(title, kind, code, filename) {
    const box = el("div", "code-box"), head = el("div", "code-head"), left = el("div", "badge-group"), acts = el("div", "badge-group");
    left.append(badge(title, kind), el("span", "preset-label", `${code.split("\n").length} lines`));
    const cp = mkBtn("Copy", "btn-sm", () => copyText(code, cp));
    acts.append(cp, mkBtn("Download", "btn-sm", () => downloadFile(filename, code)));
    head.append(left, acts); box.append(head, el("pre", "code-pre", code)); return box;
  }

  function initGrandTable() {
    const root = document.getElementById("tab-table");
    if (!root) return;

    const st = {
      p0: 1n, s0: 1n, rows: 64, cols: 64, coord: "godel", mode: "one_step", horizon: 4,
      limits: "l0", prime_only: false, activePreset: "origin", loaded: false,
      windowData: null, hoverCell: null, selectedCell: null, drag: null,
      winSeq: 0, cellSeq: 0, winAbort: null, offCanvas: document.createElement("canvas"),
    };

    // === Header & Telemetry Strip ===
    const head = el("div", "panel-head"), headTxt = el("div"), headBadges = el("div", "badge-group");
    headTxt.append(el("h1", "", "Grand Table Atlas \u2014 G(p, s)"),
      el("p", "subtitle", "Arbitrary-precision G\u00f6del p-adic & Morton Z-Order bidirectional phase map (P forward & P\u207b\u00b9 Forest of the Past / Garden of Eden). Scroll to zoom, drag to pan, click any cell to inspect & prove."));
    headBadges.append(badge("BigInt Exact", "strict"), badge("G\u00f6del / Morton", "prime"), badge("P / P\u207b\u00b9 Past", "gf2"), badge("Canvas2D HiDPI", "lean"));
    head.append(headTxt, headBadges);

    const telemGrid = el("div", "table-telemetry"), telemVals = {}, telemCards = {};
    [["elapsed_us", "Elapsed", "accent"], ["cells_per_sec", "Throughput", "strict"],
      ["horizontal_collapse", "Horiz. Collapse", ""], ["suffix_sharing", "Suffix Sharing", ""],
      ["morton_affine_rows", "Morton Affine", ""], ["noop_pct", "No-op %", ""], ["primes_rendered", "Primes Rendered", "prime"],
      ["goe_pct", "GoE %", "goe hidden"], ["inf_ray_pct", "Infinite Ray %", "ray hidden"],
      ["age_finite_pct", "Finite Age %", "accent hidden"], ["age_cycle_ray_pct", "Cycle / InfRay", "ray hidden"],
    ].forEach(([key, label, cls]) => {
      const card = el("div", cls ? `telem-card ${cls}` : "telem-card"), val = el("div", "telem-v", "-");
      telemCards[key] = card; telemVals[key] = val; card.append(el("div", "telem-k", label), val); telemGrid.appendChild(card);
    });

    // === Left Control Bar ===
    const ctrlCol = el("aside", "table-controls"), presetWrap = el("div", "table-presets"), presetBtns = new Map();
    PRESETS.forEach((p) => {
      const b = el("button", "table-preset-btn"); b.type = "button";
      b.append(el("span", "", p.name), el("span", "table-preset-sub", p.sub));
      b.addEventListener("click", () => applyPreset(p));
      presetBtns.set(p.id, b); presetWrap.appendChild(b);
    });

    const p0Input = el("input"); p0Input.id = "tableP0Input"; p0Input.type = "text"; p0Input.autocomplete = "off"; p0Input.value = "1";
    const s0Input = el("input"); s0Input.id = "tableS0Input"; s0Input.type = "text"; s0Input.autocomplete = "off"; s0Input.value = "1";
    const nudgeRow = el("div", "table-nudge-row");
    [["\u2190 s", 0n, -1n], ["s \u2192", 0n, 1n], ["\u2191 p", -1n, 0n], ["p \u2193", 1n, 0n]].forEach(([lbl, dp, ds]) => {
      nudgeRow.appendChild(mkBtn(lbl, "table-nudge-btn", () => {
        st.p0 = clamp1(st.p0 + dp * BigInt(Math.max(1, st.rows >> 1)));
        st.s0 = clamp1(st.s0 + ds * BigInt(Math.max(1, st.cols >> 1)));
        st.activePreset = null; syncInputs(); fetchWindow();
      }));
    });

    const coordSeg = el("div", "table-seg"), coordBtns = {};
    [["godel", "G\u00f6del p-adic"], ["morton", "Morton Z-Order"]].forEach(([v, lbl]) => {
      const b = mkBtn(lbl, "table-seg-btn", () => { st.coord = v; st.activePreset = null; syncInputs(); fetchWindow(); });
      coordBtns[v] = b; coordSeg.appendChild(b);
    });

    const gridSelect = mkSelect("tableGridSelect", GRID_SIZES.map((n) => [n, `${n}\u00d7${n}`]), 64, () => {
      const sz = Number(gridSelect.value) || 64; st.rows = sz; st.cols = sz; fetchWindow();
    });
    const gridMortonPair = el("div", "table-field-pair");
    gridMortonPair.append(mkField("Grid Size", gridSelect), mkField("Morton Width", el("output", "", "Per program")));

    const modeSeg = el("div", "table-seg table-seg-mode"), modeBtns = {};
    [["one_step", "1-Step \u0394", "1-Step State Delta"],
      ["horizon", "T-Step", "T-Step Horizon"],
      ["fate", "Fate G^(\u221e)", "Asymptotic Fate G^(\u221e)"],
      ["past", "Past / GoE (P\u207b\u00b9)", "Past / Garden of Eden (P\u207b\u00b9)"],
      ["age", "Age (P\u207b\u221e)", "Exact Backward Age (GoE / Finite / Cycle / InfRay)"],
    ].forEach(([v, lbl, title]) => {
      const b = mkBtn(lbl, "table-seg-btn", () => { st.mode = v; st.activePreset = null; syncInputs(); fetchWindow(); });
      b.dataset.mode = v; b.title = title;
      modeBtns[v] = b; modeSeg.appendChild(b);
    });

    const limitsSelect = mkSelect("tableLimitsSelect", [["l0", "L0 (flat)"], ["d0", "D0 (delta-free)"], ["canonical", "Canonical"]], "l0", () => {
      st.limits = limitsSelect.value; fetchWindow();
    });
    const horInput = el("input"); horInput.id = "tableHorizonInput"; horInput.type = "number"; horInput.min = "1"; horInput.max = "256"; horInput.value = "4";
    horInput.addEventListener("change", () => {
      st.horizon = Math.min(256, Math.max(1, Number(horInput.value) || 1)); horInput.value = String(st.horizon);
      if (st.mode === "horizon") fetchWindow();
    });
    const limHorPair = el("div", "table-field-pair");
    limHorPair.append(mkField("Limits", limitsSelect), mkField("Horizon T", horInput));

    const primeLbl = el("label", "check-field"), primeChk = el("input");
    primeChk.id = "tablePrimeOnlyChk"; primeChk.type = "checkbox";
    primeChk.addEventListener("change", () => { st.prime_only = primeChk.checked; st.activePreset = null; syncInputs(); fetchWindow(); });
    primeLbl.append(primeChk, el("span", "", "Prime Programs Only"));

    const renderBtn = mkBtn("Render Window", "btn-primary", () => { readOriginInputs(); fetchWindow(); });
    [p0Input, s0Input].forEach((inp) => inp.addEventListener("keydown", (ev) => { if (ev.key === "Enter") { readOriginInputs(); fetchWindow(); } }));

    ctrlCol.append(
      el("div", "table-section-title", "Quick Navigation Presets"), presetWrap,
      el("div", "table-section-title", "Window Origin (BigInt)"),
      mkField("p0 (Program ID origin)", p0Input), mkField("s0 (State origin)", s0Input), nudgeRow,
      el("div", "table-section-title", "Coordinate System"), coordSeg, gridMortonPair,
      el("div", "table-section-title", "Render Mode"), modeSeg, limHorPair, primeLbl, renderBtn
    );

    // === Center HiDPI Interactive Canvas Stage ===
    const stageCard = el("div", "table-stage-card"), stageHead = el("div", "table-stage-head");
    const rangeTxt = el("div", "table-window-range", "Window ready"), stageTools = el("div", "table-stage-tools");
    const statusPill = badge("Idle", "muted");
    stageTools.append(statusPill, mkBtn("Zoom +", "btn-sm", () => stepZoom(-1)), mkBtn("Zoom -", "btn-sm", () => stepZoom(1)));
    stageHead.append(rangeTxt, stageTools);

    const stageErr = el("div", "err-banner hidden");
    const canvasWrap = el("div", "table-canvas-wrap"), canvas = el("canvas", "table-canvas"), tooltip = el("div", "table-tooltip hidden");
    canvasWrap.append(canvas, tooltip);

    const hoverBar = el("div", "table-hover-bar"), hoverCoord = el("span", "", "Hover over any cell to inspect coordinates");
    hoverBar.append(hoverCoord, el("span", "table-hover-hint", "Wheel: zoom \u00b7 Drag: pan \u00b7 Click: inspect"));
    const legendBar = el("div", "table-legend");

    // === Macro-Zoom (1x -> 10^6x) & Blind Query Bar ===
    const mqBar = el("div", "control-card");
    const mqRow = el("div", "form-row");
    const mqSpanSel = mkSelect("tableMacroSpan", [
      ["1000", "10\u00b3 (1k)"], ["10000", "10\u2074 (10k)"],
      ["100000", "10\u2075 (100k)"], ["1000000", "10\u2076 (1M)"],
    ], "10000", () => {});
    const mqTilesInp = el("input"); mqTilesInp.type = "number"; mqTilesInp.min = "4"; mqTilesInp.max = "64"; mqTilesInp.value = "16";
    const mqFilterSel = mkSelect("tableQueryFilter", [
      ["prime_zt", "Primes + Zero-Test"], ["age_tube", "Primes + Age Tube"],
      ["phase_mixed", "Primes + Mixed Phase"], ["never_all", "Primes + Never-All"],
    ], "prime_zt", () => {});
    const mqOut = el("div", "output-area");

    async function runMacroZoom() {
      readOriginInputs();
      const span = Number(mqSpanSel.value) || 10000;
      const tiles = Math.min(64, Math.max(4, Number(mqTilesInp.value) || 16));
      mqOut.replaceChildren(el("div", "preset-label", `Scanning Macro-Zoom pyramid (${span.toLocaleString()} PIDs across ${tiles} tiles)...`));
      try {
        const d = await postJson("/api/macro-pyramid", { p0: st.p0.toString(), total_span: span, num_tiles: tiles, include_phase_sample: false });
        const box = el("div", "result-card");
        const bg = el("div", "badge-group");
        bg.append(badge(`Macro-Zoom ${d.total_scanned} PIDs`, "strict"), badge(`${d.total_primes} primes`, "prime"), badge(fmtUs(d.elapsed_us), "muted"));
        const strip = el("div", "chip-row");
        (d.tiles || []).forEach((t) => {
          const jmp = t.exemplar_prime_pid != null ? String(t.exemplar_prime_pid) : String(t.start_pid);
          const lbl = `T${t.tile_index}: ${(t.prime_permille / 10).toFixed(1)}%P ${(t.zero_test_permille / 10).toFixed(0)}%ZT`;
          const b = mkBtn(lbl, "chip", () => { st.p0 = parseBigPos(jmp, 1n); st.limits = "l0"; st.activePreset = null; syncInputs(); fetchWindow(); });
          b.title = `[${t.start_pid}..${t.end_pid}) primes=${t.prime_count} exemplar=${jmp}`;
          strip.appendChild(b);
        });
        box.append(bg, strip);
        mqOut.replaceChildren(box);
      } catch (err) { mqOut.replaceChildren(el("div", "err-banner", `Macro-Zoom Error: ${err && err.message ? err.message : String(err)}`)); }
    }

    async function runBlindQuery() {
      readOriginInputs();
      const span = Math.min(100000, Number(mqSpanSel.value) || 10000);
      const kind = mqFilterSel.value;
      mqOut.replaceChildren(el("div", "preset-label", `Running Blind Query (${kind}) over ${span.toLocaleString()} PIDs...`));
      try {
        const d = await postJson("/api/query-programs", {
          start: st.p0.toString(), count: span, prime_only: true, limit: 24,
          zero_test_only: kind === "prime_zt",
          require_age_tube: kind === "age_tube",
          require_phase_mixed: kind === "phase_mixed",
          require_never_all: kind === "never_all",
        });
        const box = el("div", "result-card");
        const bg = el("div", "badge-group");
        bg.append(badge(`Blind Query: ${d.matched_total} hits`, "strict"), badge(`scanned ${d.scanned}`, "prime"), badge(fmtUs(d.elapsed_us), "muted"));
        const chips = el("div", "chip-row");
        (d.hits || []).forEach((h) => {
          const extra = h.age_tube_sample_age ? ` age=${shortBig(h.age_tube_sample_age)}` : (h.phase_never_num ? ` N=${h.phase_never_num}/${h.phase_never_den}` : "");
          const b = mkBtn(`PID ${h.pid} (w${h.width}, ${h.ops_count}op${extra})`, "chip", () => {
            st.p0 = parseBigPos(String(h.pid), 1n); st.limits = "l0"; st.activePreset = null; syncInputs(); fetchWindow();
          });
          chips.appendChild(b);
        });
        if (!(d.hits || []).length) chips.appendChild(el("span", "preset-label", "No matching PIDs in this span."));
        box.append(bg, chips);
        mqOut.replaceChildren(box);
      } catch (err) { mqOut.replaceChildren(el("div", "err-banner", `Blind Query Error: ${err && err.message ? err.message : String(err)}`)); }
    }

    mqRow.append(
      mkField("Macro Span", mqSpanSel, "field field-sm"),
      mkField("Tiles", mqTilesInp, "field field-sm"),
      mkBtn("Macro-Zoom", "btn-sm", runMacroZoom),
      mkField("Blind Query", mqFilterSel),
      mkBtn("Query PIDs", "btn-sm", runBlindQuery)
    );
    mqBar.append(mqRow, mqOut);
    stageCard.append(stageHead, stageErr, canvasWrap, hoverBar, legendBar, mqBar);

    // === Right 1-Click Cell Inspector Drawer ===
    const inspectorCol = el("aside", "table-inspector"), inspHead = el("div", "table-section-title"), inspBody = el("div", "output-area");
    inspHead.append(el("span", "", "Cell Inspector"), badge("1-Click", "lean"));
    inspBody.appendChild(el("div", "table-inspector-empty",
      "Click any cell on the Grand Table Atlas to inspect its TIPL tree, prime factorization, forward transition (P), Forest of the Past (P\u207b\u00b9), and Lean 4 / SMT-LIB2 proof."));
    inspectorCol.append(inspHead, inspBody);

    const layout = el("div", "table-layout");
    layout.append(ctrlCol, stageCard, inspectorCol);
    root.replaceChildren(head, telemGrid, layout);

    // === Helpers ===
    const paletteFor = (mode) => (mode === "fate" ? FATE_PALETTE : mode === "past" ? PAST_PALETTE : mode === "age" ? AGE_PALETTE : STEP_PALETTE);
    const countsFor = (d) => (!d || !d.stats ? null : (d.mode || st.mode) === "fate" ? d.stats.fate_counts : (d.mode || st.mode) === "past" ? d.stats.past_counts : (d.mode || st.mode) === "age" ? d.stats.age_counts : null);
    const codeAt = (d, r, c) => (!d || !d.codes ? 0 : Array.isArray(d.codes[r]) ? Number(d.codes[r][c] ?? 0) : Number(d.codes[r * d.cols + c] ?? 0));
    const magAt = (d, r, c) => (!d || !d.magnitudes ? 128 : Array.isArray(d.magnitudes[r]) ? Number(d.magnitudes[r][c] ?? 128) : Number(d.magnitudes[r * d.cols + c] ?? 128));
    const pidAt = (d, r) => (d && Array.isArray(d.pids) && d.pids[r] != null ? String(d.pids[r]) : (parseBigPos(d ? d.p0 : st.p0, st.p0) + BigInt(r)).toString());
    const sAt = (d, c) => (parseBigPos(d ? d.s0 : st.s0, st.s0) + BigInt(c)).toString();

    function readOriginInputs() {
      st.p0 = parseBigPos(p0Input.value, st.p0);
      st.s0 = parseBigPos(s0Input.value, st.s0);
      st.horizon = Math.min(256, Math.max(1, Number(horInput.value) || 1));
      st.activePreset = null; syncInputs();
    }

    function syncInputs() {
      p0Input.value = st.p0.toString(); s0Input.value = st.s0.toString();
      gridSelect.value = String(st.rows);
      limitsSelect.value = st.limits; horInput.value = String(st.horizon); horInput.disabled = st.mode !== "horizon";
      primeChk.checked = st.prime_only;
      Object.entries(coordBtns).forEach(([k, b]) => { b.classList.toggle("active", k === st.coord); b.setAttribute("aria-pressed", String(k === st.coord)); });
      Object.entries(modeBtns).forEach(([k, b]) => { b.classList.toggle("active", k === st.mode); b.setAttribute("aria-pressed", String(k === st.mode)); });
      presetBtns.forEach((b, id) => b.classList.toggle("active", id === st.activePreset));
      const isPast = st.mode === "past", isAge = st.mode === "age";
      telemCards.goe_pct.classList.toggle("hidden", !isPast && !isAge);
      telemCards.inf_ray_pct.classList.toggle("hidden", !isPast);
      telemCards.age_finite_pct.classList.toggle("hidden", !isAge);
      telemCards.age_cycle_ray_pct.classList.toggle("hidden", !isAge);
    }

    function applyPreset(p) {
      st.p0 = parseBigPos(p.p0, 1n); st.s0 = parseBigPos(p.s0, 1n);
      if (p.rows) st.rows = p.rows;
      if (p.cols) st.cols = p.cols;
      st.coord = p.coord; st.mode = p.mode; st.prime_only = Boolean(p.prime_only);
      st.activePreset = p.id; syncInputs(); fetchWindow();
    }

    function renderLegend(mode, counts) {
      const pal = paletteFor(mode), light = isLight(), frag = document.createDocumentFragment();
      pal.forEach(([name, rgbD, rgbL], idx) => {
        const item = el("span", "legend-item"), sw = el("span", "legend-swatch");
        sw.style.backgroundColor = rgbCss(light ? rgbL : rgbD);
        const showCnt = (mode === "fate" || mode === "past" || mode === "age") && Array.isArray(counts) && counts[idx] !== undefined;
        const cnt = showCnt ? ` (${counts[idx]})` : "";
        item.append(sw, el("span", "", `${idx}:${name}${cnt}`)); frag.appendChild(item);
      });
      legendBar.replaceChildren(frag);
    }

    function updateTelemetry(d) {
      const s = (d && d.stats) || {}, effMode = (d && d.mode) || st.mode;
      telemVals.elapsed_us.textContent = fmtUs(s.elapsed_us);
      telemVals.cells_per_sec.textContent = fmtRate(s.cells_per_sec);
      telemVals.horizontal_collapse.textContent = fmtX100(s.horizontal_collapse_x100);
      telemVals.suffix_sharing.textContent = fmtX100(s.suffix_sharing_x100);
      telemVals.morton_affine_rows.textContent = s.morton_affine_rows !== undefined ? String(s.morton_affine_rows) : "-";
      telemVals.noop_pct.textContent = s.noop_permille !== undefined ? `${(Number(s.noop_permille) / 10).toFixed(1)}%` : "-";
      telemVals.primes_rendered.textContent = s.primes_rendered !== undefined ? String(s.primes_rendered) : "-";
      const isPast = effMode === "past", isAge = effMode === "age";
      telemCards.goe_pct.classList.toggle("hidden", !isPast && !isAge);
      telemCards.inf_ray_pct.classList.toggle("hidden", !isPast);
      telemCards.age_finite_pct.classList.toggle("hidden", !isAge);
      telemCards.age_cycle_ray_pct.classList.toggle("hidden", !isAge);
      if (isPast) {
        const pc = Array.isArray(s.past_counts) && s.past_counts.length >= 4 ? s.past_counts : null;
        const pTot = pc ? pc.reduce((a, x) => a + Math.max(0, Number(x) || 0), 0) : 0;
        telemVals.goe_pct.textContent = (pc && pTot > 0) ? `${((Number(pc[0]) || 0) * 100 / pTot).toFixed(1)}% (${pc[0]})` : "\u2014";
        telemVals.inf_ray_pct.textContent = (pc && pTot > 0) ? `${((Number(pc[3]) || 0) * 100 / pTot).toFixed(1)}% (${pc[3]})` : "\u2014";
      } else if (isAge) {
        const ac = Array.isArray(s.age_counts) && s.age_counts.length >= 5 ? s.age_counts : null;
        const aTot = ac ? ac.reduce((a, x) => a + Math.max(0, Number(x) || 0), 0) : 0;
        telemVals.goe_pct.textContent = (ac && aTot > 0) ? `${((Number(ac[0]) || 0) * 100 / aTot).toFixed(1)}% (${ac[0]})` : "\u2014";
        telemVals.age_finite_pct.textContent = (ac && aTot > 0) ? `${((Number(ac[1]) || 0) * 100 / aTot).toFixed(1)}% (${ac[1]})` : "\u2014";
        telemVals.age_cycle_ray_pct.textContent = ac ? `${ac[2]} cyc / ${ac[3]} ray` : "\u2014";
      }
      const pEnd = parseBigPos(d.p0, st.p0) + BigInt(Math.max(0, (d.rows || 1) - 1));
      const sEnd = parseBigPos(d.s0, st.s0) + BigInt(Math.max(0, (d.cols || 1) - 1));
      rangeTxt.textContent = `p: [${shortBig(d.p0)} .. ${shortBig(pEnd)}] \u00d7 s: [${shortBig(d.s0)} .. ${shortBig(sEnd)}] (${d.rows}\u00d7${d.cols} ${d.coord})`;
      renderLegend(effMode, countsFor(d));
    }

    // === Canvas2D Rendering ===
    function buildOffscreen(d) {
      const rows = Math.max(1, Number(d.rows) || 1), cols = Math.max(1, Number(d.cols) || 1), off = st.offCanvas;
      off.width = cols; off.height = rows;
      const octx = off.getContext("2d"); if (!octx) return;
      const img = octx.createImageData(cols, rows), buf = img.data;
      const mode = d.mode || st.mode, pal = paletteFor(mode), idxRgb = isLight() ? 2 : 1;
      for (let r = 0; r < rows; r += 1) {
        for (let c = 0; c < cols; c += 1) {
          const code = codeAt(d, r, c), mag = magAt(d, r, c), base = (pal[code] || pal[0])[idxRgb];
          const m = Math.min(255, Math.max(0, mag)) / 255;
          let f = 1.0;
          if (mode === "past") f = code === 2 ? (0.56 + m * 0.58) : code === 3 ? (0.88 + m * 0.22) : 1.0;
          else if (mode === "age") f = code === 1 ? (0.52 + m * 0.62) : 1.0;
          else if (code !== 0 || mode === "fate") f = 0.72 + m * 0.42;
          const p = (r * cols + c) * 4;
          buf[p] = Math.min(255, Math.round(base[0] * f));
          buf[p + 1] = Math.min(255, Math.round(base[1] * f));
          buf[p + 2] = Math.min(255, Math.round(base[2] * f));
          buf[p + 3] = 255;
        }
      }
      octx.putImageData(img, 0, 0);
    }

    function drawCanvas() {
      const rect = canvasWrap.getBoundingClientRect();
      const cssW = Math.max(1, Math.floor(rect.width)), cssH = Math.max(1, Math.floor(rect.height));
      const dpr = Math.min(3, window.devicePixelRatio || 1);
      if (canvas.width !== Math.round(cssW * dpr) || canvas.height !== Math.round(cssH * dpr)) {
        canvas.width = Math.round(cssW * dpr); canvas.height = Math.round(cssH * dpr);
      }
      const ctx = canvas.getContext("2d"); if (!ctx) return;
      ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
      ctx.fillStyle = isLight() ? "#f8fafc" : "#0d131b";
      ctx.fillRect(0, 0, cssW, cssH);
      const d = st.windowData; if (!d || !d.rows || !d.cols) return;

      const dx = st.drag ? st.drag.dx : 0, dy = st.drag ? st.drag.dy : 0;
      ctx.imageSmoothingEnabled = false;
      ctx.drawImage(st.offCanvas, dx, dy, cssW, cssH);
      const cellW = cssW / d.cols, cellH = cssH / d.rows;

      if (cellW >= 8 && cellH >= 8 && !st.drag) {
        ctx.strokeStyle = isLight() ? "rgba(15, 23, 42, 0.08)" : "rgba(255, 255, 255, 0.06)";
        ctx.lineWidth = 1; ctx.beginPath();
        for (let c = 1; c < d.cols; c += 1) { const x = Math.round(c * cellW) + 0.5; ctx.moveTo(x, 0); ctx.lineTo(x, cssH); }
        for (let r = 1; r < d.rows; r += 1) { const y = Math.round(r * cellH) + 0.5; ctx.moveTo(0, y); ctx.lineTo(cssW, y); }
        ctx.stroke();
      }
      if (st.hoverCell && !st.drag) {
        const { r, c } = st.hoverCell;
        ctx.fillStyle = "rgba(255, 255, 255, 0.08)";
        ctx.fillRect(0, r * cellH, cssW, cellH); ctx.fillRect(c * cellW, 0, cellW, cssH);
        ctx.strokeStyle = "#ffffff"; ctx.lineWidth = 1.5;
        ctx.strokeRect(c * cellW + 0.5, r * cellH + 0.5, Math.max(2, cellW - 1), Math.max(2, cellH - 1));
      }
      if (st.selectedCell && !st.drag) {
        const { r, c } = st.selectedCell;
        if (r >= 0 && r < d.rows && c >= 0 && c < d.cols) {
          ctx.strokeStyle = "#fbbf24"; ctx.lineWidth = 2;
          ctx.strokeRect(c * cellW + 1, r * cellH + 1, Math.max(3, cellW - 2), Math.max(3, cellH - 2));
        }
      }
    }

    // === Data Fetching & BigInt Zoom/Pan ===
    async function fetchWindow() {
      const seq = ++st.winSeq;
      if (st.winAbort) { try { st.winAbort.abort(); } catch (_) { /* ignore */ } }
      st.winAbort = typeof AbortController !== "undefined" ? new AbortController() : null;
      statusPill.textContent = "Rendering\u2026"; statusPill.className = "badge badge-warn";
      stageErr.classList.add("hidden"); renderBtn.disabled = true;
      try {
        const d = await postJson("/api/table-window", {
          p0: st.p0.toString(), s0: st.s0.toString(), rows: st.rows, cols: st.cols, coord: st.coord,
          mode: st.mode, horizon: st.horizon, limits: st.limits, prime_only: st.prime_only,
        }, st.winAbort ? st.winAbort.signal : undefined);
        if (seq !== st.winSeq) return;
        st.windowData = d; st.selectedCell = null; st.loaded = true;
        buildOffscreen(d); updateTelemetry(d); drawCanvas();
        statusPill.textContent = `${d.rows}\u00d7${d.cols} Live`; statusPill.className = "badge badge-strict";
      } catch (err) {
        if ((err && err.name === "AbortError") || seq !== st.winSeq) return;
        statusPill.textContent = "Error"; statusPill.className = "badge badge-err";
        stageErr.textContent = `Table Window Error: ${err && err.message ? err.message : String(err)}`;
        stageErr.classList.remove("hidden");
      } finally { if (seq === st.winSeq) renderBtn.disabled = false; }
    }

    function stepZoom(dir, focusRow, focusCol) {
      const cur = GRID_SIZES.indexOf(st.rows);
      const nxt = GRID_SIZES[Math.min(GRID_SIZES.length - 1, Math.max(0, (cur === -1 ? 1 : cur) + dir))];
      if (nxt === st.rows) return;
      const fr = focusRow !== undefined ? BigInt(focusRow) : BigInt(st.rows >> 1);
      const fc = focusCol !== undefined ? BigInt(focusCol) : BigInt(st.cols >> 1);
      const half = BigInt(nxt >> 1);
      st.p0 = clamp1(st.p0 + fr - half); st.s0 = clamp1(st.s0 + fc - half);
      st.rows = nxt; st.cols = nxt; st.activePreset = null; syncInputs(); fetchWindow();
    }

    function cellFromEvent(ev) {
      const d = st.windowData; if (!d || !d.rows || !d.cols) return null;
      const rect = canvas.getBoundingClientRect(); if (rect.width <= 0 || rect.height <= 0) return null;
      const x = ev.clientX - rect.left, y = ev.clientY - rect.top;
      const c = Math.min(d.cols - 1, Math.max(0, Math.floor((x / rect.width) * d.cols)));
      const r = Math.min(d.rows - 1, Math.max(0, Math.floor((y / rect.height) * d.rows)));
      return { r, c, x, y, w: rect.width, h: rect.height };
    }

    function updateHover(ev) {
      const hit = cellFromEvent(ev); if (!hit) return;
      const d = st.windowData; st.hoverCell = { r: hit.r, c: hit.c };
      const pid = pidAt(d, hit.r), s = sAt(d, hit.c), code = codeAt(d, hit.r, hit.c), mag = magAt(d, hit.r, hit.c);
      const pal = paletteFor(d.mode || st.mode), lbl = (pal[code] && pal[code][0]) || `Code ${code}`;
      hoverCoord.textContent = `PID ${shortBig(pid)} \u00b7 s = ${shortBig(s)} \u00b7 ${lbl} (mag ${mag})`;
      tooltip.textContent = `PID: ${shortBig(pid)}\ns: ${shortBig(s)}\nClass: ${lbl} [${code}]`;
      tooltip.classList.remove("hidden");
      tooltip.style.left = `${Math.min(hit.w - 190, Math.max(8, hit.x + 14))}px`;
      tooltip.style.top = `${Math.min(hit.h - 72, Math.max(8, hit.y + 14))}px`;
      drawCanvas();
    }

    canvas.addEventListener("pointerdown", (ev) => {
      if (ev.button !== 0 || !st.windowData) return;
      canvas.setPointerCapture(ev.pointerId);
      st.drag = { id: ev.pointerId, x0: ev.clientX, y0: ev.clientY, dx: 0, dy: 0, moved: false };
    });
    canvas.addEventListener("pointermove", (ev) => {
      if (st.drag && st.drag.id === ev.pointerId) {
        st.drag.dx = ev.clientX - st.drag.x0; st.drag.dy = ev.clientY - st.drag.y0;
        if (Math.hypot(st.drag.dx, st.drag.dy) >= 4) { st.drag.moved = true; canvas.classList.add("dragging"); tooltip.classList.add("hidden"); }
        drawCanvas(); return;
      }
      updateHover(ev);
    });
    canvas.addEventListener("pointerup", (ev) => {
      if (!st.drag || st.drag.id !== ev.pointerId) return;
      const drag = st.drag; st.drag = null; canvas.classList.remove("dragging");
      try { canvas.releasePointerCapture(ev.pointerId); } catch (_) { /* ignore */ }
      const d = st.windowData;
      if (drag.moved && d) {
        const rect = canvas.getBoundingClientRect();
        const dc = Math.round((-drag.dx / Math.max(1, rect.width)) * d.cols);
        const dr = Math.round((-drag.dy / Math.max(1, rect.height)) * d.rows);
        if (dc !== 0 || dr !== 0) {
          st.p0 = clamp1(st.p0 + BigInt(dr)); st.s0 = clamp1(st.s0 + BigInt(dc));
          st.activePreset = null; syncInputs(); fetchWindow(); return;
        }
        drawCanvas(); return;
      }
      const hit = cellFromEvent(ev);
      if (hit && d) { st.selectedCell = { r: hit.r, c: hit.c }; drawCanvas(); inspectCell(pidAt(d, hit.r), sAt(d, hit.c)); }
    });
    canvas.addEventListener("pointercancel", () => { st.drag = null; canvas.classList.remove("dragging"); drawCanvas(); });
    canvas.addEventListener("pointerleave", () => { if (!st.drag) { st.hoverCell = null; tooltip.classList.add("hidden"); drawCanvas(); } });
    canvas.addEventListener("wheel", (ev) => {
      ev.preventDefault(); const hit = cellFromEvent(ev);
      stepZoom(ev.deltaY > 0 ? 1 : -1, hit ? hit.r : undefined, hit ? hit.c : undefined);
    }, { passive: false });

    // === 1-Click Cell Inspector & Formal Prover ===
    async function inspectCell(pid, s) {
      const seq = ++st.cellSeq;
      inspBody.replaceChildren(el("div", "table-inspector-empty", `Inspecting PID ${shortBig(pid)}, s = ${shortBig(s)}\u2026`));
      try {
        const cell = await postJson("/api/table-cell", {
          pid: String(pid), s: String(s), coord: st.coord, mode: st.mode, horizon: st.horizon, limits: st.limits,
        });
        if (seq !== st.cellSeq) return;
        renderInspector(cell);
      } catch (err) {
        if (seq !== st.cellSeq) return;
        inspBody.replaceChildren(el("div", "err-banner", `Cell Inspector Error: ${err && err.message ? err.message : String(err)}`));
      }
    }

    function renderInspector(cell) {
      const frag = document.createDocumentFragment(), bgs = el("div", "badge-group");
      bgs.append(badge(`PID ${shortBig(cell.pid)}`, "muted"),
        badge(cell.is_prime ? "CorePrime" : "Composite", cell.is_prime ? "prime" : "warn"),
        badge(String(cell.coord || st.coord), "gf2"));
      if (cell.is_identity) bgs.appendChild(badge("Identity", "muted"));
      if (cell.fate) {
        const fs = String(cell.fate);
        bgs.appendChild(badge(fs, /never|fixed/i.test(fs) ? "strict" : /halt/i.test(fs) ? "err" : /period/i.test(fs) ? "prime" : "warn"));
      }
      frag.appendChild(bgs);

      const multStr = (cell.multiplier_num !== undefined && cell.multiplier_num !== null) ? `${cell.multiplier_num} / ${cell.multiplier_den ?? 1}` : "-";
      const kv = el("div", "table-kv-dense");
      [["PID", String(cell.pid)], ["State s", String(cell.s)], ["Width / Ops", `${cell.width ?? "-"} / ${cell.ops_count ?? "-"}`],
        ["Multiplier", multStr], ["Fate", cell.fate ?? "-"], ["Fate Detail", cell.fate_detail || "-"],
      ].forEach(([k, v]) => { const b = el("div", "kv-item"); b.append(el("div", "kv-k", k), el("div", "kv-v", v)); kv.appendChild(b); });
      frag.append(kv, el("div", "preset-label", "TIPL Tree Representation"), el("pre", "code-pre", cell.tree_repr || "(empty)"));

      const factors = Array.isArray(cell.prime_factors) ? cell.prime_factors : [];
      const facTxt = factors.length
        ? factors.map((f) => (typeof f === "object" && f !== null ? (f.pid ?? f.canonical_pid ?? JSON.stringify(f)) : String(f))).join(" \u2297 ")
        : (cell.is_prime ? `Irreducible Prime (PID ${cell.pid})` : "(none)");
      const facCard = el("div", "mini-card");
      facCard.append(el("strong", "", "Prime Factorization"), el("div", "", facTxt));

      const transCard = el("div", "mini-card");
      transCard.append(el("strong", "", "Where It Goes \u2014 Exact Transition (P)"), el("div", "", `in:    ${fmtVec(cell.state_in)}`),
        el("div", "", `out:   ${fmtVec(cell.state_out)}`), el("div", "", `delta: ${fmtVec(cell.delta)}`));
      if (cell.next_s_preview !== undefined && cell.next_s_preview !== null) {
        transCard.appendChild(el("div", "", `next_s: ${String(cell.next_s_preview)}`));
      }
      frag.append(facCard, transCard, buildPastCard(cell));

      const proveBar = el("div", "table-prove-bar"), svInput = el("input"), proofOut = el("div", "table-proof-out");
      svInput.type = "number"; svInput.min = "0"; svInput.value = "0";
      const proveBtn = mkBtn("Prove in Lean 4 / SMT-LIB2", "btn-primary btn-sm", async () => {
        const stopVar = Math.max(0, Number(svInput.value) || 0), x0Strs = normStateIn(cell.state_in);
        const mode = st.limits === "d0" ? "d0" : (st.limits === "l0" ? "l0" : "full");
        proveBtn.disabled = true;
        proofOut.replaceChildren(el("div", "preset-label", `Proving PID ${shortBig(cell.pid)} in Lean 4 & SMT-LIB2\u2026`));
        try {
          const d = await postJson("/api/prove", {
            pid: String(cell.pid), mode, initial: x0Strs, stop_variable: stopVar,
            x0: cell.state_in, stop_var: stopVar, lean4: true, smt2: true,
          });
          const outFrag = document.createDocumentFragment(), pb = el("div", "badge-group"), ok = Boolean(d.proven);
          pb.append(badge(ok ? "PROVEN" : String(d.status || "NOT PROVEN"), ok ? "strict" : "warn"));
          if (d.axiom) pb.appendChild(badge(String(d.axiom), "prime"));
          outFrag.appendChild(pb);
          if (d.summary || d.reason) outFrag.appendChild(el("div", "note-banner", d.summary || d.reason));
          const cg = el("div", "code-grid");
          if (d.lean4) cg.appendChild(mkCodeBox("Lean 4", "lean", d.lean4, `blind_table_${cell.pid}.lean`));
          if (d.smt2) cg.appendChild(mkCodeBox("SMT-LIB2", "z3", d.smt2, `blind_table_${cell.pid}.smt2`));
          if (cg.childNodes.length) outFrag.appendChild(cg);
          proofOut.replaceChildren(outFrag);
        } catch (err) {
          proofOut.replaceChildren(el("div", "err-banner", `Prove Error: ${err && err.message ? err.message : String(err)}`));
        } finally { proveBtn.disabled = false; }
      });
      proveBar.append(mkField("Stop Var", svInput, "field field-sm"), proveBtn);

      const primeJump = document.getElementById("primePidInput");
      if (primeJump) {
        proveBar.appendChild(mkBtn("Open in Sieve", "btn-sm", () => {
          primeJump.value = String(cell.pid);
          const tab1 = document.querySelector('.tab[data-tab="prime"]'); if (tab1) tab1.click();
          const run1 = document.getElementById("primeRunBtn"); if (run1) run1.click();
        }));
      }
      frag.append(proveBar, proofOut);
      inspBody.replaceChildren(frag);
    }

    function buildPastCard(cell) {
      const card = el("div", "mini-card past-card");
      const headRow = el("div", "past-card-head"), degRow = el("div", "past-deg-row");
      const kindRaw = cell.in_degree_kind !== undefined && cell.in_degree_kind !== null ? String(cell.in_degree_kind) : null;
      const cntRaw = cell.in_degree_count !== undefined && cell.in_degree_count !== null ? cell.in_degree_count : null;
      const isGoE = Boolean(kindRaw && /garden|eden|goe/i.test(kindRaw));
      const isRay = Boolean(kindRaw && /inf|ray/i.test(kindRaw));
      const isUnk = Boolean(kindRaw && /unknown/i.test(kindRaw));
      const kindCls = !kindRaw ? "muted" : isGoE ? "strict" : isRay ? "barvinok"
        : isUnk ? "muted" : /finite/i.test(kindRaw) ? (Number(cntRaw) === 1 ? "lean" : "warn") : "muted";
      const degTxt = cntRaw !== null ? `deg\u207b = ${cntRaw}` : isRay ? "deg\u207b = \u221e" : isGoE ? "deg\u207b = 0" : isUnk ? "deg\u207b = ?" : "deg\u207b = \u2014";
      degRow.append(badge(kindRaw || "\u2014", kindCls), el("span", "past-deg-count", degTxt));
      headRow.append(el("strong", "", "Forest of the Past (P\u207b\u00b9)"), degRow);
      card.appendChild(headRow);

      const meta = el("div", "past-meta-grid");
      const goeBox = el("div", "past-meta-item");
      goeBox.append(el("div", "past-meta-k", "Row GoE Density"), el("div", "past-meta-v", fmtPermille(cell.row_goe_permille)));
      meta.appendChild(goeBox);
      if (cell.backward_basin_depth !== undefined && cell.backward_basin_depth !== null) {
        const bd = cell.backward_basin_depth;
        const bTxt = (typeof bd === "number" || /^\d+$/.test(String(bd).trim())) ? `Saturated at depth ${bd}` : String(bd);
        const basinBox = el("div", "past-meta-item");
        basinBox.append(el("div", "past-meta-k", "Backward Basin"), el("div", "past-meta-v", bTxt));
        meta.appendChild(basinBox);
      }
      card.appendChild(meta);

      const predLbl = el("div", "past-meta-k", "Predecessors Sample P\u207b\u00b9(s)");
      card.appendChild(predLbl);
      if (Array.isArray(cell.predecessors_sample)) {
        if (!cell.predecessors_sample.length) {
          card.appendChild(el("div", "past-empty", isGoE ? "None \u2014 Garden of Eden leaf (no predecessor)" : "None"));
        } else {
          const list = el("div", "pred-list"), sample = cell.predecessors_sample.slice(0, 6);
          const statusNote = el("div", "past-empty hidden");
          sample.forEach((item) => {
            const isObj = item !== null && typeof item === "object" && !Array.isArray(item);
            const vec = isObj && "state" in item ? item.state : item;
            const predS = isObj && item.s !== undefined && item.s !== null ? String(item.s) : null;
            const vecStr = fmtVec(vec), lbl = predS ? `${vecStr} (s=${shortBig(predS)})` : vecStr;
            const chip = mkBtn(lbl, "pred-chip", () => {
              if (predS) { inspectCell(cell.pid, predS); return; }
              list.querySelectorAll(".pred-chip.active").forEach((c) => c.classList.remove("active"));
              chip.classList.add("active");
              copyText(vecStr, null);
              statusNote.textContent = `Selected predecessor ${vecStr} (copied)`;
              statusNote.classList.remove("hidden");
            });
            chip.title = predS ? `Inspect predecessor s = ${predS}` : `Click to select & copy ${vecStr}`;
            list.appendChild(chip);
          });
          card.append(list, statusNote);
          if (cell.predecessors_sample.length > 6) {
            card.appendChild(el("div", "past-empty", `+${cell.predecessors_sample.length - 6} more predecessors`));
          }
        }
      } else {
        card.appendChild(el("div", "past-empty", "\u2014"));
      }
      card.appendChild(buildAncestorTreeSection(cell));
      card.appendChild(buildAgeAtlasSection(cell));
      return card;
    }

    function buildAgeAtlasSection(cell) {
      const details = el("details", "past-tree-details");
      const summary = el("summary", "past-meta-k", "Exact Age (P\u207b\u221e) & PhaseAtlas");
      const body = el("div", "past-tree-body");
      const ctrl = el("div", "table-prove-bar");
      const svInp = el("input"); svInp.type = "number"; svInp.min = "0"; svInp.value = "0";
      const out = el("div", "past-tree-out");
      out.appendChild(el("div", "past-empty", "Query /api/past_age or /api/phase_atlas for this cell."));
      const fmtRat = (r) => (r && r.num !== undefined ? `${r.num}/${r.den}` : "-");

      const ageBtn = mkBtn("Exact Age", "btn-sm", async () => {
        ageBtn.disabled = true;
        out.replaceChildren(el("div", "preset-label", "Computing exact age\u2026"));
        try {
          const d = await postJson("/api/past_age", {
            pid: String(cell.pid), state: normStateIn(cell.state_in), limits: cell.limits || st.limits, max_steps: 64,
          });
          const f = document.createDocumentFragment(), b = el("div", "badge-group");
          b.append(badge(String(d.kind || "Unknown"), d.kind === "ExactFinite" ? "lean" : d.kind === "GardenOfEden" ? "strict" : "prime"));
          if (d.age !== null && d.age !== undefined) b.append(badge(`Age: ${d.age}`, "muted"));
          if (d.cycle_period) b.append(badge(`Period: ${d.cycle_period}`, "warn"));
          f.append(b, el("div", "past-tree-layers",
            `Primordial: ${d.primordial ? fmtVec(d.primordial) : "-"} \u00b7 Leap: ${d.accelerated_steps ?? 0} \u00b7 Spine: ${d.spine_steps ?? 0}`));
          out.replaceChildren(f);
        } catch (err) {
          out.replaceChildren(el("div", "err-banner", `Past Age Error: ${err && err.message ? err.message : String(err)}`));
        } finally { ageBtn.disabled = false; }
      });

      const atlasBtn = mkBtn("PhaseAtlas", "btn-sm", async () => {
        atlasBtn.disabled = true;
        out.replaceChildren(el("div", "preset-label", "Building PhaseAtlas\u2026"));
        try {
          const sv = Math.max(0, Number(svInp.value) || 0);
          const d = await postJson("/api/phase_atlas", {
            pid: String(cell.pid), stop_variable: sv, state: normStateIn(cell.state_in), limits: cell.limits || st.limits,
          });
          if (!d.supported) {
            out.replaceChildren(el("div", "note-banner", d.reason || "PhaseAtlas unsupported for this PID."));
            return;
          }
          const f = document.createDocumentFragment(), b = el("div", "badge-group");
          b.append(badge(`Regions: ${d.region_count}`, "prime"));
          if (d.classification) {
            b.append(badge(`Cell: ${d.classification.phase}`, d.classification.proven_never ? "strict" : "warn"));
          }
          f.append(b, el("div", "past-tree-layers",
            `Halt ${fmtRat(d.halt_density)} \u00b7 Cyc ${fmtRat(d.cycle_density)} \u00b7 Div ${fmtRat(d.div_density)} \u00b7 Never ${fmtRat(d.never_density)} \u00b7 Open ${fmtRat(d.open_density)}`));
          out.replaceChildren(f);
        } catch (err) {
          out.replaceChildren(el("div", "err-banner", `PhaseAtlas Error: ${err && err.message ? err.message : String(err)}`));
        } finally { atlasBtn.disabled = false; }
      });

      ctrl.append(mkField("Stop", svInp, "field field-sm"), ageBtn, atlasBtn);
      body.append(ctrl, out);
      details.append(summary, body);
      return details;
    }

    function buildAncestorTreeSection(cell) {
      const details = el("details", "past-tree-details");
      const summary = el("summary", "past-meta-k", "Ancestor Tree (P\u207b\u1d4f BFS)");
      const body = el("div", "past-tree-body");
      const ctrl = el("div", "table-prove-bar");
      const depthInp = el("input"); depthInp.type = "number"; depthInp.min = "0"; depthInp.max = "16"; depthInp.value = "4";
      const nodesInp = el("input"); nodesInp.type = "number"; nodesInp.min = "1"; nodesInp.max = "2048"; nodesInp.value = "256";
      const out = el("div", "past-tree-out");
      out.appendChild(el("div", "past-empty", "Expand or click Compute to inspect backward ancestor layers."));
      let loadedOnce = false;

      async function loadTree() {
        const md = Math.min(16, Math.max(0, Number(depthInp.value) || 0));
        const mn = Math.min(2048, Math.max(1, Number(nodesInp.value) || 256));
        runBtn.disabled = true;
        out.replaceChildren(el("div", "preset-label", `Computing ancestor tree for PID ${shortBig(cell.pid)}\u2026`));
        try {
          const d = await postJson("/api/past_tree", {
            pid: String(cell.pid),
            root: normStateIn(cell.state_in),
            max_depth: md,
            max_nodes: mn,
            limits: cell.limits || st.limits,
          });
          const resFrag = document.createDocumentFragment();
          const bgs = el("div", "badge-group");
          const kind = String(d.in_degree_kind || "Unknown");
          bgs.append(
            badge(kind, /garden|eden/i.test(kind) ? "strict" : /ray/i.test(kind) ? "barvinok" : /unknown/i.test(kind) ? "muted" : "lean"),
            badge(d.saturated ? "Saturated" : "Unsaturated", d.saturated ? "strict" : "warn"),
            badge(`Nodes: ${d.total_nodes ?? 0}`, "muted"),
          );
          if (d.hit_infinite_ray) bgs.appendChild(badge("Hit Infinite Ray", "barvinok"));
          if (d.has_calls) bgs.appendChild(badge(`CALL depth ${d.depth ?? 1}`, "gf2"));
          resFrag.appendChild(bgs);
          const layers = Array.isArray(d.layer_counts) ? d.layer_counts : [];
          const layerTxt = layers.length ? layers.map((cnt, i) => `L${i}: ${cnt}`).join(" \u2192 ") : "(empty)";
          resFrag.appendChild(el("div", "past-tree-layers", layerTxt));
          out.replaceChildren(resFrag);
        } catch (err) {
          out.replaceChildren(el("div", "err-banner", `Ancestor Tree Error: ${err && err.message ? err.message : String(err)}`));
        } finally {
          runBtn.disabled = false;
        }
      }

      const runBtn = mkBtn("Compute Tree", "btn-sm", () => { loadedOnce = true; loadTree(); });
      ctrl.append(mkField("Depth", depthInp, "field field-sm"), mkField("Nodes", nodesInp, "field field-sm"), runBtn);
      body.append(ctrl, out);
      details.append(summary, body);
      details.addEventListener("toggle", () => { if (details.open && !loadedOnce) { loadedOnce = true; loadTree(); } });
      return details;
    }

    // === Activation, Resize, and Theme Sync ===
    function onActivate() {
      syncInputs(); renderLegend(st.mode, null);
      if (!st.loaded) fetchWindow(); else requestAnimationFrame(drawCanvas);
    }
    document.addEventListener("blind:tab-change", (ev) => { if (ev && ev.detail && ev.detail.tab === "table") onActivate(); });
    if (typeof ResizeObserver !== "undefined") {
      new ResizeObserver(() => { if (root.classList.contains("active")) drawCanvas(); }).observe(canvasWrap);
    } else {
      window.addEventListener("resize", () => { if (root.classList.contains("active")) drawCanvas(); });
    }
    if (typeof MutationObserver !== "undefined") {
      new MutationObserver(() => {
        if (st.windowData) {
          buildOffscreen(st.windowData);
          renderLegend(st.windowData.mode || st.mode, countsFor(st.windowData));
          drawCanvas();
        } else renderLegend(st.mode, null);
      }).observe(document.documentElement, { attributes: true, attributeFilter: ["data-theme"] });
    }

    syncInputs(); renderLegend(st.mode, null);
    if (root.classList.contains("active")) onActivate();
  }

  if (document.readyState === "loading") document.addEventListener("DOMContentLoaded", initGrandTable);
  else initGrandTable();
})();
