(() => {
  const SVG_NS = "http://www.w3.org/2000/svg";
  const HORIZONS = [
    { label: "T=1", steps: 1 }, { label: "T=10", steps: 10 }, { label: "T=10\u00b3", steps: 1000 },
    { label: "T=10\u2076", steps: 1e6 }, { label: "T=10\u2079", steps: 1e9 }, { label: "T=10\u00b9\u00b2", steps: 1e12 },
  ];
  const SPECIMENS = [
    { label: "7 \u00b7 Drain", pid: "7", mode: "l0", init: [5, 1], sv: 1 },
    { label: "8 \u00b7 Farkas 50/50", pid: "8", mode: "l0", init: [10, 4, 0], sv: 0 },
    { label: "1771 \u00b7 Multi-SCC", pid: "1771", mode: "l0", init: [4, 3, 2], sv: 0 },
    { label: "299189 \u00b7 Fibonacci", pid: "299189", mode: "d0", init: [1, 1, 0], sv: 1 },
    { label: "1223239 \u00b7 Divisibility", pid: "1223239", mode: "l0", init: [1, 10, 3], sv: 2 },
    { label: "7900273 \u00b7 MOD", pid: "7900273", mode: "full", init: [3, 0, 3, 7], sv: 0 },
    { label: "4293983619 \u00b7 CALL", pid: "4293983619", mode: "full", init: [1,1,1,1,1,1,1,1,1,1,1], sv: 0 },
  ];
  const SEQ_PRESETS = [
    { label: "Fibonacci", seq: "1, 1, 2, 3, 5, 8, 13" }, { label: "Squares", seq: "0, 1, 4, 9, 16, 25" },
    { label: "Powers of 2", seq: "1, 2, 4, 8, 16, 32" }, { label: "Triangular", seq: "0, 1, 3, 6, 10, 15" },
  ];

  const $ = (id) => document.getElementById(id);
  const el = (tag, cls, text) => {
    const n = document.createElement(tag);
    if (cls) n.className = cls;
    if (text !== undefined && text !== null) n.textContent = String(text);
    return n;
  };
  const svgEl = (tag, attrs = {}, text) => {
    const n = document.createElementNS(SVG_NS, tag);
    for (const [k, v] of Object.entries(attrs)) n.setAttribute(k, String(v));
    if (text !== undefined) n.textContent = String(text);
    return n;
  };
  const statCard = (k, v) => { const s = el("div", "stat"); s.append(el("div", "k", k), el("div", "v", v)); return s; };
  const mkStats = (items) => { const g = el("div", "stats-grid"); items.forEach(([k, v]) => g.appendChild(statCard(k, v))); return g; };
  const mkChip = (label, onClick, cls = "chip") => { const b = el("button", cls, label); b.addEventListener("click", onClick); return b; };
  const mkBar = (frac) => {
    const bar = el("div", "bar-track"), fill = el("div", "bar-fill");
    fill.style.width = `${Math.min(100, Math.max(0, Math.round(Number(frac) * 100)))}%`;
    bar.appendChild(fill);
    return bar;
  };
  const mkTable = (headers, rows) => {
    const tbl = el("table"), th = el("thead"), hr = el("tr"), tb = el("tbody");
    headers.forEach((h) => hr.appendChild(el("th", "", h)));
    th.appendChild(hr);
    rows.forEach((cells) => {
      const tr = el("tr");
      cells.forEach((c) => { const td = el("td"); if (c instanceof Node) td.appendChild(c); else td.textContent = String(c); tr.appendChild(td); });
      tb.appendChild(tr);
    });
    tbl.append(th, tb);
    return tbl;
  };
  const postJson = async (url, payload) => {
    const r = await fetch(url, { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify(payload) });
    const d = await r.json();
    if (!r.ok || d.ok === false) throw new Error(d.error || `HTTP ${r.status}`);
    return d;
  };
  const parseCsvInts = (str) => str.split(/[,\s]+/).map((s) => s.trim()).filter(Boolean).map((s) => {
    if (!/^\d+$/.test(s)) throw new Error(`Invalid nonnegative integer: ${s}`);
    const n = Number(s);
    return Number.isSafeInteger(n) ? n : s;
  });
  const formatPosterior = (val) => (val && typeof val === "object") ? (val.decimal || `${val.num}/${val.den}`) : String(val ?? "0");
  const copyText = (txt) => (navigator.clipboard && txt ? navigator.clipboard.writeText(txt) : Promise.resolve());
  const downloadText = (filename, content) => {
    const url = URL.createObjectURL(new Blob([content], { type: "text/plain;charset=utf-8" }));
    const a = el("a"); a.href = url; a.download = filename; document.body.appendChild(a); a.click(); a.remove();
    setTimeout(() => URL.revokeObjectURL(url), 1000);
  };

  let currentMicro = null, lastLeanText = "", frontierAtoms = [];
  const frontierListeners = [];

  const activateTab = (name) => {
    document.querySelectorAll("nav.tabs button").forEach((b) => b.classList.toggle("active", b.dataset.tab === name));
    document.querySelectorAll(".tab-panel").forEach((p) => p.classList.toggle("active", p.id === `tab-${name}`));
  };
  document.querySelectorAll("nav.tabs button").forEach((b) => b.addEventListener("click", () => activateTab(b.dataset.tab)));

  const jumpToMicroscope = (pid, mode = "l0", init = null, sv = null) => {
    $("pidInput").value = String(pid); $("modeSelect").value = mode;
    if (init) $("initInput").value = init.join(", ");
    activateTab("microscope");
    runMicroscope({ initial: init, stop_variable: sv });
  };

  const loadHealth = async () => {
    try {
      const h = await (await fetch("/api/health")).json();
      $("healthBar").replaceChildren(
        el("span", "pill ok", `v${h.version} \u00b7 ${h.backend}`),
        el("span", `pill ${h.has_active_lab ? "cyan" : ""}`, h.has_active_lab ? "ActiveScientist: ON" : "Atlas Fallback"),
        el("span", `pill ${h.has_frontier_data ? "violet" : ""}`, h.has_frontier_data ? "Frontier v1: READY" : "Frontier v1: PENDING"),
        el("span", `pill ${h.has_frontier_v2 ? "ok" : ""}`, h.has_frontier_v2 ? "Frontier v2: READY" : "Frontier v2: PENDING"),
      );
    } catch (_) { $("healthBar").replaceChildren(el("span", "pill rose", "offline")); }
  };

  // ---- SHARED SCC SVG GRAPH RENDERER ----
  const renderGraphSvg = (wrap, graph) => {
    if (!graph || !Array.isArray(graph.nodes) || !graph.nodes.length) {
      wrap.replaceChildren(el("div", "muted", "No dataflow nodes to display.")); return;
    }
    const sccs = graph.sccs?.length ? graph.sccs : [{ scc_id: 0, vars: graph.nodes.map((n) => n.id), growth_law: "" }];
    const nodeMap = new Map(graph.nodes.map((n) => [n.id, n]));
    const W = 680, pad = 28, cols = Math.max(1, Math.min(sccs.length, 4)), colW = (W - pad * 2) / cols;
    const rows = Math.ceil(sccs.length / cols), rowH = 115, H = Math.max(220, rows * rowH + pad * 2);
    const svg = svgEl("svg", { viewBox: `0 0 ${W} ${H}`, width: "100%", height: H }), defs = svgEl("defs");
    const colors = { flow: "#38bdf8", delta: "#f59e0b", guard: "#a78bfa", call: "#ec4899" };
    for (const [k, col] of Object.entries(colors)) {
      const m = svgEl("marker", { id: `arr-${wrap.id}-${k}`, viewBox: "0 0 10 10", refX: 8, refY: 5, markerWidth: 6, markerHeight: 6, orient: "auto" });
      m.appendChild(svgEl("path", { d: "M 0 1 L 10 5 L 0 9 z", fill: col })); defs.appendChild(m);
    }
    svg.appendChild(defs);

    const pos = new Map();
    sccs.forEach((scc, idx) => {
      const bx = pad + (idx % cols) * colW + 6, by = pad + Math.floor(idx / cols) * rowH + 6, bw = colW - 12, bh = rowH - 16;
      svg.appendChild(svgEl("rect", { x: bx, y: by, width: bw, height: bh, rx: 10, fill: "rgba(18,28,50,0.65)", stroke: "#263b63", "stroke-dasharray": "4 3", "stroke-width": 1.2 }));
      svg.appendChild(svgEl("text", { x: bx + 8, y: by + 14, fill: "#94a3b8", "font-size": 10, "font-family": "monospace" }, `SCC#${scc.scc_id} \u00b7 ${scc.growth_law || ""}`));
      (scc.vars || []).forEach((v, vi, arr) => pos.set(v, { x: bx + ((vi + 1) * bw) / (arr.length + 1), y: by + bh * 0.62 }));
    });
    (graph.edges || []).forEach((e) => {
      const a = pos.get(e.src), b = pos.get(e.dst); if (!a || !b) return;
      const col = colors[e.kind] || "#38bdf8", marker = `url(#arr-${wrap.id}-${colors[e.kind] ? e.kind : "flow"})`;
      const d = e.src === e.dst
        ? `M ${a.x - 10} ${a.y - 16} C ${a.x - 24} ${a.y - 42}, ${a.x + 24} ${a.y - 42}, ${a.x + 10} ${a.y - 16}`
        : (() => {
            const dx = b.x - a.x, dy = b.y - a.y, dist = Math.hypot(dx, dy) || 1, r = 19;
            const sx = a.x + (dx / dist) * r, sy = a.y + (dy / dist) * r, ex = b.x - (dx / dist) * (r + 3), ey = b.y - (dy / dist) * (r + 3);
            return `M ${sx} ${sy} Q ${(sx + ex) / 2 - (dy / dist) * 14} ${(sy + ey) / 2 + (dx / dist) * 14} ${ex} ${ey}`;
          })();
      const p = svgEl("path", { d, fill: "none", stroke: col, "stroke-width": e.kind === "delta" ? 2.2 : 1.5, "marker-end": marker });
      if (e.kind === "guard") p.setAttribute("stroke-dasharray", "4 3");
      if (e.kind === "call") p.setAttribute("stroke-dasharray", "2 3");
      svg.appendChild(p);
    });
    const fillMap = { immortal: "#064e3b", mortal: "#4c0519", conditional: "#451a03", neutral: "#1e293b" };
    const strokeMap = { immortal: "#34d399", mortal: "#fb7185", conditional: "#f59e0b", neutral: "#64748b" };
    for (const [vid, pt] of pos.entries()) {
      const nd = nodeMap.get(vid) || { status: "neutral", role: "" }, g = svgEl("g");
      g.append(
        svgEl("title", {}, `x${vid} (${nd.role}, ${nd.status})`),
        svgEl("circle", { cx: pt.x, cy: pt.y, r: 17, fill: fillMap[nd.status] || "#1e293b", stroke: strokeMap[nd.status] || "#64748b", "stroke-width": 2 }),
        svgEl("text", { x: pt.x, y: pt.y + 4, "text-anchor": "middle", fill: "#f8fafc", "font-size": 12, "font-weight": "bold", "font-family": "monospace" }, `x${vid}`),
      );
      svg.appendChild(g);
    }
    wrap.replaceChildren(svg);
  };

  // ---- TAB 1: PROGRAM MICROSCOPE ----
  const renderEhrhart = (cones, sv) => {
    const wrap = $("ehrhartWrap");
    if (!cones) { wrap.replaceChildren(el("div", "muted", "Exact Ehrhart cone density unavailable for this hierarchical/general machine.")); return; }
    const nsd = cones.never_stop_density, liveFrac = nsd && Number(nsd.den) > 0 ? Number(nsd.num) / Number(nsd.den) : null, box = el("div");
    if (liveFrac !== null) {
      const svg = svgEl("svg", { viewBox: "0 0 460 36", width: "100%", height: 36 }), liveW = Math.round(460 * Math.max(0, Math.min(1, liveFrac)));
      svg.append(svgEl("rect", { x: 0, y: 4, width: liveW, height: 24, rx: 4, fill: "#10b981" }), svgEl("rect", { x: liveW, y: 4, width: 460 - liveW, height: 24, rx: 4, fill: "#e11d48" }));
      const cap = el("div", "row");
      cap.append(el("span", "pill ok", `Lives Forever (x${sv}>0): ${nsd.num}/${nsd.den} (${(liveFrac * 100).toFixed(2)}%)`),
        el("span", "pill rose", `Halts: ${((1 - liveFrac) * 100).toFixed(2)}%`), el("span", "pill", `dim=${cones.dim}`));
      box.append(svg, cap);
    }
    if (Array.isArray(cones.leaf_densities) && cones.leaf_densities.length) {
      const lrow = el("div", "row mt-6");
      cones.leaf_densities.slice(0, 6).forEach(([kind, frac]) => lrow.appendChild(el("span", "pill cyan", `${kind}: ${frac.num}/${frac.den}`)));
      box.appendChild(lrow);
    }
    wrap.replaceChildren(box);
  };

  const renderMicroscope = (d) => {
    currentMicro = d; $("microError").textContent = "";
    renderGraphSvg($("graphWrap"), d.graph);
    $("treePre").textContent = d.tree_pretty || "(empty)";
    $("metaStats").replaceChildren(...[["PID", d.pid], ["Sublanguage", d.minimal_sublanguage], ["Growth Law", d.dominant_growth],
      ["Width / Ops", `${d.width} vars / ${d.op_count} ops`], ["Depth", d.depth], ["Quotient Hash", (d.quotient_hash || "").slice(0, 12)]].map(([k, v]) => statCard(k, v)));
    $("recipePills").replaceChildren(el("span", "muted", "Solver recipe:"), ...(d.solver_recipe || []).map((r) => el("span", "pill violet", r)));
    renderEhrhart(d.cone_densities, d.stop_variable);
    $("initInput").value = (d.initial || []).join(", ");
    $("svSelect").replaceChildren(...Array.from({ length: d.width }, (_, i) => { const o = el("option", "", `x${i}`); o.value = String(i); o.selected = i === d.stop_variable; return o; }));

    const ev = d.evaluation;
    if (ev.budget_exceeded) {
      $("evalVerdict").replaceChildren(el("span", "pill amber", `BitBudget Ceiling Hit at T=${ev.steps}`), el("span", "muted", ev.budget_message || ""));
      $("evalVec").replaceChildren();
    } else {
      const fz = ev.first_zero, cls = fz.kind === "never" ? "ok" : fz.kind === "found" ? "rose" : "amber";
      const txt = fz.kind === "found" ? `x${d.stop_variable} hit 0 at step ${fz.step}` : fz.kind === "never" ? `x${d.stop_variable} never hits 0` : `No zero up to step ${fz.step}`;
      $("evalVerdict").replaceChildren(el("span", `pill ${cls}`, txt), el("span", "pill cyan", `T = ${ev.steps}`));
      $("evalVec").replaceChildren(...ev.values.map((v, i) => {
        const c = el("div", `vec-cell${i === d.stop_variable ? " stop" : ""}`); c.append(el("span", "vn", `x${i}=`), el("span", "", v.text)); return c;
      }));
    }
    $("leanPre").classList.add("hidden"); $("copyLeanBtn").classList.add("hidden");
    $("proveStatus").textContent = "Ready to synthesize a 0-axiom Lean 4 Never-Stop proof for the current state & stop variable.";
  };

  const runMicroscope = async (overrides = {}) => {
    try {
      const body = { pid: $("pidInput").value.trim(), mode: $("modeSelect").value, steps: HORIZONS[Number($("horizonSlider").value)].steps };
      if (overrides.initial !== undefined) { if (overrides.initial !== null) body.initial = overrides.initial; }
      else if (overrides.useInputs) body.initial = parseCsvInts($("initInput").value);
      if (overrides.stop_variable !== undefined) { if (overrides.stop_variable !== null) body.stop_variable = overrides.stop_variable; }
      else if (overrides.useInputs && $("svSelect").value !== "") body.stop_variable = Number($("svSelect").value);
      renderMicroscope(await postJson("/api/microscope", body));
    } catch (err) { $("microError").textContent = err.message; }
  };

  $("inspectBtn").addEventListener("click", () => runMicroscope({ initial: null, stop_variable: null }));
  $("evalBtn").addEventListener("click", () => runMicroscope({ useInputs: true }));
  $("randomBtn").addEventListener("click", () => { $("pidInput").value = String(Math.floor(Math.random() * 500000) + 1); runMicroscope({ initial: null, stop_variable: null }); });
  $("svSelect").addEventListener("change", () => runMicroscope({ useInputs: true }));
  const updateHorizonUi = (idx) => { $("horizonSlider").value = String(idx); $("horizonBtns").querySelectorAll("button").forEach((b, i) => b.classList.toggle("active", i === idx)); };
  HORIZONS.forEach((h, idx) => $("horizonBtns").appendChild(mkChip(h.label, () => { updateHorizonUi(idx); runMicroscope({ useInputs: true }); }, `chip${idx === 1 ? " active" : ""}`)));
  $("horizonSlider").addEventListener("input", (e) => { updateHorizonUi(Number(e.target.value)); runMicroscope({ useInputs: true }); });
  SPECIMENS.forEach((sp) => $("specimenChips").appendChild(mkChip(sp.label, () => jumpToMicroscope(sp.pid, sp.mode, sp.init, sp.sv))));

  $("proveBtn").addEventListener("click", async () => {
    if (!currentMicro) return;
    $("proveStatus").textContent = "Searching axiom certificate & generating Lean 4 theorem...";
    try {
      const res = await postJson("/api/prove", {
        pid: currentMicro.pid, mode: currentMicro.mode,
        initial: parseCsvInts($("initInput").value), stop_variable: Number($("svSelect").value || 0), lean4: true,
      });
      if (!res.proven) { $("proveStatus").textContent = res.reason || "Not proven."; $("leanPre").classList.add("hidden"); $("copyLeanBtn").classList.add("hidden"); return; }
      const ax = typeof res.certificate.axiom === "string" ? res.certificate.axiom : Object.keys(res.certificate.axiom || {})[0] || "Axiom";
      $("proveStatus").replaceChildren(el("span", "pill ok", `PROVEN FOREVER \u00b7 ${ax}`), el("span", "muted", ` x${res.certificate.stop_var} > 0 for all t \u2265 0`));
      lastLeanText = res.lean4 || ""; $("leanPre").textContent = lastLeanText;
      $("leanPre").classList.remove("hidden"); $("copyLeanBtn").classList.remove("hidden");
    } catch (err) { $("proveStatus").textContent = `Error: ${err.message}`; }
  });
  $("copyLeanBtn").addEventListener("click", () => copyText(lastLeanText));

  // ---- TAB 4 (v1 LAB): SEQUENCE SYNTHESIS + SOLOMONOFF OED ----
  SEQ_PRESETS.forEach((p) => $("seqPresets").appendChild(mkChip(p.label, () => { $("seqInput").value = p.seq; runSynth(); })));
  const runSynth = async () => {
    $("synthError").textContent = "";
    try {
      const d = await postJson("/api/active/synth", { sequence: parseCsvInts($("seqInput").value), predict_count: 6 });
      if (!d.synthesized) { $("synthOut").replaceChildren(el("div", "muted", "No verified program found within the search limits.")); return; }
      const p = d.program, mName = typeof p.method === "string" ? p.method : Object.keys(p.method || {})[0], box = el("div");
      box.appendChild(mkStats([["Synthesized PID", p.pid], ["Mode", d.mode], ["Method", mName], ["Width / Ops", `${p.width} / ${p.ops_count}`], ["Output Var", `x${p.output_var}`], ["Init State", `[${p.initial_state.join(", ")}]`]]));
      const predRow = el("div", "row mt-8 mb-8"); predRow.append(el("span", "muted", "Predicted next:"), ...d.predicted_next.map((t) => el("span", "pill ok", t)));
      box.append(predRow, mkChip(`Inspect PID ${p.pid} in Microscope \u2192`, () => jumpToMicroscope(p.pid, d.mode, p.initial_state, p.output_var), "btn emerald sm"));
      $("synthOut").replaceChildren(box);
    } catch (err) { $("synthError").textContent = err.message; }
  };
  $("synthBtn").addEventListener("click", runSynth);

  let observations = [{ input: "2, 1", output: "0, 3" }];
  const renderObsRows = () => $("obsList").replaceChildren(...observations.map((o, idx) => {
    const row = el("div", "row mb-8"), iIn = el("input", "w-120"), oIn = el("input", "w-120");
    iIn.value = o.input; iIn.addEventListener("input", () => { observations[idx].input = iIn.value; });
    oIn.value = o.output; oIn.addEventListener("input", () => { observations[idx].output = oIn.value; });
    row.append(el("span", "muted", "in:"), iIn, el("span", "muted", "\u2192 out:"), oIn, mkChip("\u00d7", () => { observations.splice(idx, 1); renderObsRows(); }));
    return row;
  }));
  $("addObsBtn").addEventListener("click", () => { observations.push({ input: "1, 2", output: "0, 3" }); renderObsRows(); });
  $("presetObs1").addEventListener("click", () => { observations = [{ input: "2, 1", output: "0, 3" }]; renderObsRows(); runProbe(); });
  $("presetObs2").addEventListener("click", () => { observations = [{ input: "3, 1", output: "2, 0" }]; renderObsRows(); runProbe(); });

  const runProbe = async () => {
    $("probeError").textContent = "";
    try {
      const obsPayload = observations.map((o) => ({ input: parseCsvInts(o.input), output: parseCsvInts(o.output) }));
      const d = await postJson("/api/lab/probe", { observations: obsPayload, steps: 1, atlas_count: 350 });
      $("probeEnginePill").textContent = `${d.engine} \u00b7 ${d.matching_clusters} clusters`; $("probeEnginePill").className = "pill cyan";
      if (d.distinguishing_query) {
        const dq = d.distinguishing_query, box = el("div", "dq-box"), head = el("div", "row");
        head.append(el("span", "pill amber", `Optimal x* = [${(dq.input || []).join(", ")}]`), el("span", "pill", `Gini: ${dq.split_score_decimal || dq.split_score_fraction || ""}`));
        box.appendChild(head);
        (dq.predictions || []).forEach((pr) => {
          const r = el("div", "row mt-6");
          r.append(el("span", "pill ok", `P=${pr.posterior_decimal || ""}`), el("span", "muted", `out=[${(pr.output || []).join(", ")}] \u00b7 ${pr.cluster_count || 1} clusters (ex. PID ${pr.example_pid || "?"})`),
            mkChip(`Assume [${(pr.output || []).join(",")}] \u2192`, () => { observations.push({ input: (dq.input || []).join(", "), output: (pr.output || []).join(", ") }); renderObsRows(); runProbe(); }));
          box.appendChild(r);
        });
        $("dqBox").replaceChildren(box);
      } else { $("dqBox").replaceChildren(el("div", "muted", "Single unique surviving theory (or no distinguishing probe needed).")); }
      const rows = (d.hypotheses || []).map((h) => {
        const pid = h.min_pid ?? h.pid ?? "?", post = formatPosterior(h.posterior_decimal ?? h.posterior);
        return [mkChip(String(pid), () => jumpToMicroscope(pid, "l0")), h.width ?? "-", h.pid_count ?? 1, post, mkBar(post)];
      });
      $("hypTableWrap").replaceChildren(mkTable(["Min PID", "Width", "Clones", "Exact Posterior", ""], rows));
    } catch (err) { $("probeError").textContent = err.message; }
  };
  $("probeBtn").addEventListener("click", runProbe);

  // ---- TAB 5: LIVE SIMD SWEEP + FRONTIER ATLAS v1 & v2 ----
  const renderSweepSvg = (counts, total) => {
    const W = 820, rowH = 26, H = Math.max(120, counts.length * rowH + 24), svg = svgEl("svg", { viewBox: `0 0 ${W} ${H}`, width: "100%", height: H });
    const pal = ["#38bdf8", "#34d399", "#a78bfa", "#f59e0b", "#60a5fa", "#fb7185", "#e879f9"];
    counts.forEach(([cls, cnt], i) => {
      const y = 12 + i * rowH, frac = total > 0 ? cnt / total : 0;
      svg.append(svgEl("text", { x: 10, y: y + 16, fill: "#cbd5e1", "font-size": 12, "font-family": "monospace" }, cls),
        svgEl("rect", { x: 225, y: y + 4, width: 460, height: 15, rx: 4, fill: "#0d1424" }),
        svgEl("rect", { x: 225, y: y + 4, width: Math.max(2, Math.round(frac * 460)), height: 15, rx: 4, fill: pal[i % pal.length] }),
        svgEl("text", { x: 695, y: y + 16, fill: "#94a3b8", "font-size": 11, "font-family": "monospace" }, `${cnt.toLocaleString()} (${(frac * 100).toFixed(2)}%)`));
    });
    $("sweepChart").replaceChildren(svg);
  };

  const runSweep = async () => {
    $("sweepError").textContent = "";
    try {
      const s = (await postJson("/api/sweep", { start: $("sweepStart").value.trim(), count: Number($("sweepCount").value), collect_frontier: true })).summary;
      $("sweepStats").replaceChildren(...[["Swept PIDs", s.count.toLocaleString()], ["Elapsed", `${s.elapsed_ms.toFixed(2)} ms`],
        ["Throughput", `${(s.pids_per_sec / 1e6).toFixed(2)} M PIDs/s`], ["Engine", s.used_avx2 ? "AVX2 SIMD" : "Scalar"], ["Frontier PIDs", s.total_frontier_count.toLocaleString()]].map(([k, v]) => statCard(k, v)));
      renderSweepSvg(s.class_counts, s.count);
      $("frontierChips").replaceChildren(...(s.frontier_pids.length ? s.frontier_pids.slice(0, 48).map((p) => mkChip(`PID ${p}`, () => jumpToMicroscope(p, "l0"))) : [el("span", "muted", "No frontier PIDs in this range.")]));
    } catch (err) { $("sweepError").textContent = err.message; }
  };
  $("sweepBtn").addEventListener("click", runSweep);

  const renderBbCurveSvg = (e3) => {
    const pts = [...(e3.l0_exact_1_15 || []), ...(e3.l0_frontier_16_23 || [])].filter((r) => r.primes && r.primes.steps > 0);
    if (!pts.length) return el("div", "muted", "No BB_TIPL points.");
    const W = 760, H = 160, padL = 48, padR = 18, padT = 16, padB = 26, maxLog = Math.max(1, ...pts.map((p) => Math.log10(Math.max(1, p.primes.steps))));
    const minB = pts[0].bits, maxB = pts[pts.length - 1].bits;
    const sx = (b) => padL + ((b - minB) / Math.max(1, maxB - minB)) * (W - padL - padR), sy = (v) => H - padB - (Math.log10(Math.max(1, v)) / maxLog) * (H - padT - padB);
    const svg = svgEl("svg", { viewBox: `0 0 ${W} ${H}`, width: "100%", height: H });
    svg.append(svgEl("line", { x1: padL, y1: H - padB, x2: W - padR, y2: H - padB, stroke: "#263b63" }),
      svgEl("line", { x1: padL, y1: padT, x2: padL, y2: H - padB, stroke: "#263b63" }),
      svgEl("path", { d: pts.map((p, i) => `${i ? "L" : "M"} ${sx(p.bits).toFixed(1)} ${sy(p.primes.steps).toFixed(1)}`).join(" "), fill: "none", stroke: "#38bdf8", "stroke-width": 2 }),
      svgEl("text", { x: 8, y: padT + 6, fill: "#94a3b8", "font-size": 10, "font-family": "monospace" }, "log10(steps)"));
    pts.forEach((p) => {
      const cx = sx(p.bits), cy = sy(p.primes.steps), g = svgEl("g");
      g.append(svgEl("title", {}, `${p.bits}-bit: PID ${p.primes.pid} (${p.primes.steps} steps)`), svgEl("circle", { cx, cy, r: 4, fill: p.exact_exhaustive ? "#34d399" : "#f59e0b" }));
      svg.appendChild(g);
      if (p.bits % 2 === 1 || p.bits === maxB) svg.appendChild(svgEl("text", { x: cx, y: H - 8, "text-anchor": "middle", fill: "#94a3b8", "font-size": 10, "font-family": "monospace" }, `${p.bits}b`));
    });
    return svg;
  };

  const renderFrontierV2 = (v2) => {
    const wrap = $("frontierV2Wrap");
    if (!v2) { wrap.replaceChildren(el("div", "muted", "Wave 34 Frontier v2 dataset not present.")); return; }
    const box = el("div"), e1 = v2.experiment_1_frontier_map || {}, c10 = e1.l0_10m_census || {};
    box.appendChild(mkStats([
      ["10M L0 GeneralL0 Drop", `${c10.general_l0_drop_pct_vs_360 ?? 76.39}% (${c10.wave32_mt_general_l0 ?? 360} \u2192 ${c10.wave33_general_l0 ?? 85})`],
      ["MT4 AVX2 Throughput", `${((c10.mt4_pids_per_sec || 0) / 1e6).toFixed(2)} M PIDs/s`],
      ["Frontier PIDs (10M)", (c10.total_frontier_pids ?? "-").toLocaleString()], ["Unique GenL0 Hashes", e1.general_l0_85_taxonomy?.unique_quotient_hashes ?? 85],
    ]));
    const exps = e1.l0_specimens?.ungraded_exponentials || {};
    if (Object.keys(exps).length) {
      box.appendChild(el("h3", "", "Tri-Spectral Ungraded Exponentials (\u03c6 / 2 / 1+\u221a2)"));
      const g3 = el("div", "grid-3");
      Object.entries(exps).forEach(([pid, info]) => {
        const c = el("div", "subcard"), pr = (info.probes || [])[0] || {}, act = el("div", "mt-8");
        act.appendChild(mkChip(`Inspect PID ${pid}`, () => jumpToMicroscope(pid, "l0", [1, 1, 1, 1], 0)));
        c.append(el("div", "pill violet", info.label || `PID ${pid}`), el("div", "muted mt-6", info.tree_str || ""),
          el("div", "muted mt-6", `log2 rate = ${pr.theoretical_log2_rate ?? "-"} (err ${pr.abs_error ?? 0})`), act);
        g3.appendChild(c);
      });
      box.appendChild(g3);
    }
    box.appendChild(el("h3", "", "Landmark Frontier Machines (Pisano Collatz & Canonical Hardware MOD)"));
    const lmGrid = el("div", "grid-2"), pis = e1.l0_specimens?.pisano_epoch_doubler_7354741, mod = e1.pid_7900273_mod_theorem;
    if (pis) {
      const c = el("div", "subcard"), r = el("div", "row mt-8");
      r.append(mkChip("Microscope [1,6,4,1]", () => jumpToMicroscope("7354741", "l0", [1, 6, 4, 1], 0)),
        mkChip("Phase Portrait", () => window.Obs.openPhasePreset && window.Obs.openPhasePreset(2)));
      c.append(el("div", "pill amber", "PID 7354741 \u00b7 Pisano Collatz Frontier"), el("div", "muted mt-6", pis.tree_str || ""),
        el("div", "muted mt-6", "Lucas mod-5 non-halting witness [1,6,4,1]; epoch-doubling up to 17,187+ steps."), r);
      lmGrid.appendChild(c);
    }
    if (mod) {
      const c = el("div", "subcard"), r = el("div", "row mt-8");
      r.append(mkChip("Microscope [3,0,3,7]", () => jumpToMicroscope("7900273", "full", [3, 0, 3, 7], 0)),
        mkChip("Phase Portrait", () => window.Obs.openPhasePreset && window.Obs.openPhasePreset(3)));
      c.append(el("div", "pill ok", "PID 7900273 \u00b7 First GeneralHierarchical MOD"), el("div", "muted mt-6", mod.tree_str || ""),
        el("div", "muted mt-6", `4D exact theorem: ${mod.t1_matches}/${mod.grid_4d_checked} matches, ${mod.counterexamples} counterexamples.`), r);
      lmGrid.appendChild(c);
    }
    box.appendChild(lmGrid);
    const pb = v2.experiment_2_omega_phase_atlas?.phase_boundaries;
    if (pb) {
      box.append(el("h3", "", "2D \u03a9_TIPL Phase Cliffs"), mkStats([
        ["Diagonal all-2", pb.diagonal_all2_norm], ["Asymmetric (3,2)", pb.asymmetric_3_2_norm], ["Axis e0 unit", pb.axis_e0_unit_norm],
        ["Cliff 1 (diag\u2192asym)", `-${pb.cliff_1_diag_to_asym_dec}`], ["Cliff 2 (asym\u2192e0)", `-${pb.cliff_2_asym_to_e0_dec}`],
      ]));
    }
    const e3 = v2.experiment_3_busy_beaver_frontier;
    if (e3) {
      const sw = el("div", "svg-wrap mt-6"), msRow = el("div", "row mt-8");
      sw.appendChild(renderBbCurveSvg(e3));
      [["518858", "l0", [10, 9, 10], 0, "19b GCD (518858)"], ["1223239", "l0", [1, 21, 1], 2, "21b Divisibility (1223239)"],
       ["7354741", "l0", [5, 2, 2, 2], 0, "23b Pisano (7354741)"], ["7900273", "full", [1, 1, 3, 7], 0, "23b MOD (7900273)"]]
        .forEach(([pid, mode, init, sv, lbl]) => msRow.appendChild(mkChip(lbl, () => jumpToMicroscope(pid, mode, init, sv))));
      box.append(el("h3", "", "BB_TIPL Busy Beaver Frontier Curve (1..23 bits)"), sw, msRow);
    }
    wrap.replaceChildren(box);
  };

  const loadFrontierStudy = async () => {
    const wrap = $("frontierStudyWrap");
    try {
      const res = await (await fetch("/api/frontier")).json();
      renderFrontierV2(res.v2 || null);
      if (!res.available || !res.data) { wrap.replaceChildren(el("div", "muted", res.note || "No frontier v1 dataset loaded yet.")); return; }
      const data = res.data, box = el("div");
      frontierAtoms = Array.isArray(data.atoms) ? data.atoms : [];
      frontierListeners.forEach((fn) => fn(frontierAtoms));
      if (data.omega_bounds) {
        const sym = data.omega_bounds.canonical_symmetric_sv0, vc = sym?.verified_counts, ego = sym?.elias_gamma_omega;
        const totNever = vc ? (vc.never_static_immortal || 0) + (vc.never_prove_certified || 0) : "-";
        const items = sym ? [["Queries (L0)", sym.total_queries], ["Halted / Never", `${vc?.halted ?? "-"} / ${totNever}`],
          ["Certified", `${(sym.certified_completeness_ratio * 100).toFixed(1)}%`],
          ["Halt / Never %", `${(sym.uniform_halt_ratio * 100).toFixed(2)}% / ${(sym.uniform_never_ratio * 100).toFixed(2)}%`],
          ["Elias-\u03b3 \u03a9_TIPL", ego ? `[${ego.lower_bound.toFixed(6)}, ${ego.upper_bound.toFixed(6)}]` : "-"]]
          : Object.entries(data.omega_bounds).slice(0, 6).map(([k, v]) => [k, typeof v === "object" ? JSON.stringify(v) : String(v)]);
        box.append(el("h3", "", "Halting Measure \u03a9_TIPL Bounds"), mkStats(items));
      }
      if (Array.isArray(data.minimal_general_l0) && data.minimal_general_l0.length) {
        const row = el("div", "row");
        data.minimal_general_l0.slice(0, 10).forEach((sp) => { const pid = sp.pid ?? sp.canonical_pid ?? "?"; row.appendChild(mkChip(`PID ${pid} (w=${sp.width ?? "?"})`, () => jumpToMicroscope(pid, "l0"))); });
        box.append(el("h3", "", "Smallest Unproven GeneralL0 Specimens"), row);
      }
      if (frontierAtoms.length) {
        const rows = frontierAtoms.slice(0, 15).map((a) => {
          const pid = a.pid ?? a.min_pid ?? "?";
          return [mkChip(String(pid), () => jumpToMicroscope(pid, "l0")), a.width ?? "-", a.growth_law ?? a.dominant_growth ?? "-", a.tree_str ?? a.tree ?? a.minimal_sublanguage ?? "-"];
        });
        box.append(el("h3", "", "Periodic Table of Irreducible Atoms"), mkTable(["PID", "Width", "Growth Law", "Sublanguage / Tree"], rows));
      }
      if (data.simplicity_bias) box.append(el("h3", "", "Simplicity Bias (Levin Coding Theorem)"), el("pre", "code", JSON.stringify(data.simplicity_bias, null, 2).slice(0, 1800)));
      wrap.replaceChildren(box);
    } catch (err) { wrap.replaceChildren(el("div", "error-box", err.message)); }
  };
  $("reloadFrontierBtn").addEventListener("click", loadFrontierStudy);

  window.Obs = {
    $, el, svgEl, statCard, mkStats, mkChip, mkBar, mkTable, postJson, parseCsvInts, formatPosterior, copyText, downloadText,
    activateTab, jumpToMicroscope, renderGraphSvg, getCurrentMicro: () => currentMicro, getFrontierAtoms: () => frontierAtoms,
    onFrontierLoaded: (cb) => { frontierListeners.push(cb); if (frontierAtoms.length) cb(frontierAtoms); }, openPhasePreset: null,
  };

  renderObsRows(); loadHealth(); runMicroscope({ initial: [10, 4, 0], stop_variable: 0 });
  runSynth(); runProbe(); runSweep(); loadFrontierStudy();
})();
