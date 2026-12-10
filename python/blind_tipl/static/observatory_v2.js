(() => {
  const Obs = window.Obs;
  if (!Obs) return;
  const { $, el, statCard, mkChip, mkBar, mkTable, postJson, parseCsvInts, formatPosterior, copyText, downloadText, activateTab, jumpToMicroscope, renderGraphSvg } = Obs;

  // ---- 1. TAB 1 UPGRADE: EXPORT BAR (.xd / Lean 4 0-axiom / SMT-LIB2 / JSON Cert) ----
  let exportState = { filename: "export.txt", content: "" };
  const openExportModal = (data) => {
    exportState = { filename: data.filename || `pid_${data.pid}.${data.format}`, content: data.content || "" };
    $("exportTitle").textContent = `Export ${String(data.format || "").toUpperCase()} \u00b7 PID ${data.pid}`;
    const badge = $("exportBadge");
    badge.className = `pill ${data.verified ? "ok" : "amber"}`;
    badge.textContent = data.verified ? `VERIFIED${data.axiom ? ` \u00b7 ${data.axiom}` : ""}` : "UNVERIFIED / INFO";
    $("exportMeta").textContent = `File: ${exportState.filename} \u00b7 Mode: ${data.mode}`;
    $("exportPre").textContent = exportState.content;
    $("exportModal").classList.remove("hidden");
  };
  const closeExportModal = () => $("exportModal").classList.add("hidden");
  $("exportCloseBtn").addEventListener("click", closeExportModal);
  $("exportModal").addEventListener("click", (e) => { if (e.target === $("exportModal")) closeExportModal(); });
  document.addEventListener("keydown", (e) => { if (e.key === "Escape") closeExportModal(); });
  $("exportCopyBtn").addEventListener("click", () => copyText(exportState.content));
  $("exportDlBtn").addEventListener("click", () => downloadText(exportState.filename, exportState.content));

  const exportArtifact = async (format) => {
    $("microError").textContent = "";
    try {
      const micro = Obs.getCurrentMicro();
      const body = {
        pid: $("pidInput").value.trim() || micro?.pid || "8",
        mode: $("modeSelect").value || micro?.mode || "l0",
        format, stop_variable: Number($("svSelect").value || 0),
      };
      if ($("initInput").value.trim()) body.initial = parseCsvInts($("initInput").value);
      openExportModal(await postJson("/api/export", body));
    } catch (err) { $("microError").textContent = `Export failed: ${err.message}`; }
  };
  $("expXdBtn").addEventListener("click", () => exportArtifact("xd"));
  $("expLeanBtn").addEventListener("click", () => exportArtifact("lean4"));
  $("expSmt2Btn").addEventListener("click", () => exportArtifact("smt2"));
  $("expJsonBtn").addEventListener("click", () => exportArtifact("json"));

  // ---- 2. TAB 2: 2D PHASE PORTRAIT STUDIO ----
  const PP_PRESETS = [
    { label: "PID 1223239 \u2014 Divisibility Comb (a+c)|(b-c)", pid: "1223239", mode: "l0", x_var: 1, y_var: 2, stop_var: 2, base: [1, 0, 0], grid_size: 18, max_steps: 200 },
    { label: "PID 1908943 \u2014 Euclidean Sawtooth Bands", pid: "1908943", mode: "l0", x_var: 1, y_var: 2, stop_var: 0, base: [1, 0, 0, 3], grid_size: 15, max_steps: 200 },
    { label: "PID 7354741 \u2014 Pisano Collatz Frontier", pid: "7354741", mode: "l0", x_var: 0, y_var: 1, stop_var: 0, base: [0, 0, 2, 2], grid_size: 12, max_steps: 250 },
    { label: "PID 7900273 \u2014 Canonical Hardware MOD", pid: "7900273", mode: "full", x_var: 2, y_var: 3, stop_var: 0, base: [5, 5, 0, 0], grid_size: 14, max_steps: 100 },
    { label: "PID 2 \u2014 \u03a9_TIPL Hyperplane Wall (x0=x1)", pid: "2", mode: "l0", x_var: 0, y_var: 1, stop_var: 0, base: [0, 0], grid_size: 14, max_steps: 100 },
    { label: "PID 9451340 \u2014 24b Cryptid (PositiveRegime)", pid: "9451340", mode: "l0", x_var: 0, y_var: 1, stop_var: 0, base: [0, 0, 2, 2], grid_size: 12, max_steps: 200 },
    { label: "PID 10061672 \u2014 24b Open Cryptid", pid: "10061672", mode: "l0", x_var: 0, y_var: 1, stop_var: 0, base: [0, 0, 2, 2], grid_size: 12, max_steps: 200 },
  ];
  const AXIOM_COLORS = {
    EuclideanDivisibility: "#10b981",
    FarkasDual: "#8b5cf6",
    OctagonInvariant: "#8b5cf6",
    PeriodicOrbit: "#d946ef",
    PositiveRegimeLock: "#84cc16",
    PassModularInvariant: "#14b8a6",
  };
  let ppData = null, ppGridMap = new Map(), ppGeom = { padL: 44, padT: 18, padR: 16, padB: 40, cellSize: 24, grid: 15 };

  const lerpRgb = (a, b, t) => {
    const k = Math.max(0, Math.min(1, t));
    return `rgb(${Math.round(a[0] + (b[0] - a[0]) * k)},${Math.round(a[1] + (b[1] - a[1]) * k)},${Math.round(a[2] + (b[2] - a[2]) * k)})`;
  };
  const cellColor = (cell, maxStep) => {
    if (cell.status === "halts") {
      const t = Math.log1p(Math.max(0, Number(cell.step || 0))) / Math.log1p(Math.max(1, maxStep));
      return t < 0.5 ? lerpRgb([6, 182, 212], [56, 189, 248], t * 2) : lerpRgb([56, 189, 248], [245, 158, 11], (t - 0.5) * 2);
    }
    if (cell.status === "never") return AXIOM_COLORS[String(cell.axiom || "")] || "#6366f1";
    return "#f43f5e";
  };

  const drawPhaseCanvas = (hoverKey = null) => {
    const canvas = $("ppCanvas"), ctx = canvas.getContext("2d"), W = canvas.width, H = canvas.height;
    ctx.fillStyle = "#050811"; ctx.fillRect(0, 0, W, H);
    if (!ppData) return;
    const G = ppData.grid_size, padL = 44, padT = 18, padR = 16, padB = 40;
    const cellSize = Math.floor(Math.min(W - padL - padR, H - padT - padB) / G);
    ppGeom = { padL, padT, padR, padB, cellSize, grid: G };
    const maxStep = Math.max(1, ppData.summary?.max_step || 1);

    for (const c of ppData.cells || []) {
      const px = padL + c.x * cellSize, py = padT + (G - 1 - c.y) * cellSize, sz = Math.max(1, cellSize - 2);
      ctx.fillStyle = cellColor(c, maxStep); ctx.fillRect(px + 1, py + 1, sz, sz);
      if (hoverKey === `${c.x},${c.y}`) { ctx.strokeStyle = "#f8fafc"; ctx.lineWidth = 2; ctx.strokeRect(px + 1, py + 1, sz, sz); }
    }
    ctx.fillStyle = "#94a3b8"; ctx.font = "11px ui-monospace, Menlo, Consolas, monospace";
    const stepTick = G > 16 ? 3 : G > 10 ? 2 : 1;
    ctx.textAlign = "center";
    for (let x = 0; x < G; x += stepTick) ctx.fillText(String(x), padL + x * cellSize + cellSize / 2, padT + G * cellSize + 15);
    ctx.textAlign = "right";
    for (let y = 0; y < G; y += stepTick) ctx.fillText(String(y), padL - 7, padT + (G - 1 - y) * cellSize + cellSize / 2 + 4);
    ctx.fillStyle = "#38bdf8"; ctx.textAlign = "center";
    ctx.fillText(`x${ppData.x_var}`, padL + (G * cellSize) / 2, padT + G * cellSize + 32);
    ctx.save(); ctx.translate(14, padT + (G * cellSize) / 2); ctx.rotate(-Math.PI / 2); ctx.fillText(`x${ppData.y_var}`, 0, 0); ctx.restore();
  };

  const buildCellState = (cell) => {
    const st = (ppData.base_state || []).map(Number);
    while (st.length < (ppData.width || 0)) st.push(0);
    st[ppData.x_var] = cell.x; st[ppData.y_var] = cell.y; return st;
  };
  const locateCanvasCell = (evt) => {
    if (!ppData) return null;
    const canvas = $("ppCanvas"), rect = canvas.getBoundingClientRect();
    const gx = Math.floor(((evt.clientX - rect.left) * (canvas.width / rect.width) - ppGeom.padL) / ppGeom.cellSize);
    const gy = ppGeom.grid - 1 - Math.floor(((evt.clientY - rect.top) * (canvas.height / rect.height) - ppGeom.padT) / ppGeom.cellSize);
    return (gx >= 0 && gy >= 0 && gx < ppGeom.grid && gy < ppGeom.grid) ? (ppGridMap.get(`${gx},${gy}`) || null) : null;
  };

  $("ppCanvas").addEventListener("mousemove", (evt) => {
    const cell = locateCanvasCell(evt), tip = $("ppTooltip");
    if (!cell) { tip.classList.add("hidden"); drawPhaseCanvas(null); return; }
    drawPhaseCanvas(`${cell.x},${cell.y}`);
    const st = buildCellState(cell), stepTxt = cell.step != null ? `step=${cell.step}` : "step=-", axTxt = cell.axiom ? `axiom=${cell.axiom}` : "axiom=none";
    tip.textContent = `(x${ppData.x_var}=${cell.x}, x${ppData.y_var}=${cell.y}) \u00b7 ${cell.status} \u00b7 ${stepTxt} \u00b7 ${axTxt}`;
    const wr = $("ppCanvas").parentElement.getBoundingClientRect();
    tip.style.left = `${Math.min(wr.width - 260, Math.max(8, evt.clientX - wr.left + 14))}px`;
    tip.style.top = `${Math.max(8, evt.clientY - wr.top - 34)}px`;
    tip.classList.remove("hidden");
    const r = el("div", "row"), cls = cell.status === "never" ? "ok" : cell.status === "halts" ? "cyan" : "rose";
    r.append(el("span", `pill ${cls}`, cell.status.toUpperCase()), el("span", "pill", `state=[${st.join(", ")}]`), el("span", "pill amber", stepTxt), el("span", "pill violet", axTxt));
    $("ppCellInfo").replaceChildren(r);
  });
  $("ppCanvas").addEventListener("mouseleave", () => { $("ppTooltip").classList.add("hidden"); drawPhaseCanvas(null); });
  $("ppCanvas").addEventListener("click", (evt) => { const c = locateCanvasCell(evt); if (c && ppData) jumpToMicroscope(ppData.pid, ppData.mode, buildCellState(c), ppData.stop_var); });

  const runPhasePortrait = async () => {
    $("ppError").textContent = "";
    try {
      const body = {
        pid: $("ppPid").value.trim(), mode: $("ppMode").value, x_var: Number($("ppXVar").value), y_var: Number($("ppYVar").value),
        stop_var: Number($("ppStopVar").value), grid_size: Number($("ppGrid").value), max_steps: Number($("ppMaxSteps").value), prove_never: $("ppProve").checked,
      };
      if ($("ppBase").value.trim()) body.base_state = parseCsvInts($("ppBase").value);
      const d = await postJson("/api/phase_portrait", body);
      ppData = d; ppGridMap = new Map((d.cells || []).map((c) => [`${c.x},${c.y}`, c]));
      $("ppTitle").textContent = `PID ${d.pid} (${d.mode}) \u00b7 stop=x${d.stop_var} \u00b7 ${d.grid_size}\u00d7${d.grid_size}`;
      $("ppAxisCaption").textContent = `Base vector: [${(d.base_state || []).join(", ")}] \u00b7 Sweeping x${d.x_var}, x${d.y_var} \u2208 [0..${d.grid_size - 1}]`;
      const sm = d.summary || {};
      $("ppStats").replaceChildren(statCard("Halts", sm.halts ?? 0), statCard("Never", sm.never ?? 0), statCard("Undecided", sm.undecided ?? 0), statCard("Max Step", sm.max_step ?? 0));
      const axCounts = new Map();
      (d.cells || []).forEach((c) => { if (c.axiom) axCounts.set(c.axiom, (axCounts.get(c.axiom) || 0) + 1); });
      $("ppAxiomPills").replaceChildren(...(axCounts.size ? Array.from(axCounts.entries()).map(([ax, cnt]) => {
        const cls = ax === "EuclideanDivisibility" ? "ok" : (ax === "FarkasDual" || ax === "OctagonInvariant") ? "violet" : "indigo";
        const pill = el("span", `pill ${cls}`, `${ax}: ${cnt}`);
        if (AXIOM_COLORS[ax]) { pill.style.borderColor = AXIOM_COLORS[ax]; pill.style.color = AXIOM_COLORS[ax]; }
        return pill;
      }) : [el("span", "muted", "No formal Never-Stop axioms tagged in this slice.")]));
      drawPhaseCanvas(null);
    } catch (err) { $("ppError").textContent = err.message; }
  };
  const applyPhasePreset = (idx) => {
    const p = PP_PRESETS[idx]; if (!p) return;
    $("ppPid").value = p.pid; $("ppMode").value = p.mode; $("ppXVar").value = String(p.x_var); $("ppYVar").value = String(p.y_var);
    $("ppStopVar").value = String(p.stop_var); $("ppGrid").value = String(p.grid_size); $("ppMaxSteps").value = String(p.max_steps);
    $("ppBase").value = p.base.join(", "); $("ppProve").checked = p.mode !== "full";
    activateTab("phase"); runPhasePortrait();
  };
  Obs.openPhasePreset = applyPhasePreset;
  PP_PRESETS.forEach((p, idx) => $("ppPresets").appendChild(mkChip(p.label, () => applyPhasePreset(idx))));
  $("ppRunBtn").addEventListener("click", runPhasePortrait);

  // ---- 3. TAB 3: VISUAL MOLECULE BUILDER ----
  const MOL_PRESETS = [
    { name: "min", probe: "10, 4" }, { name: "abs_diff", probe: "10, 4" }, { name: "max", probe: "10, 4" },
    { name: "mod", probe: "17, 5" }, { name: "divmod", probe: "17, 5" }, { name: "gcd", probe: "18, 12" }, { name: "pow2_scale", probe: "3, 4" },
  ];
  let lastMolecule = null;
  const parseIntMap = (txt) => {
    const s = txt.trim(); if (!s) return {}; if (s.startsWith("{")) return JSON.parse(s);
    const out = {};
    s.split(/[,\s]+/).filter(Boolean).forEach((pair) => {
      const [k, v] = pair.split(":");
      if (k === undefined || v === undefined || !/^\d+$/.test(k.trim()) || !/^\d+$/.test(v.trim())) throw new Error(`Invalid map '${pair}' (use k:v)`);
      out[k.trim()] = Number(v.trim());
    });
    return out;
  };
  const renderMolecule = (d) => {
    lastMolecule = d;
    $("molDesc").textContent = d.description || `Composed via ${d.combinator}`;
    $("molStats").replaceChildren(statCard("Encoded PID", d.pid), statCard("Mode / Comb", `${d.mode} / ${d.combinator}`),
      statCard("Width / Depth", `${d.width} vars / d=${d.depth}`), statCard("128-bit Behav Hash", `${(d.behavioral_hash || "").slice(0, 16)}\u2026`));
    $("molToMicroBtn").classList.remove("hidden");
    renderGraphSvg($("molGraphWrap"), d.graph);
    $("molTreePre").textContent = d.tree_text || "(empty)";
    const traj = d.trajectory || [];
    $("molTrajWrap").replaceChildren(traj.length
      ? mkTable(["Step t", "State Vector"], traj.map((pt) => [`t=${pt.step}`, `[${(pt.state || []).join(", ")}]`]))
      : el("div", "muted", "No probe trajectory returned."));
  };
  const runMoleculeCompose = async () => {
    $("molError").textContent = "";
    try {
      const comb = $("molComb").value, body = { combinator: comb, steps: Number($("molSteps").value || 1) };
      if ($("molProbe").value.trim()) body.probe_input = parseCsvInts($("molProbe").value);
      if (comb === "preset") { body.preset_name = $("molPresetName").value; }
      else {
        body.pid_a = $("molPidA").value.trim(); body.mode_a = $("molModeA").value;
        if (comb === "sequential" || comb === "parallel") { body.pid_b = $("molPidB").value.trim(); body.mode_b = $("molModeB").value; }
        if (comb === "sequential") body.wire_map = parseIntMap($("molWireMap").value);
        if (comb === "guarded") body.guard_vars = parseCsvInts($("molGuardVars").value);
        if (comb === "feedback") body.loopback_map = parseIntMap($("molLoopMap").value);
        if (comb === "call_loop") body.timer_var = Number($("molTimerVar").value || 0);
      }
      renderMolecule(await postJson("/api/molecule/compose", body));
    } catch (err) { $("molError").textContent = err.message; }
  };
  MOL_PRESETS.forEach((pr) => $("molPresets").appendChild(mkChip(pr.name, () => {
    $("molComb").value = "preset"; $("molPresetName").value = pr.name; $("molProbe").value = pr.probe; runMoleculeCompose();
  })));
  $("molBuildBtn").addEventListener("click", runMoleculeCompose);
  $("molToMicroBtn").addEventListener("click", () => {
    if (!lastMolecule) return;
    const init = lastMolecule.trajectory?.[0]?.state ? lastMolecule.trajectory[0].state.map(Number) : null;
    jumpToMicroscope(lastMolecule.pid, lastMolecule.mode || "full", init, 0);
  });
  Obs.onFrontierLoaded((atoms) => {
    $("molAtomList").replaceChildren(...(atoms.length ? atoms.slice(0, 20).map((a) => {
      const pid = String(a.pid ?? a.min_pid ?? "?"), row = el("div", "atom-row");
      const pick = (slot) => () => { $(`molPid${slot}`).value = pid; $(`molMode${slot}`).value = "l0"; if ($("molComb").value === "preset") $("molComb").value = "sequential"; };
      row.append(el("span", "pill cyan", `PID ${pid}`), el("span", "atom-tree", a.tree_str || a.growth_law || ""), mkChip("A", pick("A")), mkChip("B", pick("B")));
      return row;
    }) : [el("div", "muted", "No Periodic Table atoms available.")]));
  });

  // ---- 4. TAB 4 UPGRADE: INTERACTIVE ACTIVE SCIENTIST CHALLENGE ----
  let chSession = null, chSuggested = null, chWidth = "?";
  const renderChallenge = (d) => {
    chSession = d.session_id || chSession; chSuggested = d.suggested_probe || null;
    if (d.width != null) chWidth = d.width;
    $("chStatus").replaceChildren(
      el("span", "pill cyan", `Session ${(chSession || "").slice(0, 8)}`), el("span", "pill", `Width ${chWidth}`),
      el("span", `pill ${(d.candidates_remaining || 0) <= 1 ? "ok" : "amber"}`, `Candidates: ${d.candidates_remaining ?? "?"}`),
      el("span", `pill ${d.solved ? "ok" : "violet"}`, d.solved ? "SOLVED" : "INVESTIGATING"),
    );
    const sugBox = $("chSuggested");
    if (Array.isArray(chSuggested) && chSuggested.length) {
      sugBox.replaceChildren(el("span", "pill amber", `Suggested x* = [${chSuggested.join(", ")}]`), el("span", "muted", " Maximizes Solomonoff Gini split"));
      sugBox.classList.remove("hidden");
    } else { sugBox.classList.add("hidden"); }
    if (d.guess_correct === true) $("chRevealBox").replaceChildren(el("div", "pill ok", "Exact match! You identified the mystery machine."));
    else if (d.guess_correct === false) $("chRevealBox").replaceChildren(el("div", "pill rose", "Guess PID does not match the mystery behavior yet."));

    const hist = d.history || [];
    $("chHistory").replaceChildren(hist.length
      ? mkTable(["#", "Probe Input", "Observed Output"], hist.map((it, i) => [i + 1, `[${(it.input || it.probe_input || []).join(", ")}]`, `[${(it.output || []).join(", ")}]`]))
      : el("div", "muted", "No probes sent yet — click 'Use Suggested Probe' and 'Run Probe'."));
    const cands = d.top_candidates || [];
    $("chCandidates").replaceChildren(cands.length
      ? mkTable(["PID", "Posterior", "Weight", ""], cands.slice(0, 8).map((c) => {
          const pid = String(c.pid ?? c.min_pid ?? "?"), post = formatPosterior(c.posterior ?? c.posterior_decimal);
          return [mkChip(pid, () => { $("chGuessInput").value = pid; }), post, mkBar(post), mkChip("Inspect", () => jumpToMicroscope(pid, "l0"))];
        }))
      : el("div", "muted", "No remaining candidates."));
  };

  const startChallenge = async () => {
    $("chError").textContent = ""; $("chRevealBox").replaceChildren(); $("chGuessInput").value = "";
    try {
      const d = await postJson("/api/challenge/step", { action: "start", difficulty: $("chDiff").value });
      renderChallenge(d);
      if (Array.isArray(d.suggested_probe)) $("chProbeInput").value = d.suggested_probe.join(", ");
    } catch (err) { $("chError").textContent = err.message; }
  };
  const probeChallenge = async (withGuess = false) => {
    $("chError").textContent = "";
    if (!chSession) return startChallenge();
    try {
      const body = { action: "probe", session_id: chSession };
      if (withGuess) {
        const g = $("chGuessInput").value.trim();
        if (!/^\d+$/.test(g)) throw new Error("Enter a positive integer PID to guess.");
        body.guess_pid = Number(g);
      } else { body.probe_input = parseCsvInts($("chProbeInput").value); }
      renderChallenge(await postJson("/api/challenge/step", body));
    } catch (err) { $("chError").textContent = err.message; }
  };
  const revealChallenge = async () => {
    $("chError").textContent = ""; if (!chSession) return;
    try {
      const d = await postJson("/api/challenge/step", { action: "reveal", session_id: chSession }), box = el("div", "dq-box"), r = el("div", "row");
      r.append(el("span", "pill ok", `Mystery PID: ${d.mystery_pid}`), el("span", "pill", `Hash: ${(d.quotient_hash || "").slice(0, 12)}`),
        mkChip(`Inspect Mystery PID ${d.mystery_pid} \u2192`, () => jumpToMicroscope(d.mystery_pid, "l0"), "btn emerald sm"));
      box.append(r, el("pre", "code mt-6", d.tree_text || ""));
      $("chRevealBox").replaceChildren(box);
    } catch (err) { $("chError").textContent = err.message; }
  };

  $("chStartBtn").addEventListener("click", startChallenge);
  $("chUseSugBtn").addEventListener("click", () => { if (Array.isArray(chSuggested)) $("chProbeInput").value = chSuggested.join(", "); });
  $("chProbeBtn").addEventListener("click", () => probeChallenge(false));
  $("chGuessBtn").addEventListener("click", () => probeChallenge(true));
  $("chRevealBtn").addEventListener("click", revealChallenge);

  let ppBooted = false, molBooted = false, chBooted = false;
  document.querySelectorAll("nav.tabs button").forEach((b) => b.addEventListener("click", () => {
    if (b.dataset.tab === "phase" && !ppBooted) { ppBooted = true; runPhasePortrait(); }
    if (b.dataset.tab === "molecule" && !molBooted) { molBooted = true; runMoleculeCompose(); }
    if (b.dataset.tab === "lab" && !chBooted) { chBooted = true; startChallenge(); }
  }));
})();
