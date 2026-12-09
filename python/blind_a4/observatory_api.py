"""Blind-A4 TIPL Observatory v2 JSON API endpoints (exact zero-float engine logic)."""

from __future__ import annotations

import json
import secrets
from collections import OrderedDict
from fractions import Fraction
from typing import Any

import blind_a4 as ba
from blind_a4 import BudgetError, Call, Limits
from blind_a4.active_lab import ActiveScientist, _generate_probe_grid
from blind_a4.chemistry import (
    compose_call_loop, compose_feedback, compose_guarded, compose_parallel,
    compose_sequential, compute_behavioral_hash, synthesize_nonlinear,
)

_MAX_CHALLENGE_SESSIONS = 64
_DIFFICULTY_COUNTS: dict[str, int] = {"easy": 80, "medium": 250, "hard": 600}
_PRESET_DEFAULT_PROBES: dict[str, tuple[int, int]] = {
    "min": (7, 3), "abs_diff": (7, 3), "max": (7, 3),
    "mod": (17, 5), "divmod": (17, 5), "gcd": (18, 12), "pow2_scale": (3, 4),
}


def limits_for_mode(mode: str | None) -> tuple[str, Limits]:
    key = (mode or "full").strip().lower()
    if key in ("full", "l0", "d0"):
        return key, {"full": Limits(), "l0": Limits(max_depth=0), "d0": Limits(max_deltas=0)}[key]
    raise ValueError(f"unknown mode {mode!r}; expected 'full', 'l0', or 'd0'")

def parse_int(val: Any, name: str, min_val: int = 0, max_val: int | None = None) -> int:
    if isinstance(val, bool):
        raise ValueError(f"{name} must be an integer")
    try:
        iv = int(val)
    except (TypeError, ValueError) as exc:
        raise ValueError(f"{name} must be an integer") from exc
    if iv < min_val or (max_val is not None and iv > max_val):
        raise ValueError(f"{name} out of range")
    return iv

def parse_int_list(raw: Any, name: str, *, min_val: int = 0, max_len: int | None = None) -> list[int]:
    if not isinstance(raw, list):
        raise ValueError(f"{name} must be a list of integers")
    if max_len is not None and len(raw) > max_len:
        raise ValueError(f"{name} exceeds max length {max_len}")
    return [parse_int(v, name, min_val) for v in raw]

def parse_int_map(raw: Any, name: str) -> dict[int, int] | None:
    if raw is None:
        return None
    if not isinstance(raw, dict):
        raise ValueError(f"{name} must be an object mapping variable indices to variable indices")
    return {parse_int(k, f"{name} key", 0): parse_int(v, f"{name} value", 0) for k, v in raw.items()}

def frac_dec(frac: Fraction, decimals: int = 6) -> str:
    if frac == 0:
        return f"0.{'0' * decimals}"
    neg, a = ("-" if frac < 0 else ""), abs(frac)
    s = str((a.numerator * (10**decimals)) // a.denominator)
    return f"{neg}0.{'0' * (decimals - len(s))}{s}" if len(s) <= decimals else f"{neg}{s[:-decimals]}.{s[-decimals:]}"

def json_safe(obj: Any) -> Any:
    if isinstance(obj, Fraction):
        return {"num": str(obj.numerator), "den": str(obj.denominator), "decimal": frac_dec(obj)}
    if isinstance(obj, int) and not isinstance(obj, bool) and obj.bit_length() > 53:
        return str(obj)
    if isinstance(obj, dict):
        return {str(k): json_safe(v) for k, v in obj.items()}
    return [json_safe(x) for x in obj] if isinstance(obj, (list, tuple)) else obj

def format_tree(tree: tuple, indent: int = 0) -> str:
    pad = "  " * indent
    fmt = lambda op: "(" + " | ".join(", ".join(f"x{v}" for v in grp) for grp in op) + ")"  # noqa: E731
    return "\n".join(
        f"{pad}CALL {fmt(n.header)} {{\n{format_tree(n.body, indent + 1)}\n{pad}}}"
        if isinstance(n, Call) else f"{pad}{fmt(n)}"
        for n in tree
    )

def fmt_growth(gl: Any) -> str:
    if isinstance(gl, dict) and gl:
        k, v = next(iter(gl.items()))
        return f"{k}({v})"
    return str(gl or "Unknown")


def extract_edges(tree: tuple) -> list[dict[str, Any]]:
    seen: set[tuple[int, int, str]] = set()
    edges: list[dict[str, Any]] = []

    def add(s: int, d: int, k: str) -> None:
        if (key := (int(s), int(d), k)) not in seen:
            seen.add(key)
            edges.append({"src": key[0], "dst": key[1], "kind": k})

    def vars_in(nodes: tuple) -> set[int]:
        return {v for n in nodes for g in (n.header if isinstance(n, Call) else n) for v in g} | {
            v for n in nodes if isinstance(n, Call) for v in vars_in(n.body)
        }

    def walk(nodes: tuple) -> None:
        for n in nodes:
            if isinstance(n, Call):
                hs, hg, ht = n.header
                bvars = sorted(vars_in(n.body))[:6]
                [add(s, t, "flow") for s in hs for t in ht]
                [add(s, bv, "call") for s in hs for bv in bvars]
                [add(g, s, "guard") for g in hg for s in hs]
                walk(n.body)
                continue
            srcs, guards, tgts = n
            kind = "delta" if len(srcs) >= 2 else "flow"
            [add(s, t, kind) for s in srcs for t in tgts]
            if len(srcs) >= 2 and not tgts:
                add(srcs[0], srcs[1], "delta")
            anc = srcs[0] if srcs else (tgts[0] if tgts else None)
            if anc is not None:
                [add(g, anc, "guard") for g in guards]

    walk(tree)
    return edges


def build_graph(tree: tuple, info: dict[str, Any]) -> dict[str, Any]:
    sccs = [{**c, "growth_law": fmt_growth(c.get("growth_law"))} for c in (info.get("components") or [])]
    v2scc = {int(v): int(c["scc_id"]) for c in sccs for v in c.get("vars", [])}
    imm, mort = set(info.get("immortal_never_vars") or []), set(info.get("finite_mortal_vars") or [])
    cond = set(info.get("conditional_stop_vars") or [])
    nodes = [
        {"id": (vid := int(vr["var"])), "role": vr.get("role", "Unknown"), "scc_id": v2scc.get(vid, 0),
         "status": "immortal" if vid in imm else "mortal" if vid in mort else "conditional" if vid in cond else "neutral"}
        for vr in (info.get("var_roles") or [])
    ]
    return {"nodes": nodes, "edges": extract_edges(tree), "sccs": sccs}


def axiom_name(raw_axiom: Any) -> str | None:
    if raw_axiom is None:
        return None
    if isinstance(raw_axiom, dict) and raw_axiom:
        return str(next(iter(raw_axiom)))
    return str(raw_axiom)


class ObservatoryV2:
    """V2 Observatory endpoint handlers backed by `ObservatoryState`."""

    def __init__(self, state: Any) -> None:
        self._state = state
        self._sessions: OrderedDict[str, dict[str, Any]] = OrderedDict()

    def phase_portrait(self, body: dict[str, Any]) -> dict[str, Any]:
        """Compute exact 2D `(x_var, y_var)` halting/non-halting portrait + axiom tags."""
        pid = parse_int(body.get("pid"), "pid", 1)
        mode, limits = limits_for_mode(body.get("mode", "l0"))
        grid_size = parse_int(body.get("grid_size", 15), "grid_size", 3, 25)
        max_steps = parse_int(body.get("max_steps", 200), "max_steps", 1, 2000)
        do_prove = bool(body.get("prove_never", True))

        with self._state._lock:
            ap = self._state._pool.analyze(pid, limits=limits)
            width = int(ap.width)
            if width < 2:
                raise ValueError("program width must be at least 2 for a 2D phase portrait")
            x_var = parse_int(body.get("x_var", 0), "x_var", 0, width - 1)
            y_var = parse_int(body.get("y_var", 1), "y_var", 0, width - 1)
            if x_var == y_var:
                raise ValueError("x_var and y_var must be distinct")
            stop_var = parse_int(body.get("stop_var", body.get("stop_variable", 0)), "stop_var", 0, width - 1)
            raw_base = body.get("base_state")
            base_state = [0] * width if raw_base is None else (parse_int_list(raw_base, "base_state", min_val=0) + [0] * width)[:width]

            cells: list[dict[str, Any]] = []
            halts_cnt = never_cnt = undecided_cnt = max_step = 0
            for y in range(grid_size):
                for x in range(grid_size):
                    st = list(base_state)
                    st[x_var], st[y_var] = x, y
                    try:
                        fz = ap.first_zero_until(st, max_steps, stop_var)
                    except BudgetError:
                        undecided_cnt += 1
                        cells.append({"x": x, "y": y, "status": "undecided", "step": None, "axiom": None})
                        continue
                    if fz.kind == "found":
                        step_i = int(fz.step)
                        halts_cnt += 1
                        max_step = max(max_step, step_i)
                        cells.append({"x": x, "y": y, "status": "halts", "step": step_i, "axiom": None})
                    elif fz.kind == "never":
                        never_cnt += 1
                        ax: str | None = None
                        if do_prove and mode != "full":
                            try:
                                res = ba.prove_never(pid, st, stop_var, limits=limits, lean4=False)
                                ax = axiom_name(res["certificate"].get("axiom")) if res is not None else None
                            except Exception:
                                ax = None
                        cells.append({"x": x, "y": y, "status": "never", "step": None, "axiom": ax})
                    else:
                        undecided_cnt += 1
                        cells.append({"x": x, "y": y, "status": "undecided", "step": None, "axiom": None})

        return {
            "ok": True, "pid": str(pid), "mode": mode, "width": width,
            "x_var": x_var, "y_var": y_var, "stop_var": stop_var, "grid_size": grid_size,
            "base_state": json_safe(base_state), "max_steps": max_steps, "cells": cells,
            "summary": {"halts": halts_cnt, "never": never_cnt, "undecided": undecided_cnt, "max_step": max_step},
        }

    def molecule_compose(self, body: dict[str, Any]) -> dict[str, Any]:
        """Compose TIPL molecules via the 5 chemistry combinators or 7 nonlinear presets."""
        combinator = str(body.get("combinator") or "").strip().lower()
        if combinator not in ("sequential", "parallel", "guarded", "feedback", "call_loop", "preset"):
            raise ValueError(f"unknown combinator {combinator!r}")
        steps = parse_int(body.get("steps", 1), "steps", 0, 20)
        raw_probe = body.get("probe_input")
        probe_vals = None if raw_probe is None else parse_int_list(raw_probe, "probe_input", min_val=0)
        enc_limits = Limits()

        with self._state._lock:
            mol = None
            if combinator == "preset":
                preset_name = str(body.get("preset_name") or "").strip()
                if not preset_name:
                    raise ValueError("preset_name is required for combinator='preset'")
                mol = synthesize_nonlinear(preset_name, pool=self._state._pool, limits=enc_limits)
                pid, canon_tree, desc = mol.pid, mol.tree, mol.description
            else:
                pid_a = parse_int(body.get("pid_a"), "pid_a", 1)
                mode_a, lim_a = limits_for_mode(body.get("mode_a", "l0"))
                tree_a = ba.decode(pid_a, limits=lim_a)
                if combinator in ("sequential", "parallel"):
                    pid_b = parse_int(body.get("pid_b"), "pid_b", 1)
                    mode_b, lim_b = limits_for_mode(body.get("mode_b", "l0"))
                    tree_b = ba.decode(pid_b, limits=lim_b)
                    if combinator == "sequential":
                        tree = compose_sequential(tree_a, tree_b, wire_map=parse_int_map(body.get("wire_map"), "wire_map"))
                        desc = f"Sequential composition of PID {pid_a} ({mode_a}) -> PID {pid_b} ({mode_b})."
                    else:
                        tree = compose_parallel(tree_a, tree_b)
                        desc = f"Parallel tensor product of PID {pid_a} ({mode_a}) || PID {pid_b} ({mode_b})."
                elif combinator == "guarded":
                    raw_g = body.get("guard_vars")
                    if raw_g is None:
                        raise ValueError("guard_vars is required for combinator='guarded'")
                    g_vars = [parse_int(raw_g, "guard_vars", 0)] if isinstance(raw_g, int) else parse_int_list(raw_g, "guard_vars", min_val=0)
                    if not g_vars:
                        raise ValueError("guard_vars must be non-empty")
                    tree = compose_guarded(tree_a, g_vars)
                    desc = f"Guarded PID {pid_a} ({mode_a}) with positive guard(s) {g_vars}."
                elif combinator == "feedback":
                    lmap = parse_int_map(body.get("loopback_map"), "loopback_map")
                    if not lmap:
                        raise ValueError("loopback_map is required for combinator='feedback'")
                    tree = compose_feedback(tree_a, lmap)
                    desc = f"Feedback-rewired PID {pid_a} ({mode_a}) with loopback {lmap}."
                else:
                    timer_var = parse_int(body.get("timer_var", 0), "timer_var", 0)
                    raw_g = body.get("guard_vars")
                    guards = () if raw_g is None else (
                        [parse_int(raw_g, "guard_vars", 0)] if isinstance(raw_g, int) else parse_int_list(raw_g, "guard_vars", min_val=0)
                    )
                    tree = compose_call_loop(timer_var, tree_a, guards=guards, body_wire_map=parse_int_map(body.get("wire_map"), "wire_map"))
                    desc = f"Hierarchical CALL loop over PID {pid_a} ({mode_a}) with timer x{timer_var}."
                pid, _ = ba.encode(tree, limits=enc_limits)
                canon_tree = ba.decode(pid, limits=enc_limits)

            info = self._state._pool.inspect(pid, limits=enc_limits)
            ap = self._state._pool.analyze(pid, limits=enc_limits)
            width, depth = int(ap.width), int(ap.depth)
            try:
                bhash = compute_behavioral_hash(ap)
            except BudgetError:
                bhash = "budget_exceeded"

            if mol is not None:
                if probe_vals is None:
                    cur = mol.build_state(_PRESET_DEFAULT_PROBES.get(mol.name, (3, 2)))
                elif len(probe_vals) in (len(mol.input_vars), width):
                    cur = mol.build_state(probe_vals)
                else:
                    cur = tuple((probe_vals + [0] * width)[:width])
            else:
                cur = tuple([2] * width if probe_vals is None else (probe_vals + [0] * width)[:width])

            traj: list[dict[str, Any]] = [{"step": 0, "state": json_safe([int(v) for v in cur])}]
            for step_idx in range(1, steps + 1):
                try:
                    cur = ap.apply(cur, steps=1)
                except BudgetError:
                    break
                traj.append({"step": step_idx, "state": json_safe([int(v) for v in cur])})

        out: dict[str, Any] = {
            "ok": True, "combinator": combinator, "pid": str(pid), "mode": "full",
            "width": width, "depth": depth, "tree_text": format_tree(canon_tree),
            "behavioral_hash": bhash, "graph": build_graph(canon_tree, info),
            "trajectory": traj, "description": desc,
        }
        if mol is not None:
            out["preset_name"], out["input_vars"], out["output_vars"] = mol.name, list(mol.input_vars), list(mol.output_vars)
        return out

    def _challenge_top(self, sci: ActiveScientist, limit: int = 8) -> list[dict[str, Any]]:
        return [
            {"pid": str(h["min_pid"]), "quotient_hash": str(h["quotient_hash"]),
             "width": int(h["width"]), "posterior": json_safe(h["posterior_fraction"])}
            for h in sci.top_hypotheses(limit=limit)
        ]

    def _suggest_probe(self, sci: ActiveScientist, width: int) -> list[int] | None:
        dq = sci.propose_distinguishing_query(
            candidate_inputs=_generate_probe_grid([width]), steps=1, max_hypotheses=80, output_width=width
        )
        return [int(v) for v in dq["input"]] if dq is not None else None

    def challenge_step(self, body: dict[str, Any]) -> dict[str, Any]:
        """Interactive Active Scientist challenge (`start`, `probe`, `reveal`) with bounded sessions."""
        action = str(body.get("action") or "").strip().lower()
        if action not in ("start", "probe", "reveal"):
            raise ValueError(f"unknown challenge action {action!r}; expected 'start', 'probe', or 'reveal'")

        with self._state._lock:
            if action == "start":
                diff = str(body.get("difficulty") or "easy").strip().lower()
                if diff not in _DIFFICULTY_COUNTS:
                    raise ValueError(f"unknown difficulty {diff!r}; expected 'easy', 'medium', or 'hard'")
                atlas = self._state._get_atlas(_DIFFICULTY_COUNTS[diff])
                pool_clusters = [c for c in atlas.clusters if 2 <= int(c.width) <= 5] or list(atlas.clusters)
                mystery = secrets.choice(pool_clusters)
                sci = ActiveScientist(self._state._pool, atlas=atlas, include_compositional=False)
                width = int(mystery.width)
                while len(self._sessions) >= _MAX_CHALLENGE_SESSIONS:
                    self._sessions.popitem(last=False)
                sid = secrets.token_hex(8)
                self._sessions[sid] = {
                    "sci": sci, "difficulty": diff, "mystery_pid": int(mystery.min_pid),
                    "mystery_qhash": str(mystery.quotient_hash), "width": width,
                    "analyzed": mystery.analyzed, "history": [], "solved": False,
                }
                return {
                    "ok": True, "session_id": sid, "difficulty": diff, "width": width, "steps": 1,
                    "candidates_remaining": sci.surviving_count, "suggested_probe": self._suggest_probe(sci, width),
                    "history": [], "top_candidates": self._challenge_top(sci), "solved": False,
                }

            sid = str(body.get("session_id") or "").strip()
            sess = self._sessions.get(sid)
            if sess is None:
                raise ValueError("unknown or expired session_id")
            self._sessions.move_to_end(sid)
            sci, width = sess["sci"], sess["width"]

            if action == "reveal":
                tree = ba.decode(sess["mystery_pid"], limits=Limits(max_depth=0))
                return {
                    "ok": True, "session_id": sid, "mystery_pid": str(sess["mystery_pid"]),
                    "tree_text": format_tree(tree), "quotient_hash": sess["mystery_qhash"], "solved": bool(sess["solved"]),
                }

            raw_probe, raw_guess = body.get("probe_input"), body.get("guess_pid")
            if raw_probe is None and raw_guess is None:
                raise ValueError("probe action requires probe_input and/or guess_pid")

            inp_out: list[int] | None = None
            out_safe: list[Any] | None = None
            if raw_probe is not None:
                parsed = parse_int_list(raw_probe, "probe_input", min_val=0)
                if not parsed:
                    raise ValueError("probe_input must be non-empty")
                inp_vec = tuple((parsed + [0] * width)[:width])
                out_vec = tuple(int(v) for v in sess["analyzed"].apply(inp_vec, steps=1))
                sci.observe_io(inp_vec, out_vec, steps=1)
                inp_out, out_safe = list(inp_vec), json_safe(list(out_vec))
                sess["history"].append({"input": inp_out, "output": out_safe})

            guess_correct: bool | None = None
            if raw_guess is not None:
                gpid = parse_int(raw_guess, "guess_pid", 1)
                if gpid == sess["mystery_pid"]:
                    guess_correct = True
                else:
                    try:
                        cert = self._state._pool.inspect(gpid, limits=Limits(max_depth=0))
                        guess_correct = str(cert["quotient_hash"]) == sess["mystery_qhash"]
                    except Exception:
                        guess_correct = False
                if guess_correct:
                    sess["solved"] = True

            return {
                "ok": True, "session_id": sid, "probe_input": inp_out, "output": out_safe,
                "candidates_remaining": sci.surviving_count,
                "suggested_probe": None if sess["solved"] else self._suggest_probe(sci, width),
                "history": list(sess["history"]), "top_candidates": self._challenge_top(sci),
                "solved": bool(sess["solved"]), "guess_correct": guess_correct,
            }

    def export_program(self, body: dict[str, Any]) -> dict[str, Any]:
        """Export a program as `.xd` source, zero-axiom Lean 4 proof, SMT-LIB2, or JSON certificate."""
        pid = parse_int(body.get("pid"), "pid", 1)
        mode, limits = limits_for_mode(body.get("mode", "l0"))
        fmt = str(body.get("format") or "xd").strip().lower()
        if fmt not in ("xd", "lean4", "smt2", "json"):
            raise ValueError(f"unknown export format {fmt!r}; expected 'xd', 'lean4', 'smt2', or 'json'")

        with self._state._lock:
            tree = ba.decode(pid, limits=limits)
            info = self._state._pool.inspect(pid, limits=limits)
            width = int(info["width"])
            sv = parse_int(body.get("stop_variable", body.get("stop_var", 0)), "stop_variable", 0, max(0, width - 1))
            raw_init = body.get("initial")
            init = [2] * width if raw_init is None else (parse_int_list(raw_init, "initial", min_val=0) + [0] * width)[:width]

            if fmt == "xd":
                hdr = (
                    "# Blind-A4 TIPL Program (.xd)\n"
                    f"# PID: {pid}  mode: {mode}  width: {width}  depth: {info.get('depth', 0)}  ops: {info.get('op_count', len(tree))}\n"
                    f"# sublanguage: {info.get('minimal_sublanguage', 'Unknown')}  quotient_hash: {info.get('quotient_hash', '')}\n"
                )
                return {
                    "ok": True, "pid": str(pid), "mode": mode, "format": "xd",
                    "filename": f"tipl_pid_{pid}_{mode}.xd", "content": hdr + format_tree(tree) + "\n",
                    "axiom": None, "verified": True,
                }

            prove_res, prove_err = None, "No Never-Stop certificate found for this state and stop variable."
            try:
                prove_res = ba.prove_never(pid, init, sv, limits=limits, lean4=(fmt == "lean4"), smt2=(fmt == "smt2"))
            except Exception as exc:
                prove_err = str(exc)

            ax = axiom_name(prove_res["certificate"].get("axiom")) if prove_res is not None else None
            if fmt == "lean4":
                fname = f"blind_a4_pid_{pid}_{mode}_x{sv}.lean"
                if prove_res is not None and prove_res.get("lean4"):
                    return {"ok": True, "pid": str(pid), "mode": mode, "format": "lean4", "filename": fname, "content": str(prove_res["lean4"]), "axiom": ax, "verified": True}
                msg = f"-- No zero-axiom Lean 4 Never-Stop proof available for PID {pid} ({mode}) at initial={init}, stop_variable=x{sv}.\n-- Reason: {prove_err}\n"
                return {"ok": True, "pid": str(pid), "mode": mode, "format": "lean4", "filename": fname, "content": msg, "axiom": None, "verified": False}

            if fmt == "smt2":
                fname = f"blind_pid_{pid}.smt2"
                if prove_res is not None and prove_res.get("smt2"):
                    return {"ok": True, "pid": str(pid), "mode": mode, "format": "smt2", "filename": fname, "content": str(prove_res["smt2"]), "axiom": ax, "verified": True}
                reason = "SMT-LIB2 export is unavailable for hierarchical (depth >= 1) certificates." if prove_res is not None else prove_err
                msg = f";; No SMT-LIB2 (LIA) Never-Stop proof available for PID {pid} ({mode}) at initial={init}, stop_variable=x{sv}.\n;; Reason: {reason}\n"
                return {"ok": True, "pid": str(pid), "mode": mode, "format": "smt2", "filename": fname, "content": msg, "axiom": ax, "verified": False}

            cert_doc = {
                "blind_a4_version": ba.__version__, "pid": str(pid), "mode": mode,
                "initial": [str(v) for v in init], "stop_variable": sv,
                "inspect": info, "prove_never": prove_res["certificate"] if prove_res is not None else None,
            }
            return {
                "ok": True, "pid": str(pid), "mode": mode, "format": "json",
                "filename": f"blind_a4_pid_{pid}_{mode}_cert.json",
                "content": json.dumps(cert_doc, indent=2, sort_keys=True) + "\n",
                "axiom": ax, "verified": prove_res is not None,
            }
