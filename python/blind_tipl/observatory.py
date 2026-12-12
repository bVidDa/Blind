"""Blind TIPL Observatory: loopback-only interactive web server (stdlib + blind_tipl)."""

from __future__ import annotations

import argparse
import inspect as pyinspect
import json
import threading
from fractions import Fraction
from http import HTTPStatus
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Any
from urllib.parse import urlparse

import blind_tipl as ba
from blind_tipl import BudgetError, Limits, Pool, SequenceAtlas
from blind_tipl.observatory_api import (
    ObservatoryV2,
    build_graph as _build_graph,
    fmt_growth as _fmt_growth,
    format_tree as _format_tree,
    frac_dec as _frac_dec,
    json_safe as _json_safe,
    limits_for_mode as _limits_for_mode,
    parse_int as _parse_int,
)
from blind_tipl.studio_api import handle_discover as _handle_discover

_LOOPBACK = frozenset({"127.0.0.1", "localhost", "::1"})
_STATIC_DIR = Path(__file__).resolve().with_name("static")
_HTML_PATH = Path(__file__).resolve().with_name("observatory.html")
_STATIC_ALLOWLIST: dict[str, str] = {
    "observatory.html": "text/html; charset=utf-8",
    "observatory.css": "text/css; charset=utf-8",
    "observatory_core.js": "application/javascript; charset=utf-8",
    "observatory_v2.js": "application/javascript; charset=utf-8",
}
_RESEARCH_DIR = Path(__file__).resolve().parents[2] / "docs" / "research"
_FRONTIER_PATH = _RESEARCH_DIR / "tipl_frontier_data.json"
_FRONTIER_V2_PATH = _RESEARCH_DIR / "tipl_frontier_v2_data.json"
_MAX_BODY, _MAX_SWEEP = 1_048_576, 1_000_000
_GROWTH_RANK = {
    "Zero": 0, "Constant": 1, "BoundedFinite": 2, "Affine": 3, "Linear": 3,
    "Polynomial": 4, "Exponential": 5, "SuperExponential": 6, "Unknown": 7,
}
_PROBE_GRID: tuple[tuple[int, ...], ...] = (
    (1, 0), (0, 1), (1, 1), (2, 1), (1, 2), (2, 2), (3, 1), (1, 3),
    (2, 3), (3, 2), (3, 3), (1, 1, 1), (2, 1, 0), (0, 2, 1), (2, 2, 1), (1, 2, 3),
)


def _fmt_big(val: int) -> dict[str, Any]:
    bits = val.bit_length()
    if bits <= 13_000:
        return {"text": str(val), "bits": bits, "truncated": False}
    approx = int(bits * 0.3010299956639812) + 1
    return {"text": f"~10^{approx - 1:,} ({bits:,} bits)", "bits": bits, "approx_digits": approx, "truncated": True}


class ObservatoryState:
    """Thread-safe native engine wrapper, cached atlas, and v2 API state."""

    def __init__(self) -> None:
        self._lock = threading.Lock()
        self._pool = Pool()
        self._atlas_cache: dict[int, SequenceAtlas] = {}
        self.v2 = ObservatoryV2(self)

    def close(self) -> None:
        with self._lock:
            self._pool.close()

    def _get_atlas(self, count: int) -> SequenceAtlas:
        capped = max(50, min(count, 1000))
        if capped not in self._atlas_cache:
            atlas = SequenceAtlas(limits=Limits(max_depth=0))
            atlas.index_range(self._pool, start=1, count=capped)
            self._atlas_cache[capped] = atlas
        return self._atlas_cache[capped]

    def microscope(self, body: dict[str, Any]) -> dict[str, Any]:
        pid = _parse_int(body.get("pid"), "pid", 1)
        mode, limits = _limits_for_mode(body.get("mode"))
        steps = _parse_int(body.get("steps", 10), "steps", 0, 10**18)

        with self._lock:
            tree = ba.decode(pid, limits=limits)
            info = self._pool.inspect(pid, limits=limits)
            ap = self._pool.analyze(pid, limits=limits)
            w = ap.width
            raw_init = body.get("initial")
            if raw_init is not None and not isinstance(raw_init, list):
                raise ValueError("initial must be a list of nonnegative integers")
            init = [2] * w if raw_init is None else ([_parse_int(v, "initial", 0) for v in raw_init] + [0] * w)[:w]
            cand = (info.get("conditional_stop_vars") or []) + (info.get("immortal_never_vars") or [])
            sv = (
                (int(cand[0]) if cand else 0)
                if body.get("stop_variable") is None
                else _parse_int(body["stop_variable"], "stop_variable", 0, max(0, w - 1))
            )
            try:
                ev = ap.evaluate(init, steps=steps, stop_variable=sv)
                eval_out: dict[str, Any] = {
                    "steps": str(ev.steps), "values": [_fmt_big(v) for v in ev.values],
                    "first_zero": {"kind": ev.first_zero.kind, "step": None if ev.first_zero.step is None else str(ev.first_zero.step)},
                    "terminated": bool(ev.terminated), "budget_exceeded": False, "budget_message": None,
                }
            except BudgetError as exc:
                eval_out = {
                    "steps": str(steps), "values": [], "first_zero": {"kind": "budget", "step": None},
                    "terminated": False, "budget_exceeded": True, "budget_message": str(exc),
                }
            try:
                cones = ba.cone_densities(pid, stop_variable=sv, limits=limits)
            except Exception:
                cones = None

        comps = info.get("components") or []
        laws = [_fmt_growth(c.get("growth_law")) for c in comps]
        return {
            "ok": True, "pid": str(pid), "mode": mode, "width": w, "depth": int(info.get("depth", ap.depth)),
            "op_count": int(info.get("op_count", len(tree))), "minimal_sublanguage": info.get("minimal_sublanguage", "Unknown"),
            "solver_recipe": info.get("solver_recipe") or [], "growth_laws": laws,
            "dominant_growth": max(laws, key=lambda g: _GROWTH_RANK.get(g.split("(")[0], 3)) if laws else "Unknown",
            "immortal_never_vars": info.get("immortal_never_vars") or [], "finite_mortal_vars": info.get("finite_mortal_vars") or [],
            "conditional_stop_vars": info.get("conditional_stop_vars") or [], "quotient_hash": info.get("quotient_hash", ""),
            "ir_hash": info.get("ir_hash", ap.ir_hash), "tree_pretty": _format_tree(tree), "graph": _build_graph(tree, info),
            "cone_densities": cones, "stop_variable": sv, "initial": [str(v) for v in init], "evaluation": eval_out,
        }

    def prove(self, body: dict[str, Any]) -> dict[str, Any]:
        pid, (mode, limits) = _parse_int(body.get("pid"), "pid", 1), _limits_for_mode(body.get("mode", "l0"))
        sv, raw_init = _parse_int(body.get("stop_variable", 0), "stop_variable", 0), body.get("initial")
        if not isinstance(raw_init, list) or not raw_init:
            raise ValueError("initial must be a non-empty list of nonnegative integers")
        init = [_parse_int(v, "initial", 0) for v in raw_init]
        try:
            res = ba.prove_never(pid, init, sv, limits=limits, lean4=bool(body.get("lean4", True)))
        except Exception as exc:
            return {"ok": True, "proven": False, "mode": mode, "reason": str(exc)}
        if res is None:
            return {"ok": True, "proven": False, "mode": mode, "reason": "No Never-Stop certificate found for this state & stop variable."}
        return {"ok": True, "proven": True, "mode": mode, "certificate": res["certificate"], "lean4": res.get("lean4")}

    def synthesize(self, body: dict[str, Any]) -> dict[str, Any]:
        raw_seq = body.get("sequence")
        if not isinstance(raw_seq, list) or len(raw_seq) < 2:
            raise ValueError("sequence must be a list of at least 2 nonnegative integers")
        seq = [_parse_int(v, "sequence term", 0) for v in raw_seq]
        prog = ba.synthesize_sequence(seq, max_order=_parse_int(body.get("max_order", 5), "max_order", 1, 8))
        if prog is None:
            return {"ok": True, "synthesized": False, "sequence": [str(x) for x in seq]}
        language = prog["limits_mode"]
        mode, limits = _limits_for_mode("full" if language == "canonical" else language)
        pid, out_var = int(prog["pid"]), int(prog["output_var"])
        state = tuple(int(x) for x in prog["initial_state"])
        predict_n = _parse_int(body.get("predict_count", 6), "predict_count", 1, 20)
        orbit = [_fmt_big(state[out_var])["text"]]
        with self._lock:
            ap = self._pool.analyze(pid, limits=limits)
            for _ in range(len(seq) + predict_n - 1):
                state = ap.apply(state, steps=1)
                orbit.append(_fmt_big(state[out_var])["text"])
        return {
            "ok": True, "synthesized": True, "mode": mode, "program": prog,
            "observed": orbit[: len(seq)], "predicted_next": orbit[len(seq) :], "full_orbit": orbit,
        }

    def probe(self, body: dict[str, Any]) -> dict[str, Any]:
        steps = _parse_int(body.get("steps", 1), "steps", 1, 64)
        atlas_count = _parse_int(body.get("atlas_count", 350), "atlas_count", 50, 1000)
        raw_obs = body.get("observations") or []
        if not isinstance(raw_obs, list):
            raise ValueError("observations must be a list of {input, output} objects")
        pairs: list[tuple[tuple[int, ...], tuple[int, ...]]] = []
        for item in raw_obs:
            if not isinstance(item, dict):
                raise ValueError("each observation must be an object")
            inp = tuple(_parse_int(v, "input", 0) for v in (item.get("input") or []))
            out = tuple(_parse_int(v, "output", 0) for v in (item.get("output") or []))
            if not inp or not out:
                raise ValueError("observation input and output must be non-empty")
            pairs.append((inp, out))
        return self._try_active_lab(pairs, steps, atlas_count) or self._fallback_probe(pairs, steps, atlas_count)

    def _try_active_lab(
        self, pairs: list[tuple[tuple[int, ...], tuple[int, ...]]], steps: int, atlas_count: int
    ) -> dict[str, Any] | None:
        try:
            from .active_lab import ActiveScientist
        except Exception:
            return None
        with self._lock:
            try:
                atlas = self._get_atlas(atlas_count)
                params = pyinspect.signature(ActiveScientist).parameters
                kw: dict[str, Any] = {}
                if "atlas" in params:
                    kw["atlas"] = atlas
                if "include_compositional" in params:
                    kw["include_compositional"] = False
                sci = ActiveScientist(self._pool, **kw) if "pool" in params else ActiveScientist(**kw)
                for inp, out in pairs:
                    sci.observe_io(inp, out, steps=steps)
                top = [_json_safe(h if isinstance(h, dict) else vars(h)) for h in sci.top_hypotheses(limit=10)]
                dq = sci.propose_distinguishing_query(steps=steps)
                count = int(getattr(sci, "surviving_count", len(top)))
                return {
                    "ok": True, "engine": "ActiveScientist", "matching_clusters": count,
                    "hypotheses": top, "distinguishing_query": _json_safe(dq) if dq else None,
                }
            except Exception:
                return None

    def _fallback_probe(
        self, pairs: list[tuple[tuple[int, ...], tuple[int, ...]]], steps: int, atlas_count: int
    ) -> dict[str, Any]:
        with self._lock:
            atlas = self._get_atlas(atlas_count)
            res = atlas.query_io(pairs, steps=steps, max_results=25)
            hashes = {m.quotient_hash for m in res.matches}
            surviving = [c for c in atlas.clusters if c.quotient_hash in hashes]
            best_query, best_score = None, Fraction(-1)
            out_len = max((len(o) for _, o in pairs), default=2)
            for cand in (_PROBE_GRID if len(surviving) >= 2 else ()):
                buckets: dict[tuple[int, ...], list[Any]] = {}
                total_w = Fraction(0)
                for c in surviving:
                    if c.width < len(cand):
                        continue
                    try:
                        got = tuple(int(v) for v in c.analyzed.apply(cand + (0,) * (c.width - len(cand)), steps=steps)[:out_len])
                    except Exception:
                        continue
                    total_w += c.weight
                    b = buckets.setdefault(got, [Fraction(0), 0, c.min_pid])
                    b[0], b[1], b[2] = b[0] + c.weight, b[1] + 1, min(b[2], c.min_pid)
                if len(buckets) < 2 or total_w == 0:
                    continue
                gini = Fraction(1) - sum((b[0] / total_w) ** 2 for b in buckets.values())
                if gini > best_score:
                    best_score = gini
                    preds = sorted(buckets.items(), key=lambda kv: (-kv[1][0], kv[1][2]))[:6]
                    best_query = {
                        "input": list(cand), "steps": steps,
                        "split_score_fraction": f"{gini.numerator}/{gini.denominator}",
                        "split_score_decimal": _frac_dec(gini),
                        "predictions": [
                            {"output": list(ov), "cluster_count": b[1], "example_pid": str(b[2]),
                             "posterior_fraction": f"{(b[0] / total_w).numerator}/{(b[0] / total_w).denominator}",
                             "posterior_decimal": _frac_dec(b[0] / total_w)}
                            for ov, b in preds
                        ],
                    }
        return {
            "ok": True, "engine": "SequenceAtlas",
            "matching_clusters": res.matching_clusters, "matching_pids": res.matching_pids,
            "hypotheses": [
                {"min_pid": str(m.min_pid), "pid_count": m.pid_count, "width": m.width,
                 "posterior_decimal": m.posterior_decimal, "quotient_hash": m.quotient_hash}
                for m in res.matches[:10]
            ],
            "distinguishing_query": best_query,
        }

    def simd_sweep(self, body: dict[str, Any]) -> dict[str, Any]:
        s = ba.simd_census_l0(
            _parse_int(body.get("start", 1), "start", 1),
            _parse_int(body.get("count", 100_000), "count", 1, _MAX_SWEEP),
            collect_frontier=bool(body.get("collect_frontier", True)),
        )
        fr = s.get("frontier_pids") or []
        return {
            "ok": True,
            "summary": {
                "start": str(s["start"]), "count": int(s["count"]), "elapsed_ms": float(s["elapsed_ms"]),
                "pids_per_sec": float(s["pids_per_sec"]), "used_avx2": bool(s["used_avx2"]),
                "class_counts": [[str(k), int(v)] for k, v in s["class_counts"]],
                "frontier_pids": [str(p) for p in fr[:120]], "total_frontier_count": len(fr),
            },
        }

    def discover(self, body: dict[str, Any]) -> dict[str, Any]:
        with self._lock:
            return _handle_discover(body)


def load_frontier_data(path: Path | None = None, v2_path: Path | None = None) -> dict[str, Any]:
    target = _FRONTIER_PATH if path is None else path
    if not target.exists():
        res: dict[str, Any] = {
            "ok": True, "available": False, "path": str(target),
            "data": None, "note": "Frontier dataset not generated yet.",
        }
    else:
        try:
            res = {"ok": True, "available": True, "path": str(target), "data": json.loads(target.read_text(encoding="utf-8"))}
        except Exception as exc:
            res = {"ok": True, "available": False, "path": str(target), "data": None, "note": str(exc)}
    v2_target = _FRONTIER_V2_PATH if v2_path is None else v2_path
    v2_data: Any = None
    if v2_target.exists():
        try:
            v2_data = json.loads(v2_target.read_text(encoding="utf-8"))
        except Exception:
            v2_data = None
    res["v2"] = v2_data
    res["v2_available"] = v2_data is not None
    return res


def _resolve_static_asset(name: str) -> tuple[Path, str] | None:
    if not name or "/" in name or "\\" in name or ".." in name:
        return None
    ctype = _STATIC_ALLOWLIST.get(name)
    if ctype is None:
        return None
    root = _STATIC_DIR.resolve()
    target = (root / name).resolve()
    if target.parent != root or not target.is_file():
        return None
    return target, ctype


def _read_index_html() -> bytes | None:
    static_html = _resolve_static_asset("observatory.html")
    if static_html is not None:
        return static_html[0].read_bytes()
    if _HTML_PATH.is_file():
        return _HTML_PATH.read_bytes()
    return None


def _make_handler(state: ObservatoryState, frontier_path: Path | None = None):
    class ObservatoryHandler(BaseHTTPRequestHandler):
        def log_message(self, format: str, *args: Any) -> None:  # noqa: A002
            return

        def _send(self, status: int, ctype: str, data: bytes) -> None:
            self.send_response(status)
            for k, v in (("Content-Type", ctype), ("Content-Length", str(len(data))),
                         ("X-Content-Type-Options", "nosniff"), ("Cache-Control", "no-store")):
                self.send_header(k, v)
            self.end_headers()
            self.wfile.write(data)

        def _json(self, status: int, payload: dict[str, Any]) -> None:
            self._send(status, "application/json; charset=utf-8", json.dumps(payload, separators=(",", ":")).encode("utf-8"))

        def _read_json(self) -> dict[str, Any]:
            length = _parse_int(self.headers.get("Content-Length", "0"), "Content-Length", 0, _MAX_BODY)
            if length == 0:
                return {}
            data = json.loads(self.rfile.read(length).decode("utf-8"))
            if not isinstance(data, dict):
                raise ValueError("JSON body must be an object")
            return data

        def do_GET(self) -> None:  # noqa: N802
            raw_path = self.path.split("?", 1)[0].split("#", 1)[0]
            path = urlparse(self.path).path
            if raw_path in ("/", "/index.html"):
                html = _read_index_html()
                if html is None:
                    self._json(HTTPStatus.NOT_FOUND, {"ok": False, "error": "observatory.html not found"})
                else:
                    self._send(HTTPStatus.OK, "text/html; charset=utf-8", html)
            elif raw_path.startswith("/static/"):
                asset = _resolve_static_asset(raw_path[len("/static/"):])
                if asset is None:
                    self._json(HTTPStatus.NOT_FOUND, {"ok": False, "error": f"not found: {raw_path}"})
                else:
                    self._send(HTTPStatus.OK, asset[1], asset[0].read_bytes())
            elif path == "/api/health":
                try:
                    from . import active_lab as _al
                    has_active = hasattr(_al, "ActiveScientist")
                except Exception:
                    has_active = False
                self._json(HTTPStatus.OK, {
                    "ok": True, "version": ba.__version__, "backend": "pyo3" if ba._core_mod is not None else "ctypes",
                    "has_active_lab": has_active,
                    "has_frontier_data": (_FRONTIER_PATH if frontier_path is None else frontier_path).exists(),
                    "has_frontier_v2": _FRONTIER_V2_PATH.exists(),
                    "has_discover": True,
                })
            elif path == "/api/frontier":
                self._json(HTTPStatus.OK, load_frontier_data(frontier_path))
            else:
                self._json(HTTPStatus.NOT_FOUND, {"ok": False, "error": f"not found: {path}"})

        def do_POST(self) -> None:  # noqa: N802
            routes = {
                "/api/microscope": state.microscope,
                "/api/prove": state.prove,
                "/api/lab/synthesize": state.synthesize,
                "/api/active/synth": state.synthesize,
                "/api/lab/probe": state.probe,
                "/api/simd-sweep": state.simd_sweep,
                "/api/sweep": state.simd_sweep,
                "/api/phase_portrait": state.v2.phase_portrait,
                "/api/molecule/compose": state.v2.molecule_compose,
                "/api/challenge/step": state.v2.challenge_step,
                "/api/export": state.v2.export_program,
                "/api/discover": state.discover,
            }
            fn = routes.get(urlparse(self.path).path)
            if fn is None:
                return self._json(HTTPStatus.NOT_FOUND, {"ok": False, "error": "not found"})
            try:
                self._json(HTTPStatus.OK, fn(self._read_json()))
            except (ValueError, TypeError, json.JSONDecodeError) as exc:
                self._json(HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
            except Exception as exc:
                self._json(HTTPStatus.INTERNAL_SERVER_ERROR, {"ok": False, "error": str(exc)})

    return ObservatoryHandler


def create_server(port: int = 8765, host: str = "127.0.0.1", *, frontier_path: Path | None = None) -> tuple[ThreadingHTTPServer, ObservatoryState]:
    """Create a strict loopback-only Observatory HTTP server."""
    if host not in _LOOPBACK:
        raise ValueError(f"observatory only binds to loopback 127.0.0.1 (got {host!r})")
    state = ObservatoryState()
    return ThreadingHTTPServer(("127.0.0.1", int(port)), _make_handler(state, frontier_path)), state


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Blind TIPL Observatory (loopback-only web app)")
    ap.add_argument("--port", type=int, default=8765, help="Loopback TCP port (default: 8765)")
    server, state = create_server(port=ap.parse_args(argv).port, host="127.0.0.1")
    print(f"Blind TIPL Observatory listening on http://127.0.0.1:{server.server_address[1]} (Ctrl+C to stop)")
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        server.server_close()
        state.close()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
