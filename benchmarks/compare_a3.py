"""Head-to-head read-only benchmark & parity suite: Blind vs Blind-A3."""

from __future__ import annotations

import argparse
import json
import math
import os
import statistics
import subprocess
import sys
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Callable

sys.dont_write_bytecode = True

REPO_ROOT = Path(__file__).resolve().parents[1]
DEFAULT_A3_ROOT = Path(r"C:\Users\bvidd\Documents\Claude\Source\Blind-A3")
sys.path.insert(0, str(REPO_ROOT / "python"))

import blind_tipl as ba  # noqa: E402
from blind_tipl.compiler.programs import read_definitions as a4_read_definitions  # noqa: E402
from blind_tipl.compiler.syntax import Tokens as A4Tokens  # noqa: E402


@dataclass(frozen=True)
class BenchCase:
    suite: str
    name: str
    quick: bool
    kind: str  # "pid" | "xd"


def _bench_fn(fn: Callable[[], Any], rounds: int, timeout_s: float) -> tuple[Any, dict[str, Any]]:
    t0 = time.perf_counter_ns()
    first = fn()
    cold_ns = time.perf_counter_ns() - t0
    if cold_ns > timeout_s * 0.35 * 1e9:
        us = cold_ns / 1000.0
        return first, {"p50_us": us, "p95_us": us, "samples": 1}

    eff_rounds = rounds
    if cold_ns * rounds > timeout_s * 0.55 * 1e9:
        eff_rounds = max(3, int((timeout_s * 0.55 * 1e9) // max(cold_ns, 1)))
    warmup = 1 if cold_ns > 50_000_000 else 2
    for _ in range(warmup):
        fn()
    samples_us: list[float] = []
    for _ in range(eff_rounds):
        s0 = time.perf_counter_ns()
        out = fn()
        samples_us.append((time.perf_counter_ns() - s0) / 1000.0)
        first = out
    samples_us.sort()
    p50 = statistics.median(samples_us)
    p95 = samples_us[min(len(samples_us) - 1, int(0.95 * len(samples_us)))]
    return first, {"p50_us": p50, "p95_us": p95, "samples": len(samples_us)}


def _import_a3(a3_root: Path) -> dict[str, Any]:
    sys.dont_write_bytecode = True
    root_str = str(a3_root)
    if root_str not in sys.path:
        sys.path.insert(0, root_str)
    import d0 as a3_d0  # type: ignore[import-not-found]
    import pid as a3_pid  # type: ignore[import-not-found]
    from compiler.programs import read_definitions as a3_read_defs  # type: ignore[import-not-found]
    from compiler.syntax import Tokens as A3Tokens  # type: ignore[import-not-found]

    return {
        "d0": a3_d0,
        "pid": a3_pid,
        "read_definitions": a3_read_defs,
        "Tokens": A3Tokens,
    }


def _build_fixture(raw: tuple, entry: tuple[int, ...], *, limits: ba.Limits | None = None) -> tuple[int, tuple[int, ...], tuple[int, ...]]:
    lim = ba.Limits() if limits is None else limits
    pid, names = ba.encode(raw, limits=lim, index_to_name=True)
    return pid, tuple(entry[v] for v in names), names


def _move(src: int, dst: int, guards: tuple[int, ...] = ()) -> tuple:
    return ((src,), guards, (dst,))


def _copy_var(src: int, dst: int, scratch: int) -> tuple:
    return (((src,), (), (dst, scratch)), _move(scratch, src))


def _unipotent_12var_spec(steps: int) -> dict[str, Any]:
    ops = []
    for i in range(9, -1, -1):
        ops.append(((i,), (), (i + 1, 11)))
        ops.append(((11,), (), (i,)))
    pid, names = ba.encode(tuple(ops), limits=ba.Limits(max_depth=0), index_to_name=True)
    orig = [1] * 11 + [0]
    return {"pid": pid, "limits": "l0", "init": tuple(orig[v] for v in names), "steps": steps, "stop": None}


def _scc_12var_spec() -> dict[str, Any]:
    raw = (
        ((0,), (), (1,)),
        ((1,), (), (2,)),
        ((2,), (), (3,)),
        ((3,), (), (0, 4)),
        ((4,), (), (5,)),
        ((5,), (), (6,)),
        ((6,), (), (7,)),
        ((7,), (), (4, 8)),
        ((8,), (), (9,)),
        ((9,), (), (10,)),
        ((10,), (), (11,)),
        ((11,), (), (8,)),
    )
    pid, names = ba.encode(raw, index_to_name=True)
    orig = [0] * 12
    orig[0], orig[4], orig[8] = 2, 1, 3
    return {"pid": pid, "limits": None, "init": tuple(orig[v] for v in names), "steps": 10**9, "stop": None}


def _fib_2x2_spec() -> dict[str, Any]:
    fib = (((0,), (), (2,)), ((1,), (), (0, 2)), ((2,), (), (1,)))
    pid, names = ba.encode(fib, index_to_name=True)
    orig = [1, 1, 0]
    return {"pid": pid, "limits": None, "init": tuple(orig[v] for v in names), "steps": 200, "stop": None}


def _siblings_spec(steps: int) -> dict[str, Any]:
    swap = (_move(2, 4), _move(3, 2), _move(4, 3))
    rotate = (ba.Call(_move(0, 1), swap), _move(1, 0))
    clipped = (
        ba.Call(((5,), (7,), (6,)), (((7,), (), (8, 2)),)),
        ((8,), (5,), (7, 9)),
        _move(6, 5),
    )
    raw = rotate + clipped
    pid, vals, names = _build_fixture(raw, (171, 4, 1, 0, 0, 3, 2, 1, 0, 0))
    return {"pid": pid, "limits": None, "init": vals, "steps": steps, "stop": names.index(2)}


def _fb_variable_spec(n: int) -> dict[str, Any]:
    drift = (((2, 3), (), (4, 5)), *_copy_var(4, 2, 6), _move(5, 3))
    raw = (
        ba.Call(((0,), (), ()), drift),
        _move(6, 0),
        ((7,), (9,), (0, 8)),
        _move(8, 7),
        ((9, 10), (), (11,)),
        _move(11, 10),
    )
    entry = (5, 0, 7, 1, 0, 0, 0, 1, 0, n, 1, 0)
    pid, vals, names = _build_fixture(raw, entry)
    return {"pid": pid, "limits": None, "init": vals, "steps": n + 21, "stop": names.index(9)}


def _fb_coupled_spec(n: int) -> dict[str, Any]:
    raw = (
        ba.Call(_move(0, 1), (((2, 3), (), (4, 5)), _move(4, 3))),
        _move(5, 0),
        *_copy_var(6, 0, 7),
        _move(7, 6),
    )
    entry = (5, 0, 2, 1, 0, n + 1, 1, 0)
    pid, vals, names = _build_fixture(raw, entry)
    return {"pid": pid, "limits": None, "init": vals, "steps": n + 3, "stop": names.index(2)}


def _clk_rearmed_spec(n: int) -> dict[str, Any]:
    debit = (((4, 5), (), (6, 7)), _move(6, 5))
    raw = (ba.Call(_move(0, 1), debit), _move(1, 0), _move(7, 8), ba.Call(_move(2, 3), debit), _move(3, 2))
    pid, vals, names = _build_fixture(raw, (1, 0, 1, 0, 2 * n, 1, 0, 0, 7))
    return {"pid": pid, "limits": None, "init": vals, "steps": n, "stop": names.index(4)}


def _clk_recharge_spec(n: int) -> dict[str, Any]:
    swap = (_move(5, 6), _move(7, 5), _move(6, 7))
    raw = (((0, 1), (), (2, 3)), ba.Call(((2,), (), (4,)), swap), _move(3, 1))
    pid, vals, names = _build_fixture(raw, (2 * n + 1, 2, 0, 0, 9, 13, 0, 0))
    return {"pid": pid, "limits": None, "init": vals, "steps": n + 1, "stop": names.index(5)}


def _copy_pair(src: int, first: int, second: int) -> tuple:
    return ((src,), (), (first, second))


def _fb_guard_cut_spec(n: int, *, large_interior: bool) -> dict[str, Any]:
    guard_debit = (((2, 3), (), (4, 5)), _move(4, 3))
    stock_debit = (((10, 11), (), (12, 13)), _move(12, 11))
    clipped = (
        ba.Call(((0,), (2,), (1,)), guard_debit),
        _move(1, 8),
        ba.Call(_move(8, 9), stock_debit),
        _copy_pair(5, 2, 0),
        _copy_pair(14, 0, 15),
        _move(15, 14),
    )
    if large_interior:
        entry = (n + 1, 0, n, 1, 0, 0, 0, 0, 0, 7, n * n, 1, 0, 3, 1, 0)
        steps = n + 17
    else:
        entry = (n, 0, 2, 1, 0, 0, 0, 0, 0, 7, n, 1, 0, 3, 1, 0)
        steps = n
    pid, vals, names = _build_fixture(clipped, entry)
    return {"pid": pid, "limits": None, "init": vals, "steps": steps, "stop": names.index(10)}


def _fb_root_nested_spec(n: int) -> dict[str, Any]:
    drift = (((2, 3), (), (4, 5)), _copy_pair(4, 2, 6), _move(5, 3))
    variable = (
        ba.Call(((0,), (), ()), drift),
        _move(6, 0),
        ((7,), (9,), (0, 8)),
        _move(8, 7),
        ((9, 10), (), (11,)),
        _move(11, 10),
    )
    nested = (ba.Call(_move(16, 17), variable), _move(17, 18), _move(18, 16))
    stock = 2 * n - 1
    entry = (5, 0, 7, 1, 0, 0, 0, 1, 0, stock, 1, 0, 0, 0, 0, 0, 2, 0, 0)
    pid, vals, names = _build_fixture(nested, entry)
    return {"pid": pid, "limits": None, "init": vals, "steps": n + 21, "stop": names.index(9)}


def _pos_fir_return_spec(h: int, steps: int) -> dict[str, Any]:
    n = 4
    rows: list[tuple] = [((0, 1), (), (2, 3))]

    def allocate(count: int) -> tuple[int, ...]:
        nonlocal n
        out = tuple(range(n, n + count))
        n += count
        return out

    upper, delayed = allocate(h), allocate(h + 1)
    rows.append(((2,), (), (upper[0], delayed[0])))
    lower = (3,) + allocate(h - 1)
    for stages, target in ((upper, 0), (delayed, 0), (lower, 1)):
        for j in range(len(stages) - 1, -1, -1):
            rows.append(((stages[j],), (), (target if j + 1 == len(stages) else stages[j + 1],)))
    entry = (2, 10031) + (1,) * (n - 2)
    lim = ba.Limits(max_depth=0)
    pid, vals, names = _build_fixture(tuple(rows), entry, limits=lim)
    return {"pid": pid, "limits": "l0", "init": vals, "steps": steps, "stop": names.index(0)}


def _frontier_slice_spec() -> dict[str, Any]:
    raw = (
        ((0, 1), (7,), (2, 3)),
        ((2,), (), (0, 4)),
        ((3,), (), (1,)),
        ((4,), (), (5, 6)),
        ((5,), (), (4,)),
        ((6,), (), (4,)),
        ((7,), (), (9, 10)),
        ((8,), (), (7,)),
        ((9,), (), (8,)),
    )
    pid, vals, names = _build_fixture(raw, (1, 2, 0, 0, 1, 0, 0, 1, 0, 0, 0), limits=ba.Limits(max_depth=0))
    return {"pid": pid, "limits": "l0", "init": vals, "steps": 10**6, "stop": names.index(10)}


CASES: tuple[BenchCase, ...] = (
    # Core D0 / BigInt / L0 / xd
    BenchCase("core", "pid7_T2_stop0", True, "pid"),
    BenchCase("core", "v6_12var_T1_ones", True, "pid"),
    BenchCase("core", "fib_2x2_T200", True, "pid"),
    BenchCase("core", "d0_scc_12var_T1e9", True, "pid"),
    BenchCase("core", "unipotent_12var_T2p96", True, "pid"),
    BenchCase("core", "unipotent_12var_T2p512", True, "pid"),
    BenchCase("core", "pid1771_T1e12_stop2", True, "pid"),
    BenchCase("core", "xd_divmod_1e9_7", True, "xd"),
    BenchCase("core", "xd_stern_brocot_1e9_7", False, "xd"),
    # Blind-A3 hard cases
    BenchCase("a3_hard", "l0_18446744073689374622_T1e6", True, "pid"),
    BenchCase("a3_hard", "l0_18446744073689374622_T1e18", True, "pid"),
    BenchCase("a3_hard", "l0_frontier_slice_T1e6", False, "pid"),
    BenchCase("a3_hard", "coexist_1039958", True, "pid"),
    BenchCase("a3_hard", "coexist_5535814", False, "pid"),
    BenchCase("a3_hard", "pay_ring_T2p96", True, "pid"),
    BenchCase("a3_hard", "pay_siblings", True, "pid"),
    BenchCase("a3_hard", "fb_variable_T2p64", True, "pid"),
    BenchCase("a3_hard", "fb_coupled_T1e6", False, "pid"),
    BenchCase("a3_hard", "fb_guard_cut_returns_partial", True, "pid"),
    BenchCase("a3_hard", "fb_large_interior_cut_replenish", True, "pid"),
    BenchCase("a3_hard", "fb_root_samples_nested", True, "pid"),
    BenchCase("a3_hard", "clk_rearmed_T2p96", True, "pid"),
    BenchCase("a3_hard", "clk_recharge_T2p96", False, "pid"),
    BenchCase("a3_hard", "tanda4_alt_2p96", True, "pid"),
    BenchCase("a3_hard", "stop_dag_10279_T2p96", True, "pid"),
    BenchCase("a3_hard", "stop_dag_1633_T2p96", True, "pid"),
    BenchCase("a3_hard", "pos_fir_h4_T100", True, "pid"),
)


def _resolve_spec(name: str) -> dict[str, Any]:
    if name == "pid7_T2_stop0":
        return {"pid": 7, "limits": None, "init": (3, 4), "steps": 2, "stop": 0}
    if name == "v6_12var_T1_ones":
        return {
            "pid": 6384036600242818039392775720010839491,
            "limits": None,
            "init": (1,) * 12,
            "steps": 1,
            "stop": None,
        }
    if name == "fib_2x2_T200":
        return _fib_2x2_spec()
    if name == "d0_scc_12var_T1e9":
        return _scc_12var_spec()
    if name == "unipotent_12var_T2p96":
        return _unipotent_12var_spec((1 << 96) + 19)
    if name == "unipotent_12var_T2p512":
        return _unipotent_12var_spec((1 << 512) + 7)
    if name == "pid1771_T1e12_stop2":
        return {"pid": 1771, "limits": "l0", "init": (1, 3, 10**12), "steps": 10**12, "stop": 2}
    if name == "xd_divmod_1e9_7":
        return {"file": "arithmetic.xd", "prog": "$divmod", "args": (10**9, 7)}
    if name == "xd_stern_brocot_1e9_7":
        return {"file": "stern_brocot.xd", "prog": "$stern_brocot_steps", "args": (10**9, 7)}
    if name == "l0_18446744073689374622_T1e6":
        return {
            "pid": 18446744073689374622,
            "limits": "l0",
            "init": (4, 0, 3, 6, 2, 10**6, 1),
            "steps": 10**6,
            "stop": 0,
        }
    if name == "l0_18446744073689374622_T1e18":
        return {
            "pid": 18446744073689374622,
            "limits": "l0",
            "init": (4, 0, 3, 6, 2, 10**18, 1),
            "steps": 10**18,
            "stop": 0,
        }
    if name == "l0_frontier_slice_T1e6":
        return _frontier_slice_spec()
    if name == "coexist_1039958":
        tree = ba.decode(1039958, limits=ba.Limits(max_depth=0))
        width = max((max(max(r[0], default=0), max(r[1], default=0), max(r[2], default=0)) for r in tree), default=0) + 1
        return {"pid": 1039958, "limits": "l0", "init": tuple(range(width, 0, -1)), "steps": 10**6, "stop": 0}
    if name == "coexist_5535814":
        tree = ba.decode(5535814, limits=ba.Limits(max_depth=0))
        width = max((max(max(r[0], default=0), max(r[1], default=0), max(r[2], default=0)) for r in tree), default=0) + 1
        return {"pid": 5535814, "limits": "l0", "init": tuple(range(width, 0, -1)), "steps": 10**6, "stop": 0}
    if name == "pay_ring_T2p96":
        return {
            "pid": 404869981285672165,
            "limits": None,
            "init": (16385, 0, 2, 0, 1, 1, 0),
            "steps": (1 << 96) + 19,
            "stop": None,
        }
    if name == "pay_siblings":
        return _siblings_spec((1 << 96) + 19)
    if name == "fb_variable_T2p64":
        return _fb_variable_spec(1 << 64)
    if name == "fb_coupled_T1e6":
        return _fb_coupled_spec(10**6)
    if name == "fb_guard_cut_returns_partial":
        return _fb_guard_cut_spec(1 << 96, large_interior=False)
    if name == "fb_large_interior_cut_replenish":
        return _fb_guard_cut_spec(1 << 96, large_interior=True)
    if name == "fb_root_samples_nested":
        return _fb_root_nested_spec(1 << 96)
    if name == "clk_rearmed_T2p96":
        return _clk_rearmed_spec(1 << 96)
    if name == "clk_recharge_T2p96":
        return _clk_recharge_spec(1 << 96)
    if name == "tanda4_alt_2p96":
        return {
            "pid": 3444076349770118074715967255015836845401740578851,
            "limits": None,
            "init": (0, 3, 0, 2, 0, (1 << 96) + 1),
            "steps": 1,
            "stop": 5,
        }
    if name == "stop_dag_10279_T2p96":
        return {
            "pid": 10279734969952476039292748565,
            "limits": None,
            "init": (1, 0, 64, 0, 1, 0, 0, 0, 1, 0, 0, 0),
            "steps": 1 << 96,
            "stop": 4,
            "fz_only": True,
        }
    if name == "stop_dag_1633_T2p96":
        return {
            "pid": 1633003711143709914739201,
            "limits": None,
            "init": (64, 0, 1, 0, 0, 0, 1, 0, 0, 0),
            "steps": 1 << 96,
            "stop": 2,
            "fz_only": True,
        }
    if name == "pos_fir_h4_T100":
        return _pos_fir_return_spec(4, 100)
    raise KeyError(f"unknown benchmark case: {name}")


def _serialize_a4_eval(res: ba.EvalResult | tuple[int, ...], stop: int | None) -> dict[str, Any]:
    if stop is None:
        return {"values": [str(int(v)) for v in res]}
    assert isinstance(res, ba.EvalResult)
    return {
        "values": [str(int(v)) for v in res.values],
        "steps": str(int(res.steps)),
        "terminated": bool(res.terminated),
        "fz_kind": res.first_zero.kind,
        "fz_step": None if res.first_zero.step is None else str(int(res.first_zero.step)),
    }


def _serialize_a3_eval(res: Any, stop: int | None) -> dict[str, Any]:
    if stop is None:
        return {"values": [str(int(v)) for v in res]}
    return {
        "values": [str(int(v)) for v in res.values],
        "steps": str(int(res.steps)),
        "terminated": bool(res.terminated),
        "fz_step": None if res.first_zero is None else str(int(res.first_zero)),
    }


def _run_probe(engine: str, case_name: str, a3_root: Path, rounds: int, timeout_s: float) -> int:
    spec = _resolve_spec(case_name)
    case_meta = next(c for c in CASES if c.name == case_name)
    if engine == "a4":
        with ba.Pool(max_value_bits=1 << 20) as pool:
            if case_meta.kind == "xd":
                src = (REPO_ROOT / "examples" / spec["file"]).read_text(encoding="utf-8")
                prog = a4_read_definitions(A4Tokens(src, spec["file"]))[spec["prog"]]
                args = spec["args"]
                out, metrics = _bench_fn(lambda: prog.evaluate(pool, args), rounds, timeout_s)
                payload = {"values": [str(int(v)) for v in out]}
            else:
                lim = ba.Limits(max_depth=0) if spec["limits"] == "l0" else ba.Limits()
                an = pool.analyze(spec["pid"], limits=lim)
                init, steps, stop = spec["init"], spec["steps"], spec["stop"]
                if spec.get("fz_only"):
                    out, metrics = _bench_fn(
                        lambda: an.first_zero_until(init, steps, stop), rounds, timeout_s
                    )
                    payload = {
                        "fz_only": True,
                        "fz_kind": out.kind,
                        "fz_step": None if out.step is None else str(int(out.step)),
                    }
                elif stop is None:
                    out, metrics = _bench_fn(lambda: an.apply(init, steps=steps), rounds, timeout_s)
                    payload = _serialize_a4_eval(out, stop)
                else:
                    out, metrics = _bench_fn(
                        lambda: an.evaluate(init, steps=steps, stop_variable=stop), rounds, timeout_s
                    )
                    payload = _serialize_a4_eval(out, stop)
    else:
        a3 = _import_a3(a3_root)
        pool = a3["d0"].Pool()
        if case_meta.kind == "xd":
            src = (REPO_ROOT / "examples" / spec["file"]).read_text(encoding="utf-8")
            prog = a3["read_definitions"](a3["Tokens"](src, spec["file"]))[spec["prog"]]
            an = pool.analyze(prog.pid)
            init = prog.initial_values(spec["args"])
            outs = prog.outputs
            out, metrics = _bench_fn(
                lambda: tuple(an.apply(init, steps=1)[i] for i in outs), rounds, timeout_s
            )
            payload = {"values": [str(int(v)) for v in out]}
        else:
            lim = a3["pid"].Limits(max_depth=0) if spec["limits"] == "l0" else a3["pid"].Limits()
            an = pool.analyze(spec["pid"], limits=lim)
            init, steps, stop = spec["init"], spec["steps"], spec["stop"]
            if spec.get("fz_only"):
                out, metrics = _bench_fn(
                    lambda: an.first_zero_until(init, steps, stop), rounds, timeout_s
                )
                payload = {
                    "fz_only": True,
                    "fz_kind": str(out.status).lower(),
                    "fz_step": None if out.steps is None else str(int(out.steps)),
                }
            elif stop is None:
                out, metrics = _bench_fn(lambda: an.apply(init, steps=steps), rounds, timeout_s)
                payload = _serialize_a3_eval(out, stop)
            else:
                out, metrics = _bench_fn(
                    lambda: an.evaluate(init, steps=steps, stop_variable=stop), rounds, timeout_s
                )
                payload = _serialize_a3_eval(out, stop)

    print(json.dumps({"ok": True, "metrics": metrics, "result": payload}))
    return 0


def _invoke_probe(engine: str, case_name: str, a3_root: Path, rounds: int, timeout_s: float) -> dict[str, Any]:
    cmd = [
        sys.executable,
        "-B",
        str(Path(__file__).resolve()),
        "--_probe",
        "--_engine",
        engine,
        "--_case",
        case_name,
        "--a3-root",
        str(a3_root),
        "--_rounds",
        str(rounds),
        "--timeout",
        str(timeout_s),
    ]
    try:
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout_s, check=False)
    except subprocess.TimeoutExpired:
        return {"status": "TIMEOUT"}
    if proc.returncode != 0:
        err = (proc.stderr or proc.stdout).strip().splitlines()
        return {"status": "ERROR", "error": err[-1] if err else f"exit {proc.returncode}"}
    try:
        return {"status": "OK", **json.loads(proc.stdout.strip().splitlines()[-1])}
    except Exception as exc:
        return {"status": "ERROR", "error": str(exc)}


def _check_parity(case_name: str, a4_res: dict[str, Any], a3_res: dict[str, Any]) -> tuple[bool, str]:
    if a4_res.get("fz_only"):
        if a4_res["fz_kind"] != a3_res["fz_kind"] or a4_res["fz_step"] != a3_res["fz_step"]:
            return False, (
                f"MISMATCH (A4:{a4_res['fz_kind']}@{a4_res['fz_step']} "
                f"vs A3:{a3_res['fz_kind']}@{a3_res['fz_step']})"
            )
        return True, "parity OK"
    if a4_res["values"] != a3_res["values"]:
        return False, "MISMATCH (values A4!=A3)"
    if "steps" not in a4_res:
        return True, "parity OK"
    if a4_res["steps"] != a3_res["steps"]:
        return False, f"MISMATCH (steps A4={a4_res['steps']} vs A3={a3_res['steps']})"
    if a4_res["terminated"] != a3_res["terminated"]:
        return False, f"MISMATCH (term A4={a4_res['terminated']} vs A3={a3_res['terminated']})"
    if a4_res["terminated"] and a3_res["fz_step"] is not None:
        if a4_res["fz_step"] != a3_res["fz_step"]:
            return False, f"MISMATCH (fz A4={a4_res['fz_step']} vs A3={a3_res['fz_step']})"
    if a4_res["fz_kind"] == "never" and a3_res["fz_step"] is not None:
        return False, f"MISMATCH (A4=never vs A3={a3_res['fz_step']})"
    return True, "parity OK"


def main() -> int:
    parser = argparse.ArgumentParser(description="Head-to-head Blind vs Blind-A3 benchmark")
    parser.add_argument("--mode", choices=("quick", "full"), default="quick")
    parser.add_argument(
        "--a3-root",
        type=Path,
        default=Path(os.environ.get("BLIND_A3_ROOT", str(DEFAULT_A3_ROOT))),
    )
    parser.add_argument("--timeout", type=float, default=1.5)
    parser.add_argument("--json-out", type=Path, default=None)
    parser.add_argument("--_probe", action="store_true", help=argparse.SUPPRESS)
    parser.add_argument("--_engine", choices=("a4", "a3"), default="a4", help=argparse.SUPPRESS)
    parser.add_argument("--_case", type=str, default="", help=argparse.SUPPRESS)
    parser.add_argument("--_rounds", type=int, default=9, help=argparse.SUPPRESS)
    args = parser.parse_args()

    if args._probe:
        return _run_probe(args._engine, args._case, args.a3_root, args._rounds, args.timeout)

    if not args.a3_root.is_dir() or not (args.a3_root / "d0.py").is_file():
        print(f"[SKIP] Blind-A3 not found at '{args.a3_root}'. Pass --a3-root <path> or set BLIND_A3_ROOT.")
        return 0

    rounds = 9 if args.mode == "quick" else 25
    selected = [c for c in CASES if args.mode == "full" or c.quick]
    print(f"Blind: Python FFI ({ba._native.find_library().name})")
    print(f"Blind-A3: Python engine @ {args.a3_root} (read-only, dont_write_bytecode=True)")
    print(f"Mode: {args.mode} (cases={len(selected)}, rounds={rounds}, timeout={args.timeout:.2f}s)\n")

    rows: list[dict[str, Any]] = []
    for c in selected:
        r4 = _invoke_probe("a4", c.name, args.a3_root, rounds, args.timeout)
        r3 = _invoke_probe("a3", c.name, args.a3_root, rounds, args.timeout)
        a4_us = r4["metrics"]["p50_us"] if r4["status"] == "OK" else None
        a3_us = r3["metrics"]["p50_us"] if r3["status"] == "OK" else None
        speedup = None if (a4_us is None or a3_us is None or a4_us <= 0) else a3_us / a4_us
        if r4["status"] == "OK" and r3["status"] == "OK":
            parity_ok, note = _check_parity(c.name, r4["result"], r3["result"])
        else:
            parity_ok = None
            parts = []
            if r4["status"] != "OK":
                parts.append(f"A4:{r4['status']}")
            if r3["status"] != "OK":
                parts.append(f"A3:{r3['status']}")
            note = ", ".join(parts)
        rows.append(
            {
                "suite": c.suite,
                "case": c.name,
                "a4_status": r4["status"],
                "a3_status": r3["status"],
                "parity_ok": parity_ok,
                "a4_p50_us": a4_us,
                "a3_p50_us": a3_us,
                "speedup_a4_over_a3": speedup,
                "notes": note,
            }
        )

    print("| Suite | Case | Blind p50 (us) | Blind-A3 p50 (us) | Speedup A4/A3 | Status / Parity |")
    print("|---|---|---:|---:|---:|---|")
    speedups: list[float] = []
    both_ok = 0
    parity_ok_count = 0
    for r in rows:
        s4 = f"{r['a4_p50_us']:.2f}" if r["a4_p50_us"] is not None else r["a4_status"]
        s3 = f"{r['a3_p50_us']:.2f}" if r["a3_p50_us"] is not None else r["a3_status"]
        if r["parity_ok"] is not None:
            both_ok += 1
        if r["parity_ok"] is True:
            parity_ok_count += 1
        if r["speedup_a4_over_a3"] is not None and r["parity_ok"] is True:
            speedups.append(r["speedup_a4_over_a3"])
            sp = f"{r['speedup_a4_over_a3']:.2f}x"
        else:
            sp = "N/A"
        print(f"| {r['suite']} | {r['case']} | {s4} | {s3} | {sp} | {r['notes']} |")

    geomean = math.exp(sum(math.log(s) for s in speedups) / len(speedups)) if speedups else 0.0
    print(
        f"\nParity verified: {parity_ok_count}/{both_ok} completed pairs "
        f"({len(rows)} total cases), Geometric mean speedup (A4/A3): {geomean:.2f}x"
    )
    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(
            json.dumps({"mode": args.mode, "geomean_speedup": geomean, "rows": rows}, indent=2),
            encoding="utf-8",
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
