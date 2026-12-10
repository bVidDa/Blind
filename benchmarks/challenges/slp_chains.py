"""Challenge 1 (`slp_chains`): Shortest Addition Chains & Linear SLP Matrix Synthesis over N.

Benchmarks Blind-A4's zero-delta (`d0`) linear straight-line program (SLP) matrix synthesizer,
canonical search (`canonical=True` / `blind.exe synth-matrix --canonical`), signed `l0` delta
matrix synthesis, and guarded `LeafMatrix` ROBDD synthesis with 100% mathematical verification.
"""

from __future__ import annotations

import json
import math
import random
import subprocess
import sys
import time
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from benchmarks.challenges.common import (  # noqa: E402
    CaseResult,
    ChallengeReport,
    InterestingPid,
    backend_name,
    finalize_cli,
    format_tipl_tree,
    limits_for_mode,
    make_arg_parser,
    resolve_blind_exe,
    time_us,
)

import blind_tipl as ba  # noqa: E402

# Exact shortest addition-chain lengths l(n) (OEIS A003313), including Scholz-Brauer (2^k - 1),
# A003064 minimal hard targets, and Hansen's 12509 non-star Brauer counterexample.
A003313_EXACT: dict[int, int] = {
    2: 1, 3: 2, 4: 2, 5: 3, 6: 3, 7: 4, 8: 3,
    15: 5, 23: 6, 31: 7, 47: 8, 79: 9, 127: 10, 191: 11,
    379: 12, 607: 13, 1087: 14, 1279: 14, 2559: 15, 4095: 15,
    12509: 17, 25018: 18, 65535: 19,
}

CHAIN_TARGETS_BY_MODE: dict[str, tuple[int, ...]] = {
    "smoke": (15, 23, 31, 127, 379, 12509),
    "quick": (15, 23, 31, 47, 79, 127, 191, 379, 607, 12509),
    "full": (
        15, 23, 31, 47, 79, 127, 191, 379,
        607, 1087, 1279, 2559, 4095, 12509, 25018, 65535,
    ),
}

CANONICAL_TARGETS_BY_MODE: dict[str, tuple[int, ...]] = {
    "smoke": (3, 5, 7),
    "quick": (2, 3, 4, 5, 7),
    "full": (2, 3, 4, 5, 6, 7, 8),
}

SIGNED_SPECS: tuple[tuple[str, str, list[list[int]]], ...] = (
    ("signed_abs_diff_2x2", "Symmetric ReLU difference [[1,-1],[-1,1]]", [[1, -1], [-1, 1]]),
    ("signed_laplacian_2x2", "1D discrete Laplacian [[2,-1],[-1,2]]", [[2, -1], [-1, 2]]),
    ("signed_cyclic_diff_3x3", "3-cycle directed difference", [[1, -1, 0], [0, 1, -1], [-1, 0, 1]]),
    ("signed_mixed_2x2", "Asymmetric signed layer [[1,-2],[3,-1]]", [[1, -2], [3, -1]]),
    ("signed_laplacian_3x3", "3x3 tridiagonal discrete Laplacian", [[2, -1, 0], [-1, 2, -1], [0, -1, 2]]),
    ("signed_stencil_3x3", "3x3 signed second-difference stencil", [[1, -1, 1], [-1, 2, -1], [1, -1, 1]]),
)

GUARDED_TREES: tuple[tuple[str, str, tuple[Any, ...]], ...] = (
    ("leaf_mux_swap_4", "Guarded mux-swap d0 (w=4)", (((1,), (0,), (2,)), ((2,), (0,), (1,)), ((3,), (), ()))),
    ("leaf_branch_3", "Doubly-branched d0 (w=3)", (((0,), (1,), (2,)), ((2,), (0,), (1,)))),
    ("leaf_tri_guard_4", "Tri-guard ROBDD (w=4, 9 nodes)", (((0,), (1,), (2,)), ((1,), (2,), (0,)), ((2,), (0, 1), (3,)))),
    ("leaf_double_guard_4", "Double-guard ROBDD (w=4, 9 nodes)", (((0,), (1, 2), (3,)), ((1,), (0,), (2,)), ((2,), (1,), (0, 3)))),
    ("leaf_ring_5", "Guarded ring ROBDD (w=5, 25 nodes)", (((0,), (1,), (2,)), ((1,), (2,), (3,)), ((2,), (3,), (4,)), ((3,), (4,), (0,)))),
)

CSWAP_LEAF_SPEC = (
    "lm(width=3) { let L0 = [[1,0,0],[0,1,0],[0,0,1]]; "
    "let L1 = [[1,0,0],[0,0,1],[0,1,0]]; if v0 ? L1 : L0 }"
)


def _binary_chain_cost(n: int) -> int:
    return 0 if n <= 1 else (n.bit_length() - 1) + n.bit_count() - 1


def _mat_mul(a: list[list[int]], b: list[list[int]]) -> list[list[int]]:
    n = len(a)
    return [[sum(a[i][k] * b[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def _mat_pow(mat: list[list[int]], exp: int) -> list[list[int]]:
    n = len(mat)
    res = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    base = [row[:] for row in mat]
    while exp > 0:
        if exp & 1:
            res = _mat_mul(res, base)
        base = _mat_mul(base, base)
        exp >>= 1
    return res


def _pascal_upper(n: int) -> list[list[int]]:
    return [[math.comb(j, i) if j >= i else 0 for j in range(n)] for i in range(n)]


def _vandermonde(n: int) -> list[list[int]]:
    return [[(i + 1) ** j for j in range(n)] for i in range(n)]


def _walsh_positive(n: int) -> list[list[int]]:
    h = [[1]]
    while len(h) < n:
        m = len(h)
        h = [[h[i][j] for j in range(m)] * 2 for i in range(m)] + [
            [h[i][j] for j in range(m)] + [-h[i][j] for j in range(m)] for i in range(m)
        ]
    return [[(v + 1) // 2 for v in row] for row in h]


def _fir_toeplitz(n: int, taps: tuple[int, ...]) -> list[list[int]]:
    r = len(taps) // 2
    return [[taps[j - i + r] if 0 <= j - i + r < len(taps) else 0 for j in range(n)] for i in range(n)]


def _dct_positive(n: int, scale: int = 8) -> list[list[int]]:
    raw = [
        [int(round(scale * math.cos(math.pi * (2 * j + 1) * i / (2 * n)))) for j in range(n)]
        for i in range(n)
    ]
    shift = -min(min(row) for row in raw)
    return [[v + shift for v in row] for row in raw]


def _random_matrix(n: int, seed: int, zero_prob: float, max_val: int) -> list[list[int]]:
    rng = random.Random(seed)
    mat = [[0 if rng.random() < zero_prob else rng.randint(1, max_val) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        if not any(mat[i]):
            mat[i][i] = rng.randint(1, max_val)
    return mat


def _build_structured_matrices(mode: str) -> list[tuple[str, str, list[list[int]]]]:
    fib = [[0, 1], [1, 1]]
    smoke = [
        ("fib_pow4_2x2", "Fibonacci F^4 (2x2)", _mat_pow(fib, 4)),
        ("vandermonde_3x3", "Vandermonde V_3 (3x3)", _vandermonde(3)),
        ("pascal_4x4", "Upper-triangular Pascal P_4 (4x4)", _pascal_upper(4)),
        ("walsh_pos_4x4", "Positive Walsh-Hadamard block (4x4)", _walsh_positive(4)),
        ("fir_kernel_5x5", "Symmetric binomial FIR Toeplitz (5x5)", _fir_toeplitz(5, (1, 4, 6, 4, 1))),
        ("pascal_6x6", "Upper-triangular Pascal P_6 (6x6)", _pascal_upper(6)),
    ]
    if mode == "smoke":
        return smoke
    quick = smoke + [
        ("fib_pow6_2x2", "Fibonacci F^6 (2x2)", _mat_pow(fib, 6)),
        ("vandermonde_4x4", "Vandermonde V_4 (4x4)", _vandermonde(4)),
        ("rand_sparse_6x6", "Deterministic sparse matrix (6x6)", _random_matrix(6, 20260401, 0.55, 15)),
        ("walsh_pos_8x8", "Positive Walsh-Hadamard block (8x8)", _walsh_positive(8)),
    ]
    if mode == "quick":
        return quick
    return quick + [
        ("fib_pow8_2x2", "Fibonacci F^8 (2x2)", _mat_pow(fib, 8)),
        ("dct_pos_4x4", "Nonnegative quantized DCT-II (4x4)", _dct_positive(4)),
        ("dct_pos_8x8", "Nonnegative quantized DCT-II (8x8)", _dct_positive(8)),
        ("rand_dense_8x8", "Deterministic dense matrix (8x8)", _random_matrix(8, 20260408, 0.10, 31)),
        ("fir_toeplitz_10x10", "Banded FIR Toeplitz (10x10)", _fir_toeplitz(10, (1, 4, 10, 16, 10, 4, 1))),
        ("rand_sparse_10x10", "Deterministic sparse matrix (10x10)", _random_matrix(10, 20260410, 0.60, 63)),
    ]


def _naive_binary_matrix_ops(mat: list[list[int]]) -> int:
    total = 0
    for j in range(len(mat)):
        col = [mat[i][j] for i in range(len(mat))]
        col_max = max(col)
        if col_max > 0:
            total += (col_max.bit_length() - 1) + max(0, sum(v.bit_count() for v in col if v > 0) - 1)
    return max(1, total)


def _verify_nonneg_matrix_pid(pool: ba.Pool, mat: list[list[int]], res: dict[str, Any]) -> bool:
    """Verify synthesized d0 PID on 0 and every standard basis vector e_j (proves exactness on N^n)."""
    n, width, aux, imap = len(mat), int(res["width"]), int(res["auxiliaries"]), list(res["indexmap"])
    if width != n + aux or len(imap) != n or len(set(imap)) != n or any(not (0 <= k < width) for k in imap):
        return False
    prog = pool.analyze(int(res["pid"]), limits=limits_for_mode("d0"))
    if prog.width != width or prog.has_guards or prog.has_deltas or prog.has_calls:
        return False
    aux_idx = [k for k in range(width) if k not in imap]
    if any(v != 0 for v in prog.apply([0] * width, steps=1)):
        return False
    for j in range(n):
        state = [0] * width
        state[imap[j]] = 1
        out = prog.apply(state, steps=1)
        if [out[imap[i]] for i in range(n)] != [mat[i][j] for i in range(n)] or any(out[k] != 0 for k in aux_idx):
            return False
    return True


def _verify_signed_matrix_pid(pool: ba.Pool, mat: list[list[int]], res: dict[str, Any]) -> bool:
    """Verify synthesized l0 signed matrix PID against max(0, (M*x)_i) across deterministic cone probes."""
    n, width, aux, imap = len(mat), int(res["width"]), int(res["auxiliaries"]), list(res["indexmap"])
    if width != n + aux or len(imap) != n or len(set(imap)) != n:
        return False
    prog = pool.analyze(int(res["pid"]), limits=limits_for_mode(str(res.get("limits", "l0"))))
    if prog.width != width:
        return False
    aux_idx = [k for k in range(width) if k not in imap]
    probes: list[list[int]] = [[0] * n, [1] * n, [3] * n]
    for j in range(n):
        for amp in (1, 5):
            e = [0] * n
            e[j] = amp
            probes.append(e)
    rng = random.Random(20260501 + n)
    probes.extend([rng.randint(0, 7) for _ in range(n)] for _ in range(12))
    for x in probes:
        state = [0] * width
        for k, v in enumerate(x):
            state[imap[k]] = v
        out = prog.apply(state, steps=1)
        exp = [max(0, sum(mat[i][j] * x[j] for j in range(n))) for i in range(n)]
        if [out[imap[i]] for i in range(n)] != exp or any(out[k] != 0 for k in aux_idx):
            return False
    return True


def _verify_leaf_roundtrip(pool: ba.Pool, orig_pid: int, lm: dict[str, Any], syn: dict[str, Any]) -> bool:
    """Verify LeafMatrix ROBDD synthesis against the original guarded d0 PID over multi-step faces."""
    if syn.get("hash_hex") != lm.get("hash_hex") or syn.get("formatted") != lm.get("formatted"):
        return False
    w, syn_w, imap = int(lm["width"]), int(syn["width"]), list(syn["indexmap"])
    if syn_w != w + int(syn["auxiliaries"]) or len(imap) != w or len(set(imap)) != w:
        return False
    d0 = limits_for_mode("d0")
    orig_prog, syn_prog = pool.analyze(orig_pid, limits=d0), pool.analyze(int(syn["pid"]), limits=d0)
    if orig_prog.width != w or syn_prog.width != syn_w:
        return False
    aux_idx = [k for k in range(syn_w) if k not in imap]
    if w <= 4:
        probes = [tuple(((mask >> i) & 1) * (i + 2) for i in range(w)) for mask in range(1 << w)]
    else:
        rng = random.Random(20260605 + orig_pid)
        probes = [tuple(0 for _ in range(w)), tuple(i + 1 for i in range(w))] + [
            tuple(0 if rng.random() < 0.4 else rng.randint(1, 5) for _ in range(w)) for _ in range(14)
        ]
    for idx, x0 in enumerate(probes):
        syn_x0 = [0] * syn_w
        for k, val in enumerate(x0):
            syn_x0[imap[k]] = val
        for steps in (1, 5, 15):
            sv = None if (idx + steps) % 3 != 0 else ((idx + steps) % w)
            r_o = orig_prog.evaluate(x0, steps=steps, stop_variable=sv)
            r_s = syn_prog.evaluate(syn_x0, steps=steps, stop_variable=None if sv is None else imap[sv])
            if tuple(r_s.values[imap[k]] for k in range(w)) != r_o.values or any(r_s.values[k] != 0 for k in aux_idx):
                return False
            if (r_s.steps, r_s.terminated, r_s.first_zero) != (r_o.steps, r_o.terminated, r_o.first_zero):
                return False
    return True


def _verify_cswap_leaf(pool: ba.Pool, syn: dict[str, Any]) -> bool:
    """Verify hand-crafted controlled-swap LeafMatrix ROBDD PID across all guard faces."""
    w, imap = int(syn["width"]), list(syn["indexmap"])
    if int(syn["principal_width"]) != 3 or w != 3 + int(syn["auxiliaries"]) or len(imap) != 3:
        return False
    prog = pool.analyze(int(syn["pid"]), limits=limits_for_mode("d0"))
    if prog.width != w:
        return False
    aux_idx = [k for k in range(w) if k not in imap]
    for x in ((0, 0, 0), (0, 3, 7), (0, 9, 0), (1, 3, 7), (4, 0, 8), (5, 2, 11)):
        state = [0] * w
        for k, val in enumerate(x):
            state[imap[k]] = val
        for steps in (1, 2, 7):
            out = prog.apply(state, steps=steps)
            exp = (x[0], x[2], x[1]) if (x[0] > 0 and steps % 2 == 1) else x
            if tuple(out[imap[k]] for k in range(3)) != exp or any(out[k] != 0 for k in aux_idx):
                return False
    return True


def _run_cli_canonical(exe: Path, n: int) -> dict[str, Any]:
    proc = subprocess.run(
        [str(exe), "synth-matrix", "--matrix", f"[[{n}]]", "--canonical", "--json"],
        capture_output=True, text=True, check=True,
    )
    data = json.loads(proc.stdout)
    data["pid"] = int(data["pid"])
    return data


def _make_case(
    case_id: str, family: str, ok: bool, blind_us: float, pid: int, metrics: dict[str, Any],
    *, baseline_us: float | None = None, baseline_name: str | None = None,
) -> CaseResult:
    speedup = round(baseline_us / blind_us, 2) if baseline_us is not None and blind_us > 0 else None
    return CaseResult(
        case_id=case_id, family=family, status="ok" if ok else "error", verified=ok,
        blind_us=blind_us, baseline_us=baseline_us, baseline_name=baseline_name,
        speedup=speedup, pid=pid, metrics=metrics,
    )


def _run_family_a(pool: ba.Pool, mode: str, rounds: int) -> list[CaseResult]:
    cases: list[CaseResult] = []
    for n in CHAIN_TARGETS_BY_MODE[mode]:
        mat = [[n]]
        res, p50_us, p95_us = time_us(lambda m=mat: ba.synthesize_matrix(m), rounds=rounds, warmup=1)
        ok = _verify_nonneg_matrix_pid(pool, mat, res)
        ops, aux, opt, bin_cost, pid = (
            len(res["ops"]), int(res["auxiliaries"]), A003313_EXACT[n], _binary_chain_cost(n), int(res["pid"]),
        )
        cases.append(_make_case(f"chain_{n}", "addition_chains", ok, p50_us, pid, {
            "target_n": n, "canonical": False, "ops": ops, "auxiliaries": aux, "width": int(res["width"]),
            "a003313_opt": opt, "binary_cost": bin_cost, "ops_gap_vs_opt": ops - opt,
            "ops_over_opt": round(ops / opt, 3), "ops_over_binary": round(ops / max(1, bin_cost), 3),
            "pid_bits": pid.bit_length(), "p95_us": p95_us,
        }))

    exe, cli_rounds = resolve_blind_exe(), (1 if mode == "smoke" else 2)
    for n in CANONICAL_TARGETS_BY_MODE[mode]:
        mat = [[n]]
        dag_ops = len(ba.synthesize_matrix(mat)["ops"])
        can_res, p50_us, p95_us = time_us(
            lambda m=mat: ba.synthesize_matrix(m, canonical=True), rounds=2 if n >= 6 else rounds, warmup=1,
        )
        ok = _verify_nonneg_matrix_pid(pool, mat, can_res)
        cli_us, cli_parity = None, True
        if exe is not None:
            cli_res, cli_us, _ = time_us(
                lambda e=exe, target=n: _run_cli_canonical(e, target), rounds=cli_rounds, warmup=0,
            )
            cli_parity = (
                int(cli_res["pid"]) == int(can_res["pid"])
                and len(cli_res["ops"]) == len(can_res["ops"])
                and bool(cli_res.get("proved")) == bool(can_res.get("proved"))
            )
            ok = ok and cli_parity
        ops, pid = len(can_res["ops"]), int(can_res["pid"])
        cases.append(_make_case(
            f"chain_canonical_{n}", "addition_chains", ok, p50_us, pid,
            {
                "target_n": n, "canonical": True, "proved": bool(can_res.get("proved", False)),
                "branches": int(can_res.get("branches", 0)), "ops": ops, "dag_ops": dag_ops,
                "ops_saved_vs_dag": dag_ops - ops, "auxiliaries": int(can_res["auxiliaries"]),
                "a003313_opt": A003313_EXACT[n], "cli_parity": cli_parity,
                "pid_bits": pid.bit_length(), "p95_us": p95_us,
            },
            baseline_us=cli_us, baseline_name="blind_cli" if cli_us is not None else None,
        ))
    return cases


def _run_family_b(pool: ba.Pool, mode: str, rounds: int) -> list[CaseResult]:
    cases: list[CaseResult] = []
    for case_id, label, mat in _build_structured_matrices(mode):
        res, p50_us, p95_us = time_us(lambda m=mat: ba.synthesize_matrix(m), rounds=rounds, warmup=1)
        ok = _verify_nonneg_matrix_pid(pool, mat, res)
        ops, pid = len(res["ops"]), int(res["pid"])
        entry_sum, naive_bin = sum(sum(row) for row in mat), _naive_binary_matrix_ops(mat)
        cases.append(_make_case(case_id, "constant_matrices", ok, p50_us, pid, {
            "description": label, "dim": len(mat), "nnz": sum(1 for r in mat for v in r if v > 0),
            "entry_sum": entry_sum, "max_entry": max(max(row) for row in mat), "ops": ops,
            "auxiliaries": int(res["auxiliaries"]), "width": int(res["width"]),
            "naive_binary_ops": naive_bin, "ops_over_binary": round(ops / naive_bin, 3),
            "ops_over_entry_sum": round(ops / max(1, entry_sum), 3),
            "pid_bits": pid.bit_length(), "p95_us": p95_us,
        }))
    return cases


def _run_family_c(pool: ba.Pool, mode: str, rounds: int) -> list[CaseResult]:
    cases: list[CaseResult] = []
    for case_id, label, mat in SIGNED_SPECS[: {"smoke": 2, "quick": 4, "full": 6}[mode]]:
        res, p50_us, p95_us = time_us(
            lambda m=mat: ba.synthesize_signed_matrix(m, canonical=True),
            rounds=2 if mode == "smoke" else rounds, warmup=1,
        )
        ok, pid = _verify_signed_matrix_pid(pool, mat, res), int(res["pid"])
        cases.append(_make_case(case_id, "signed_and_leaf", ok, p50_us, pid, {
            "kind": "signed_matrix", "description": label, "dim": len(mat),
            "limits": str(res.get("limits", "l0")), "ops": len(res["ops"]),
            "auxiliaries": int(res["auxiliaries"]), "width": int(res["width"]),
            "proved": bool(res.get("proved", False)), "branches": int(res.get("branches", 0)),
            "pid_bits": pid.bit_length(), "p95_us": p95_us,
        }))

    cswap_syn, cswap_us, cswap_p95 = time_us(
        lambda: ba.synthesize_leaf_matrix(CSWAP_LEAF_SPEC), rounds=rounds, warmup=1,
    )
    cswap_ok, cswap_pid = _verify_cswap_leaf(pool, cswap_syn), int(cswap_syn["pid"])
    cases.append(_make_case("leaf_cswap_3", "signed_and_leaf", cswap_ok, cswap_us, cswap_pid, {
        "kind": "leaf_matrix_text", "description": "Controlled-swap LeafMatrix ROBDD (width=3)",
        "principal_width": int(cswap_syn["principal_width"]), "width": int(cswap_syn["width"]),
        "auxiliaries": int(cswap_syn["auxiliaries"]), "ops": len(cswap_syn["ops"]),
        "node_count": int(cswap_syn["node_count"]), "hash_hex": str(cswap_syn["hash_hex"]),
        "pid_bits": cswap_pid.bit_length(), "p95_us": cswap_p95,
    }))

    d0 = limits_for_mode("d0")
    for case_id, label, tree in GUARDED_TREES[: {"smoke": 1, "quick": 3, "full": 5}[mode]]:
        orig_pid, _ = ba.encode(tree, limits=d0)
        lm = ba.leaf_matrix_info(orig_pid, limits=d0, resynth=False)
        spec_text = str(lm["formatted"])
        syn, p50_us, p95_us = time_us(
            lambda s=spec_text: ba.synthesize_leaf_matrix(s), rounds=2 if len(tree) >= 4 else rounds, warmup=1,
        )
        ok = _verify_leaf_roundtrip(pool, orig_pid, lm, syn)
        syn_pid, syn_ops, orig_ops = int(syn["pid"]), len(syn["ops"]), len(tree)
        cases.append(_make_case(case_id, "signed_and_leaf", ok, p50_us, syn_pid, {
            "kind": "leaf_matrix_roundtrip", "description": label, "orig_pid": orig_pid,
            "orig_ops": orig_ops, "ops": syn_ops, "ops_blowup": round(syn_ops / orig_ops, 2),
            "principal_width": int(lm["width"]), "width": int(syn["width"]),
            "auxiliaries": int(syn["auxiliaries"]), "node_count": int(lm["node_count"]),
            "hash_hex": str(syn["hash_hex"]), "pid_bits": syn_pid.bit_length(), "p95_us": p95_us,
        }))
    return cases


def _make_pid(
    pid: int, mode_key: str, category: str, title: str, why: str, metrics: dict[str, Any],
) -> InterestingPid:
    return InterestingPid(
        pid=pid, mode=mode_key, challenge="slp_chains", category=category, title=title,
        why_interesting=why, metrics=metrics,
        decoded_tree=format_tipl_tree(pid, limits=limits_for_mode(mode_key), max_ops=8),
    )


def _build_interesting_pids(cases: list[CaseResult]) -> list[InterestingPid]:
    by_id = {c.case_id: c for c in cases}
    items: list[InterestingPid] = []

    for n in (3, 5):
        c = by_id.get(f"chain_canonical_{n}")
        if c and c.pid is not None and c.metrics.get("proved"):
            m = c.metrics
            items.append(_make_pid(
                c.pid, "d0", "canonical_addition_chain", f"Proved minimal d0 scalar x{n}",
                f"Proved minimal PID ({m['ops']} ops, {m['auxiliaries']} aux; "
                f"saved {m['ops_saved_vs_dag']} ops vs DAG; A003313 l({n})={m['a003313_opt']}).",
                {"target_n": n, "ops": m["ops"], "aux": m["auxiliaries"], "a003313": m["a003313_opt"]},
            ))

    if (c12509 := by_id.get("chain_12509")) and c12509.pid is not None:
        m = c12509.metrics
        items.append(_make_pid(
            c12509.pid, "d0", "hansen_brauer_chain", "Hansen-Brauer counterexample x12509",
            f"Smallest non-star integer (l(12509)=17, binary={m['binary_cost']}); "
            f"synthesized in {m['ops']} d0 ops, {m['auxiliaries']} aux ({c12509.blind_us} us).",
            {"target_n": 12509, "ops": m["ops"], "aux": m["auxiliaries"], "a003313": 17},
        ))

    mat_cases = [c for c in cases if c.family == "constant_matrices" and c.pid is not None]
    if mat_cases:
        smallest = min(mat_cases, key=lambda c: (c.metrics["pid_bits"], c.metrics["ops"]))
        sm = smallest.metrics
        items.append(_make_pid(
            smallest.pid, "d0", "compact_linear_layer", f"Compact matrix SLP: {smallest.case_id}",
            f"{sm['description']} in {sm['ops']} ops, {sm['auxiliaries']} aux "
            f"({sm['pid_bits']}b, entry_sum={sm['entry_sum']}).",
            {"dim": sm["dim"], "ops": sm["ops"], "aux": sm["auxiliaries"], "pid_bits": sm["pid_bits"]},
        ))
        largest = max(mat_cases, key=lambda c: (c.metrics["dim"], c.metrics["ops"]))
        if largest.case_id != smallest.case_id and largest.pid is not None:
            lm = largest.metrics
            items.append(_make_pid(
                largest.pid, "d0", "structured_linear_layer", f"Largest structured SLP: {largest.case_id}",
                f"{lm['description']} in {lm['ops']} ops, {lm['auxiliaries']} aux "
                f"({largest.blind_us} us; {lm['ops_over_binary']}x naive binary).",
                {"dim": lm["dim"], "ops": lm["ops"], "aux": lm["auxiliaries"], "p50_us": largest.blind_us},
            ))

    signed_cases = [c for c in cases if c.metrics.get("kind") == "signed_matrix" and c.pid is not None]
    if signed_cases:
        best_sig = min(signed_cases, key=lambda c: (c.metrics["ops"], c.metrics["auxiliaries"]))
        bm = best_sig.metrics
        items.append(_make_pid(
            best_sig.pid, bm["limits"], "signed_delta_layer", f"Minimal signed delta PID: {best_sig.case_id}",
            f"{bm['description']} in {bm['ops']} op(s), {bm['auxiliaries']} aux (proved={bm['proved']}).",
            {"ops": bm["ops"], "aux": bm["auxiliaries"], "proved": bm["proved"]},
        ))

    if (cswap := by_id.get("leaf_cswap_3")) and cswap.pid is not None:
        cm = cswap.metrics
        items.append(_make_pid(
            cswap.pid, "d0", "guarded_leaf_robdd", "Guarded controlled-swap LeafMatrix PID",
            f"Fredkin-like guarded swap from ROBDD text in {cm['ops']} ops, "
            f"{cm['auxiliaries']} aux ({cm['node_count']} nodes).",
            {"ops": cm["ops"], "aux": cm["auxiliaries"], "nodes": cm["node_count"]},
        ))
    return items


def _build_optimization_targets(cases: list[CaseResult]) -> list[dict[str, Any]]:
    targets: list[dict[str, Any]] = []
    dag_chains = [c for c in cases if c.family == "addition_chains" and not c.metrics.get("canonical")]
    for c in sorted(dag_chains, key=lambda x: (-x.metrics["ops_gap_vs_opt"], -x.metrics["target_n"]))[:2]:
        m = c.metrics
        targets.append({
            "target": f"d0/synth_dag.rs: scalar_chain_n={m['target_n']}",
            "metric": "ops_gap_vs_a003313", "current": m["ops"], "optimal": m["a003313_opt"],
            "gap": m["ops_gap_vs_opt"], "auxiliaries": m["auxiliaries"],
            "reason": (
                f"[[{m['target_n']}]] synthesizes to {m['ops']} ops ({m['auxiliaries']} aux) vs A003313 "
                f"l({m['target_n']})={m['a003313_opt']} (gap +{m['ops_gap_vs_opt']}, binary={m['binary_cost']}); "
                "narrow remaining addition-chain gap with Brauer/non-star search."
            ),
        })

    unproved_can = [
        c for c in cases if c.family == "addition_chains" and c.metrics.get("canonical") and not c.metrics["proved"]
    ]
    if unproved_can:
        m = min(unproved_can, key=lambda x: x.metrics["target_n"]).metrics
        targets.append({
            "target": f"d0/synthesis.rs: canonical_branch_cap_n={m['target_n']}",
            "metric": "canonical_proved", "current": m["ops"],
            "branches": m["branches"], "auxiliaries": m["auxiliaries"],
            "reason": (
                f"canonical=True for [[{m['target_n']}]] hits its {m['branches']}-branch cap (proved=False) "
                f"and falls back to {m['ops']} ops / {m['auxiliaries']} aux; add symmetry-breaking / MITM pruning."
            ),
        })

    mat_cases = [c for c in cases if c.family == "constant_matrices"]
    if mat_cases:
        worst = max(mat_cases, key=lambda c: (c.metrics["ops_over_binary"], c.metrics["auxiliaries"]))
        m = worst.metrics
        targets.append({
            "target": f"d0/synth_dag.rs: matrix_{worst.case_id}", "metric": "ops_over_binary",
            "current": m["ops"], "naive_binary_ops": m["naive_binary_ops"], "auxiliaries": m["auxiliaries"],
            "reason": (
                f"{worst.case_id} ({m['dim']}x{m['dim']}) takes {m['ops']} ops and {m['auxiliaries']} aux "
                f"({m['ops_over_binary']}x naive binary={m['naive_binary_ops']}); share cross-column CSE sums."
            ),
        })

    rt_leaves = [c for c in cases if c.metrics.get("kind") == "leaf_matrix_roundtrip"]
    if rt_leaves:
        worst_leaf = max(rt_leaves, key=lambda c: c.metrics["ops_blowup"])
        m = worst_leaf.metrics
        if float(m["ops_blowup"]) > 1.0:
            targets.append({
                "target": f"d0/leaf_synth_opt.rs: leaf_robdd_{worst_leaf.case_id}", "metric": "leaf_ops_blowup",
                "current": m["ops"], "orig_ops": m["orig_ops"], "auxiliaries": m["auxiliaries"],
                "reason": (
                    f"{worst_leaf.case_id} ({m['node_count']} ROBDD nodes) expands from {m['orig_ops']} original "
                    f"ops to {m['ops']} ops and +{m['auxiliaries']} aux ({m['ops_blowup']}x blowup); factor shared guards."
                ),
            })

    unproved_sig = [c for c in cases if c.metrics.get("kind") == "signed_matrix" and not c.metrics["proved"]]
    if unproved_sig:
        worst_sig = max(unproved_sig, key=lambda c: c.metrics["ops"])
        m = worst_sig.metrics
        targets.append({
            "target": f"d0/synthesis.rs: signed_{worst_sig.case_id}", "metric": "signed_ops",
            "current": m["ops"], "auxiliaries": m["auxiliaries"],
            "reason": (
                f"{worst_sig.case_id} falls back unproved to {m['ops']} l0 ops and {m['auxiliaries']} aux; "
                "prune redundant delta-transfer schedules."
            ),
        })
    return targets


def run_challenge(mode: str = "smoke", *, use_external: bool = True) -> ChallengeReport:
    """Execute Challenge 1 (`slp_chains`) in `smoke`, `quick`, or `full` mode."""
    if mode not in ("smoke", "quick", "full"):
        raise ValueError(f"unsupported mode {mode!r}; expected 'smoke', 'quick', or 'full'")
    _ = use_external

    t0 = time.perf_counter()
    rounds = {"smoke": 3, "quick": 5, "full": 7}[mode]
    with ba.Pool() as pool:
        cases = (
            _run_family_a(pool, mode, rounds)
            + _run_family_b(pool, mode, rounds)
            + _run_family_c(pool, mode, rounds)
        )

    elapsed_s = round(time.perf_counter() - t0, 4)
    verified_count = sum(1 for c in cases if c.verified)
    dag_chains = [c for c in cases if c.family == "addition_chains" and not c.metrics.get("canonical")]
    can_chains = [c for c in cases if c.family == "addition_chains" and c.metrics.get("canonical")]
    mat_cases = [c for c in cases if c.family == "constant_matrices"]
    summary = {
        "total_cases": len(cases),
        "verified": f"{verified_count}/{len(cases)}",
        "chain_avg_ops_over_a003313": round(
            sum(c.metrics["ops_over_opt"] for c in dag_chains) / max(1, len(dag_chains)), 3
        ),
        "canonical_proved": f"{sum(1 for c in can_chains if c.metrics['proved'])}/{len(can_chains)}",
        "max_matrix_dim": max((c.metrics["dim"] for c in mat_cases), default=0),
        "signed_cases": sum(1 for c in cases if c.metrics.get("kind") == "signed_matrix"),
        "leaf_cases": sum(1 for c in cases if str(c.metrics.get("kind", "")).startswith("leaf_matrix")),
    }
    return ChallengeReport(
        challenge="slp_chains",
        title="Shortest Addition Chains & Linear SLP Matrix Synthesis over N",
        mode=mode,
        blind_version=ba.__version__,
        backend=backend_name(),
        elapsed_s=elapsed_s,
        summary=summary,
        cases=cases,
        interesting_pids=_build_interesting_pids(cases),
        optimization_targets=_build_optimization_targets(cases),
    )


def main(argv: list[str] | None = None) -> int:
    parser = make_arg_parser(
        "slp_chains",
        "Challenge 1: Shortest Addition Chains & Linear SLP Matrix Synthesis over N.",
    )
    args = parser.parse_args(argv)
    report = run_challenge(mode=args.mode, use_external=not args.no_external)
    return finalize_cli(report, args)


if __name__ == "__main__":
    raise SystemExit(main())
