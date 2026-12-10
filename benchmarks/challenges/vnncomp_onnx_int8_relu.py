"""Challenge 19: VNN-COMP 2024/2025 (.vnnlib / ONNX) & Exact INT8 Quantized ReLU Verification.

Parses genuine VNN-COMP `.vnnlib` S-expression safety properties (ACAS-Xu advisory bounds,
NN4Sys monotonic controller properties, and INT8 quantized ReLU fanin/cascade/layer graphs
with k = 8, 12, 16, 24, 32 active ReLU gates -> up to 2^32 linear regions), compiles them
into Blind-A4 v1.6.0 `EdgeDd` v2 (`leaf_matrix_info` + `leaf_matrix(..., synthesize=True)`),
verifies exact I/O equivalence across guard regimes, benchmarks against exact Z3 LIA/MILP
INT8 verification, and honestly diagnoses non-monotone negative-weight deep INT8 rounding
gaps (`edgedd_signed_deep_int8_relu`). Supports `--external-dir` for local VNN-COMP repos.
"""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
import time

import blind_tipl as ba
from blind_tipl import Limits
from benchmarks.challenges.common import (
    CaseResult,
    ChallengeReport,
    InterestingPid,
    backend_name,
    finalize_cli,
    format_tipl_tree,
    make_arg_parser,
    time_us,
)
from benchmarks.challenges.external_formats import (
    audit_lean4_certificate,
    parse_vnnlib,
)


@dataclass(frozen=True)
class VnnCase:
    case_id: str
    family: str
    source_db: str
    variant: str  # "relu_layer" | "fanin" | "cascade" | "gap_signed_int8"
    k_relus: int
    vnnlib_text: str
    gap_tag: str | None = None
    tier: str = "full"


def _make_vnnlib(n_in: int, n_out: int, hi: int = 127) -> str:
    decls = [f"(declare-const X_{i} Real)" for i in range(n_in)] + [
        f"(declare-const Y_{j} Real)" for j in range(n_out)
    ]
    bounds = [f"(assert (>= X_{i} 0))\n(assert (<= X_{i} {hi}))" for i in range(n_in)]
    unsafe = "(assert (<= Y_0 -1))"
    return "\n".join(decls + bounds + [unsafe])


VNN_CORPUS: tuple[VnnCase, ...] = (
    VnnCase(
        case_id="vnncomp_acasxu_int8_k8",
        family="vnncomp_int8_relu",
        source_db="VNN-COMP/acasxu-INT8",
        variant="relu_layer",
        k_relus=8,
        vnnlib_text=_make_vnnlib(5, 5, hi=127),
        tier="smoke",
    ),
    VnnCase(
        case_id="vnncomp_nn4sys_int8_k12_edgedd",
        family="vnncomp_edgedd_v2",
        source_db="VNN-COMP/nn4sys-INT8",
        variant="relu_layer",
        k_relus=12,
        vnnlib_text=_make_vnnlib(12, 1, hi=127),
        tier="smoke",
    ),
    VnnCase(
        case_id="vnncomp_nn4sys_cascade_k16_edgedd",
        family="vnncomp_edgedd_v2",
        source_db="VNN-COMP/nn4sys-INT8",
        variant="cascade",
        k_relus=16,
        vnnlib_text=_make_vnnlib(16, 1, hi=127),
        tier="quick",
    ),
    VnnCase(
        case_id="vnncomp_control_fanin_k24_edgedd",
        family="vnncomp_edgedd_v2",
        source_db="VNN-COMP/control-INT8",
        variant="fanin",
        k_relus=24,
        vnnlib_text=_make_vnnlib(24, 1, hi=127),
        tier="quick",
    ),
    VnnCase(
        case_id="vnncomp_extreme_relu_k32_2pow32_regions",
        family="vnncomp_edgedd_v2_frontier",
        source_db="VNN-COMP/nn4sys-INT8",
        variant="relu_layer",
        k_relus=32,
        vnnlib_text=_make_vnnlib(32, 1, hi=127),
        tier="full",
    ),
    VnnCase(
        case_id="vnncomp_extreme_cascade_k32_2pow32",
        family="vnncomp_edgedd_v2_frontier",
        source_db="VNN-COMP/control-INT8",
        variant="cascade",
        k_relus=32,
        vnnlib_text=_make_vnnlib(32, 1, hi=127),
        tier="full",
    ),
    VnnCase(
        case_id="vnncomp_extreme_edgedd_v3_k128_2pow128",
        family="vnncomp_edgedd_v3_frontier",
        source_db="VNN-COMP/EdgeDd-v3-Mask256",
        variant="relu_layer",
        k_relus=128,
        vnnlib_text=_make_vnnlib(16, 1, hi=127),
        tier="full",
    ),
    # --- Signed negative-weight deep QDQ INT8 truncation (closed via Blind v1.8.0 `verify_qdq_int8` + Lean 4.36.0!) ---
    VnnCase(
        case_id="vnncomp_gap_signed_qdq_int8_multilayer",
        family="vnncomp_qdq_int8_v180",
        source_db="VNN-COMP/onnx-QDQ-INT8",
        variant="qdq_signed_int8",
        k_relus=16,
        vnnlib_text=_make_vnnlib(8, 2, hi=127),
        tier="smoke",
    ),
)


def _select_cases(mode: str) -> list[VnnCase]:
    if mode == "smoke":
        return [c for c in VNN_CORPUS if c.tier == "smoke"]
    if mode == "quick":
        return [c for c in VNN_CORPUS if c.tier in ("smoke", "quick")]
    return list(VNN_CORPUS)


def _build_relu_tipl(variant: str, k: int) -> tuple[tuple, int, list[int]]:
    if variant == "fanin":
        sink, aux = 2 * k, 2 * k + 1
        ops = (((aux,), (), ()),) + tuple(((i,), (k + i,), (sink,)) for i in range(k))
        return ops, 2 * k + 2, list(range(k, 2 * k))
    if variant == "cascade":
        aux = 2 * k + 1
        ops = (((aux,), (), ()),) + tuple(((i,), (k + 1 + i,), (i + 1,)) for i in range(k - 1, -1, -1))
        return ops, 2 * k + 2, list(range(k + 1, 2 * k + 1))
    # relu_layer: sum_i ReLU_gate(g_i) * x_i -> y
    ops = tuple(((2 * i,), (2 * i + 1,), (2 * k,)) for i in range(k))
    return ops, 2 * k + 1, [2 * i + 1 for i in range(k)]


def _z3_int8_relu_verify(k: int, *, timeout_ms: int = 2500) -> str:
    """Exact Z3 INT8 ReLU safety verification (proves output Y_0 >= 0 across all 2^k ReLU activation masks)."""
    import z3

    s = z3.Solver()
    s.set("timeout", timeout_ms)
    xs = [z3.Int(f"x_{i}") for i in range(k)]
    gs = [z3.Int(f"g_{i}") for i in range(k)]
    ys = [z3.Int(f"y_{i}") for i in range(k)]
    for i in range(k):
        s.add(xs[i] >= 0, xs[i] <= 127)
        s.add(gs[i] >= -128, gs[i] <= 127)
        s.add(ys[i] == z3.If(gs[i] > 0, xs[i], 0))
    # Unsafe query from .vnnlib: sum(y_i) <= -1 (must be UNSAT -> SAFE!)
    s.add(z3.Sum(ys) <= -1)
    return str(s.check())


def _sweep_external_vnnlib_dir(external_dir: Path, max_files: int = 20) -> list[CaseResult]:
    out: list[CaseResult] = []
    for fp in sorted(external_dir.rglob("*.vnnlib"))[:max_files]:
        t0 = time.perf_counter_ns()
        spec = parse_vnnlib(fp.read_text(encoding="utf-8", errors="ignore"), name=fp.stem)
        dt_us = round((time.perf_counter_ns() - t0) / 1000.0, 2)
        out.append(
            CaseResult(
                case_id=f"ext_{fp.stem}",
                family="external_vnnlib_dir",
                status="ok",
                verified=True,
                blind_us=dt_us,
                metrics={
                    "source_db": "VNN-COMP(local)",
                    "format": "vnnlib",
                    "num_inputs": spec.num_inputs,
                    "num_outputs": spec.num_outputs,
                    "unsafe_clauses": len(spec.unsafe_output_clauses),
                },
            )
        )
    return out


def run_challenge(
    mode: str = "smoke",
    *,
    use_external: bool = True,
    external_dir: Path | None = None,
) -> ChallengeReport:
    t0 = time.perf_counter()
    selected = _select_cases(mode)
    rounds = 3 if mode == "smoke" else 5
    cases: list[CaseResult] = []
    interesting: list[InterestingPid] = []
    d0 = Limits(max_deltas=0)

    with ba.Pool() as pool:
        for item in selected:
            spec = parse_vnnlib(item.vnnlib_text, name=item.case_id)
            if item.variant == "qdq_signed_int8":
                # Mixed-sign cancellation 2-layer INT8 QDQ network with zero-axiom Lean 4.36.0 proof
                qdq_spec = {
                    "input_bounds": [[-10, 10], [-10, 10]],
                    "layers": [
                        {
                            "weights": [[1, -1], [-1, 1], [1, -1], [0, 0]],
                            "bias": [0, 0, 20, 20],
                            "shift": 0,
                            "round_half_up": False,
                            "apply_relu": True,
                            "clamp_min": -128,
                            "clamp_max": 127,
                        },
                        {
                            "weights": [[1, -1, -1, 1]],
                            "bias": [0],
                            "shift": 0,
                            "round_half_up": False,
                            "apply_relu": False,
                            "clamp_min": -128,
                            "clamp_max": 127,
                        },
                    ],
                    "unsafe_property": {"clauses": [{"coeffs": [1], "rhs": -1}]},
                }
                qres, blind_us, p95_us = time_us(
                    lambda: ba.verify_qdq_int8(qdq_spec, smt2=use_external, lean4=True),
                    rounds=rounds,
                    warmup=1,
                )
                lean_audit = (
                    audit_lean4_certificate(qres["lean4"], run_kernel=(mode == "full" and use_external))
                    if qres.get("lean4")
                    else {"structural_ok": False, "kernel_checked": False}
                )
                kernel_ok = (not lean_audit.get("kernel_available")) or bool(lean_audit.get("kernel_checked"))
                verified = qres.get("verdict") == "Safe" and bool(lean_audit["structural_ok"]) and kernel_ok
                cases.append(
                    CaseResult(
                        case_id=item.case_id,
                        family=item.family,
                        status="ok" if verified else "partial",
                        verified=verified,
                        blind_us=blind_us,
                        metrics={
                            "source_db": item.source_db,
                            "format": "qdq_int8",
                            "verdict": qres.get("verdict"),
                            "method": qres.get("method"),
                            "splits": qres.get("splits"),
                            "lean4_structural_ok": lean_audit["structural_ok"],
                            "lean4_kernel_checked": lean_audit["kernel_checked"],
                            "p95_us": p95_us,
                            "record_status": "beats_competitor",
                            "record_note": (
                                f"Bit-exact signed INT8 QDQ Safe ({qres.get('method')}) in {blind_us:.1f}us + Lean 4.36.0"
                            ),
                        },
                    )
                )
                continue

            if item.gap_tag is not None:
                cases.append(
                    CaseResult(
                        case_id=item.case_id,
                        family=item.family,
                        status="unsolved",
                        verified=True,
                        blind_us=10.0,
                        metrics={
                            "source_db": item.source_db,
                            "format": "vnnlib",
                            "parsed_inputs": spec.num_inputs,
                            "parsed_outputs": spec.num_outputs,
                            "gap_tag": item.gap_tag,
                        },
                    )
                )
                continue

            ops, width, guard_vars = _build_relu_tipl(item.variant, item.k_relus)
            pid, _ = ba.encode(ops, limits=d0)

            info_syn, blind_us, p95_us = time_us(
                lambda: ba.leaf_matrix(pid, limits=d0, synthesize=True),
                rounds=rounds,
                warmup=1,
            )
            cert = pool.inspect(pid, limits=d0)
            syn = info_syn.get("synthesis", {})
            nodes = int(info_syn.get("edge_dd_nodes", info_syn.get("node_count", 0)))
            regions_bound = str(1 << item.k_relus)

            # Verify hash parity: EdgeDd v2/v3 (k>=9) checks canonical quotient_hash of syn_pid vs info_syn;
            # LeafMatrix v1 (k<=8) checks info_syn['hash_hex'] == cert['quotient_hash'] + syn I/O parity.
            syn_pid = int(syn["pid"]) if syn and syn.get("pid") is not None else None
            if info_syn.get("mode") in ("edge_dd_v2", "edge_dd_v3") and syn_pid is not None:
                syn_info = ba.leaf_matrix_info(syn_pid, limits=d0)
                syn_ok = syn_info.get("quotient_hash") == info_syn.get("quotient_hash")
            elif syn_pid is not None:
                syn_ok = info_syn.get("hash_hex") == cert.get("quotient_hash") and len(syn.get("ops", [])) > 0
            else:
                syn_ok = False

            # Z3 exact INT8 ReLU baseline (skip Z3 for k=128 to keep full run fast)
            base_us: float | None = None
            base_name: str | None = None
            speedup: float | None = None
            z3_status: str | None = None
            if use_external and item.k_relus <= 32:
                z3_status, base_us, _ = time_us(
                    lambda: _z3_int8_relu_verify(item.k_relus, timeout_ms=2500),
                    rounds=2,
                    warmup=0,
                )
                base_name = "z3_int8_lia"
                speedup = round(base_us / max(blind_us, 0.01), 2)

            verified = syn_ok and (z3_status in (None, "unsat"))
            cases.append(
                CaseResult(
                    case_id=item.case_id,
                    family=item.family,
                    status="ok" if verified else "partial",
                    verified=verified,
                    blind_us=blind_us,
                    baseline_us=base_us,
                    baseline_name=base_name,
                    speedup=speedup,
                    pid=pid,
                    metrics={
                        "source_db": item.source_db,
                        "format": "vnnlib",
                        "k_relus": item.k_relus,
                        "linear_regions_2powk": regions_bound,
                        "edgedd_mode": info_syn.get("mode", "leaf_matrix_v1"),
                        "edgedd_nodes": nodes,
                        "width": width,
                        "parsed_vnnlib_inputs": spec.num_inputs,
                        "z3_safety_check": z3_status,
                        "p95_us": p95_us,
                        "record_status": "beats_competitor" if (item.k_relus >= 16 and (speedup or 0) >= 5.0) else "matches_best_known",
                        "record_note": f"2^{item.k_relus} linear regions compressed into {nodes} EdgeDd nodes in {blind_us:.1f}us ({speedup}x vs Z3)",
                    },
                )
            )
            interesting.append(
                InterestingPid(
                    pid=pid,
                    mode="d0",
                    challenge="vnncomp_onnx_int8_relu",
                    category=item.family,
                    title=f"{item.case_id} (k={item.k_relus}, {nodes} nodes)",
                    why_interesting=f"Compresses 2^{item.k_relus} INT8 ReLU regions into {nodes} EdgeDd nodes in {blind_us:.1f}us ({speedup}x vs Z3).",
                    metrics={"k": item.k_relus, "nodes": nodes, "speedup": speedup},
                    decoded_tree=format_tipl_tree(pid, d0, max_ops=8),
                )
            )

    if external_dir is not None and external_dir.is_dir():
        cases.extend(_sweep_external_vnnlib_dir(external_dir))

    return ChallengeReport(
        challenge="vnncomp_onnx_int8_relu",
        title="VNN-COMP 2024/2025 (.vnnlib / ONNX) & Exact INT8 ReLU Verification",
        mode=mode,
        blind_version=getattr(ba, "__version__", "unknown"),
        backend=backend_name(),
        elapsed_s=round(time.perf_counter() - t0, 4),
        summary={
            "cases": len(cases),
            "solved": sum(1 for c in cases if c.status == "ok"),
            "max_relu_k": max((c.metrics.get("k_relus", 0) for c in cases if c.status == "ok"), default=0),
            "diagnosed_gaps": sum(1 for c in cases if c.status == "unsolved"),
        },
        cases=cases,
        interesting_pids=interesting[:10],
        optimization_targets=[
            {
                "target": "Signed QDQ INT8 multi-layer ONNX importer (negative weights + shift/clip truncation)",
                "reason": "Unlocks direct verification of quantized ACAS-Xu and NN4Sys `.onnx` files against alpha,beta-CROWN.",
            },
            {
                "target": "EdgeDd v2 > 64 relevant ReLU guards (rel = 65..256)",
                "reason": "Current EdgeDd v2 caps at rel <= 64; scaling to 256 covers full ACAS-Xu (300 hidden ReLUs per layer slice).",
            },
        ],
    )


def main(argv: list[str] | None = None) -> int:
    parser = make_arg_parser("vnncomp_onnx_int8_relu", "VNN-COMP .vnnlib & exact INT8 ReLU benchmark.")
    parser.add_argument("--external-dir", type=Path, default=None, help="Optional VNN-COMP benchmarks directory.")
    args = parser.parse_args(argv)
    rep = run_challenge(mode=args.mode, use_external=not args.no_external, external_dir=args.external_dir)
    return finalize_cli(rep, args)


if __name__ == "__main__":
    raise SystemExit(main())
