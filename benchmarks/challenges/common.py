"""Shared schema, timing, exact serialization, and CLI helpers for Blind (`blind_tipl`) challenge benchmarks."""

from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass, field
from fractions import Fraction
import json
import os
from pathlib import Path
import sys
import time
from typing import Any, Callable

REPO_ROOT = Path(__file__).resolve().parents[2]
PYTHON_SRC = REPO_ROOT / "python"
if str(PYTHON_SRC) not in sys.path:
    sys.path.insert(0, str(PYTHON_SRC))

import blind_tipl as ba  # noqa: E402
from blind_tipl import Call, Limits, decode  # noqa: E402

WAVE1_CHALLENGES: tuple[str, ...] = (
    "slp_chains",
    "tpdb_loops",
    "skolem_lrs",
    "oeis_synthesis",
    "cryptid_beaver",
)

WAVE2_CHALLENGES: tuple[str, ...] = (
    "petri_pop_protocols",
    "matrix_mortality_jsr",
    "sandpile_chipfiring",
    "ehrhart_polytopes",
    "quantized_relu_vnn",
    "chc_svcomp_invariants",
    "antihydra_tag_cryptids",
)

WAVE3_CHALLENGES: tuple[str, ...] = (
    "termcomp_ari_real",
    "chccomp_lia_lin",
    "spiral_mcm_mds_slp",
    "mcc_pnml_biomodels_sbml",
    "normaliz_latte_ehrhart",
    "skolem_positivity_purser",
    "vnncomp_onnx_int8_relu",
    "bb6_cryptids_lean4_kernel",
)

CHALLENGE_ORDER: tuple[str, ...] = WAVE1_CHALLENGES + WAVE2_CHALLENGES + WAVE3_CHALLENGES


@dataclass
class InterestingPid:
    """Notable PID surfaced by a challenge benchmark for deeper research or optimization."""

    pid: int
    mode: str
    challenge: str
    category: str
    title: str
    why_interesting: str
    metrics: dict[str, Any] = field(default_factory=dict)
    decoded_tree: str | None = None


@dataclass
class CaseResult:
    """Single benchmark case measurement and verification outcome."""

    case_id: str
    family: str
    status: str  # "ok" | "partial" | "unsolved" | "budget" | "error"
    verified: bool
    blind_us: float
    baseline_us: float | None = None
    baseline_name: str | None = None
    speedup: float | None = None
    pid: int | None = None
    metrics: dict[str, Any] = field(default_factory=dict)


@dataclass
class ChallengeReport:
    """Structured report produced by each challenge benchmark module."""

    challenge: str
    title: str
    mode: str
    blind_version: str
    backend: str
    elapsed_s: float
    summary: dict[str, Any]
    cases: list[CaseResult]
    interesting_pids: list[InterestingPid] = field(default_factory=list)
    optimization_targets: list[dict[str, Any]] = field(default_factory=list)

    def to_dict(self) -> dict[str, Any]:
        return json_safe(asdict(self))


def fraction_to_decimal(value: Fraction, decimals: int = 6) -> str:
    """Convert an exact `Fraction` to a decimal string using integer arithmetic only."""
    if value == 0:
        return f"0.{'0' * decimals}" if decimals > 0 else "0"
    neg = "-" if value < 0 else ""
    a = abs(value)
    scaled = (a.numerator * (10**decimals)) // a.denominator
    s = str(scaled)
    if decimals == 0:
        return f"{neg}{s}"
    if len(s) <= decimals:
        return f"{neg}0.{'0' * (decimals - len(s))}{s}"
    return f"{neg}{s[:-decimals]}.{s[-decimals:]}"


def json_safe(obj: Any) -> Any:
    """Convert nested structures to JSON-safe primitives preserving exact big integers & fractions."""
    if isinstance(obj, Fraction):
        return {
            "num": str(obj.numerator),
            "den": str(obj.denominator),
            "decimal": fraction_to_decimal(obj, 6),
        }
    if isinstance(obj, int) and not isinstance(obj, bool):
        return str(obj) if obj.bit_length() > 53 else obj
    if isinstance(obj, Path):
        return str(obj)
    if isinstance(obj, dict):
        return {str(k): json_safe(v) for k, v in obj.items()}
    if isinstance(obj, (list, tuple)):
        return [json_safe(v) for v in obj]
    return obj


def backend_name() -> str:
    """Return active Blind-A4 native backend (`pyo3` or `ctypes`)."""
    if os.environ.get("BLIND_FORCE_CTYPES") == "1":
        return "ctypes"
    return "pyo3" if getattr(ba, "_core_mod", None) is not None else "ctypes"


def limits_for_mode(mode: str) -> Limits:
    """Map canonical mode string (`d0`, `l0`, `canonical`/`full`) to `Limits`."""
    key = mode.strip().lower()
    if key == "d0":
        return Limits(max_deltas=0)
    if key == "l0":
        return Limits(max_depth=0)
    if key in ("canonical", "full"):
        return Limits()
    raise ValueError(f"unknown limits mode {mode!r}; expected 'd0', 'l0', or 'canonical'")


def resolve_blind_exe() -> Path | None:
    """Locate the release `blind` CLI binary inside this worktree if present."""
    name = "blind.exe" if os.name == "nt" else "blind"
    candidate = REPO_ROOT / "target" / "release" / name
    return candidate if candidate.is_file() else None


def _fmt_row(row: tuple[tuple[int, ...], tuple[int, ...], tuple[int, ...]]) -> str:
    srcs, guards, tgts = row
    s_part = (
        f"({','.join(f'x{v}' for v in srcs)})"
        if len(srcs) > 1
        else (f"x{srcs[0]}" if srcs else "0")
    )
    g_part = f" [if {','.join(f'x{g}>0' for g in guards)}]" if guards else ""
    t_part = ",".join(f"x{t}" for t in tgts) if tgts else "0"
    return f"{s_part}{g_part} -> {t_part}"


def _fmt_nodes(nodes: tuple[Any, ...], max_ops: int) -> str:
    parts: list[str] = []
    for i, node in enumerate(nodes):
        if i >= max_ops:
            parts.append(f"...(+{len(nodes) - max_ops})")
            break
        if isinstance(node, Call):
            parts.append(f"CALL ({_fmt_row(node.header)}) {{ {_fmt_nodes(node.body, max_ops)} }}")
        else:
            parts.append(_fmt_row(node))
    return "; ".join(parts)


def format_tipl_tree(pid: int, limits: Limits | None = None, *, max_ops: int = 12) -> str:
    """Decode `pid` under `limits` and return a concise human-readable TIPL string."""
    lim = Limits() if limits is None else limits
    try:
        tree = decode(int(pid), limits=lim)
    except Exception as exc:  # pragma: no cover - defensive display helper
        return f"<decode error: {exc}>"
    return _fmt_nodes(tree, max_ops)


def time_us(fn: Callable[[], Any], *, rounds: int = 5, warmup: int = 1) -> tuple[Any, float, float]:
    """Time `fn` for `rounds` calls after `warmup` calls; return `(last_result, p50_us, p95_us)`."""
    res: Any = None
    for _ in range(max(0, warmup)):
        res = fn()
    samples: list[float] = []
    n = max(1, rounds)
    for _ in range(n):
        t0 = time.perf_counter_ns()
        res = fn()
        samples.append((time.perf_counter_ns() - t0) / 1000.0)
    samples.sort()
    mid = n // 2
    p50 = samples[mid] if n % 2 == 1 else 0.5 * (samples[mid - 1] + samples[mid])
    idx95 = min(n - 1, int(0.95 * (n - 1) + 0.5))
    return res, round(p50, 2), round(samples[idx95], 2)


def make_arg_parser(challenge: str, description: str) -> argparse.ArgumentParser:
    """Create a uniform CLI argument parser for a challenge benchmark."""
    parser = argparse.ArgumentParser(prog=f"benchmarks/challenges/{challenge}.py", description=description)
    parser.add_argument(
        "--mode",
        choices=("smoke", "quick", "full"),
        default="smoke",
        help="Benchmark scale: smoke (<5s), quick (<30s), or full (deep research run).",
    )
    parser.add_argument(
        "--json",
        type=Path,
        default=None,
        help="Optional output path to write the structured JSON report.",
    )
    parser.add_argument(
        "--no-external",
        action="store_true",
        help="Skip optional external baselines (z3 / sympy) even if installed.",
    )
    parser.add_argument(
        "--quiet",
        action="store_true",
        help="Suppress Markdown stdout table (useful when saving --json only).",
    )
    return parser


def _fmt_opt_float(val: float | None, suffix: str = "") -> str:
    return "-" if val is None else f"{val:.2f}{suffix}"


def axiom_short_name(axiom: Any) -> str:
    """Extract a concise axiom name from a Blind-A4 certificate `axiom` string or tagged dict."""
    if axiom is None:
        return "None"
    if isinstance(axiom, dict) and axiom:
        return str(next(iter(axiom.keys())))
    return str(axiom)


def _fmt_pid_short(pid: int | str | None) -> str:
    if pid is None:
        return "-"
    s = str(pid)
    return s if len(s) <= 22 else f"{s[:10]}...{s[-8:]} ({len(s)}d)"


def render_markdown_summary(report: ChallengeReport, *, max_cases: int = 30) -> str:
    """Render a compact Markdown report suitable for terminals, PRs, and agent logs."""
    lines: list[str] = [
        f"## [{report.challenge}] {report.title}",
        f"- **Version:** `Blind v{report.blind_version}` (`{report.backend}`) | **Mode:** `{report.mode}` | **Elapsed:** `{report.elapsed_s:.2f}s`",
    ]
    if report.summary:
        kv = " | ".join(f"`{k}`={json_safe(v)}" for k, v in report.summary.items())
        lines.append(f"- **Summary:** {kv}")

    if report.cases:
        lines.append("")
        lines.append("| Case | Family | Status | OK | Blind (us) | Base (us) | Speedup | PID |")
        lines.append("|---|---|---|---:|---:|---:|---:|---|")
        for c in report.cases[:max_cases]:
            base_str = (
                f"{c.baseline_us:.2f} ({c.baseline_name})"
                if c.baseline_us is not None and c.baseline_name
                else _fmt_opt_float(c.baseline_us)
            )
            lines.append(
                f"| `{c.case_id}` | {c.family} | {c.status} | {'yes' if c.verified else 'NO'} "
                f"| {c.blind_us:.2f} | {base_str} | {_fmt_opt_float(c.speedup, 'x')} | `{_fmt_pid_short(c.pid)}` |"
            )
        if len(report.cases) > max_cases:
            lines.append(f"\n*({len(report.cases) - max_cases} additional cases omitted in terminal table; use `--json` for full output.)*")

    if report.interesting_pids:
        lines.append("")
        lines.append("### Interesting PIDs Surfaced")
        lines.append("| PID | Mode | Category | Title | Why Interesting | Decoded Tree |")
        lines.append("|---|---|---|---|---|---|")
        for item in report.interesting_pids[:12]:
            tree_s = (item.decoded_tree or "-").replace("|", "\\|")
            why_s = item.why_interesting.replace("|", "\\|")
            lines.append(
                f"| `{_fmt_pid_short(item.pid)}` | `{item.mode}` | `{item.category}` | {item.title} | {why_s} | `{tree_s}` |"
            )

    if report.optimization_targets:
        lines.append("")
        lines.append("### Top Optimization Targets for Future Agents")
        for tgt in report.optimization_targets[:8]:
            lines.append(f"- **{tgt.get('target', 'target')}**: {tgt.get('reason', '')}")

    return "\n".join(lines)


def write_json_report(report: ChallengeReport, path: Path) -> None:
    """Persist `report` as deterministic UTF-8 JSON."""
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(report.to_dict(), indent=2, sort_keys=False) + "\n", encoding="utf-8")


def finalize_cli(report: ChallengeReport, args: argparse.Namespace) -> int:
    """Handle standard CLI output (`--quiet`, `--json`) and exit status."""
    if not args.quiet:
        print(render_markdown_summary(report))
    if args.json is not None:
        write_json_report(report, args.json)
    has_err = any(c.status == "error" or not c.verified for c in report.cases)
    return 1 if has_err else 0
