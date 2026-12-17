"""Lazy REPL + WAL window benchmark harness across background DB scales (16 / 128 / 1,024 / 100k)."""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[1]
DEFAULT_SCALES = (16, 128, 1024)


def _find_blind_bin(explicit: Path | None) -> Path:
    if explicit is not None:
        if not explicit.is_file():
            raise FileNotFoundError(f"CLI binary not found: {explicit}")
        return explicit
    names = ("blind.exe", "blind") if sys.platform.startswith("win") else ("blind",)
    built = [
        REPO_ROOT / "target" / prof / name
        for prof in ("release-fast", "release")
        for name in names
        if (REPO_ROOT / "target" / prof / name).is_file()
    ]
    if built:
        return max(built, key=lambda p: p.stat().st_mtime_ns)
    raise FileNotFoundError(
        "Release CLI binary not found. Run: cargo build --release -p blind-cli "
        "(or --profile release-fast)"
    )


def _run_repl_batch(
    exe: Path,
    db_path: Path,
    script: str,
    *,
    l0: bool = True,
    d0: bool = True,
    preload_first: bool = False,
    sync_mode: str = "normal",
) -> tuple[dict[str, Any], float]:
    cmd = [
        str(exe),
        "repl",
        "--db",
        str(db_path),
        "--batch",
        "-",
        "--sync",
        sync_mode,
    ]
    if l0:
        cmd.append("--l0")
    if d0:
        cmd.append("--d0")
    if preload_first:
        cmd.append("--preload-first")

    t0 = time.perf_counter_ns()
    proc = subprocess.run(cmd, input=script, text=True, capture_output=True, check=True)
    wall_ms = (time.perf_counter_ns() - t0) / 1_000_000.0
    for line in reversed(proc.stdout.splitlines()):
        if line.startswith("summary: "):
            return json.loads(line.split("summary: ", 1)[1]), wall_ms
    raise RuntimeError(f"Missing summary line in REPL output:\n{proc.stdout}\n{proc.stderr}")


def _synth_orbit_probe_pid(exe: Path) -> tuple[str, int, int, int]:
    proc = subprocess.run(
        [str(exe), "synth-matrix", "--matrix", "[[0,0,0,0],[1,0,0,0],[0,1,0,0],[0,0,1,0]]", "--json"],
        text=True,
        capture_output=True,
        check=True,
    )
    payload = json.loads(proc.stdout)
    idxmap: list[int] = payload["indexmap"]
    stop_pos = idxmap.index(0) if 0 in idxmap else 0
    sink_pos = idxmap.index(3) if 3 in idxmap else len(idxmap) - 1
    return str(payload["pid"]), int(payload["width"]), stop_pos, sink_pos


def _make_probe_script(pids: list[int | str], body: str = "1 0") -> str:
    return "".join(f"{pid}\n{body}\n0\n" for pid in pids) + "0\n"


def benchmark_scale(
    exe: Path, scale: int, probes: int, *, preload_first: bool = False
) -> dict[str, Any]:
    probe_pid, orbit_width, stop_pos, sink_pos = _synth_orbit_probe_pid(exe)
    use_preload = preload_first or scale >= 100_000
    with tempfile.TemporaryDirectory(prefix=f"blind_repl_{scale}_") as tmp:
        tmp_dir = Path(tmp)
        db_path = tmp_dir / f"cache_{scale}.sqlite"

        # 1) Seed `scale` background PIDs using bounded 64-PID WAL window + orbit probe PID.
        seed_script = "".join(f"{p}\n1 0\n0\n" for p in range(1, scale + 1)) + "0\n"
        seed_summary, seed_wall_ms = _run_repl_batch(exe, db_path, seed_script, l0=True, d0=True)

        # Seed orbit probe under --d0 (canonical depth, max_deltas=0) for single-orbit delta verification.
        vec_a = ["0"] * orbit_width
        vec_a[stop_pos] = "1"
        vec_b = list(vec_a)
        vec_b[sink_pos] = "1"
        v_init, v_new = " ".join(vec_a), " ".join(vec_b)
        _run_repl_batch(
            exe,
            db_path,
            f"{probe_pid}\n:stop {stop_pos}\n{v_init}\n0\n0\n",
            l0=False,
            d0=True,
        )

        # 2) Cold lazy-select probe across uniformly spaced background PIDs (new process, empty RAM Pool).
        k = min(probes, scale)
        probe_ids = sorted({1 + (i * max(scale - 1, 0)) // max(k - 1, 1) for i in range(k)})
        probe_script = _make_probe_script(probe_ids)
        lazy_sum, lazy_wall_ms = _run_repl_batch(exe, db_path, probe_script, l0=True, d0=True)

        # 3) Hot repeat in a fresh process -> must write 0 logical bytes and have 0 IR misses.
        hot_sum, hot_wall_ms = _run_repl_batch(
            exe, db_path, probe_script, l0=True, d0=True, preload_first=use_preload
        )

        # 4) --preload-first window session.
        pre_sum, pre_wall_ms = _run_repl_batch(
            exe, db_path, probe_script, l0=True, d0=True, preload_first=True
        )

        # 5) 1 new orbit mask -> <= 32 logical bytes, then 0 bytes on immediate repeat.
        orbit_new_sum, _ = _run_repl_batch(
            exe,
            db_path,
            f"{probe_pid}\n:stop {stop_pos}\n{v_new}\n0\n0\n",
            l0=False,
            d0=True,
        )
        orbit_rep_sum, _ = _run_repl_batch(
            exe,
            db_path,
            f"{probe_pid}\n:stop {stop_pos}\n{v_new}\n0\n0\n",
            l0=False,
            d0=True,
        )

        # 6) --sync full hot repeat.
        full_sum, _ = _run_repl_batch(
            exe,
            db_path,
            probe_script,
            l0=True,
            d0=True,
            preload_first=use_preload,
            sync_mode="full",
        )

        assert lazy_sum["ir_misses"] == 0, f"scale={scale}: lazy ir_misses={lazy_sum['ir_misses']}"
        assert lazy_sum["loaded_pids"] == len(probe_ids), (
            f"scale={scale}: loaded={lazy_sum['loaded_pids']} != {len(probe_ids)}"
        )
        assert lazy_sum["select_p50_ms"] <= 1.0, (
            f"scale={scale}: select_p50_ms={lazy_sum['select_p50_ms']} > 1.0 ms"
        )
        assert lazy_sum["select_p95_ms"] <= 2.0, (
            f"scale={scale}: select_p95_ms={lazy_sum['select_p95_ms']} > 2.0 ms"
        )
        assert pre_sum["ir_misses"] == 0, f"scale={scale}: preload ir_misses={pre_sum['ir_misses']}"
        assert pre_sum["loaded_pids"] == len(probe_ids), (
            f"scale={scale}: preload loaded={pre_sum['loaded_pids']} != {len(probe_ids)}"
        )
        assert pre_sum["select_p50_ms"] <= 1.0, (
            f"scale={scale}: preload select_p50_ms={pre_sum['select_p50_ms']} > 1.0 ms"
        )
        assert pre_sum["select_p95_ms"] <= 2.0, (
            f"scale={scale}: preload select_p95_ms={pre_sum['select_p95_ms']} > 2.0 ms"
        )
        assert pre_sum["written_bytes"] == 0, f"scale={scale}: preload bytes={pre_sum['written_bytes']}"
        assert hot_sum["written_bytes"] == 0, f"scale={scale}: hot written_bytes={hot_sum['written_bytes']}"
        assert orbit_new_sum["d0_entry_rows"] in (1, 2), (
            f"scale={scale}: expected 1-2 new orbit/fz rows, got {orbit_new_sum}"
        )
        assert 0 < orbit_new_sum["written_bytes"] <= 32, (
            f"scale={scale}: orbit written_bytes={orbit_new_sum['written_bytes']} not in (0, 32]"
        )
        assert orbit_rep_sum["written_bytes"] == 0, (
            f"scale={scale}: orbit repeat written_bytes={orbit_rep_sum['written_bytes']}"
        )
        assert full_sum["written_bytes"] == 0, f"scale={scale}: full sync hot write={full_sum['written_bytes']}"

        db_bytes = db_path.stat().st_size
        return {
            "scale": scale,
            "probes": len(probe_ids),
            "db_bytes": db_bytes,
            "seed_ms": round(seed_wall_ms, 2),
            "seed_checkpoints": seed_summary["checkpoints"],
            "select_p50_ms": lazy_sum["select_p50_ms"],
            "select_p95_ms": lazy_sum["select_p95_ms"],
            "lazy_wall_ms": round(lazy_wall_ms, 2),
            "preload_ms": pre_sum["preload_ms"],
            "preload_select_p50_ms": pre_sum["select_p50_ms"],
            "preload_select_p95_ms": pre_sum["select_p95_ms"],
            "preload_wall_ms": round(pre_wall_ms, 2),
            "preload_mode": use_preload,
            "hot_repeat_bytes": hot_sum["written_bytes"],
            "hot_wall_ms": round(hot_wall_ms, 2),
            "new_orbit_bytes": orbit_new_sum["written_bytes"],
            "orbit_repeat_bytes": orbit_rep_sum["written_bytes"],
            "full_sync_hot_bytes": full_sum["written_bytes"],
        }


def main() -> int:
    parser = argparse.ArgumentParser(description="Benchmark lazy REPL + WAL window across DB scales")
    parser.add_argument("--bin", type=Path, default=None, help="Path to release blind CLI executable")
    parser.add_argument("--scales", type=int, nargs="+", default=list(DEFAULT_SCALES))
    parser.add_argument(
        "--include-100k",
        action="store_true",
        help="Include 100,000-PID benchmark mode (using --preload-first)",
    )
    parser.add_argument(
        "--preload-first",
        action="store_true",
        help="Also enable --preload-first on hot-repeat and sync-full benchmark passes",
    )
    parser.add_argument("--probes", type=int, default=16, help="Probes per lazy session")
    parser.add_argument("--save", type=Path, default=None, help="Optional JSON output path")
    parser.add_argument("--json", action="store_true", help="Print JSON instead of Markdown table")
    args = parser.parse_args()

    scales = list(args.scales)
    if args.include_100k and 100_000 not in scales:
        scales.append(100_000)

    exe = _find_blind_bin(args.bin)
    rows = [
        benchmark_scale(exe, scale, args.probes, preload_first=args.preload_first)
        for scale in scales
    ]

    if args.save is not None:
        args.save.parent.mkdir(parents=True, exist_ok=True)
        args.save.write_text(json.dumps({"rows": rows}, indent=2), encoding="utf-8")

    if args.json:
        print(json.dumps({"rows": rows}, indent=2))
    else:
        print(
            "| Scale (PIDs) | DB (KiB) | Seed (ms) | Lazy p50 (ms) | Lazy p95 (ms) "
            "| Preload (ms) | Hot Repeat (B) | New Orbit (B) | Sync Full (B) |"
        )
        print("|---:|---:|---:|---:|---:|---:|---:|---:|---:|")
        for r in rows:
            print(
                f"| {r['scale']:,} | {r['db_bytes'] / 1024:.1f} | {r['seed_ms']:.1f} "
                f"| {r['select_p50_ms']:.4f} | {r['select_p95_ms']:.4f} | {r['preload_ms']:.4f} "
                f"| {r['hot_repeat_bytes']} | {r['new_orbit_bytes']} | {r['full_sync_hot_bytes']} |"
            )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
