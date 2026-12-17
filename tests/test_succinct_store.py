"""End-to-end tests for BLNDSUCC SuccinctStore and exact 128-bit behavioral indexing."""

from __future__ import annotations

import json
import os
import statistics
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path

from blind_tipl import BlindError, Limits, Pool, SuccinctStore, behavioral_hash, build_succinct_store

REPO_ROOT = Path(__file__).resolve().parents[1]
_FNV1A_128_OFFSET = 0x6C62272E07BB014262B821756295C58D
_FNV1A_128_PRIME = 0x0000000001000000000000000000013B
_MASK_128 = (1 << 128) - 1
_PROBE5_PRIMES = (2, 5, 3, 7, 11, 13, 17, 19)


def _skip_dup_ctypes_parity() -> bool:
    return (
        os.environ.get("BLIND_FORCE_CTYPES") == "1"
        and os.environ.get("BLIND_RUN_BOTH_BACKENDS") == "1"
    )


def _blind_exe() -> Path:
    return REPO_ROOT / "target" / "release" / ("blind.exe" if sys.platform == "win32" else "blind")


def _fnv1a_128(data: bytes) -> str:
    h = _FNV1A_128_OFFSET
    for b in data:
        h = ((h ^ b) * _FNV1A_128_PRIME) & _MASK_128
    return f"{h:032x}"


def _canonical_probes(width: int) -> list[list[int]]:
    p0 = [1] + [0] * (width - 1) if width > 0 else []
    p1 = [] if width == 0 else ([2] if width == 1 else [0, 1] + [0] * (width - 2))
    p2 = list(range(1, width + 1))
    p3 = list(range(width, 0, -1))
    p4 = [3] + [2] * (width - 1) if width > 0 else []
    p5 = [_PROBE5_PRIMES[i % 8] for i in range(width)]
    return [p0, p1, p2, p3, p4, p5]


def _py_reference_behavioral_hash(pid: int, limits: Limits | None = None) -> str:
    with Pool() as pool:
        prog = pool.analyze(pid, limits=limits)
        w = prog.width
        parts = [f"B1|w={w}|"]
        for p, probe in enumerate(_canonical_probes(w)):
            for t in (1, 2):
                vals = prog.evaluate(probe, steps=t).values
                parts.append(f"p={p}|t={t}|{','.join(str(v) for v in vals)};")
        return _fnv1a_128("".join(parts).encode("utf-8"))


class SuccinctStoreTests(unittest.TestCase):
    def test_fnv1a_reference_vector_and_behavioral_hash_exact(self) -> None:
        self.assertEqual(_fnv1a_128(b"foobar"), "343e1662793c64bf6f0d3597ba446f18")
        for pid in (1, 2, 7, 19, 1_223_239, 1_741_759):
            actual = behavioral_hash(pid)
            self.assertEqual(len(actual), 32)
            self.assertEqual(actual, _py_reference_behavioral_hash(pid))
        lim = Limits(max_depth=0)
        for pid in (1, 2, 7, 19):
            self.assertEqual(behavioral_hash(pid, limits=lim), _py_reference_behavioral_hash(pid, lim))

    def test_build_open_get_lookup_and_lifecycle(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            for mode in ("behavioral", "quotient"):
                path = Path(tmp) / f"idx_{mode}.blndsucc"
                stats = build_succinct_store(path, 1, 250, mode=mode)
                self.assertEqual(stats["indexed_pids"], 250)
                self.assertEqual(stats["skipped_pids"], 0)
                self.assertEqual(stats["mode"], mode)
                self.assertGreater(stats["clusters"], 0)
                self.assertEqual(stats["file_bytes"], path.stat().st_size)

                with SuccinctStore.open(path) as store:
                    self.assertEqual(len(store), stats["clusters"])
                    self.assertEqual(store.len(), stats["clusters"])
                    self.assertEqual(store.file_bytes(), stats["file_bytes"])
                    self.assertIsNone(store.get(stats["clusters"]))
                    self.assertIsNone(store.lookup_hash("0" * 32))
                    with self.assertRaises(ValueError):
                        store.lookup_hash("not-hex")

                    prev_pid = 0
                    for cid in range(len(store)):
                        c = store.get(cid)
                        assert c is not None
                        self.assertGreaterEqual(c["min_pid"], prev_pid)
                        prev_pid = c["min_pid"]
                        self.assertIsInstance(c["weight_mantissa"], int)
                        self.assertIsInstance(c["weight_exp_shift"], int)
                        self.assertEqual(store.lookup_hash(c["quotient_hash"]), c)

                    if mode == "behavioral":
                        hit = store.lookup_hash(behavioral_hash(7))
                        assert hit is not None
                        self.assertLessEqual(hit["min_pid"], 7)

                with self.assertRaises(BlindError):
                    store.len()

    def test_pyo3_and_ctypes_parity(self) -> None:
        if _skip_dup_ctypes_parity():
            return
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "parity.blndsucc"
            stats = build_succinct_store(path, 1, 300, mode="behavioral")
            h7, hbig = behavioral_hash(7), behavioral_hash(1_223_239)
            with SuccinctStore.open(path) as store:
                c0, c7 = store.get(0), store.lookup_hash(h7)
                n_clusters, fbytes = len(store), store.file_bytes()

            code = (
                "import json, blind_tipl as ba\n"
                f"with ba.SuccinctStore.open({str(path)!r}) as st:\n"
                "    print(json.dumps({'h7': ba.behavioral_hash(7), "
                "'hbig': ba.behavioral_hash(1223239), 'len': len(st), 'bytes': st.file_bytes(), "
                "'c0': st.get(0), 'c7': st.lookup_hash(ba.behavioral_hash(7))}))\n"
            )
            env = {**os.environ, "BLIND_FORCE_CTYPES": "1", "PYTHONPATH": str(REPO_ROOT / "python")}
            cp = subprocess.run(
                [sys.executable, "-B", "-c", code], check=True, capture_output=True, text=True, env=env
            )
            ct = json.loads(cp.stdout)
            self.assertEqual(
                (ct["h7"], ct["hbig"], ct["len"], ct["bytes"], ct["c0"], ct["c7"]),
                (h7, hbig, n_clusters, fbytes, c0, c7),
            )
            self.assertEqual(stats["clusters"], n_clusters)

    def test_cold_open_sub_millisecond_10k_and_50k(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            for count in (10_000, 50_000):
                path = Path(tmp) / f"beh_{count}.blndsucc"
                stats = build_succinct_store(path, 1, count, mode="behavioral")
                self.assertEqual(stats["indexed_pids"], count)
                opens = []
                for _ in range(7):
                    t0 = time.perf_counter()
                    st = SuccinctStore.open(path)
                    opens.append((time.perf_counter() - t0) * 1000.0)
                    st.close()
                med_ms = statistics.median(opens)
                self.assertLess(med_ms, 1.0, f"cold open {med_ms:.3f} ms >= 1.0 ms ({count} PIDs)")
                h_mid = behavioral_hash(count // 2)
                with SuccinctStore.open(path) as st:
                    hit = st.lookup_hash(h_mid)
                    assert hit is not None
                    self.assertLessEqual(hit["min_pid"], count // 2)

    def test_cli_and_mcp_succinct_store(self) -> None:
        exe = _blind_exe()
        if not exe.exists():
            self.skipTest(f"missing release CLI at {exe}")
        with tempfile.TemporaryDirectory() as tmp:
            out_path = Path(tmp) / "cli.blndsucc"
            cp_build = subprocess.run(
                [
                    str(exe), "store", "build-succinct", "--start", "1", "--count", "400",
                    "--mode", "behavioral", "--out", str(out_path), "--json",
                ],
                check=True, capture_output=True, text=True,
            )
            self.assertEqual(json.loads(cp_build.stdout)["indexed_pids"], 400)

            h7 = behavioral_hash(7)
            cp_lkp = subprocess.run(
                [str(exe), "store", "lookup-succinct", "--store", str(out_path), "--hash", h7, "--json"],
                check=True, capture_output=True, text=True,
            )
            ldata = json.loads(cp_lkp.stdout)
            self.assertTrue(ldata["found"])
            self.assertEqual(ldata["cluster"]["quotient_hash"], h7)

            reqs = (
                json.dumps({"jsonrpc": "2.0", "id": 1, "method": "tools/list"}) + "\n"
                + json.dumps({
                    "jsonrpc": "2.0", "id": 2, "method": "tools/call",
                    "params": {"name": "lookup_succinct_store", "arguments": {"path": str(out_path), "pid": "7"}},
                }) + "\n"
            )
            cp_mcp = subprocess.run(
                [str(exe), "mcp"], input=reqs, check=True, capture_output=True, text=True
            )
            lines = [json.loads(ln) for ln in cp_mcp.stdout.splitlines() if ln.strip()]
            self.assertIn("lookup_succinct_store", [t["name"] for t in lines[0]["result"]["tools"]])
            payload = json.loads(lines[1]["result"]["content"][0]["text"])
            self.assertFalse(lines[1]["result"]["isError"])
            self.assertTrue(payload["found"])
            self.assertEqual(payload["cluster"]["quotient_hash"], h7)


if __name__ == "__main__":
    unittest.main()
