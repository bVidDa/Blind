"""Wave 16 Worker 2 tests: local loopback UI server (`blind ui`) and HTTP JSON API."""

from __future__ import annotations

import json
import socket
import subprocess
import sys
import tempfile
import unittest
import urllib.error
import urllib.request
from contextlib import contextmanager
from pathlib import Path
from typing import Any

import blind_tipl as ba

REPO_ROOT = Path(__file__).resolve().parents[1]


def _blind_exe() -> Path:
    return REPO_ROOT / "target" / "release" / ("blind.exe" if sys.platform == "win32" else "blind")


@contextmanager
def _run_ui_server(db_path: Path | None = None):
    exe = _blind_exe()
    if not exe.exists():
        raise unittest.SkipTest(f"release binary missing at {exe}; run cargo build --release -p blind-cli")
    cmd = [str(exe), "ui", "--port", "0"]
    if db_path is not None:
        cmd.extend(["--db", str(db_path)])
    proc = subprocess.Popen(
        cmd,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    try:
        assert proc.stdout is not None
        line = proc.stdout.readline().strip()
        if not line.startswith("LISTENING http://127.0.0.1:"):
            err = proc.stderr.read() if proc.stderr else ""
            raise RuntimeError(f"unexpected startup line {line!r}; stderr={err!r}")
        yield line.removeprefix("LISTENING ").strip()
    finally:
        proc.terminate()
        try:
            proc.wait(timeout=5)
        except subprocess.TimeoutExpired:
            proc.kill()
            proc.wait(timeout=5)
        for stream in (proc.stdout, proc.stderr):
            if stream is not None:
                stream.close()


def _http_req(
    url: str,
    payload: bytes | None = None,
    method: str | None = None,
) -> tuple[int, str, str]:
    headers = {"Content-Type": "application/json"} if payload is not None else {}
    req = urllib.request.Request(url, data=payload, headers=headers, method=method)
    try:
        with urllib.request.urlopen(req, timeout=10) as resp:
            return resp.status, resp.headers.get("Content-Type", ""), resp.read().decode("utf-8")
    except urllib.error.HTTPError as exc:
        body = exc.read().decode("utf-8")
        ct = exc.headers.get("Content-Type", "")
        exc.close()
        return exc.code, ct, body


def _raw_http(base_url: str, raw: bytes) -> tuple[int, dict[str, Any]]:
    host_port = base_url.removeprefix("http://")
    host, port_s = host_port.split(":", 1)
    with socket.create_connection((host, int(port_s)), timeout=5) as sock:
        sock.sendall(raw)
        chunks: list[bytes] = []
        while data := sock.recv(4096):
            chunks.append(data)
    head, _, body = b"".join(chunks).partition(b"\r\n\r\n")
    status = int(head.splitlines()[0].split()[1])
    return status, json.loads(body.decode("utf-8"))


class CliUiTests(unittest.TestCase):
    def _eval_pid(
        self, pid_dec: str, indexmap: list[int], vec: list[int], l0: bool = False
    ) -> list[int]:
        lim = ba.Limits(max_depth=0) if l0 else ba.Limits(max_deltas=0)
        pid = int(pid_dec)
        nodes = ba.decode(pid, limits=lim)
        self.assertGreater(len(nodes), 0)
        with ba.Pool() as pool:
            prog = pool.analyze(pid, limits=lim)
            state = [0] * prog.width
            for k, val in enumerate(vec):
                state[indexmap[k]] = val
            out = prog.evaluate(state, steps=1)
            return [out.values[indexmap[k]] for k in range(len(vec))]

    def test_ui_endpoints_and_error_handling(self) -> None:
        with _run_ui_server() as base:
            code, ct, html = _http_req(f"{base}/")
            self.assertEqual(code, 200)
            self.assertIn("text/html", ct)
            self.assertIn("Blind", html)
            self.assertIn("/api/synth-matrix", html)
            self.assertIn("/api/synth-leaf", html)

            # Natural matrix synthesis (standard, shortest, canonical)
            for extra in ({}, {"canonical": True}):
                c, _, raw = _http_req(
                    f"{base}/api/synth-matrix",
                    json.dumps({"matrix": [[0, 1], [1, 1]], **extra}).encode(),
                )
                self.assertEqual(c, 200)
                d = json.loads(raw)
                self.assertEqual(d["limits"], "d0")
                self.assertEqual(len(d["matrix_hash"]), 32)
                self.assertEqual(self._eval_pid(d["pid"], d["indexmap"], [2, 3]), [3, 5])

            c, _, raw = _http_req(
                f"{base}/api/synth-matrix",
                json.dumps({"matrix": [[0, 1, 0], [1, 1, 1], [0, 0, 0]], "shortest": True}).encode(),
            )
            self.assertEqual(c, 200)
            ds = json.loads(raw)
            self.assertEqual(ds["auxiliaries"], 0)
            self.assertEqual(len(ds["ops"]), 3)
            self.assertEqual(self._eval_pid(ds["pid"], ds["indexmap"], [4, 7, 9]), [7, 20, 0])

            # Signed matrix synthesis (max(0, A*x))
            for extra in ({}, {"canonical": True}):
                c, _, raw = _http_req(
                    f"{base}/api/synth-signed",
                    json.dumps({"matrix": [[1, -1], [-1, 1]], **extra}).encode(),
                )
                self.assertEqual(c, 200)
                sd = json.loads(raw)
                self.assertEqual(sd["limits"], "l0")
                self.assertIsNone(sd["matrix_hash"])
                self.assertEqual(self._eval_pid(sd["pid"], sd["indexmap"], [5, 2], l0=True), [3, 0])
                self.assertEqual(self._eval_pid(sd["pid"], sd["indexmap"], [1, 4], l0=True), [0, 3])

            # LeafMatrix layered boolean guards + PID roundtrip
            expr = "lm(width=2) { let m0 = [[0,1],[1,1]]; if v0 ? m0 : [[0,0],[0,0]] }"
            c, _, raw = _http_req(f"{base}/api/synth-leaf", json.dumps({"expr": expr}).encode())
            self.assertEqual(c, 200)
            ld = json.loads(raw)
            self.assertEqual(ld["width"], 2)
            self.assertEqual(ld["node_count"], 3)
            self.assertEqual(len(ld["robdd"]["nodes"]), 3)
            self.assertEqual(self._eval_pid(ld["pid"], ld["indexmap"], [1, 2]), [2, 3])
            self.assertEqual(self._eval_pid(ld["pid"], ld["indexmap"], [0, 2]), [0, 0])

            c, _, raw = _http_req(
                f"{base}/api/synth-leaf",
                json.dumps({"pid": ld["pid"], "d0": True}).encode(),
            )
            self.assertEqual(c, 200)
            lpid = json.loads(raw)
            self.assertEqual(lpid["width"], ld["synth_width"])
            self.assertEqual(len(lpid["robdd"]["nodes"]), lpid["node_count"])

            # Reverse lookup without --db
            c, _, raw = _http_req(
                f"{base}/api/reverse-lookup",
                json.dumps({"kind": "auto", "hash_hex": ld["hash_hex"]}).encode(),
            )
            self.assertEqual(c, 200)
            rv = json.loads(raw)
            self.assertFalse(rv["db_configured"])
            self.assertFalse(rv["found"])
            self.assertIsNone(rv["pid"])

            # Error handling: 400 JSON, 404, 405, invalid framing
            for url, body in (
                (f"{base}/api/synth-matrix", b"{bad"),
                (f"{base}/api/synth-matrix", json.dumps({"matrix": [[1, 2]]}).encode()),
                (f"{base}/api/reverse-lookup", json.dumps({"hash_hex": "zz"}).encode()),
            ):
                c, _, raw = _http_req(url, body)
                self.assertEqual(c, 400)
                self.assertIn("error", json.loads(raw))

            c, _, _ = _http_req(f"{base}/missing")
            self.assertEqual(c, 404)
            c, _, _ = _http_req(f"{base}/api/synth-matrix", method="DELETE")
            self.assertEqual(c, 405)

            s1, e1 = _raw_http(base, b"POST /api/synth-matrix HTTP/1.1\r\nContent-Length: abc\r\n\r\n{}")
            self.assertEqual(s1, 400)
            self.assertIn("error", e1)
            s2, e2 = _raw_http(base, b"POST /api/synth-matrix HTTP/1.1\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n")
            self.assertEqual(s2, 400)
            self.assertIn("error", e2)

            # Server remains healthy after malformed requests
            c, _, _ = _http_req(f"{base}/")
            self.assertEqual(c, 200)

    def test_reverse_lookup_with_db(self) -> None:
        mat_pid, _ = ba.encode((((0,), (), (1,)), ((0,), (), (1,)), ((1,), (), (0,))))
        mhash = ba.synthesize_matrix([[1, 1], [0, 0]])["matrix_hash"]
        leaf_pid, _ = ba.encode((((1,), (0,), (2,)), ((2,), (0,), (1,)), ((3,), (), ())))
        lhash = ba.leaf_matrix(leaf_pid)["hash_hex"]
        with tempfile.TemporaryDirectory() as tmp:
            db_path = Path(tmp) / "ui_lookup.sqlite"
            with ba.Pool() as pool:
                pool.analyze(mat_pid)
                pool.analyze(leaf_pid)
                pool.save(db_path)

            with _run_ui_server(db_path=db_path) as base:
                c, _, raw = _http_req(
                    f"{base}/api/reverse-lookup",
                    json.dumps({"kind": "matrix", "hash_hex": mhash}).encode(),
                )
                self.assertEqual(c, 200)
                rm = json.loads(raw)
                self.assertTrue(rm["db_configured"])
                self.assertTrue(rm["found"])
                self.assertEqual(rm["pid"], str(mat_pid))

                c, _, raw = _http_req(
                    f"{base}/api/reverse-lookup",
                    json.dumps({"kind": "leaf", "hash_hex": lhash}).encode(),
                )
                self.assertEqual(c, 200)
                rl = json.loads(raw)
                self.assertTrue(rl["found"])
                self.assertEqual(rl["pid"], str(leaf_pid))

                c, _, raw = _http_req(
                    f"{base}/api/reverse-lookup",
                    json.dumps({"kind": "auto", "hash_hex": "0" * 32}).encode(),
                )
                self.assertEqual(c, 200)
                self.assertFalse(json.loads(raw)["found"])


if __name__ == "__main__":
    unittest.main()
