"""Wave 56A tests: Blind Studio v3 `/api/discover` bridge & static asset hygiene."""

from __future__ import annotations

import json
import re
import shutil
import subprocess
import threading
import unittest
from html.parser import HTMLParser
from pathlib import Path
from urllib.error import HTTPError
from urllib.request import Request, urlopen

from blind_tipl.observatory import create_server
from blind_tipl.studio_api import _MAX_SOURCE_BYTES, handle_discover

REPO_ROOT = Path(__file__).resolve().parents[1]
CLI_SRC = REPO_ROOT / "crates" / "blind-cli" / "src"
VOID_TAGS = frozenset({"meta", "link", "input", "br", "hr", "img"})
NORM_3D = "amb_space 4\ninequalities 4\n 1 0 0 0\n 0 1 0 0\n 0 0 1 0\n-1 -1 -1 1\ngrading\n 0 0 0 1\n"


class _TagBalanceParser(HTMLParser):
    def __init__(self) -> None:
        super().__init__()
        self.stack, self.ids, self.errors = [], set(), []

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        self.ids.update(v for k, v in attrs if k == "id" and v)
        if tag not in VOID_TAGS:
            self.stack.append(tag)

    def handle_endtag(self, tag: str) -> None:
        if tag not in VOID_TAGS:
            if not self.stack or self.stack[-1] != tag:
                self.errors.append(f"unmatched </{tag}>")
            else:
                self.stack.pop()


def _check_js_delimiters(src: str) -> None:
    stack: list[str] = []
    pairs, i, n = {")": "(", "]": "[", "}": "{"}, 0, len(src)
    while i < n:
        ch, nxt = src[i], (src[i + 1] if i + 1 < n else "")
        if ch == "/" and nxt == "/":
            i = n if (nl := src.find("\n", i)) == -1 else nl + 1
            continue
        if ch == "/" and nxt == "*":
            assert (end := src.find("*/", i + 2)) != -1, "unterminated block comment"
            i = end + 2
            continue
        if ch in ("'", '"', "`"):
            q, i = ch, i + 1
            while i < n and src[i] != q:
                i += 2 if src[i] == "\\" else 1
            assert i < n, f"unterminated string {q}"
        elif ch in "([{":
            stack.append(ch)
        elif ch in ")]}":
            assert stack and stack[-1] == pairs[ch], f"unmatched {ch} at {i}"
            stack.pop()
        i += 1
    assert not stack, f"unclosed delimiters: {stack}"


class StudioApiAndAssetsTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.server, cls.state = create_server(port=0, host="127.0.0.1")
        cls.base = f"http://127.0.0.1:{cls.server.server_address[1]}"
        cls.thread = threading.Thread(target=cls.server.serve_forever, daemon=True)
        cls.thread.start()

    @classmethod
    def tearDownClass(cls) -> None:
        cls.server.shutdown()
        cls.server.server_close()
        cls.state.close()
        cls.thread.join(timeout=3)

    def _post(self, path: str, body: dict) -> tuple[int, dict]:
        req = Request(self.base + path, data=json.dumps(body).encode("utf-8"),
                      headers={"Content-Type": "application/json"}, method="POST")
        try:
            with urlopen(req, timeout=30) as r:
                return r.status, json.loads(r.read().decode("utf-8"))
        except HTTPError as err:
            return err.code, json.loads(err.read().decode("utf-8"))

    def test_discover_sequence_normaliz_pid_and_json(self) -> None:
        for src in ("1, 1, 2, 3, 5, 8, 13, 21, 34, 55", [1, 1, 2, 3, 5, 8, 13, 21, 34, 55]):
            st, d = self._post("/api/discover", {"source": src})
            self.assertEqual((st, d["ok"], d["format"], d["verdict"]), (200, True, "sequence", "NeverZero"))

        st_n, d_n = self._post("/api/discover", {"source": NORM_3D})
        self.assertEqual((st_n, d_n["format"], d_n["verdict"], d_n["details"]["volume"]), (200, "normaliz", "computed", "1/6"))
        st_p, d_p = self._post("/api/discover", {"source": {"pid": 8, "initial": [10, 4, 0], "stop_var": 0}})
        self.assertEqual((st_p, d_p["format"], d_p["verdict"]), (200, "pid", "never_zero"))
        self.assertIn("namespace BlindCert", d_p["lean4"])
        self.assertIn("(check-sat)", d_p["smt2"])
        st_s, d_s = self._post("/api/discover", {"source": "8", "smt2": False, "lean4": False})
        self.assertEqual((st_s, d_s["format"], d_s["smt2"], d_s["lean4"]), (200, "pid", None, None))
        its_str = json.dumps({
            "vars": ["x"], "init": {"ineqs": [{"coeffs": [-1], "rhs": -1}], "mods": []},
            "rules": [{"name": "inc", "guard": {"ineqs": [], "mods": []}, "update": [{"coeffs": [1], "constant": 1}]}],
            "query": {"kind": "safety", "unsafe_disjuncts": [{"ineqs": [{"coeffs": [1], "rhs": 0}], "mods": []}]},
        })
        st_i, d_i = self._post("/api/discover", {"source": its_str})
        self.assertEqual((st_i, d_i["format"], d_i["verdict"]), (200, "its", "safe"))

    def test_discover_validation_and_bounds(self) -> None:
        for bad in ({}, {"source": "   "}, {"source": "8", "format": "bogus"}, {"source": "(format LCTRS)"}):
            st, d = self._post("/api/discover", bad)
            self.assertEqual((st, d["ok"]), (400, False))
        with self.assertRaises(ValueError):
            handle_discover({"source": "1" * (_MAX_SOURCE_BYTES + 1)})

    def test_studio_static_assets_hygiene(self) -> None:
        texts: dict[str, str] = {}
        for name, max_lines in (("ui_studio.html", 300), ("ui_studio.css", 350), ("ui_studio.js", 550)):
            txt = (CLI_SRC / name).read_text(encoding="utf-8")
            texts[name] = txt
            self.assertLessEqual(len(txt.splitlines()), max_lines, name)
            self.assertNotIn("http://", txt.lower())
            self.assertNotIn("https://", txt.lower())
        self.assertLessEqual(len((REPO_ROOT / "python" / "blind_tipl" / "studio_api.py").read_text(encoding="utf-8").splitlines()), 250)
        for name in ("ui_studio.html", "ui_studio.js"):
            self.assertFalse(any(b in texts[name] for b in ("innerHTML", "outerHTML", "document.write")))
        parser = _TagBalanceParser()
        parser.feed(texts["ui_studio.html"])
        self.assertEqual((parser.errors, parser.stack), ([], []))
        js_src = texts["ui_studio.js"]
        self.assertIn('"use strict";', js_src)
        _check_js_delimiters(js_src)
        self.assertEqual(set(re.findall(r'\$\("([A-Za-z0-9_-]+)"\)', js_src)) - parser.ids, set())
        if (node := shutil.which("node")) is not None:
            proc = subprocess.run([node, "--check", str(CLI_SRC / "ui_studio.js")], capture_output=True, text=True)
            self.assertEqual(proc.returncode, 0, proc.stderr)


if __name__ == "__main__":
    unittest.main()
