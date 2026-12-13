#!/usr/bin/env python3
"""Reproducible offline packaging & WASM bundle builder/verifier for Blind (v2.4.0+)."""

from __future__ import annotations

import argparse
import ast
import hashlib
import importlib.util
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Any

try:
    import tomllib  # type: ignore[import-not-found]
except ModuleNotFoundError:  # pragma: no cover - Python 3.10 stdlib fallback
    tomllib = None

WASM_MAGIC_HEADER = b"\x00asm\x01\x00\x00\x00"
WASM_SECTION_EXPORT = 7
REQUIRED_WASM_EXPORTS = (
    "blind_wasm_alloc",
    "blind_wasm_dealloc",
    "blind_wasm_version_ptr",
    "blind_wasm_version_len",
    "blind_wasm_dispatch",
)
WEB_DEMO_FILES = ("blind_wasm.js", "index.html", "style.css")


def _parse_toml_fallback(text: str) -> dict[str, Any]:
    """Minimal TOML subset parser for Python 3.10 stdlib-only environments."""
    root: dict[str, Any] = {}
    cur: dict[str, Any] = root
    for raw in text.splitlines():
        line = raw.split("#", 1)[0].strip()
        if not line:
            continue
        if line.startswith("[") and line.endswith("]"):
            cur = root
            for part in line[1:-1].strip().split("."):
                part = part.strip().strip('"')
                nxt = cur.setdefault(part, {})
                if isinstance(nxt, dict):
                    cur = nxt
            continue
        if "=" not in line:
            continue
        k, v = (s.strip() for s in line.split("=", 1))
        if v.startswith('"') and v.endswith('"'):
            cur[k] = v[1:-1]
        elif v.startswith("[") and v.endswith("]"):
            cur[k] = [x.strip().strip('"') for x in v[1:-1].split(",") if x.strip()]
        elif v.startswith("{") and v.endswith("}"):
            inner: dict[str, str] = {}
            for pair in v[1:-1].split(","):
                if "=" in pair:
                    ik, iv = (s.strip() for s in pair.split("=", 1))
                    inner[ik] = iv.strip('"')
            cur[k] = inner
        else:
            cur[k] = v
    return root


def load_toml(path: Path) -> dict[str, Any]:
    text = path.read_text(encoding="utf-8")
    if tomllib is not None:
        return tomllib.loads(text)
    return _parse_toml_fallback(text)


def read_python_init_version(path: Path) -> str:
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    for node in tree.body:
        if isinstance(node, ast.Assign):
            for target in node.targets:
                if isinstance(target, ast.Name) and target.id == "__version__":
                    if isinstance(node.value, ast.Constant) and isinstance(node.value.value, str):
                        return node.value.value
    raise ValueError(f"Could not find string __version__ assignment in {path}")


def validate_metadata(repo_root: Path) -> dict[str, Any]:
    pyproject_path = repo_root / "pyproject.toml"
    cargo_path = repo_root / "Cargo.toml"
    init_path = repo_root / "python" / "blind_tipl" / "__init__.py"

    py = load_toml(pyproject_path)
    cargo = load_toml(cargo_path)
    py_init_ver = read_python_init_version(init_path)

    errors: list[str] = []
    build_sys = py.get("build-system", {})
    if build_sys.get("build-backend") != "maturin":
        errors.append("pyproject.toml [build-system].build-backend must be 'maturin'")
    if not build_sys.get("requires"):
        errors.append("pyproject.toml [build-system].requires must be non-empty")

    proj = py.get("project", {})
    if proj.get("name") != "blind-tipl":
        errors.append(f"pyproject.toml [project].name expected 'blind-tipl', got {proj.get('name')!r}")
    for req_field in ("version", "description", "readme", "requires-python", "license"):
        if not proj.get(req_field):
            errors.append(f"pyproject.toml [project].{req_field} missing or empty")

    maturin_cfg = py.get("tool", {}).get("maturin", {})
    for req_m in ("manifest-path", "python-source", "module-name"):
        if not maturin_cfg.get(req_m):
            errors.append(f"pyproject.toml [tool.maturin].{req_m} missing or empty")

    py_ver = str(proj.get("version", ""))
    cargo_ver = str(cargo.get("workspace", {}).get("package", {}).get("version", ""))
    if not re.fullmatch(r"\d+\.\d+\.\d+(?:[-+][0-9A-Za-z.-]+)?", py_ver):
        errors.append(f"Invalid semver in pyproject.toml: {py_ver!r}")
    if py_ver != cargo_ver:
        errors.append(f"Version mismatch: pyproject.toml={py_ver!r} != Cargo.toml={cargo_ver!r}")
    if py_ver != py_init_ver:
        errors.append(f"Version mismatch: pyproject.toml={py_ver!r} != __init__.py={py_init_ver!r}")

    if errors:
        raise ValueError("; ".join(errors))

    return {
        "name": proj["name"],
        "version": py_ver,
        "cargo_workspace_version": cargo_ver,
        "python_init_version": py_init_ver,
        "maturin_module_name": maturin_cfg["module-name"],
        "maturin_manifest_path": maturin_cfg["manifest-path"],
        "ok": True,
    }


def _clean_cargo_env() -> dict[str, str]:
    env = os.environ.copy()
    env["CARGO_BUILD_RUSTC_WRAPPER"] = ""
    env["RUSTC_WRAPPER"] = ""
    return env


def build_wasm(repo_root: Path) -> None:
    cmd = [
        "cargo",
        "build",
        "--profile",
        "wasm-release",
        "--target",
        "wasm32-unknown-unknown",
        "-p",
        "blind-wasm",
    ]
    subprocess.run(cmd, cwd=repo_root, env=_clean_cargo_env(), check=True)


def _read_uleb128(buf: bytes, pos: int) -> tuple[int, int]:
    result = 0
    shift = 0
    while True:
        if pos >= len(buf):
            raise ValueError("Truncated ULEB128 in WASM binary")
        byte = buf[pos]
        pos += 1
        result |= (byte & 0x7F) << shift
        if (byte & 0x80) == 0:
            return result, pos
        shift += 7
        if shift > 35:
            raise ValueError("ULEB128 overflow in WASM binary")


def parse_wasm_exports(wasm_bytes: bytes) -> list[str]:
    if len(wasm_bytes) < 8 or wasm_bytes[:8] != WASM_MAGIC_HEADER:
        raise ValueError("Invalid WASM binary header (expected \\0asm version 1)")
    pos = 8
    exports: list[str] = []
    n = len(wasm_bytes)
    while pos < n:
        sec_id = wasm_bytes[pos]
        pos += 1
        sec_len, pos = _read_uleb128(wasm_bytes, pos)
        sec_end = pos + sec_len
        if sec_end > n:
            raise ValueError(f"WASM section {sec_id} extends past EOF")
        if sec_id == WASM_SECTION_EXPORT:
            count, p = _read_uleb128(wasm_bytes, pos)
            for _ in range(count):
                name_len, p = _read_uleb128(wasm_bytes, p)
                if p + name_len + 1 > sec_end:
                    raise ValueError("Truncated WASM export entry")
                name = wasm_bytes[p : p + name_len].decode("utf-8")
                p += name_len + 1  # skip export kind byte
                _, p = _read_uleb128(wasm_bytes, p)  # skip export index
                exports.append(name)
            if p != sec_end:
                raise ValueError("Trailing bytes in WASM export section")
        pos = sec_end
    return exports


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def locate_wasm_artifact(repo_root: Path) -> Path:
    target_dir = Path(os.environ.get("CARGO_TARGET_DIR") or (repo_root / "target"))
    return target_dir / "wasm32-unknown-unknown" / "wasm-release" / "blind_wasm.wasm"


def detect_maturin() -> list[str] | None:
    exe = shutil.which("maturin")
    if exe:
        return [exe]
    if importlib.util.find_spec("maturin") is not None:
        return [sys.executable, "-m", "maturin"]
    return None


def handle_maturin(repo_root: Path, build_wheel: bool, check_only: bool) -> str:
    cmd = detect_maturin()
    if cmd is None:
        return "not_installed_offline_ok"
    if build_wheel and not check_only:
        subprocess.run([*cmd, "build", "--release"], cwd=repo_root, env=_clean_cargo_env(), check=True)
        return "wheel_built"
    return "available_skipped"


def stage_wasm_bundle(
    repo_root: Path, out_dir: Path, version: str, maturin_status: str
) -> dict[str, Any]:
    wasm_src = locate_wasm_artifact(repo_root)
    if not wasm_src.is_file():
        raise FileNotFoundError(f"WASM artifact not found: {wasm_src}")

    wasm_bytes = wasm_src.read_bytes()
    exports = parse_wasm_exports(wasm_bytes)
    missing = [name for name in REQUIRED_WASM_EXPORTS if name not in exports]
    if missing:
        raise ValueError(f"Missing required WASM ABI exports: {missing}")

    demo_dir = repo_root / "web" / "blind-wasm-demo"
    out_dir.mkdir(parents=True, exist_ok=True)
    staged: list[Path] = []

    wasm_dst = out_dir / "blind_wasm.wasm"
    shutil.copyfile(wasm_src, wasm_dst)
    staged.append(wasm_dst)

    for fname in WEB_DEMO_FILES:
        src = demo_dir / fname
        if not src.is_file():
            raise FileNotFoundError(f"Demo asset not found: {src}")
        dst = out_dir / fname
        shutil.copyfile(src, dst)
        staged.append(dst)

    staged.sort(key=lambda p: p.name)
    files_meta: list[dict[str, Any]] = []
    sum_lines: list[str] = []
    for path in staged:
        digest = sha256_file(path)
        size = path.stat().st_size
        files_meta.append({"name": path.name, "sha256": digest, "size_bytes": size})
        sum_lines.append(f"{digest}  {path.name}\n")

    (out_dir / "SHA256SUMS.txt").write_text("".join(sum_lines), encoding="utf-8", newline="\n")
    manifest = {
        "files": files_meta,
        "maturin_status": maturin_status,
        "package": "blind-tipl",
        "required_abi_exports": list(REQUIRED_WASM_EXPORTS),
        "sha256sums_file": "SHA256SUMS.txt",
        "version": version,
        "wasm_exports": sorted(exports),
    }
    (out_dir / "manifest.json").write_text(
        json.dumps(manifest, indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n"
    )
    return manifest


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    p = argparse.ArgumentParser(description="Blind v2.4.0 offline packaging & WASM bundle verifier.")
    p.add_argument("--skip-build", action="store_true", help="Verify existing .wasm without cargo build.")
    p.add_argument("--out-dir", type=Path, default=Path("dist/blind-wasm"), help="Bundle output directory.")
    p.add_argument("--check-only", action="store_true", help="Validate metadata & tool status only.")
    p.add_argument("--build-wheel", action="store_true", help="Run maturin build --release if installed.")
    p.add_argument("--json", type=Path, default=None, help="Write JSON report to path.")
    return p.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    repo_root = Path(__file__).resolve().parent.parent
    out_dir = args.out_dir if args.out_dir.is_absolute() else (repo_root / args.out_dir)

    meta = validate_metadata(repo_root)
    maturin_status = handle_maturin(repo_root, args.build_wheel, args.check_only)

    report: dict[str, Any] = {
        "check_only": args.check_only,
        "maturin_status": maturin_status,
        "metadata": meta,
        "out_dir": str(out_dir),
        "skip_build": args.skip_build,
    }

    if not args.check_only:
        if not args.skip_build:
            build_wasm(repo_root)
        report["bundle"] = stage_wasm_bundle(repo_root, out_dir, meta["version"], maturin_status)

    if args.json is not None:
        args.json.parent.mkdir(parents=True, exist_ok=True)
        args.json.write_text(
            json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n"
        )

    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
