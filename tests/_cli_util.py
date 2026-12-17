"""Shared helper to locate the compiled `blind` CLI binary across Cargo profiles."""

from __future__ import annotations

import os
import sys
from pathlib import Path

_DEFAULT_REPO_ROOT = Path(__file__).resolve().parents[1]


def find_cli_binary(repo_root: Path | None = None) -> Path:
    """Return the newest built `blind` CLI binary across release/release-fast/debug."""
    env_bin = os.environ.get("BLIND_CLI_BIN")
    if env_bin:
        p = Path(env_bin)
        if p.is_file():
            return p

    root = _DEFAULT_REPO_ROOT if repo_root is None else repo_root
    name = "blind.exe" if sys.platform == "win32" else "blind"
    preferred = [
        root / "target" / "release-fast" / name,
        root / "target" / "release" / name,
    ]
    existing = [p for p in preferred if p.is_file()]
    if existing:
        return max(existing, key=lambda p: p.stat().st_mtime_ns)

    dbg = root / "target" / "debug" / name
    if dbg.is_file():
        return dbg
    return root / "target" / "release" / name
