//! Shared Lean 4.37.0 & Z3 batch verification + concurrent-safe perf ceiling helpers
//! for `blind-core` integration tests.

use std::fmt::Write as _;
use std::io::Write as _;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::OnceLock;
use std::time::Instant;

/// Returns the cached Lean 4.37.0 executable path without repeatedly spawning `lean --version`.
pub(crate) fn find_lean_exe() -> &'static PathBuf {
    static LEAN_EXE: OnceLock<PathBuf> = OnceLock::new();
    LEAN_EXE.get_or_init(|| {
        let name = if cfg!(windows) { "lean.exe" } else { "lean" };
        for key in ["USERPROFILE", "HOME"] {
            if let Some(home) = std::env::var_os(key) {
                let tc_root = PathBuf::from(&home).join(".elan").join("toolchains");
                let pinned = tc_root
                    .join("leanprover--lean4---v4.37.0")
                    .join("bin")
                    .join(name);
                if pinned.is_file() {
                    return pinned;
                }
                if let Ok(entries) = std::fs::read_dir(&tc_root) {
                    let mut cands: Vec<PathBuf> = entries
                        .filter_map(|e| e.ok().map(|d| d.path()))
                        .filter(|dir| dir.join("lib").join("lean").join("Init.olean").is_file())
                        .map(|dir| dir.join("bin").join(name))
                        .filter(|p| p.is_file())
                        .collect();
                    cands.sort();
                    if let Some(p) = cands.pop() {
                        return p;
                    }
                }
                let shim = PathBuf::from(home).join(".elan").join("bin").join(name);
                if shim.is_file() {
                    return shim;
                }
            }
        }
        if let Some(paths) = std::env::var_os("PATH") {
            for dir in std::env::split_paths(&paths) {
                let cand = dir.join(name);
                if cand.is_file() {
                    return cand;
                }
            }
        }
        PathBuf::from("lean")
    })
}

/// Verifies a batch of standalone Lean 4.37.0 proofs in a single `lean --stdin` invocation
/// by isolating each proof inside `namespace Case_i ... end Case_i`.
pub(crate) fn verify_lean4_batch(batch_label: &str, cases: &[(&str, &str)]) -> u128 {
    assert!(!cases.is_empty(), "[{batch_label}] empty Lean 4 batch");
    let mut combined = String::new();
    for (i, &(label, src)) in cases.iter().enumerate() {
        let _ = writeln!(combined, "-- Case_{i}: {label}");
        let _ = writeln!(combined, "namespace Case_{i}");
        combined.push_str(src);
        let _ = writeln!(combined, "\nend Case_{i}\n");
    }

    let t0 = Instant::now();
    let mut child = Command::new(find_lean_exe())
        .arg("--stdin")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap_or_else(|e| panic!("[{batch_label}] failed to spawn Lean 4.37.0: {e}"));
    child
        .stdin
        .take()
        .expect("lean stdin")
        .write_all(combined.as_bytes())
        .expect("write Lean 4 batch");
    let out = child.wait_with_output().expect("wait for lean");
    let elapsed_ms = t0.elapsed().as_millis();
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "[{batch_label}] live Lean 4.37.0 rejected batch ({} proofs, exit {:?}) in {elapsed_ms}ms:\nstdout:\n{stdout}\nstderr:\n{stderr}",
        cases.len(),
        out.status.code(),
    );
    assert!(
        !stdout.contains("sorryAx") && !stdout.contains("ofReduceBool"),
        "[{batch_label}] forbidden axiom in Lean 4 output:\n{stdout}"
    );
    elapsed_ms
}

/// Verifies a batch of 3-VC SMT-LIB2 proofs (`unsat`, `unsat`, `unsat`) in a single Python/Z3 call.
pub(crate) fn verify_z3_3unsat_batch(batch_label: &str, cases: &[(&str, &str)]) {
    assert!(!cases.is_empty(), "[{batch_label}] empty Z3 batch");
    let mut payload = String::new();
    for (i, &(label, src)) in cases.iter().enumerate() {
        if i > 0 {
            payload.push('\x1e');
        }
        payload.push_str(label);
        payload.push('\x1f');
        payload.push_str(src);
    }
    let script = r#"
import sys, z3
raw = sys.stdin.read()
for entry in raw.split("\x1e"):
    label, src = entry.split("\x1f", 1)
    chunks = src.split("(push 1)")
    header = chunks[0]
    results = []
    for ch in chunks[1:]:
        body = ch.split("(check-sat)")[0]
        s = z3.Solver()
        s.from_string(header + "\n" + body)
        results.append(str(s.check()))
    if results != ["unsat", "unsat", "unsat"]:
        print(f"[{label}] unexpected z3 results: {results}", file=sys.stderr)
        sys.exit(1)
"#;
    let mut child = Command::new("python")
        .args(["-B", "-c", script])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap_or_else(|e| panic!("[{batch_label}] failed to spawn python z3: {e}"));
    child
        .stdin
        .take()
        .expect("python stdin")
        .write_all(payload.as_bytes())
        .expect("write Z3 batch");
    let out = child.wait_with_output().expect("wait for python z3");
    assert!(
        out.status.success(),
        "[{batch_label}] live Z3 batch failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
}

/// Verifies a batch of LIA SMT-LIB2 proofs (header `sat` + `n_push` blocks `unsat`) in one Python/Z3 call.
pub(crate) fn verify_z3_lia_batch(batch_label: &str, cases: &[(&str, &str, usize)]) {
    assert!(!cases.is_empty(), "[{batch_label}] empty Z3 LIA batch");
    let mut payload = String::new();
    for (i, &(label, src, n_push)) in cases.iter().enumerate() {
        if i > 0 {
            payload.push('\x1e');
        }
        let _ = write!(payload, "{label}\x1f{n_push}\x1f{src}");
    }
    let script = r#"
import sys, z3
raw = sys.stdin.read()
for entry in raw.split("\x1e"):
    label, n_push_s, src = entry.split("\x1f", 2)
    n_push = int(n_push_s)
    hdr, blocks, cur = [], [], None
    for ln in src.splitlines():
        s = ln.strip()
        if s == "(push 1)":
            cur = []
        elif s == "(pop 1)" and cur is not None:
            blocks.append("\n".join(cur))
            cur = None
        elif cur is not None:
            if not s.startswith("(check-sat)"):
                cur.append(ln)
        elif not s.startswith("(set-logic"):
            hdr.append(ln)
    h = "\n".join(hdr)
    s_hdr = z3.Solver()
    s_hdr.set("timeout", 5000)
    s_hdr.from_string(h)
    hdr_st = str(s_hdr.check())
    out = []
    for b in blocks:
        sv = z3.Solver()
        sv.set("timeout", 5000)
        sv.from_string(h + "\n" + b)
        out.append(str(sv.check()))
    expected = "sat|" + ",".join(["unsat"] * n_push)
    got = hdr_st + "|" + ",".join(out)
    if got != expected:
        print(f"[{label}] Z3 mismatch: got {got}, expected {expected}", file=sys.stderr)
        sys.exit(1)
"#;
    let mut child = Command::new("python")
        .args(["-B", "-c", script])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap_or_else(|e| panic!("[{batch_label}] failed to spawn python z3: {e}"));
    child
        .stdin
        .take()
        .expect("python stdin")
        .write_all(payload.as_bytes())
        .expect("write Z3 LIA batch");
    let out = child.wait_with_output().expect("wait for python z3");
    assert!(
        out.status.success(),
        "[{batch_label}] live Z3 LIA batch failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
}

#[inline]
pub(crate) fn strict_perf() -> bool {
    std::env::var_os("BLIND_STRICT_PERF").is_some()
}

#[inline]
pub(crate) fn perf_ceiling_u128(strict: u128) -> u128 {
    if strict_perf() {
        strict
    } else {
        strict.saturating_mul(10)
    }
}

#[inline]
pub(crate) fn perf_ceiling_f64(strict: f64) -> f64 {
    if strict_perf() {
        strict
    } else {
        strict * 10.0
    }
}

#[inline]
pub(crate) fn perf_min_speedup_u128(strict: u128) -> u128 {
    if strict_perf() {
        strict
    } else {
        (strict / 10).max(2)
    }
}

#[inline]
pub(crate) fn perf_min_speedup_f64(strict: f64) -> f64 {
    if strict_perf() {
        strict
    } else {
        (strict / 10.0).max(2.0)
    }
}
