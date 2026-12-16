//! Blind MCP & dispatch integration tests:
//! - 5 MCP tools: `blind_inverse_hier`, `blind_reduce_l1`, `blind_past_age`,
//!   `blind_phase_atlas`, `blind_hier_basin_prove`
//! - `blind_render_table_window` with `mode="age"` (`age_counts` length 5)
//! - Direct `blind_dispatch::dispatch_json` parity for `past_age`, `phase_atlas`, and `table_window`.

use blind_dispatch::dispatch_wasm_json;
use serde_json::{json, Value};
use std::io::{BufRead, BufReader, Write};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

fn blind_bin() -> &'static str {
    env!("CARGO_BIN_EXE_blind")
}

struct McpSession {
    child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
    next_id: i64,
}

impl McpSession {
    fn spawn() -> Self {
        let mut child = Command::new(blind_bin())
            .args(["mcp", "--max-ram-mb", "64"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn blind mcp");
        let stdin = child.stdin.take().expect("stdin");
        let stdout = BufReader::new(child.stdout.take().expect("stdout"));
        Self {
            child,
            stdin,
            stdout,
            next_id: 1,
        }
    }

    fn rpc(&mut self, method: &str, params: Value) -> Value {
        let id = self.next_id;
        self.next_id += 1;
        let req = json!({ "jsonrpc": "2.0", "id": id, "method": method, "params": params });
        writeln!(self.stdin, "{req}").expect("write rpc");
        self.stdin.flush().expect("flush rpc");
        let mut line = String::new();
        assert!(
            self.stdout.read_line(&mut line).expect("read rpc") > 0,
            "unexpected EOF"
        );
        let resp: Value = serde_json::from_str(line.trim()).expect("valid jsonrpc");
        assert_eq!(resp["jsonrpc"], "2.0");
        assert_eq!(resp["id"], id);
        resp
    }

    fn call_tool(&mut self, name: &str, arguments: Value) -> Value {
        let resp = self.rpc(
            "tools/call",
            json!({ "name": name, "arguments": arguments }),
        );
        assert!(resp.get("error").is_none(), "rpc error on {name}: {resp}");
        let res = &resp["result"];
        assert_eq!(res["isError"], false, "tool {name} errored: {res}");
        serde_json::from_str(res["content"][0]["text"].as_str().expect("text"))
            .expect("payload json")
    }

    fn finish(self) {
        drop(self.stdin);
        let mut child = self.child;
        let status = child.wait().expect("wait blind mcp");
        assert!(status.success(), "blind mcp exited with {status}");
    }
}

fn assert_clean_lean4(src: &str, expected_substr: &str) {
    assert!(
        src.contains(expected_substr),
        "missing expected Lean 4 token `{expected_substr}`:\n{src}"
    );
    for (lineno, raw) in src.lines().enumerate() {
        let code = raw.split("--").next().unwrap_or("");
        for bad in [
            "axiom ",
            "sorry",
            "admit",
            "import Mathlib",
            "native_decide",
        ] {
            assert!(
                !code.contains(bad),
                "forbidden Lean 4 token `{bad}` on line {}:\n{src}",
                lineno + 1
            );
        }
    }
}

#[test]
fn mcp_v230_five_new_tools_and_age_table_mode() {
    let mut mcp = McpSession::spawn();

    // 1. blind_inverse_hier: 2^k * x from ONLY k >= 2 + null wildcards
    let inv = mcp.call_tool(
        "blind_inverse_hier",
        json!({
            "p0": "1",
            "count": 500,
            "max_timer": 16,
            "allow_guarded": true,
            "pairs": [
                [[2, 3, 0, 0], [0, 12, null, null]],
                [[3, 5, 0, 0], [0, 40, null, null]],
                [[5, 2, 0, 0], [0, 64, null, null]]
            ]
        }),
    );
    assert_eq!(inv["found"], true);
    assert_eq!(inv["kind"], "MatrixPowerLift");
    assert_eq!(inv["verified_pairs"], 3);
    assert!(inv["pid"].is_string());

    // 2. blind_reduce_l1: Canonical PID 19 (IdempotentPreGuard) with Lean 4 export
    let red = mcp.call_tool(
        "blind_reduce_l1",
        json!({ "pid": "19", "limits": "canonical", "lean4": true }),
    );
    assert_eq!(red["reducible"], true);
    assert_eq!(red["regime"], "IdempotentPreGuard");
    assert_eq!(red["is_exact_one_pass"], true);
    let lean_red = red["lean4"].as_str().expect("lean4 reduction proof");
    assert_clean_lean4(lean_red, "theorem ");

    // 3. blind_past_age: L0 PID 6399 at [3, 10^18, 0] exact leap + primordial ancestor
    let age = mcp.call_tool(
        "blind_past_age",
        json!({
            "pid": "6399",
            "limits": "l0",
            "state": ["3", "1000000000000000000", "0"],
            "max_steps": 64
        }),
    );
    assert_eq!(age["kind"], "ExactFinite");
    assert_eq!(age["age"], "333333333333333334");
    assert_eq!(age["primordial"], json!(["2", "0", "1"]));
    assert_eq!(age["accelerated_steps"], "333333333333333331");

    // 4. blind_phase_atlas: L0 PID 2 + classify_state + Lean 4 + QF_LIA SMT2
    let atlas = mcp.call_tool(
        "blind_phase_atlas",
        json!({
            "pid": "2",
            "limits": "l0",
            "stop_variable": 0,
            "state": ["5", "3"],
            "lean4": true,
            "smt2": true
        }),
    );
    assert_eq!(atlas["supported"], true);
    assert!(atlas["region_count"].as_u64().unwrap() >= 2);
    assert_eq!(atlas["classification"]["proven_never"], true);
    let lean_pa = atlas["lean4"].as_str().expect("phase atlas lean4");
    assert_clean_lean4(lean_pa, "phase_region_never_halts");
    let smt_pa = atlas["smt2"].as_str().expect("phase atlas smt2");
    assert!(smt_pa.contains("(set-logic QF_LIA)") && smt_pa.contains("(check-sat)"));

    // 5. blind_hier_basin_prove: Canonical PID 21 counter > 0 + Lean 4
    let hb = mcp.call_tool(
        "blind_hier_basin_prove",
        json!({
            "pid": "21",
            "limits": "canonical",
            "initial": ["2", "1", "3"],
            "stop_variable": 1,
            "lean4": true,
            "theorem_name": "pid21_mcp_never_zero"
        }),
    );
    assert_eq!(hb["proven"], true);
    assert_eq!(hb["path"], "StutteringFlatBasin");
    let lean_hb = hb["lean4"].as_str().expect("hier basin lean4");
    assert_clean_lean4(lean_hb, "theorem pid21_mcp_never_zero");

    // 6. blind_render_table_window with mode="age"
    let tbl = mcp.call_tool(
        "blind_render_table_window",
        json!({
            "p0": "1",
            "s0": "1",
            "rows": 8,
            "cols": 8,
            "coord": "godel",
            "mode": "age",
            "limits": "l0"
        }),
    );
    assert_eq!(tbl["mode"], "age");
    let ac = tbl["stats"]["age_counts"].as_array().expect("age_counts");
    assert_eq!(ac.len(), 5);
    let total: u64 = ac.iter().map(|v| v.as_u64().unwrap()).sum();
    assert_eq!(total, 64);

    mcp.finish();
}

#[test]
fn dispatch_past_age_phase_atlas_and_age_table_window() {
    let age_raw = dispatch_wasm_json(
        &json!({
            "action": "past_age",
            "pid": "6399",
            "limits": "l0",
            "state": ["3", "1000000000000000000", "0"]
        })
        .to_string(),
    );
    let age: Value = serde_json::from_str(&age_raw).expect("past_age json");
    assert_eq!(age["ok"], true);
    assert_eq!(age["report"]["kind"], "ExactFinite");
    assert_eq!(age["report"]["age"], "333333333333333334");

    let pa_raw = dispatch_wasm_json(
        &json!({
            "action": "phase_atlas_classify",
            "pid": "2",
            "limits": "l0",
            "stop_variable": 0,
            "state": ["5", "3"]
        })
        .to_string(),
    );
    let pa: Value = serde_json::from_str(&pa_raw).expect("phase_atlas json");
    assert_eq!(pa["ok"], true);
    assert_eq!(pa["report"]["proven_never"], true);

    let win_raw = dispatch_wasm_json(
        &json!({
            "action": "table_window",
            "p0": "1",
            "s0": "1",
            "rows": 8,
            "cols": 8,
            "coord": "godel",
            "mode": "age",
            "limits": "l0"
        })
        .to_string(),
    );
    let win: Value = serde_json::from_str(&win_raw).expect("table_window json");
    assert_eq!(win["ok"], true);
    assert_eq!(win["report"]["mode"], "Age");
    assert_eq!(
        win["report"]["stats"]["age_counts"]
            .as_array()
            .unwrap()
            .len(),
        5
    );
}
