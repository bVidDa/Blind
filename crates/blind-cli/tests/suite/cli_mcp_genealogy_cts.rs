//! CLI, MCP, and `blind-dispatch` integration tests:
//! - 5 MCP tools: `blind_macro_pyramid`, `blind_query_programs`, `blind_trace_genealogy`,
//!   `blind_universal_cts` (+ live CTS eval & zero-axiom Lean 4 proof), `blind_compile_tipl`
//! - Direct `blind_dispatch::dispatch_json` verification for `macro_pyramid`, `query_programs`,
//!   `genealogy`, `inverse_hier`, and `compile_tipl`.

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
        "missing expected Lean 4 token `{expected_substr}`"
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
                "forbidden Lean 4 token `{bad}` on line {}",
                lineno + 1
            );
        }
    }
}

#[test]
fn mcp_v240_five_new_tools_end_to_end() {
    let mut mcp = McpSession::spawn();

    // 1. blind_macro_pyramid
    let pyr = mcp.call_tool(
        "blind_macro_pyramid",
        json!({
            "p0": "1",
            "total_span": 1000,
            "num_tiles": 8,
            "include_phase_sample": false
        }),
    );
    assert_eq!(pyr["total_scanned"], 1000);
    assert_eq!(pyr["num_tiles"], 8);
    assert!(pyr["total_primes"].as_u64().unwrap() > 0);
    assert_eq!(pyr["tiles"].as_array().unwrap().len(), 8);

    // 2. blind_query_programs
    let qry = mcp.call_tool(
        "blind_query_programs",
        json!({
            "start": "1",
            "count": 2000,
            "prime_only": true,
            "zero_test_only": true,
            "limit": 16
        }),
    );
    assert_eq!(qry["scanned"], 2000);
    assert!(qry["matched_total"].as_u64().unwrap() > 0);
    let hits = qry["hits"].as_array().expect("hits array");
    assert!(!hits.is_empty());
    assert_eq!(hits[0]["is_prime"], true);
    assert_eq!(hits[0]["zero_test_capable"], true);

    // 3. blind_trace_genealogy: PID 6399 at [3, 10^18, 0]
    let gen = mcp.call_tool(
        "blind_trace_genealogy",
        json!({
            "pid": "6399",
            "state": ["3", "1000000000000000000", "0"],
            "stop_var": 0,
            "limits": "l0",
            "past_depth": 3,
            "future_steps": 4
        }),
    );
    assert_eq!(gen["pid"], "6399");
    assert_eq!(gen["age_kind"], "ExactFinite");
    assert_eq!(gen["exact_age"], "333333333333333334");
    assert_eq!(gen["primordial"], json!(["2", "0", "1"]));
    assert!(!gen["nodes"].as_array().unwrap().is_empty());
    assert!(!gen["edges"].as_array().unwrap().is_empty());

    // 4. blind_universal_cts: 785-bit guardless L0 machine + live CTS eval + Lean 4.37.0 proof
    let cts = mcp.call_tool(
        "blind_universal_cts",
        json!({
            "productions": ["0", ""],
            "init_bits": "10",
            "max_passes": 5000,
            "lean4": true
        }),
    );
    assert_eq!(cts["pid_bits"], 785);
    assert_eq!(cts["ops_count"], 52);
    assert_eq!(cts["width"], 38);
    assert_eq!(cts["guard_count"], 0);
    assert_eq!(cts["num_states"], 25);
    assert_eq!(cts["eval"]["halted"], true);
    assert_eq!(cts["eval"]["pool_agreed"], true);
    assert_eq!(cts["eval"]["control_token_sum"], "1");
    assert_eq!(cts["eval"]["shadow_token_sum"], "0");
    assert_eq!(cts["eval"]["reference"]["halted"], true);
    let lean_cts = cts["lean4"].as_str().expect("universal cts lean4");
    assert_clean_lean4(lean_cts, "theorem stepPass_simulates_fused_bounded");
    assert_clean_lean4(lean_cts, "theorem halt_fixed_point");

    // 5. blind_compile_tipl: CALL (0) { (1) -> () } -> PID 19 + L1->L0 reduction
    let cmp = mcp.call_tool(
        "blind_compile_tipl",
        json!({
            "source": "CALL (0) { (1) -> () }",
            "limits": "canonical",
            "reduce_l1": true
        }),
    );
    assert_eq!(cmp["pid"], "19");
    assert_eq!(cmp["width"], 2);
    assert_eq!(cmp["depth"], 1);
    assert_eq!(cmp["ops_count"], 2);
    assert_eq!(cmp["l1_reduction"]["regime"], "IdempotentPreGuard");
    assert!(cmp["l1_reduction"]["pid"].is_string());

    mcp.finish();
}

#[test]
fn dispatch_pyramid_query_genealogy_inverse_and_compile_tipl() {
    let pyr: Value = serde_json::from_str(&dispatch_wasm_json(
        &json!({ "action": "macro_pyramid", "p0": "1", "total_span": 500, "num_tiles": 5 })
            .to_string(),
    ))
    .expect("pyramid json");
    assert_eq!(pyr["ok"], true);
    assert_eq!(pyr["report"]["total_scanned"], "500");

    let qry: Value = serde_json::from_str(&dispatch_wasm_json(
        &json!({ "action": "query_programs", "start": "1", "count": 500, "prime_only": true, "limit": 8 })
            .to_string(),
    ))
    .expect("query json");
    assert_eq!(qry["ok"], true);
    assert!(qry["report"]["matched_total"].as_u64().unwrap() > 0);

    let gen: Value = serde_json::from_str(&dispatch_wasm_json(
        &json!({ "action": "genealogy", "pid": "6399", "state": ["3", "1000000000000000000", "0"], "limits": "l0" })
            .to_string(),
    ))
    .expect("genealogy json");
    assert_eq!(gen["ok"], true);
    assert_eq!(gen["report"]["exact_age"], "333333333333333334");

    let inv: Value = serde_json::from_str(&dispatch_wasm_json(
        &json!({
            "action": "inverse_hier",
            "p0": "1",
            "count": 500,
            "max_timer": 16,
            "pairs": [
                [[2, 3, 0, 0], [0, 12, null, null]],
                [[3, 5, 0, 0], [0, 40, null, null]],
                [[5, 2, 0, 0], [0, 64, null, null]]
            ]
        })
        .to_string(),
    ))
    .expect("inverse json");
    assert_eq!(inv["ok"], true);
    assert_eq!(inv["report"]["found"], true);

    let cmp: Value = serde_json::from_str(&dispatch_wasm_json(
        &json!({ "action": "compile_tipl", "source": "CALL (0) { (1) -> () }", "limits": "canonical", "reduce_l1": true })
            .to_string(),
    ))
    .expect("compile json");
    assert_eq!(cmp["ok"], true);
    assert_eq!(cmp["report"]["pid"], "19");
    assert_eq!(
        cmp["report"]["l1_reduction"]["regime"],
        "IdempotentPreGuard"
    );
}
