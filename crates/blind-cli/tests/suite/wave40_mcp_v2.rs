//! Wave 40 Track A integration tests: MCP v2 Resources (`resources/list`, `resources/read`)
//! and 4 AI-Native Research Tools (`blind_compile_xd`, `blind_conjecture_check`,
//! `blind_hunt_frontier`, `blind_export_formal`) over stdio JSON-RPC 2.0.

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

    fn call_tool_err(&mut self, name: &str, arguments: Value) -> String {
        let resp = self.rpc(
            "tools/call",
            json!({ "name": name, "arguments": arguments }),
        );
        let res = &resp["result"];
        assert_eq!(
            res["isError"], true,
            "expected isError=true for {name}: {res}"
        );
        let payload: Value =
            serde_json::from_str(res["content"][0]["text"].as_str().expect("text"))
                .expect("err json");
        payload["error"].as_str().expect("error string").to_string()
    }

    fn finish(self) {
        drop(self.stdin);
        let mut child = self.child;
        let status = child.wait().expect("wait blind mcp");
        assert!(status.success(), "blind mcp exited with {status}");
    }
}

#[test]
fn mcp_v2_resources_and_13_tools_contract() {
    let mut mcp = McpSession::spawn();

    // 1. initialize declares tools + resources capabilities
    let init = mcp.rpc(
        "initialize",
        json!({ "protocolVersion": "2024-11-05", "capabilities": {}, "clientInfo": { "name": "w40", "version": "1" } }),
    );
    assert_eq!(init["result"]["protocolVersion"], "2024-11-05");
    assert!(init["result"]["capabilities"]["tools"].is_object());
    assert!(init["result"]["capabilities"]["resources"].is_object());

    // 2. resources/list -> exact 5 URIs
    let rlist = mcp.rpc("resources/list", json!({}));
    let uris: Vec<&str> = rlist["result"]["resources"]
        .as_array()
        .expect("resources")
        .iter()
        .filter_map(|r| r["uri"].as_str())
        .collect();
    assert_eq!(
        uris,
        vec![
            "blind://guide/ai_researcher",
            "blind://grammar/xd",
            "blind://catalog/atoms_top15",
            "blind://catalog/open_cryptids",
            "blind://cryptids/open_pack",
        ]
    );

    // 3. resources/read -> all 4 valid + unknown URI -> -32602
    let guide = mcp.rpc(
        "resources/read",
        json!({ "uri": "blind://guide/ai_researcher" }),
    );
    assert_eq!(guide["result"]["contents"][0]["mimeType"], "text/markdown");
    let gtxt = guide["result"]["contents"][0]["text"].as_str().unwrap();
    assert!(gtxt.contains("blind_conjecture_check") && gtxt.contains("blind_hunt_frontier"));

    let grammar = mcp.rpc("resources/read", json!({ "uri": "blind://grammar/xd" }));
    assert_eq!(
        grammar["result"]["contents"][0]["mimeType"],
        "text/markdown"
    );
    assert!(grammar["result"]["contents"][0]["text"]
        .as_str()
        .unwrap()
        .contains("CALL"));

    let atoms_r = mcp.rpc(
        "resources/read",
        json!({ "uri": "blind://catalog/atoms_top15" }),
    );
    assert_eq!(
        atoms_r["result"]["contents"][0]["mimeType"],
        "application/json"
    );
    let atoms_j: Value =
        serde_json::from_str(atoms_r["result"]["contents"][0]["text"].as_str().unwrap()).unwrap();
    assert_eq!(atoms_j["top_15_atoms"].as_array().unwrap().len(), 15);
    let mol_pids: Vec<&str> = atoms_j["nonlinear_chemistry_molecules"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|m| m["pid"].as_str())
        .collect();
    assert_eq!(mol_pids.len(), 7);
    for exp in [
        "8",
        "2576",
        "1322934",
        "22557103",
        "206303292823069",
        "4710139446108747",
        "10150205800709887758982029692211129",
    ] {
        assert!(mol_pids.contains(&exp), "missing molecule PID {exp}");
    }

    let cryp_r = mcp.rpc(
        "resources/read",
        json!({ "uri": "blind://catalog/open_cryptids" }),
    );
    assert_eq!(
        cryp_r["result"]["contents"][0]["mimeType"],
        "application/json"
    );
    let cryp_j: Value =
        serde_json::from_str(cryp_r["result"]["contents"][0]["text"].as_str().unwrap()).unwrap();
    let cpids: Vec<&str> = cryp_j["cryptids"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|c| c["pid"].as_str())
        .collect();
    assert_eq!(cpids.len(), 10);
    for exp in [
        "1223239", "1741759", "1908943", "3342217", "6686005", "7354737", "7354741", "7900273",
        "9451340", "10061672",
    ] {
        assert!(cpids.contains(&exp), "missing cryptid PID {exp}");
    }

    let pack_r = mcp.rpc(
        "resources/read",
        json!({ "uri": "blind://cryptids/open_pack" }),
    );
    assert_eq!(
        pack_r["result"]["contents"][0]["mimeType"],
        "application/json"
    );
    let pack_j: Value =
        serde_json::from_str(pack_r["result"]["contents"][0]["text"].as_str().unwrap()).unwrap();
    assert_eq!(pack_j["engine_version"], "1.6.0");
    assert_eq!(pack_j["reaudit_summary"]["v150_open_survivors"], 98);
    assert_eq!(pack_j["reaudit_summary"]["v160_closed_survivors"], 96);
    assert_eq!(pack_j["reaudit_summary"]["v160_remaining_open"], 2);
    assert_eq!(pack_j["open_challenges"].as_array().unwrap().len(), 6);

    let bad_uri = mcp.rpc("resources/read", json!({ "uri": "blind://does/not_exist" }));
    assert_eq!(bad_uri["error"]["code"], -32602);

    // 4. tools/list -> all 44 exact tool names
    let tlist = mcp.rpc("tools/list", json!({}));
    let names: Vec<&str> = tlist["result"]["tools"]
        .as_array()
        .expect("tools")
        .iter()
        .filter_map(|t| t["name"].as_str())
        .collect();
    assert_eq!(names.len(), 44);
    for exp in [
        "blind_evaluate",
        "blind_first_zero",
        "blind_inspect",
        "blind_search_sequence",
        "blind_census",
        "blind_synth_matrix",
        "blind_prove_never",
        "blind_synthesize_sequence",
        "lookup_succinct_store",
        "blind_compile_xd",
        "blind_conjecture_check",
        "blind_hunt_frontier",
        "blind_export_formal",
        "blind_verify_its",
        "blind_verify_qdq_int8",
        "blind_decide_skolem",
        "blind_synthesize_mcm_shl",
        "blind_synthesize_gf2_xor",
        "blind_build_universal_l0",
        "blind_ehrhart_hrep",
        "blind_census_depth1",
        "blind_fuse_relays",
        "blind_prime_decompose",
        "blind_hunt_prime_frontier",
        "blind_verify_multiloc_its",
        "blind_hoist_hierarchy",
        "blind_render_table_window",
        "blind_prime_atlas_search",
        "blind_certify_gf2_circuit",
        "blind_decide_bb_tm",
        "blind_past_forest",
        "blind_prune_cone",
        "blind_past_ancestor_tree",
        "blind_inverse_search_batch",
        "blind_inverse_hier",
        "blind_reduce_l1",
        "blind_past_age",
        "blind_phase_atlas",
        "blind_hier_basin_prove",
        "blind_macro_pyramid",
        "blind_query_programs",
        "blind_trace_genealogy",
        "blind_universal_cts",
        "blind_compile_tipl",
    ] {
        assert!(names.contains(&exp), "missing MCP tool {exp}");
    }

    mcp.finish();
}

#[test]
fn mcp_v2_compile_conjecture_hunt_and_formal_export() {
    let mut mcp = McpSession::spawn();

    // 1. blind_compile_xd: flat L0 + hierarchical CALL round-trips
    let d_flat = mcp.call_tool("blind_compile_xd", json!({ "pid": "1223239", "l0": true }));
    assert_eq!(d_flat["pid"], "1223239");
    assert_eq!(d_flat["width"], 3);
    assert_eq!(d_flat["depth"], 0);
    assert_eq!(d_flat["op_count"], 3);
    assert_eq!(d_flat["engine_class"], "ParametricClosedL0");
    assert_eq!(d_flat["roundtrip_ok"], true);
    assert_eq!(
        d_flat["canonical_source"],
        "x0 -> x1, x2; x2 -> x0; (x0, x1) -> x2"
    );

    let c_flat = mcp.call_tool(
        "blind_compile_xd",
        json!({ "source": d_flat["canonical_source"], "l0": true }),
    );
    assert_eq!(c_flat["pid"], "1223239");
    assert_eq!(c_flat["roundtrip_ok"], true);

    let hier_src =
        "x0 -> x1, x2\n# guarded delta\n(x1, x2) [if x3>0] -> x0; CALL (x0 -> 0) { x1 -> x2 }";
    let c_hier = mcp.call_tool("blind_compile_xd", json!({ "source": hier_src }));
    assert_eq!(c_hier["depth"], 1);
    assert_eq!(c_hier["width"], 4);
    assert_eq!(c_hier["roundtrip_ok"], true);
    let d_hier = mcp.call_tool("blind_compile_xd", json!({ "pid": c_hier["pid"] }));
    assert_eq!(d_hier["canonical_source"], c_hier["canonical_source"]);

    let c_79 = mcp.call_tool(
        "blind_compile_xd",
        json!({ "source": "x0 -> x1; CALL (x1 -> 0) { x0 -> x2; (x2, x3) -> x0 }" }),
    );
    assert_eq!(c_79["pid"], "7900273");
    assert_eq!(c_79["depth"], 1);
    assert_eq!(c_79["roundtrip_ok"], true);
    let c_xd = mcp.call_tool(
        "blind_compile_xd",
        json!({ "source": "(0||1) [1 (0||2) (2,3||0)]" }),
    );
    assert_eq!(c_xd["pid"], "7900273");

    // Proposal 4: exact homogeneous-cone dead-op / dead-branch pruning in `blind_compile_xd`
    let c_prune = mcp.call_tool(
        "blind_compile_xd",
        json!({ "source": "(1||) (2||) (0||1,2) (3||1) (1,2||4) (2,5||6)", "l0": true, "prune": true }),
    );
    assert_eq!(c_prune["op_count"], 6);
    assert_eq!(c_prune["cone_prune"]["complete"], true);
    assert_eq!(c_prune["cone_prune"]["dead_op_indices"], json!([5]));
    assert_eq!(c_prune["cone_prune"]["pruned_op_count"], 5);
    assert_eq!(
        c_prune["cone_prune"]["forced_deltas"]
            .as_array()
            .unwrap()
            .len(),
        1
    );

    // 2. blind_conjecture_check: falsification on PID 1223239 + source mode on PID 2 + cap check
    let fals = mcp.call_tool(
        "blind_conjecture_check",
        json!({ "pid": "1223239", "l0": true, "stop": 2, "box": [[1, 2], [3, 5], [1, 2]], "max_steps": 100, "expect": "always_never" }),
    );
    assert_eq!(fals["total"], 12);
    assert_eq!(fals["verdict"], "FALSIFIED");
    assert_eq!(fals["counterexample"]["input"], json!([1, 3, 1]));
    assert_eq!(fals["counterexample"]["step"], "3");
    assert!(
        fals["axioms_used"]["EuclideanDivisibility"]
            .as_u64()
            .unwrap()
            >= 1
    );

    let conf = mcp.call_tool(
        "blind_conjecture_check",
        json!({ "source": "(x0, x1) -> 0", "l0": true, "stop": 0, "box": [[5, 8], [1, 3]], "max_steps": 50, "expect": "always_never" }),
    );
    assert_eq!(conf["pid"], "2");
    assert_eq!(conf["total"], 12);
    assert_eq!(conf["halts"], 0);
    assert_eq!(conf["never_proven"], 12);
    assert_eq!(conf["undecided"], 0);
    assert_eq!(conf["verdict"], "CONFIRMED_ON_BOX");
    assert!(conf["counterexample"].is_null());
    assert_eq!(conf["axioms_used"]["FarkasDual"], 12);

    let cap_err = mcp.call_tool_err(
        "blind_conjecture_check",
        json!({ "pid": "2", "l0": true, "stop": 0, "box": [[0, 100], [0, 25]] }),
    );
    assert!(cap_err.contains("2000"), "unexpected cap err: {cap_err}");

    // 3. blind_hunt_frontier: 100k 24-bit scan
    let hunt = mcp.call_tool(
        "blind_hunt_frontier",
        json!({ "start": "8388608", "count": 100_000, "max_steps": 2000, "threads": 0 }),
    );
    assert_eq!(hunt["start"], "8388608");
    assert_eq!(hunt["count"], 100_000);
    assert!(hunt["frontier_count"].as_u64().unwrap() > 0);
    assert!(hunt["general_l0_pids"].as_array().unwrap().len() <= 100);
    assert!(hunt["general_l0_total"].is_u64());
    assert!(hunt["elapsed_ms"].as_f64().unwrap() >= 0.0);
    assert!(hunt["simd_ms"].as_f64().unwrap() >= 0.0);
    assert!(hunt["bb_winner"].is_object());
    assert!(!hunt["class_counts"].as_array().unwrap().is_empty());

    // 4. blind_export_formal: flat PID 1223239 (both) + hierarchical PID 7900273 (lean4 & both)
    let exp_flat = mcp.call_tool(
        "blind_export_formal",
        json!({ "pid": "1223239", "l0": true, "input": ["1", "3", "2"], "stop": 2, "format": "both" }),
    );
    assert_eq!(exp_flat["verified"], true);
    assert_eq!(exp_flat["axiom"], "EuclideanDivisibility");
    let lean_flat = exp_flat["lean4"].as_str().expect("flat lean4");
    assert!(
        lean_flat.contains("theorem never_zero")
            && !lean_flat.contains("axiom ")
            && !lean_flat.contains("sorry")
    );
    let smt_flat = exp_flat["smt2"].as_str().expect("flat smt2");
    assert!(smt_flat.contains("(set-logic LIA)") && smt_flat.contains("(check-sat)"));

    let exp_hier = mcp.call_tool(
        "blind_export_formal",
        json!({ "pid": "7900273", "input": ["2", "1", "3", "7"], "stop": 2, "format": "lean4" }),
    );
    assert_eq!(exp_hier["verified"], true);
    assert_eq!(exp_hier["depth"], 1);
    let lean_hier = exp_hier["lean4"].as_str().expect("hier lean4");
    assert!(lean_hier.contains("def runCall_0") && lean_hier.contains("theorem never_zero"));
    assert!(!lean_hier.contains("axiom ") && !lean_hier.contains("sorry"));
    assert!(exp_hier["smt2"].is_null());

    let exp_hier_both = mcp.call_tool(
        "blind_export_formal",
        json!({ "pid": "7900273", "input": ["2", "1", "3", "7"], "stop": 2, "format": "both" }),
    );
    assert_eq!(exp_hier_both["verified"], true);
    assert!(exp_hier_both["lean4"].is_string());
    let smt_hier = exp_hier_both["smt2"].as_str().expect("hier smt2");
    assert!(smt_hier.contains("(set-logic LIA)") && smt_hier.contains("(check-sat)"));
    assert!(exp_hier_both["smt2_note"].is_null());

    // Halting witness returns verified=false cleanly
    let exp_halt = mcp.call_tool(
        "blind_export_formal",
        json!({ "pid": "1223239", "l0": true, "input": ["1", "3", "1"], "stop": 2, "format": "both" }),
    );
    assert_eq!(exp_halt["verified"], false);
    assert!(exp_halt["lean4"].is_null() && exp_halt["smt2"].is_null());

    mcp.finish();
}
