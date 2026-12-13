//! Blind v2.4.0 (Wave 76) CLI, MCP (`39 -> 44`), and Blind Studio v5 integration tests:
//! - 5 new MCP tools: `blind_macro_pyramid`, `blind_query_programs`, `blind_trace_genealogy`,
//!   `blind_universal_cts` (+ live CTS eval & zero-axiom Lean 4.36.0 proof), `blind_compile_tipl`
//! - Live Blind Studio v5 loopback HTTP endpoints (`GET /ui_lab.js`, `GET /api/specimens`,
//!   `POST /api/macro-pyramid`, `/api/query-programs`, `/api/genealogy`, `/api/inverse-hier`,
//!   `/api/compile-tipl`)
//! - Strict static asset hygiene & line-count gates (`ui_studio.html <= 295L`, `ui_studio.js <= 550L`,
//!   `ui_lab.js <= 500L`, `ui_table.js <= 900L`, zero `innerHTML`/`outerHTML`/`document.write`,
//!   zero `http://`/`https://`).

use serde_json::{json, Value};
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::time::Duration;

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

    // 4. blind_universal_cts: 785-bit guardless L0 machine + live CTS eval + Lean 4.36.0 proof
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

fn http_request(port: u16, method: &str, path: &str, body: Option<&Value>) -> (String, String) {
    let payload = body.map(Value::to_string).unwrap_or_default();
    let req = if body.is_some() {
        format!(
            "{method} {path} HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{payload}",
            payload.len()
        )
    } else {
        format!("{method} {path} HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\nConnection: close\r\n\r\n")
    };
    let mut stream = TcpStream::connect(("127.0.0.1", port)).expect("connect studio");
    stream.set_read_timeout(Some(Duration::from_secs(10))).ok();
    stream.write_all(req.as_bytes()).expect("write http");
    stream.flush().ok();
    let mut raw = String::new();
    stream.read_to_string(&mut raw).expect("read http");
    let (head, body_s) = raw.split_once("\r\n\r\n").expect("http split");
    assert!(
        head.contains("200 OK"),
        "non-200 response for {method} {path}: {raw}"
    );
    (head.to_string(), body_s.to_string())
}

#[test]
fn studio_v5_http_endpoints_and_static_asset_hygiene() {
    // 1. Static asset hygiene & hard line-count gates
    let src_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    for (fname, max_lines) in [
        ("ui_studio.html", 295usize),
        ("ui_studio.js", 550usize),
        ("ui_lab.js", 500usize),
        ("ui_table.js", 900usize),
    ] {
        let src = std::fs::read_to_string(src_dir.join(fname)).expect("read asset");
        let lines = src.lines().count();
        assert!(
            lines <= max_lines,
            "{fname} has {lines} lines, exceeding hard gate <= {max_lines}"
        );
        let lower = src.to_ascii_lowercase();
        assert!(
            !src.contains("innerHTML"),
            "{fname} must not contain innerHTML"
        );
        assert!(
            !src.contains("outerHTML"),
            "{fname} must not contain outerHTML"
        );
        assert!(
            !src.contains("document.write"),
            "{fname} must not contain document.write"
        );
        assert!(
            !lower.contains("http://"),
            "{fname} must not contain http:// URLs"
        );
        assert!(
            !lower.contains("https://"),
            "{fname} must not contain https:// URLs"
        );
        if fname.ends_with(".js") {
            assert!(
                src.contains("\"use strict\";"),
                "{fname} must enable strict mode"
            );
        }
    }

    // 2. Live Studio v5 loopback HTTP smoke tests
    let probe = TcpListener::bind(("127.0.0.1", 0)).expect("bind ephemeral");
    let port = probe.local_addr().expect("addr").port();
    drop(probe);

    let mut child = Command::new(blind_bin())
        .args(["ui", "--port", &port.to_string()])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn blind ui");
    let mut out = BufReader::new(child.stdout.take().expect("stdout"));
    let mut ready = String::new();
    out.read_line(&mut ready).expect("read LISTENING line");
    assert!(
        ready.contains("LISTENING"),
        "unexpected ui startup: {ready}"
    );

    let (_, html) = http_request(port, "GET", "/", None);
    assert!(html.contains("STUDIO v5"));
    assert!(html.contains("data-tab=\"lab\""));
    assert!(html.contains("id=\"tab-lab\""));
    assert!(html.contains("/ui_lab.js"));

    let (_, lab_js) = http_request(port, "GET", "/ui_lab.js", None);
    assert!(lab_js.contains("\"use strict\";"));

    let (_, spec_raw) = http_request(port, "GET", "/api/specimens", None);
    let spec: Value = serde_json::from_str(&spec_raw).expect("specimens json");
    assert_eq!(spec["ok"], true);
    let sps = spec["specimens"].as_array().expect("specimens array");
    assert_eq!(sps.len(), 5);
    assert!(sps.iter().any(|s| s["pid"] == "6399"));
    assert!(sps.iter().any(|s| s["pid_bits"] == 785));

    let (_, pyr_raw) = http_request(
        port,
        "POST",
        "/api/macro-pyramid",
        Some(&json!({ "p0": "1", "total_span": 500, "num_tiles": 5 })),
    );
    let pyr: Value = serde_json::from_str(&pyr_raw).expect("pyramid json");
    assert_eq!(pyr["ok"], true);
    assert_eq!(pyr["total_scanned"], "500");

    let (_, qry_raw) = http_request(
        port,
        "POST",
        "/api/query-programs",
        Some(&json!({ "start": "1", "count": 500, "prime_only": true, "limit": 8 })),
    );
    let qry: Value = serde_json::from_str(&qry_raw).expect("query json");
    assert_eq!(qry["ok"], true);
    assert!(qry["matched_total"].as_u64().unwrap() > 0);

    let (_, gen_raw) = http_request(
        port,
        "POST",
        "/api/genealogy",
        Some(&json!({ "pid": "6399", "state": ["3", "1000000000000000000", "0"], "limits": "l0" })),
    );
    let gen: Value = serde_json::from_str(&gen_raw).expect("genealogy json");
    assert_eq!(gen["ok"], true);
    assert_eq!(gen["exact_age"], "333333333333333334");

    let (_, inv_raw) = http_request(
        port,
        "POST",
        "/api/inverse-hier",
        Some(&json!({
            "p0": "1",
            "count": 500,
            "max_timer": 16,
            "pairs": [
                [[2, 3, 0, 0], [0, 12, null, null]],
                [[3, 5, 0, 0], [0, 40, null, null]],
                [[5, 2, 0, 0], [0, 64, null, null]]
            ]
        })),
    );
    let inv: Value = serde_json::from_str(&inv_raw).expect("inverse json");
    assert_eq!(inv["ok"], true);
    assert_eq!(inv["found"], true);

    let (_, cmp_raw) = http_request(
        port,
        "POST",
        "/api/compile-tipl",
        Some(
            &json!({ "source": "CALL (0) { (1) -> () }", "limits": "canonical", "reduce_l1": true }),
        ),
    );
    let cmp: Value = serde_json::from_str(&cmp_raw).expect("compile json");
    assert_eq!(cmp["ok"], true);
    assert_eq!(cmp["pid"], "19");
    assert_eq!(cmp["l1_reduction"]["regime"], "IdempotentPreGuard");

    let _ = child.kill();
    let _ = child.wait();
}
