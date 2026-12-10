//! Wave 26 Part 2 integration tests: Zero-Extra-Dep JSON-RPC 2.0 stdio MCP server (`blind mcp`)
//! and Wave 25 `blind search-seq` CLI subcommand.

use serde_json::{json, Value};
use std::io::{BufRead, BufReader, Write};
use std::process::{Command, Stdio};

fn blind_bin() -> &'static str {
    env!("CARGO_BIN_EXE_blind")
}

fn send_rpc(
    stdin: &mut impl Write,
    stdout: &mut BufReader<impl std::io::Read>,
    msg: &Value,
) -> Value {
    writeln!(stdin, "{msg}").expect("write jsonrpc");
    stdin.flush().expect("flush");
    let mut line = String::new();
    let n = stdout.read_line(&mut line).expect("read jsonrpc");
    assert!(n > 0, "unexpected EOF from blind mcp");
    serde_json::from_str(line.trim()).expect("valid jsonrpc response")
}

fn extract_tool_payload(resp: &Value) -> Value {
    assert_eq!(resp["jsonrpc"], "2.0");
    assert!(resp.get("error").is_none(), "unexpected rpc error: {resp}");
    let result = &resp["result"];
    assert_eq!(result["isError"], false, "tool returned error: {result}");
    let text = result["content"][0]["text"]
        .as_str()
        .expect("content[0].text string");
    serde_json::from_str(text).expect("tool json payload")
}

#[test]
fn mcp_stdio_roundtrip_all_six_tools_and_wal_persistence() {
    let unique = format!(
        "blind_wave26_mcp_{}_{}.sqlite",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .expect("time")
            .as_nanos()
    );
    let db_path = std::env::temp_dir().join(unique);
    let _ = std::fs::remove_file(&db_path);

    let mut child = Command::new(blind_bin())
        .arg("mcp")
        .arg("--db")
        .arg(&db_path)
        .arg("--max-ram-mb")
        .arg("64")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn blind mcp");

    let mut stdin = child.stdin.take().expect("stdin");
    let mut stdout = BufReader::new(child.stdout.take().expect("stdout"));

    // 1. initialize
    let init = send_rpc(
        &mut stdin,
        &mut stdout,
        &json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": { "protocolVersion": "2024-11-05", "capabilities": {}, "clientInfo": { "name": "test", "version": "1" } }
        }),
    );
    assert_eq!(init["id"], 1);
    assert_eq!(init["result"]["serverInfo"]["name"], "blind");
    assert!(init["result"]["capabilities"]["tools"].is_object());

    // 2. notifications/initialized (notification: no id -> must NOT produce a response)
    writeln!(
        stdin,
        "{}",
        json!({ "jsonrpc": "2.0", "method": "notifications/initialized" })
    )
    .expect("write notification");
    stdin.flush().expect("flush");

    // 3. ping (proves notification emitted no stray output)
    let ping = send_rpc(
        &mut stdin,
        &mut stdout,
        &json!({ "jsonrpc": "2.0", "id": 2, "method": "ping" }),
    );
    assert_eq!(ping["id"], 2);
    assert_eq!(ping["result"], json!({}));

    // 4. tools/list -> all 6 tools present
    let list = send_rpc(
        &mut stdin,
        &mut stdout,
        &json!({ "jsonrpc": "2.0", "id": 3, "method": "tools/list" }),
    );
    let tools = list["result"]["tools"].as_array().expect("tools array");
    let names: Vec<&str> = tools.iter().filter_map(|t| t["name"].as_str()).collect();
    for expected in [
        "blind_evaluate",
        "blind_first_zero",
        "blind_inspect",
        "blind_search_sequence",
        "blind_census",
        "blind_synth_matrix",
    ] {
        assert!(names.contains(&expected), "missing MCP tool {expected}");
    }

    // 5. blind_synth_matrix (Fibonacci [[1,1],[1,0]])
    let synth = extract_tool_payload(&send_rpc(
        &mut stdin,
        &mut stdout,
        &json!({
            "jsonrpc": "2.0",
            "id": 4,
            "method": "tools/call",
            "params": {
                "name": "blind_synth_matrix",
                "arguments": { "matrix": "[[1,1],[1,0]]" }
            }
        }),
    ));
    let fib_pid = synth["pid"].as_str().expect("fib pid").to_string();
    let idx0 = synth["indexmap"][0].as_u64().expect("idx0") as usize;
    let idx1 = synth["indexmap"][1].as_u64().expect("idx1") as usize;
    let fib_width = synth["width"].as_u64().expect("width") as usize;
    assert!(synth["matrix_hash"].is_string());
    assert!(fib_width >= 2);

    // 6. blind_evaluate on synthesized Fibonacci PID: 10 steps from [1, 0] -> F_11 = 89, F_10 = 55
    let mut fib_in = vec!["0".to_string(); fib_width];
    fib_in[idx0] = "1".to_string();
    let eval_small = extract_tool_payload(&send_rpc(
        &mut stdin,
        &mut stdout,
        &json!({
            "jsonrpc": "2.0",
            "id": 5,
            "method": "tools/call",
            "params": {
                "name": "blind_evaluate",
                "arguments": { "pid": fib_pid, "d0": true, "input": fib_in, "steps": "10" }
            }
        }),
    ));
    assert_eq!(eval_small["values"][idx0], "89");
    assert_eq!(eval_small["values"][idx1], "55");

    // Verify `max_digits` bounded truncation on large Fibonacci step (step 500 > 100 digits)
    let eval_big = extract_tool_payload(&send_rpc(
        &mut stdin,
        &mut stdout,
        &json!({
            "jsonrpc": "2.0",
            "id": 6,
            "method": "tools/call",
            "params": {
                "name": "blind_evaluate",
                "arguments": { "pid": fib_pid, "d0": true, "input": fib_in, "steps": "500", "max_digits": 24 }
            }
        }),
    ));
    assert_eq!(eval_big["values"][idx0]["truncated"], true);

    // 7. blind_first_zero
    let fz = extract_tool_payload(&send_rpc(
        &mut stdin,
        &mut stdout,
        &json!({
            "jsonrpc": "2.0",
            "id": 7,
            "method": "tools/call",
            "params": {
                "name": "blind_first_zero",
                "arguments": { "pid": fib_pid, "d0": true, "input": ["1", "1"], "steps": "20", "stop": 0 }
            }
        }),
    ));
    assert!(matches!(
        fz["first_zero"]["kind"].as_str(),
        Some("found" | "up_to" | "never")
    ));

    // 8. blind_inspect
    let insp = extract_tool_payload(&send_rpc(
        &mut stdin,
        &mut stdout,
        &json!({
            "jsonrpc": "2.0",
            "id": 8,
            "method": "tools/call",
            "params": {
                "name": "blind_inspect",
                "arguments": { "pid": fib_pid, "d0": true }
            }
        }),
    ));
    assert_eq!(insp["pid"], fib_pid);
    assert!(insp["ir_hash"].as_str().unwrap().len() == 32);
    assert!(insp["engine_class"].as_str().is_some());
    assert!(insp["canonical_pid"].as_str().is_some());
    assert!(insp["minimal_sublanguage"].as_str().is_some());
    assert!(insp["components"].as_array().is_some());
    assert!(insp["solver_recipe"].as_array().is_some());

    // 9. blind_search_sequence (orbit + pagination)
    let search = extract_tool_payload(&send_rpc(
        &mut stdin,
        &mut stdout,
        &json!({
            "jsonrpc": "2.0",
            "id": 9,
            "method": "tools/call",
            "params": {
                "name": "blind_search_sequence",
                "arguments": {
                    "l0": true,
                    "start": "1",
                    "count": 400,
                    "seed": ["1", "1"],
                    "prefix": [],
                    "limit": 3,
                    "offset": 1
                }
            }
        }),
    ));
    assert_eq!(search["total_indexed_pids"], 400);
    assert!(search["total_clusters"].as_u64().unwrap() < 400);
    assert_eq!(search["limit"], 3);
    assert_eq!(search["offset"], 1);
    assert!(search["matches"].as_array().unwrap().len() <= 3);

    // 10. blind_census (bounded + paginated)
    let census = extract_tool_payload(&send_rpc(
        &mut stdin,
        &mut stdout,
        &json!({
            "jsonrpc": "2.0",
            "id": 10,
            "method": "tools/call",
            "params": {
                "name": "blind_census",
                "arguments": { "l0": true, "start": "1", "count": 200, "limit": 5, "offset": 0 }
            }
        }),
    ));
    assert_eq!(census["count"], 200);
    assert_eq!(census["total_decoded"], 200);
    assert!(census["classes"].as_array().unwrap().len() <= 5);

    // 11. JSON-RPC error cases: unknown method (-32601), unknown tool (-32602), parse error (-32700)
    let err_method = send_rpc(
        &mut stdin,
        &mut stdout,
        &json!({ "jsonrpc": "2.0", "id": 11, "method": "no/such/method" }),
    );
    assert_eq!(err_method["error"]["code"], -32601);

    let err_tool = send_rpc(
        &mut stdin,
        &mut stdout,
        &json!({
            "jsonrpc": "2.0",
            "id": 12,
            "method": "tools/call",
            "params": { "name": "nonexistent_tool", "arguments": {} }
        }),
    );
    assert_eq!(err_tool["error"]["code"], -32602);

    writeln!(stdin, "{{not valid json").expect("write bad json");
    stdin.flush().expect("flush");
    let mut bad_line = String::new();
    stdout.read_line(&mut bad_line).expect("read parse error");
    let err_parse: Value = serde_json::from_str(bad_line.trim()).expect("parse error json");
    assert_eq!(err_parse["error"]["code"], -32700);

    // Close stdin cleanly so `blind mcp` flushes WAL v5 cache and exits 0.
    drop(stdin);
    let status = child.wait().expect("wait child");
    assert!(status.success(), "blind mcp exited with {status}");
    assert!(db_path.exists(), "WAL v5 cache file should be created");
    for suffix in ["", "-wal", "-shm"] {
        let mut p = db_path.as_os_str().to_os_string();
        p.push(suffix);
        let _ = std::fs::remove_file(p);
    }
}

#[test]
fn cli_search_seq_orbit_and_io_json() {
    let out_orbit = Command::new(blind_bin())
        .args([
            "search-seq",
            "--l0",
            "--start",
            "1",
            "--count",
            "400",
            "--seed",
            "1,1",
            "--var",
            "0",
            "--prefix",
            "",
            "--limit",
            "5",
            "--json",
        ])
        .output()
        .expect("run blind search-seq orbit");
    assert!(
        out_orbit.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out_orbit.stderr)
    );
    let j: Value = serde_json::from_slice(&out_orbit.stdout).expect("valid orbit json");
    assert_eq!(j["mode"], "orbit");
    assert_eq!(j["total_indexed_pids"], 400);
    assert!(j["total_clusters"].as_u64().unwrap() < 400);
    assert!(!j["next_predictions"].as_array().unwrap().is_empty());

    let out_io = Command::new(blind_bin())
        .args([
            "search-seq",
            "--l0",
            "--start",
            "1",
            "--count",
            "400",
            "--io",
            "1->1",
            "--probe",
            "2,3",
            "--limit",
            "5",
            "--json",
        ])
        .output()
        .expect("run blind search-seq io");
    assert!(
        out_io.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out_io.stderr)
    );
    let j_io: Value = serde_json::from_slice(&out_io.stdout).expect("valid io json");
    assert_eq!(j_io["mode"], "io");
    assert!(j_io["matching_clusters"].as_u64().unwrap() > 0);
    assert!(!j_io["probe_predictions"].as_array().unwrap().is_empty());
}
