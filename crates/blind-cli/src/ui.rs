use crate::ui_lab::{
    api_compile_tipl, api_genealogy, api_inverse_hier, api_macro_pyramid, api_query_programs,
    api_specimens, LAB_JS,
};
use crate::ui_studio::{
    api_circuit, api_ehrhart, api_health, api_its, api_past_age, api_phase_atlas, api_prime_sieve,
    api_prove, STUDIO_CSS, STUDIO_HTML, STUDIO_JS,
};
use crate::ui_table::{
    api_bb_decide, api_circuit_certify, api_past_tree, api_table_cell, api_table_window, TABLE_CSS,
    TABLE_JS,
};
use crate::{format_ops_json, hex16, json_esc, leaf_from_pid, synth_nat_core, synth_signed_core};
use blind_bigint::Nat;
use blind_codec::Limits;
use blind_core::{d0::*, Pool, PoolConfig};
use blind_store::DiskStore;
use clap::Args;
use std::io::{self, BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::time::Duration;

const JCT: &str = "application/json; charset=utf-8";
type R<T> = Result<T, String>;
type Resp = (u16, &'static str, &'static str, String);

#[derive(Args)]
pub struct UiArgs {
    #[arg(long, default_value_t = 8787)]
    port: u16,
    #[arg(long)]
    db: Option<PathBuf>,
}

fn se(e: impl std::fmt::Display) -> String {
    e.to_string()
}
fn chk(ok: bool, m: &str) -> R<()> {
    ok.then_some(()).ok_or_else(|| m.into())
}

pub fn run_ui(args: UiArgs) -> R<()> {
    let ln = TcpListener::bind(("127.0.0.1", args.port)).map_err(se)?;
    println!("LISTENING http://{}", ln.local_addr().map_err(se)?);
    let _ = io::stdout().flush();
    let mut pool = Pool::new(PoolConfig::default());
    if let Some(p) = &args.db {
        let st = DiskStore::open(p).map_err(se)?;
        st.load_into_pool(&mut pool).map_err(se)?;
    }
    for mut s in ln.incoming().flatten() {
        let (c, m, ct, b) = dispatch(&s, args.db.as_deref(), &mut pool).unwrap_or_else(|e| {
            (
                400,
                "Bad Request",
                JCT,
                format!(r#"{{"ok":false,"error":"{}"}}"#, json_esc(&e)),
            )
        });
        let h = format!("HTTP/1.1 {c} {m}\r\nContent-Type: {ct}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n", b.len());
        let _ = s.write_all(h.as_bytes());
        let _ = s.write_all(b.as_bytes());
    }
    Ok(())
}

fn dispatch(s: &TcpStream, db: Option<&Path>, pool: &mut Pool) -> R<Resp> {
    let (m, p, b) = read_http(s)?;
    let ht = "text/html; charset=utf-8";
    let ct_css = "text/css; charset=utf-8";
    let ct_js = "application/javascript; charset=utf-8";
    let ct_tjs = "text/javascript; charset=utf-8";
    let m405 = r#"{"ok":false,"error":"method not allowed"}"#.into();
    Ok(match (m.as_str(), p.as_str()) {
        ("GET", "/" | "/index.html") => (200, "OK", ht, STUDIO_HTML.into()),
        ("GET", "/ui_studio.css") => (200, "OK", ct_css, STUDIO_CSS.into()),
        ("GET", "/ui_studio.js") => (200, "OK", ct_js, STUDIO_JS.into()),
        ("GET", "/ui_table.css") => (200, "OK", ct_css, TABLE_CSS.into()),
        ("GET", "/ui_table.js") => (200, "OK", ct_tjs, TABLE_JS.into()),
        ("GET", "/ui_lab.js") => (200, "OK", ct_tjs, LAB_JS.into()),
        ("GET", "/api/health") => (200, "OK", JCT, api_health()),
        ("GET", "/api/specimens") => (200, "OK", JCT, api_specimens()?),
        ("POST", "/api/macro-pyramid") => (200, "OK", JCT, api_macro_pyramid(&b)?),
        ("POST", "/api/query-programs") => (200, "OK", JCT, api_query_programs(&b)?),
        ("POST", "/api/genealogy") => (200, "OK", JCT, api_genealogy(&b)?),
        ("POST", "/api/inverse-hier") => (200, "OK", JCT, api_inverse_hier(&b)?),
        ("POST", "/api/compile-tipl") => (200, "OK", JCT, api_compile_tipl(&b)?),
        ("POST", "/api/prime-sieve") => (200, "OK", JCT, api_prime_sieve(&b)?),
        ("POST", "/api/prove") => (200, "OK", JCT, api_prove(pool, &b)?),
        ("POST", "/api/its") => (200, "OK", JCT, api_its(&b)?),
        ("POST", "/api/circuit") => (200, "OK", JCT, api_circuit(&b)?),
        ("POST", "/api/ehrhart") => (200, "OK", JCT, api_ehrhart(&b)?),
        ("POST", "/api/past_age") => (200, "OK", JCT, api_past_age(&b)?),
        ("POST", "/api/phase_atlas") => (200, "OK", JCT, api_phase_atlas(&b)?),
        ("POST", "/api/table-window") => (200, "OK", JCT, api_table_window(&b)?),
        ("POST", "/api/table-cell") => (200, "OK", JCT, api_table_cell(&b)?),
        ("POST", "/api/past_tree") => (200, "OK", JCT, api_past_tree(&b)?),
        ("POST", "/api/bb-decide") => (200, "OK", JCT, api_bb_decide(&b)?),
        ("POST", "/api/circuit-certify") => (200, "OK", JCT, api_circuit_certify(&b)?),
        ("POST", "/api/synth-matrix") => (200, "OK", JCT, api_synth(&b, false)?),
        ("POST", "/api/synth-signed") => (200, "OK", JCT, api_synth(&b, true)?),
        ("POST", "/api/synth-leaf") => (200, "OK", JCT, api_synth_leaf(&b)?),
        ("POST", "/api/reverse-lookup") => (200, "OK", JCT, api_reverse(db, pool, &b)?),
        ("GET" | "POST", _) => (
            404,
            "Not Found",
            JCT,
            r#"{"ok":false,"error":"not found"}"#.into(),
        ),
        _ => (405, "Method Not Allowed", JCT, m405),
    })
}

fn read_http(s: &TcpStream) -> R<(String, String, Vec<u8>)> {
    let _ = s.set_read_timeout(Some(Duration::from_secs(5)));
    let (mut r, mut line) = (BufReader::new(s), String::new());
    chk(r.read_line(&mut line).map_err(se)? > 0, "empty request")?;
    let mut rq = line.split_whitespace();
    let m = rq.next().ok_or("missing method")?.to_string();
    let rp = rq.next().ok_or("missing path")?;
    let p = rp.split('?').next().unwrap_or(rp).to_string();
    let (mut cl, mut hb) = (None::<usize>, line.len());
    loop {
        line.clear();
        let n = r.read_line(&mut line).map_err(se)?;
        hb += n;
        chk(n > 0 && hb <= 65_536, "bad or oversized headers")?;
        let t = line.trim();
        if t.is_empty() {
            break;
        }
        let (k, v) = t.split_once(':').unwrap_or(("", ""));
        let kt = k.trim();
        if kt.eq_ignore_ascii_case("transfer-encoding") {
            chk(!v.to_ascii_lowercase().contains("chunked"), "chunked")?;
        }
        if kt.eq_ignore_ascii_case("content-length") {
            let n: usize = v.trim().parse().map_err(|_| "bad Content-Length")?;
            let ok = cl.is_none_or(|x| x == n) && n <= 1_048_576;
            chk(ok, "bad Content-Length")?;
            cl = Some(n);
        }
    }
    let mut body = vec![0u8; cl.unwrap_or(0)];
    r.read_exact(&mut body).map_err(|_| "truncated body")?;
    Ok((m, p, body))
}

fn syn_json(s: &MatrixSynthesis, wk: &str, mh: Option<[u8; 16]>, pv: Option<bool>) -> String {
    let l = if mh.is_some() { "d0" } else { "l0" };
    let mh = mh.map_or("null".into(), |h| format!(r#""{}""#, hex16(&h)));
    let pv = pv.map_or("null".into(), |b| b.to_string());
    let (ops, pid, w) = (format_ops_json(&s.ops), &s.pid, s.width);
    let (aux, ix) = (s.auxiliaries, &s.indexmap);
    format!(
        r#""pid":"{pid}","{wk}":{w},"auxiliaries":{aux},"indexmap":{ix:?},"limits":"{l}","ops":[{ops}],"matrix_hash":{mh},"proved":{pv}"#
    )
}

fn api_synth(body: &[u8], signed: bool) -> R<String> {
    let j = J::parse(body)?;
    let mo = match j.f("max_ops") {
        Some(J::N) | None => None,
        Some(v) => Some(v.s()?.parse().map_err(se)?),
    };
    let m = j.f("matrix").ok_or("missing matrix")?;
    let ca = matches!(j.f("canonical"), Some(J::B(true)));
    let (s, mh, _, pv, _, _) = if signed {
        let (n, d) = parse_mat(m, |x| x.s()?.parse().map_err(se))?;
        synth_signed_core(n, &d, ca, mo)?
    } else {
        let (n, d) = parse_mat(m, |x| Nat::from_decimal_str(x.s()?))?;
        synth_nat_core(n, d, matches!(j.f("shortest"), Some(J::B(true))), ca, mo)?
    };
    Ok(format!("{{{}}}", syn_json(&s, "width", mh, pv)))
}

fn api_synth_leaf(body: &[u8]) -> R<String> {
    use LeafNode::{Branch as B, Leaf as L};
    let j = J::parse(body)?;
    let lm = match (j.f("expr"), j.f("pid")) {
        (Some(J::S(e)), _) => parse_leaf_matrix(e).map_err(se)?,
        (_, Some(J::S(p))) => {
            let d0 = matches!(j.f("d0"), Some(J::B(true)));
            leaf_from_pid(
                &Nat::from_decimal_str(p)?,
                &if d0 { Limits::d0() } else { Limits::default() },
            )?
        }
        _ => return Err("missing expr or pid".into()),
    };
    let syn = synthesize_leaf_matrix(&lm, None).map_err(se)?;
    let mut ns = Vec::with_capacity(lm.nodes.len());
    for (id, node) in lm.nodes.iter().enumerate() {
        if let L { mat_hash: h, mat } = node {
            let (mh, mm) = (hex16(&h.0), fmt_mat(mat));
            ns.push(format!(
                r#"{{"id":{id},"kind":"leaf","matrix_hash":"{mh}","matrix":{mm}}}"#
            ));
        } else if let B {
            var: v,
            if_zero: z,
            if_pos: p,
        } = node
        {
            ns.push(format!(
                r#"{{"id":{id},"kind":"branch","var":{v},"if_zero":{z},"if_pos":{p}}}"#
            ));
        }
    }
    let (h, nj) = (hex16(&lm.hash.0), ns.join(","));
    let ef = json_esc(&format_leaf_matrix(&lm));
    let sj = syn_json(&syn, "synth_width", Some(lm.hash.0), Some(true));
    let (w, r, nc) = (lm.width, lm.root, lm.nodes.len());
    Ok(format!(
        r#"{{"width":{w},"root":{r},"node_count":{nc},"hash_hex":"{h}","formatted":"{ef}","robdd":{{"width":{w},"root":{r},"hash_hex":"{h}","nodes":[{nj}]}},{sj}}}"#
    ))
}

fn api_reverse(db: Option<&Path>, pool: &mut Pool, body: &[u8]) -> R<String> {
    let j = J::parse(body)?;
    let k = j.f("kind").and_then(|v| v.s().ok()).unwrap_or("auto");
    let b = parse_hex16(j.f("hash_hex").ok_or("missing hash_hex")?.s()?)?;
    let pm = pool.lookup_matrix_pid(&MatrixHash(b));
    let pl = pool.lookup_leaf_matrix_pid(&LeafMatrixHash(b));
    let pid = match k {
        "matrix" => pm,
        "leaf" => pl,
        "auto" => pm.or(pl),
        _ => return Err("bad kind".into()),
    };
    let pj = pid.map_or("null".into(), |n| format!(r#""{n}""#));
    let hx = hex16(&b);
    let (dc, fd) = (db.is_some(), pid.is_some());
    Ok(format!(
        r#"{{"db_configured":{dc},"found":{fd},"kind":"{k}","hash_hex":"{hx}","pid":{pj}}}"#
    ))
}

fn fmt_mat(m: &NatMatrix) -> String {
    let mut rows = Vec::with_capacity(m.rows);
    for r in 0..m.rows {
        let cs: Vec<_> = (0..m.cols).map(|c| m.get(r, c).to_string()).collect();
        rows.push(format!("[{}]", cs.join(",")));
    }
    format!("[{}]", rows.join(","))
}

fn parse_mat<T>(v: &J, mut f: impl FnMut(&J) -> R<T>) -> R<(usize, Vec<T>)> {
    let rows = v.arr()?;
    let n = rows.len();
    chk((1..=16).contains(&n), "dim 1..=16")?;
    let mut d = Vec::with_capacity(n * n);
    for r in rows {
        let cs = r.arr()?;
        chk(cs.len() == n, "not square")?;
        for c in cs {
            d.push(f(c)?);
        }
    }
    Ok((n, d))
}

fn parse_hex16(s: &str) -> R<[u8; 16]> {
    let s = s.trim();
    chk(s.len() == 32 && s.is_ascii(), "expected 32 hex chars")?;
    let mut o = [0u8; 16];
    for (i, b) in o.iter_mut().enumerate() {
        *b = u8::from_str_radix(&s[i * 2..i * 2 + 2], 16).map_err(|_| "bad hex")?;
    }
    Ok(o)
}

enum J {
    N,
    B(bool),
    S(String),
    A(Vec<J>),
    O(Vec<(String, J)>),
}
impl J {
    fn parse(b: &[u8]) -> R<J> {
        let s = std::str::from_utf8(b).map_err(|_| "utf8")?.as_bytes();
        let mut i = 0;
        let v = jval(s, &mut i)?;
        chk(ws(s, &mut i).is_none() && matches!(v, J::O(_)), "json obj")?;
        Ok(v)
    }
    fn f(&self, k: &str) -> Option<&J> {
        let J::O(m) = self else { return None };
        m.iter().rev().find(|(x, _)| x == k).map(|(_, v)| v)
    }
    fn arr(&self) -> R<&[J]> {
        let J::A(a) = self else {
            return Err("arr".into());
        };
        Ok(a)
    }
    fn s(&self) -> R<&str> {
        let J::S(s) = self else {
            return Err("str".into());
        };
        Ok(s)
    }
}

fn ws(b: &[u8], i: &mut usize) -> Option<u8> {
    while *i < b.len() && b[*i].is_ascii_whitespace() {
        *i += 1;
    }
    b.get(*i).copied()
}
fn jlist<T>(b: &[u8], i: &mut usize, end: u8, f: fn(&[u8], &mut usize) -> R<T>) -> R<Vec<T>> {
    *i += 1;
    let mut out = Vec::new();
    while ws(b, i) != Some(end) {
        if !out.is_empty() {
            chk(ws(b, i) == Some(b','), "','")?;
            *i += 1;
        }
        out.push(f(b, i)?);
    }
    chk(ws(b, i) == Some(end), "bad json")?;
    *i += 1;
    Ok(out)
}
fn jkv(b: &[u8], i: &mut usize) -> R<(String, J)> {
    chk(ws(b, i) == Some(b'"'), "key")?;
    let k = jstr(b, i)?;
    chk(ws(b, i) == Some(b':'), "':'")?;
    *i += 1;
    Ok((k, jval(b, i)?))
}
fn jval(b: &[u8], i: &mut usize) -> R<J> {
    match ws(b, i).ok_or("EOF")? {
        b'{' => jlist(b, i, b'}', jkv).map(J::O),
        b'[' => jlist(b, i, b']', jval).map(J::A),
        b'"' => jstr(b, i).map(J::S),
        b't' | b'f' | b'n' => {
            let (t, v): (&[u8], J) = match b[*i] {
                b't' => (b"true", J::B(true)),
                b'f' => (b"false", J::B(false)),
                _ => (b"null", J::N),
            };
            chk(b[*i..].starts_with(t), "bad literal")?;
            *i += t.len();
            Ok(v)
        }
        b'-' | b'0'..=b'9' => {
            let s = *i;
            *i += usize::from(b[*i] == b'-');
            let d0 = *i;
            while *i < b.len() && b[*i].is_ascii_digit() {
                *i += 1;
            }
            chk(*i > d0, "num")?;
            Ok(J::S(std::str::from_utf8(&b[s..*i]).unwrap().into()))
        }
        _ => Err("bad json".into()),
    }
}
fn jstr(b: &[u8], i: &mut usize) -> R<String> {
    *i += 1;
    let mut o = Vec::new();
    while let Some(&c) = b.get(*i) {
        *i += 1;
        match c {
            b'"' => return String::from_utf8(o).map_err(|_| "utf8".into()),
            b'\\' => match *b.get(*i).ok_or("EOF")? {
                b'u' => {
                    let sl = b.get(*i + 1..*i + 5).ok_or("u")?;
                    let h = std::str::from_utf8(sl).map_err(|_| "u")?;
                    *i += 5;
                    let ch =
                        char::from_u32(u32::from_str_radix(h, 16).map_err(|_| "u")?).ok_or("cp")?;
                    o.extend_from_slice(ch.encode_utf8(&mut [0; 4]).as_bytes());
                }
                e => {
                    *i += 1;
                    let p = br#""\/nrtbf"#.iter().position(|&x| x == e).ok_or("esc")?;
                    o.push(b"\"\\/\n\r\t\x08\x0c"[p]);
                }
            },
            0..=0x1f => return Err("ctrl".into()),
            _ => o.push(c),
        }
    }
    Err("unterminated".into())
}
