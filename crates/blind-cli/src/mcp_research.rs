//! Wave 40 AI-Native MCP v2 research tools (`blind_compile_xd`, `blind_conjecture_check`,
//! `blind_hunt_frontier`, `blind_export_formal`).

use blind_bigint::Nat;
use blind_codec::{decode, encode, Limits, Node, Row};
use blind_core::census::classify_region_engine;
use blind_core::hierarchy::hier_prove::region_ops_count;
use blind_core::its::{verify_its_report, ItsSpec};
use blind_core::l0::simd_census::hunt_frontier_batch_filtered;
use blind_core::proof_cert::{
    export_lean4_parametric_theorem, export_lean4_region_theorem, export_lean4_split_bundle,
    verify_proof_region_certificate, ProofAxiom,
};
use blind_core::smt2_export::export_smt2_region_theorem;
use blind_core::StopResult;
use blind_ir::lower_tree;
use serde_json::{json, Value};
use std::collections::{BTreeMap, HashMap};

use crate::mcp::{parse_limits, parse_nat_array, parse_nat_field, McpState};

const MAX_CONJECTURE_POINTS: u128 = 2_000;
const MAX_CONJECTURE_STEPS: u64 = 2_000;
const MAX_HUNT_COUNT: u64 = 2_000_000;
const MAX_HUNT_STEPS: u64 = 20_000;
const MAX_HUNT_PROBES: usize = 16;
const MAX_HUNT_LIST_CAP: usize = 100;

/// Tool JSON schemas for the 4 Wave 40 AI-native research tools.
pub(crate) fn research_tools_schema() -> Vec<Value> {
    vec![
        json!({
            "name": "blind_compile_xd",
            "description": "Bidirectional TIPL/.xd source <-> canonical pid-tree-v1 PID compiler and decompiler with round-trip verification.",
            "inputSchema": { "type": "object", "properties": {
                "source": { "type": "string" }, "pid": { "type": "string" },
                "l0": { "type": "boolean" }, "d0": { "type": "boolean" },
                "depth": { "type": "integer", "minimum": 0 }, "deltas": { "type": "integer", "minimum": 0 },
                "prune": { "type": "boolean" }
            }}
        }),
        json!({
            "name": "blind_conjecture_check",
            "description": "Exact conjecture & counterexample oracle over a bounded Cartesian input box (<= 2000 points) with formal Never proof axioms.",
            "inputSchema": { "type": "object", "properties": {
                "pid": { "type": "string" }, "source": { "type": "string" },
                "stop": { "type": "integer", "minimum": 0 },
                "box": { "type": "array", "items": { "type": "array", "items": { "type": "integer", "minimum": 0 }, "minItems": 2, "maxItems": 2 } },
                "max_steps": { "type": "integer", "minimum": 1, "maximum": 2000, "default": 200 },
                "expect": { "type": ["string", "null"], "enum": ["always_never", "always_halts", null] },
                "l0": { "type": "boolean" }, "d0": { "type": "boolean" },
                "depth": { "type": "integer", "minimum": 0 }, "deltas": { "type": "integer", "minimum": 0 }
            }, "required": ["stop", "box"] }
        }),
        json!({
            "name": "blind_hunt_frontier",
            "description": "Multithreaded AVX2 SIMD L0 frontier hunter and Busy Beaver / unproven cryptid scanner (`hunt_frontier_batch`).",
            "inputSchema": { "type": "object", "properties": {
                "start": { "type": "string", "default": "8388608" },
                "count": { "type": "integer", "minimum": 1, "maximum": 2000000, "default": 100000 },
                "probes": { "type": "array", "items": { "type": "array", "items": { "type": "integer", "minimum": 0 } } },
                "max_steps": { "type": "integer", "minimum": 1, "maximum": 20000, "default": 5000 },
                "threads": { "type": "integer", "minimum": 0, "default": 0 },
                "limit": { "type": "integer", "minimum": 1, "maximum": 100, "default": 100 },
                "offset": { "type": "integer", "minimum": 0, "default": 0 },
                "primes_only": { "type": "boolean", "default": false }
            }}
        }),
        json!({
            "name": "blind_export_formal",
            "description": "Dual-prover formal StopResult::Never exporter (zero-axiom Lean 4 + SMT-LIB2 LIA for both flat L0/D0 and hierarchical depth>=1 CALL programs, with optional parametric proofs and Comparator-style spec/proof split).",
            "inputSchema": { "type": "object", "properties": {
                "pid": { "type": "string" }, "input": { "type": "array", "items": { "type": "string" } },
                "stop": { "type": "integer", "minimum": 0 },
                "format": { "type": "string", "enum": ["lean4", "smt2", "both"], "default": "both" },
                "parametric": { "type": "boolean", "default": false },
                "split_spec": { "type": "boolean", "default": false },
                "l0": { "type": "boolean" }, "d0": { "type": "boolean" },
                "depth": { "type": "integer", "minimum": 0 }, "deltas": { "type": "integer", "minimum": 0 }
            }, "required": ["pid", "input", "stop"] }
        }),
        json!({
            "name": "blind_verify_its",
            "description": "Zero-float exact verification of Nondeterministic Integer Transition Systems (NondetIts) for Safety (Octagon, FarkasPolyhedron, ModularInvariant, bounded BFS Counterexample) and Termination (RankingTermination, FiniteStepTermination), with optional pure-LIA SMT-LIB2 and zero-axiom Lean 4.37.0 proof export.",
            "inputSchema": { "type": "object", "properties": {
                "vars": { "type": "array", "items": { "type": "string" } },
                "init": { "type": "object" },
                "rules": { "type": "array", "items": { "type": "object" } },
                "query": { "type": "object" },
                "spec": { "type": "object", "description": "Optional nested {vars, init, rules, query} specification object" },
                "smt2": { "type": "boolean", "default": false },
                "lean4": { "type": "boolean", "default": false }
            }}
        }),
    ]
}

// TIPL / .xd Formatter & Recursive-Descent Parser
fn format_row_tipl(r: &Row) -> String {
    let src = match r.sources.as_slice() {
        [a, b] => format!("(x{a}, x{b})"),
        [a] => format!("x{a}"),
        _ => "0".to_string(),
    };
    let guard = if r.guards.is_empty() {
        String::new()
    } else {
        format!(
            " [if {}]",
            r.guards
                .iter()
                .map(|g| format!("x{g}>0"))
                .collect::<Vec<_>>()
                .join(", ")
        )
    };
    let tgt = if r.targets.is_empty() {
        "0".to_string()
    } else {
        r.targets
            .iter()
            .map(|t| format!("x{t}"))
            .collect::<Vec<_>>()
            .join(", ")
    };
    format!("{src}{guard} -> {tgt}")
}

/// Format a decoded `pid-tree-v1` AST into canonical human/AI-readable TIPL syntax.
pub(crate) fn format_tipl_nodes(nodes: &[Node]) -> String {
    nodes
        .iter()
        .map(|node| match node {
            Node::Ordinary(r) => format_row_tipl(r),
            Node::Call { header, body } => {
                format!(
                    "CALL ({}) {{ {} }}",
                    format_row_tipl(header),
                    format_tipl_nodes(body)
                )
            }
        })
        .collect::<Vec<_>>()
        .join("; ")
}

fn is_ident_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || matches!(c, '_' | '$')
}

struct TiplParser {
    src: Vec<char>,
    pos: usize,
    vars: HashMap<String, u32>,
    next_var: u32,
}

impl TiplParser {
    fn new(raw: &str) -> Self {
        let cleaned: String = raw
            .lines()
            .flat_map(|l| [l.split('#').next().unwrap_or(""), "\n"])
            .collect();
        Self {
            src: cleaned.chars().collect(),
            pos: 0,
            vars: HashMap::new(),
            next_var: 0,
        }
    }
    fn peek(&self) -> Option<char> {
        self.src.get(self.pos).copied()
    }
    fn skip_hws(&mut self) {
        while matches!(self.peek(), Some(' ' | '\t' | '\r')) {
            self.pos += 1;
        }
    }
    fn skip_ws(&mut self) {
        while self.peek().is_some_and(char::is_whitespace) {
            self.pos += 1;
        }
    }
    fn skip_sep(&mut self) {
        while self.peek().is_some_and(|c| c.is_whitespace() || c == ';') {
            self.pos += 1;
        }
    }
    fn starts_with(&self, s: &str) -> bool {
        s.chars()
            .enumerate()
            .all(|(i, ch)| self.src.get(self.pos + i) == Some(&ch))
    }

    fn expect_char(&mut self, expected: char, ctx: &str) -> Result<(), String> {
        if self.peek() != Some(expected) {
            return Err(format!("expected '{expected}' {ctx} at char {}", self.pos));
        }
        self.pos += 1;
        Ok(())
    }

    fn starts_with_kw(&self, kw: &str) -> bool {
        kw.chars().enumerate().all(|(i, ch)| {
            self.src
                .get(self.pos + i)
                .is_some_and(|c| c.eq_ignore_ascii_case(&ch))
        }) && !self
            .src
            .get(self.pos + kw.len())
            .copied()
            .is_some_and(is_ident_char)
    }

    fn intern(&mut self, name: &str) -> u32 {
        if let Some(&id) = self.vars.get(name) {
            return id;
        }
        let id = self.next_var;
        self.next_var += 1;
        self.vars.insert(name.to_string(), id);
        id
    }

    fn parse_ident(&mut self, allow_numeric: bool) -> Result<String, String> {
        self.skip_hws();
        let start = self.pos;
        while self.peek().is_some_and(is_ident_char) {
            self.pos += 1;
        }
        if self.pos == start {
            return Err(format!("expected identifier at char {}", self.pos));
        }
        let tok: String = self.src[start..self.pos].iter().collect();
        if !allow_numeric && tok.chars().all(|c| c.is_ascii_digit()) {
            return Err(format!(
                "bare integer '{tok}' not allowed in arrow syntax (use x{tok})"
            ));
        }
        Ok(tok)
    }

    fn parse_block(&mut self, closing: Option<char>) -> Result<Vec<Node>, String> {
        let mut nodes = Vec::new();
        loop {
            self.skip_sep();
            match (self.peek(), closing) {
                (None, None) => break,
                (None, Some(c)) => return Err(format!("unexpected end of input, expected '{c}'")),
                (Some(ch), Some(c)) if ch == c => {
                    self.pos += 1;
                    break;
                }
                _ => nodes.push(self.parse_node()?),
            }
        }
        if nodes.is_empty() {
            return Err("program or CALL body must be non-empty".to_string());
        }
        Ok(nodes)
    }

    fn parse_node(&mut self) -> Result<Node, String> {
        self.skip_sep();
        if self.starts_with_kw("CALL") {
            return self.parse_call_arrow();
        }
        if self.peek() == Some('[') {
            self.pos += 1;
            let header = self.parse_xd_row_inner(&[' ', '\t', '\n', '\r', '(', '[', ']'])?;
            validate_call_header(&header)?;
            return Ok(Node::Call {
                header,
                body: self.parse_block(Some(']'))?,
            });
        }
        if self.peek() == Some('(') && self.is_xd_paren_row() {
            self.pos += 1;
            let row = self.parse_xd_row_inner(&[')'])?;
            self.expect_char(')', "closing .xd row")?;
            if row.sources.is_empty() || row.sources.len() > 2 {
                return Err("ordinary instruction requires 1 or 2 sources".to_string());
            }
            return Ok(Node::Ordinary(row));
        }
        Ok(Node::Ordinary(self.parse_arrow_row(false)?))
    }

    fn is_xd_paren_row(&self) -> bool {
        let (mut p, mut has_pipe) = (self.pos + 1, false);
        while let Some(&c) = self.src.get(p) {
            if c == '|' {
                has_pipe = true;
            } else if c == ')' {
                if has_pipe {
                    return true;
                }
                let mut q = p + 1;
                while matches!(self.src.get(q), Some(' ' | '\t' | '\r')) {
                    q += 1;
                }
                let arrow = self.src.get(q) == Some(&'-') && self.src.get(q + 1) == Some(&'>');
                return self.src.get(q) != Some(&'[') && !arrow;
            } else if c == '\n' {
                return false;
            }
            p += 1;
        }
        false
    }

    fn parse_xd_row_inner(&mut self, stop_chars: &[char]) -> Result<Row, String> {
        let (mut groups, mut g): ([Vec<u32>; 3], usize) = ([Vec::new(), Vec::new(), Vec::new()], 0);
        loop {
            self.skip_hws();
            match self.peek() {
                None => break,
                Some(c) if stop_chars.contains(&c) => break,
                Some('|') => {
                    self.pos += 1;
                    g += 1;
                    if g >= 3 {
                        return Err("too many '|' in .xd row".into());
                    }
                }
                Some(',') => self.pos += 1,
                Some(_) => {
                    let tok = self.parse_ident(true)?;
                    let id = self.intern(&tok);
                    if groups[g].len() >= 2 {
                        return Err("each .xd role holds at most 2 variables".into());
                    }
                    groups[g].push(id);
                }
            }
        }
        let [s, grd, t] = groups;
        let row = Row::new(s, grd, t);
        row.validate_disjoint().map_err(|e| e.to_string())?;
        Ok(row)
    }

    fn parse_call_arrow(&mut self) -> Result<Node, String> {
        self.pos += 4;
        self.skip_ws();
        let header = if self.peek() == Some('(') {
            self.pos += 1;
            self.skip_ws();
            let pipe = self.src[self.pos..]
                .iter()
                .take_while(|&&c| c != ')' && c != '{')
                .any(|&c| c == '|');
            let row = if pipe {
                self.parse_xd_row_inner(&[')'])?
            } else {
                self.parse_arrow_row(true)?
            };
            self.skip_ws();
            self.expect_char(')', "closing CALL header")?;
            row
        } else {
            self.parse_arrow_row(true)?
        };
        validate_call_header(&header)?;
        self.skip_ws();
        self.expect_char('{', "opening CALL body")?;
        Ok(Node::Call {
            header,
            body: self.parse_block(Some('}'))?,
        })
    }

    fn parse_var_group(&mut self, max_len: usize, allow_empty: bool) -> Result<Vec<u32>, String> {
        self.skip_hws();
        let (mut out, paren) = (Vec::with_capacity(max_len), self.peek() == Some('('));
        if paren {
            self.pos += 1;
            self.skip_hws();
            if allow_empty && self.peek() == Some(')') {
                self.pos += 1;
                return Ok(out);
            }
        }
        if allow_empty
            && self.peek() == Some('0')
            && !self
                .src
                .get(self.pos + 1)
                .copied()
                .is_some_and(is_ident_char)
        {
            self.pos += 1;
            if paren {
                self.skip_hws();
                self.expect_char(')', "after '0'")?;
            }
            return Ok(out);
        }
        loop {
            let name = self.parse_ident(false)?;
            if out.len() >= max_len {
                return Err(format!("too many variables (max {max_len})"));
            }
            out.push(self.intern(&name));
            self.skip_hws();
            if self.peek() == Some(',') {
                self.pos += 1;
                self.skip_hws();
                continue;
            }
            break;
        }
        if paren {
            self.skip_hws();
            self.expect_char(')', "closing variable list")?;
        }
        Ok(out)
    }

    fn parse_guards(&mut self, max_len: usize) -> Result<Vec<u32>, String> {
        let mut guards = Vec::with_capacity(max_len);
        self.skip_hws();
        if self.peek() != Some('[') {
            return Ok(guards);
        }
        self.pos += 1;
        self.skip_hws();
        if self.starts_with_kw("if") {
            self.pos += 2;
            self.skip_hws();
        }
        if self.peek() == Some(']') {
            self.pos += 1;
            return Ok(guards);
        }
        loop {
            let name = self.parse_ident(false)?;
            if guards.len() >= max_len {
                return Err(format!("too many guard variables (max {max_len})"));
            }
            guards.push(self.intern(&name));
            self.skip_hws();
            if self.peek() == Some('>') {
                self.pos += 1;
                self.skip_hws();
                self.expect_char('0', "in guard 'var>0'")?;
                self.skip_hws();
            }
            if self.peek() == Some(',') {
                self.pos += 1;
                self.skip_hws();
                continue;
            }
            if self.starts_with("&&") {
                self.pos += 2;
                self.skip_hws();
                continue;
            }
            if self.starts_with_kw("and") {
                self.pos += 3;
                self.skip_hws();
                continue;
            }
            break;
        }
        self.expect_char(']', "closing guard clause")?;
        Ok(guards)
    }

    fn parse_arrow_row(&mut self, is_call: bool) -> Result<Row, String> {
        let cap = if is_call { 1 } else { 2 };
        let (sources, guards) = (self.parse_var_group(cap, false)?, self.parse_guards(cap)?);
        self.skip_hws();
        let targets = if self.starts_with("->") {
            self.pos += 2;
            self.parse_var_group(cap, true)?
        } else if is_call {
            Vec::new()
        } else {
            return Err(format!("expected '->' at char {}", self.pos));
        };
        let row = Row::new(sources, guards, targets);
        row.validate_disjoint().map_err(|e| e.to_string())?;
        Ok(row)
    }
}

fn validate_call_header(header: &Row) -> Result<(), String> {
    if header.sources.len() != 1 || header.guards.len() > 1 || header.targets.len() > 1 {
        return Err("CALL header requires 1 timer, <=1 guard, and <=1 counter".to_string());
    }
    header.validate_disjoint().map_err(|e| e.to_string())
}

pub(crate) fn parse_tipl_source(source: &str) -> Result<Vec<Node>, String> {
    TiplParser::new(source).parse_block(None)
}

fn resolve_pid_or_source(args: &Value, lim: &Limits) -> Result<Nat, String> {
    let src_opt = args.get("source").and_then(Value::as_str);
    let has_pid = args.get("pid").is_some_and(|v| !v.is_null());
    if src_opt.is_some() && has_pid {
        return Err("provide either 'source' or 'pid', not both".into());
    }
    if let Some(src) = src_opt {
        Ok(encode(&parse_tipl_source(src)?, lim)
            .map_err(|e| e.to_string())?
            .0)
    } else if has_pid {
        parse_nat_field(args, "pid", None)
    } else {
        Err("provide either 'source' or 'pid'".into())
    }
}

// Tool 10: `blind_compile_xd`
pub(crate) fn handle_compile_xd(args: &Value) -> Result<Value, String> {
    let lim = parse_limits(args)?;
    let pid = resolve_pid_or_source(args, &lim)?;
    let canonical_nodes = decode(&pid, &lim, None).map_err(|e| e.to_string())?;
    let canonical_source = format_tipl_nodes(&canonical_nodes);
    let (re_pid, _) =
        encode(&parse_tipl_source(&canonical_source)?, &lim).map_err(|e| e.to_string())?;
    let ir = lower_tree(&canonical_nodes).map_err(|e| e.to_string())?;
    let mut out = json!({
        "pid": pid.to_decimal_string(), "width": ir.width, "depth": ir.depth,
        "op_count": region_ops_count(&ir), "engine_class": classify_region_engine(&ir).label(),
        "canonical_source": canonical_source, "roundtrip_ok": re_pid == pid,
    });
    if args.get("prune").and_then(Value::as_bool).unwrap_or(false) {
        if let Some(flat_ops) = ir.flat_ops() {
            let rep = blind_ir::prune_cone_dead_ops(flat_ops, ir.width);
            let pruned_nodes: Vec<Node> = rep
                .ops
                .iter()
                .map(|op| {
                    Node::Ordinary(Row::new(
                        op.src_slice().to_vec(),
                        op.guard_slice().to_vec(),
                        op.target_slice().to_vec(),
                    ))
                })
                .collect();
            let pruned_source = format_tipl_nodes(&pruned_nodes);
            let pruned_pid = if pruned_nodes.is_empty() {
                None
            } else {
                encode(&pruned_nodes, &lim)
                    .ok()
                    .map(|(p, _)| p.to_decimal_string())
            };
            let post_p1 =
                blind_ir::prune_cone_dead_ops_post_pass1(flat_ops, ir.width).map(|v| v.len());
            out["cone_prune"] = json!({
                "complete": rep.complete,
                "dead_op_indices": rep.dead_op_indices,
                "forced_deltas": rep.forced_deltas,
                "leaves_explored": rep.leaves_explored,
                "pruned_op_count": rep.ops.len(),
                "pruned_source": pruned_source,
                "pruned_pid": pruned_pid,
                "post_pass1_op_count": post_p1,
            });
        }
    }
    Ok(out)
}

// Tool 11: `blind_conjecture_check`
fn axiom_name(axiom: &ProofAxiom) -> &'static str {
    match axiom {
        ProofAxiom::NoReachableConsumer => "NoReachableConsumer",
        ProofAxiom::FarkasDual { .. } => "FarkasDual",
        ProofAxiom::RecurrentGuardLock { .. } => "RecurrentGuardLock",
        ProofAxiom::OctagonInvariant(_) => "OctagonInvariant",
        ProofAxiom::EuclideanDivisibility(_) => "EuclideanDivisibility",
        ProofAxiom::GeometricSaturation(_) => "GeometricSaturation",
        ProofAxiom::PeriodicOrbit(_) => "PeriodicOrbit",
        ProofAxiom::PositiveRegimeLock(_) => "PositiveRegimeLock",
        ProofAxiom::ConeRouterLock(_) => "ConeRouterLock",
        ProofAxiom::ModularConeRouter(_) => "ModularConeRouter",
        ProofAxiom::HomogeneousScaling(_) => "HomogeneousScaling",
        ProofAxiom::PassModularInvariant { .. } => "PassModularInvariant",
        ProofAxiom::PeriodicAffineStride(_) => "PeriodicAffineStride",
        ProofAxiom::PassLinearInvariant(_) => "PassLinearInvariant",
        ProofAxiom::ModularEpochReturn(_) => "ModularEpochReturn",
        ProofAxiom::PisanoDoubling(_) => "PisanoDoubling",
        ProofAxiom::SinkProjected { .. } => "SinkProjected",
        ProofAxiom::ConstGuardProjected { .. } => "ConstGuardProjected",
        ProofAxiom::HierarchicalItsSummary(_) => "HierarchicalItsSummary",
        ProofAxiom::HierarchicalMultiLocIts(_) => "HierarchicalMultiLocIts",
        ProofAxiom::HierSinkProjected { .. } => "HierSinkProjected",
        ProofAxiom::HierBackwardBasin(_) => "HierBackwardBasin",
        ProofAxiom::SemigroupGrowthWitness { .. } => "SemigroupGrowthWitness",
        ProofAxiom::BackwardBasinSaturation(_) => "BackwardBasinSaturation",
    }
}

fn parse_box_ranges(args: &Value) -> Result<(Vec<(u64, u64)>, usize), String> {
    let arr = args
        .get("box")
        .and_then(Value::as_array)
        .ok_or("missing required array field 'box'")?;
    if arr.is_empty() {
        return Err("'box' must contain at least one [lo, hi] range".into());
    }
    let (mut ranges, mut total) = (Vec::with_capacity(arr.len()), 1u128);
    for (idx, item) in arr.iter().enumerate() {
        let pair = item
            .as_array()
            .filter(|p| p.len() == 2)
            .ok_or_else(|| format!("box[{idx}] must be [lo, hi]"))?;
        let lo = pair[0]
            .as_u64()
            .ok_or_else(|| format!("box[{idx}][0] must be u64"))?;
        let hi = pair[1]
            .as_u64()
            .ok_or_else(|| format!("box[{idx}][1] must be u64"))?;
        if lo > hi {
            return Err(format!("box[{idx}] has lo ({lo}) > hi ({hi})"));
        }
        total = total.saturating_mul(u128::from(hi - lo) + 1);
        if total > MAX_CONJECTURE_POINTS {
            return Err(format!(
                "box grid size exceeds maximum cap of {MAX_CONJECTURE_POINTS} points"
            ));
        }
        ranges.push((lo, hi));
    }
    Ok((ranges, total as usize))
}

fn advance_box(cur: &mut [u64], ranges: &[(u64, u64)]) -> bool {
    for dim in (0..cur.len()).rev() {
        if cur[dim] < ranges[dim].1 {
            cur[dim] += 1;
            return true;
        }
        cur[dim] = ranges[dim].0;
    }
    false
}

pub(crate) fn handle_conjecture_check(state: &mut McpState, args: &Value) -> Result<Value, String> {
    let lim = parse_limits(args)?;
    let pid = resolve_pid_or_source(args, &lim)?;
    let stop = args
        .get("stop")
        .and_then(Value::as_u64)
        .ok_or("missing required integer field 'stop'")? as usize;
    let max_steps = args
        .get("max_steps")
        .and_then(Value::as_u64)
        .unwrap_or(200)
        .clamp(1, MAX_CONJECTURE_STEPS);
    let expect = match args.get("expect") {
        None | Some(Value::Null) => None,
        Some(Value::String(s)) if s == "always_never" || s == "always_halts" => Some(s.as_str()),
        _ => return Err("'expect' must be 'always_never', 'always_halts', or null".into()),
    };

    let (mut ranges, total) = parse_box_ranges(args)?;
    let ir = state
        .pool
        .analyze(&pid, &lim, None)
        .map_err(|e| e.to_string())?;
    if stop >= ir.width {
        return Err(format!(
            "stop variable {stop} out of range for width {}",
            ir.width
        ));
    }
    if ranges.len() > ir.width {
        return Err(format!(
            "box dimension {} exceeds width {}",
            ranges.len(),
            ir.width
        ));
    }
    ranges.resize(ir.width, (0, 0));

    let max_steps_nat = Nat::from_u64(max_steps);
    let (mut cur, mut pt_nats) = (
        ranges.iter().map(|&(lo, _)| lo).collect::<Vec<_>>(),
        vec![Nat::ZERO; ir.width],
    );
    let (mut halts, mut never_proven, mut never_unproven, mut undecided) =
        (0usize, 0usize, 0usize, 0usize);
    let (mut max_halt_steps, mut axioms_used) = (0u64, BTreeMap::<String, usize>::new());
    let (mut first_halt, mut first_never, mut first_undec) = (None, None, None);

    loop {
        for (i, &v) in cur.iter().enumerate() {
            pt_nats[i] = Nat::from_u64(v);
        }
        match state
            .pool
            .first_zero_until(&ir, &pt_nats, &max_steps_nat, stop)
            .map_err(|e| e.to_string())?
        {
            StopResult::Found(t) => {
                halts += 1;
                if let Some(s) = t.to_u64() {
                    max_halt_steps = max_halt_steps.max(s);
                }
                first_halt.get_or_insert_with(
                    || json!({ "input": cur.clone(), "step": t.to_decimal_string() }),
                );
            }
            sr @ (StopResult::Never | StopResult::UpTo(_)) => {
                if let Some(cert) = state.pool.prove_never(&ir, &pt_nats, stop, Some(&pid)) {
                    let ax = axiom_name(&cert.axiom);
                    never_proven += 1;
                    *axioms_used.entry(ax.to_string()).or_insert(0) += 1;
                    first_never.get_or_insert_with(
                        || json!({ "input": cur.clone(), "proven": true, "axiom": ax }),
                    );
                } else if matches!(sr, StopResult::Never) {
                    never_unproven += 1;
                    first_never.get_or_insert_with(
                        || json!({ "input": cur.clone(), "proven": false, "axiom": Value::Null }),
                    );
                } else {
                    undecided += 1;
                    first_undec
                        .get_or_insert_with(|| json!({ "input": cur.clone(), "up_to": max_steps }));
                }
            }
        }
        if !advance_box(&mut cur, &ranges) {
            break;
        }
    }

    let (verdict, counterexample) = match expect {
        Some("always_never") if halts > 0 => (
            json!("FALSIFIED"),
            first_halt.clone().unwrap_or(Value::Null),
        ),
        Some("always_never") if undecided > 0 => (
            json!("INCONCLUSIVE"),
            first_undec.clone().unwrap_or(Value::Null),
        ),
        Some("always_never") => (json!("CONFIRMED_ON_BOX"), Value::Null),
        Some("always_halts") if never_proven + never_unproven > 0 => (
            json!("FALSIFIED"),
            first_never.clone().unwrap_or(Value::Null),
        ),
        Some("always_halts") if undecided > 0 => (
            json!("INCONCLUSIVE"),
            first_undec.clone().unwrap_or(Value::Null),
        ),
        Some("always_halts") => (json!("CONFIRMED_ON_BOX"), Value::Null),
        _ => (Value::Null, Value::Null),
    };

    Ok(json!({
        "pid": pid.to_decimal_string(), "width": ir.width, "stop": stop, "max_steps": max_steps,
        "total": total, "halts": halts, "never_proven": never_proven,
        "never_unproven": never_unproven, "undecided": undecided, "axioms_used": axioms_used,
        "max_halt_steps": max_halt_steps, "first_halting_witness": first_halt,
        "first_never_witness": first_never, "first_undecided_witness": first_undec,
        "expect": expect, "verdict": verdict, "counterexample": counterexample,
    }))
}

// Tool 12: `blind_hunt_frontier` & Tool 13: `blind_export_formal`
pub(crate) fn handle_hunt_frontier(args: &Value) -> Result<Value, String> {
    let start = parse_nat_field(args, "start", Some("8388608"))?
        .to_u64()
        .filter(|&v| v >= 1)
        .ok_or("'start' must be an integer in 1..=u64::MAX")?;
    let count = args.get("count").and_then(Value::as_u64).unwrap_or(100_000);
    if count == 0 || count > MAX_HUNT_COUNT {
        return Err(format!("'count' must be in 1..={MAX_HUNT_COUNT}"));
    }
    let max_steps = args
        .get("max_steps")
        .and_then(Value::as_u64)
        .unwrap_or(5_000)
        .clamp(1, MAX_HUNT_STEPS);
    let threads = args.get("threads").and_then(Value::as_u64).unwrap_or(0) as usize;
    let limit = args
        .get("limit")
        .and_then(Value::as_u64)
        .map_or(MAX_HUNT_LIST_CAP, |v| {
            (v as usize).clamp(1, MAX_HUNT_LIST_CAP)
        });
    let offset = args.get("offset").and_then(Value::as_u64).unwrap_or(0) as usize;

    let mut probes = Vec::new();
    if let Some(arr) = args.get("probes").and_then(Value::as_array) {
        if arr.len() > MAX_HUNT_PROBES {
            return Err(format!("at most {MAX_HUNT_PROBES} custom probes allowed"));
        }
        for (pi, item) in arr.iter().enumerate() {
            probes.push(
                item.as_array()
                    .ok_or_else(|| format!("probes[{pi}] must be an array"))?
                    .iter()
                    .map(|v| {
                        v.as_u64()
                            .ok_or_else(|| format!("probes[{pi}] entries must be u64"))
                    })
                    .collect::<Result<Vec<_>, _>>()?,
            );
        }
    }

    let primes_only = args
        .get("primes_only")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let report =
        hunt_frontier_batch_filtered(start, count, &probes, max_steps, threads, primes_only);
    let general_l0_pids: Vec<u64> = report
        .general_l0_pids
        .iter()
        .skip(offset)
        .take(limit)
        .copied()
        .collect();
    let unproven_cryptids: Vec<_> = report
        .unproven_cryptids
        .iter()
        .take(MAX_HUNT_LIST_CAP)
        .collect();
    let bb_winner = report
        .best_pid
        .map(|pid| json!({ "pid": pid, "steps": report.best_steps, "probe": report.best_probe }));

    Ok(json!({
        "start": report.start.to_string(), "count": report.count, "max_steps": report.max_steps,
        "used_avx2": report.used_avx2, "elapsed_ms": report.elapsed_ms, "simd_ms": report.census_elapsed_ms,
        "pids_per_sec": report.pids_per_sec, "frontier_count": report.frontier_count,
        "parametric_closed_count": report.parametric_closed_count, "general_l0_total": report.general_l0_count,
        "general_l0_offset": offset, "general_l0_limit": limit, "general_l0_pids": general_l0_pids,
        "bb_winner": bb_winner, "unproven_cryptids_total": report.unproven_cryptids.len(),
        "unproven_cryptids": unproven_cryptids, "class_counts": report.class_counts,
    }))
}

pub(crate) fn handle_export_formal(state: &mut McpState, args: &Value) -> Result<Value, String> {
    let pid = parse_nat_field(args, "pid", None)?;
    let stop = args
        .get("stop")
        .and_then(Value::as_u64)
        .ok_or("missing required integer field 'stop'")? as usize;
    if args.get("input").is_none() {
        return Err("missing required field 'input'".into());
    }
    let mut init = parse_nat_array(args, "input")?;
    let format = args.get("format").and_then(Value::as_str).unwrap_or("both");
    if !matches!(format, "lean4" | "smt2" | "both") {
        return Err("'format' must be 'lean4', 'smt2', or 'both'".into());
    }
    let lim = parse_limits(args)?;
    let ir = state
        .pool
        .analyze(&pid, &lim, None)
        .map_err(|e| e.to_string())?;
    if stop >= ir.width {
        return Err(format!(
            "stop variable {stop} out of range for width {}",
            ir.width
        ));
    }
    if init.len() > ir.width {
        return Err(format!(
            "input length {} exceeds width {}",
            init.len(),
            ir.width
        ));
    }
    init.resize(ir.width, Nat::ZERO);

    let Some(cert) = state.pool.prove_never(&ir, &init, stop, Some(&pid)) else {
        return Ok(json!({
            "pid": pid.to_decimal_string(), "width": ir.width, "depth": ir.depth, "stop": stop,
            "verified": false, "certificate": Value::Null, "lean4": Value::Null,
            "smt2": Value::Null, "smt2_note": Value::Null,
        }));
    };
    verify_proof_region_certificate(&ir, &init, &cert).map_err(|e| e.to_string())?;

    let parametric = args
        .get("parametric")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let split_spec = args
        .get("split_spec")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let param_src = if parametric {
        ir.flat_ops()
            .and_then(|ops| export_lean4_parametric_theorem(ops, ir.width, &init, &cert))
    } else {
        None
    };
    let is_parametric = param_src.is_some();
    let lean4 = if matches!(format, "lean4" | "both") {
        Some(param_src.unwrap_or_else(|| export_lean4_region_theorem(&ir, &init, &cert)))
    } else {
        None
    };
    let (smt2, smt2_note) = if matches!(format, "smt2" | "both") {
        match export_smt2_region_theorem(&ir, &init, &cert) {
            Some(src) => (Some(src), None),
            None => (
                None,
                Some("SMT-LIB2 export is unavailable for this hierarchical axiom or exceeded unroll budget."),
            ),
        }
    } else {
        (None, None)
    };

    let mut resp = json!({
        "pid": pid.to_decimal_string(), "width": ir.width, "depth": ir.depth, "stop": stop,
        "verified": true, "axiom": axiom_name(&cert.axiom), "certificate": cert,
        "lean4": lean4, "smt2": smt2, "smt2_note": smt2_note,
    });
    if let Some(obj) = resp.as_object_mut() {
        if parametric || split_spec {
            obj.insert("parametric".into(), json!(is_parametric));
        }
        if split_spec {
            let bundle = export_lean4_split_bundle(&ir, &init, &cert, parametric);
            obj.insert("lean4_spec".into(), json!(bundle.spec_lean));
            obj.insert("lean4_proof".into(), json!(bundle.proof_lean));
            obj.insert(
                "has_non_vacuity_witness".into(),
                json!(bundle.has_non_vacuity_witness),
            );
        }
    }
    Ok(resp)
}

pub(crate) fn handle_verify_its(args: &Value) -> Result<Value, String> {
    let emit_smt2 = args.get("smt2").and_then(Value::as_bool).unwrap_or(false);
    let emit_lean4 = args.get("lean4").and_then(Value::as_bool).unwrap_or(false);
    let spec_val = args.get("spec").unwrap_or(args);
    let spec: ItsSpec =
        serde_json::from_value(spec_val.clone()).map_err(|e| format!("invalid ITS spec: {e}"))?;
    let report = verify_its_report(&spec, emit_smt2, emit_lean4)?;
    serde_json::to_value(report).map_err(|e| format!("serialize error: {e}"))
}
