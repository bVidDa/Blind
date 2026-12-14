//! Readable TIPL source parser and canonical `pid-tree-v1` compiler.
//!
//! Pure Rust, zero floating-point arithmetic, `wasm32-unknown-unknown` clean.
//! Accepts arrow syntax `(0, 1) | (2) -> (3)`, `x`-prefixed syntax `x0 | x1 -> _`,
//! Python-tuple syntax `((0, 1), (2,), (3,))`, and nested `CALL` blocks
//! (`CALL((0,), (), ()) { ... }` or `CALL (0) | (1) -> (2) { ... }`).

use blind_codec::{decode, encode, Limits, Node, Row};
use blind_ir::{lower_tree, RegionIr, RegionItem};
use serde::Serialize;
use smallvec::SmallVec;

use crate::hierarchy::l1_reduce::{reduce_l1_to_l0, L1ReduceRegime};

/// Summary of an exact symbolic `L1 -> L0` reduction attached to a compile report.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct TiplL1ReductionSummary {
    pub regime: String,
    pub pid: Option<String>,
    pub flat_width: usize,
    pub reduced_pid_width: Option<usize>,
    pub extra_vars: usize,
    pub orig_to_flat: Vec<usize>,
    pub is_exact_one_pass: bool,
    pub relay_var: Option<usize>,
    pub phase_one_var: Option<usize>,
    pub phase_active_var: Option<usize>,
}

/// Complete compilation report for a readable TIPL source program.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct TiplCompileReport {
    pub pid: String,
    pub pid_bits: usize,
    pub width: usize,
    pub depth: usize,
    pub ops_count: usize,
    pub order: Vec<u32>,
    pub pretty: String,
    pub limits: String,
    pub l1_reduction: Option<TiplL1ReductionSummary>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum TokKind {
    LParen,
    RParen,
    LBrace,
    RBrace,
    Comma,
    Pipe,
    Arrow,
    Semi,
    Newline,
    Underscore,
    Call,
    Var(u32),
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct Token {
    kind: TokKind,
    line: usize,
}

fn tokenize(source: &str) -> Result<Vec<Token>, String> {
    let mut tokens = Vec::new();
    let mut chars = source.char_indices().peekable();
    let mut line = 1usize;

    while let Some(&(idx, ch)) = chars.peek() {
        let single = match ch {
            ' ' | '\t' | '\r' => {
                chars.next();
                continue;
            }
            '\n' => {
                chars.next();
                tokens.push(Token {
                    kind: TokKind::Newline,
                    line,
                });
                line += 1;
                continue;
            }
            '#' => {
                while chars.peek().is_some_and(|&(_, c)| c != '\n') {
                    chars.next();
                }
                continue;
            }
            '/' => {
                chars.next();
                if !matches!(chars.peek(), Some(&(_, '/'))) {
                    return Err(format!(
                        "line {line}: unexpected '/' (expected '//' comment)"
                    ));
                }
                while chars.peek().is_some_and(|&(_, c)| c != '\n') {
                    chars.next();
                }
                continue;
            }
            '(' => Some(TokKind::LParen),
            ')' => Some(TokKind::RParen),
            '{' => Some(TokKind::LBrace),
            '}' => Some(TokKind::RBrace),
            ',' => Some(TokKind::Comma),
            '|' => Some(TokKind::Pipe),
            ';' => Some(TokKind::Semi),
            '_' => Some(TokKind::Underscore),
            '→' => Some(TokKind::Arrow),
            '-' => {
                chars.next();
                if matches!(chars.peek(), Some(&(_, '>'))) {
                    chars.next();
                    tokens.push(Token {
                        kind: TokKind::Arrow,
                        line,
                    });
                    continue;
                }
                return Err(format!("line {line}: unexpected '-' (expected '->')"));
            }
            _ => None,
        };
        if let Some(kind) = single {
            chars.next();
            tokens.push(Token { kind, line });
            continue;
        }
        if ch.is_ascii_digit() {
            while chars.peek().is_some_and(|&(_, d)| d.is_ascii_digit()) {
                chars.next();
            }
            let end = chars.peek().map_or(source.len(), |&(i, _)| i);
            let val = source[idx..end]
                .parse::<u32>()
                .map_err(|_| format!("line {line}: variable index out of u32 range"))?;
            tokens.push(Token {
                kind: TokKind::Var(val),
                line,
            });
        } else if ch.is_ascii_alphabetic() {
            while chars
                .peek()
                .is_some_and(|&(_, a)| a.is_ascii_alphanumeric() || a == '_')
            {
                chars.next();
            }
            let end = chars.peek().map_or(source.len(), |&(i, _)| i);
            let word = &source[idx..end];
            if word.eq_ignore_ascii_case("CALL") {
                tokens.push(Token {
                    kind: TokKind::Call,
                    line,
                });
            } else if matches!(word.as_bytes().first(), Some(b'x' | b'X'))
                && word.len() >= 2
                && word[1..].bytes().all(|b| b.is_ascii_digit())
            {
                let val = word[1..]
                    .parse::<u32>()
                    .map_err(|_| format!("line {line}: variable '{word}' out of u32 range"))?;
                tokens.push(Token {
                    kind: TokKind::Var(val),
                    line,
                });
            } else {
                return Err(format!("line {line}: unexpected identifier '{word}'"));
            }
        } else {
            return Err(format!("line {line}: unexpected character '{ch}'"));
        }
    }
    Ok(tokens)
}

struct Parser {
    tokens: Vec<Token>,
    pos: usize,
}

impl Parser {
    fn new(tokens: Vec<Token>) -> Self {
        Self { tokens, pos: 0 }
    }

    fn peek(&self) -> Option<&Token> {
        self.tokens.get(self.pos)
    }

    fn peek_kind(&self) -> Option<&TokKind> {
        self.peek().map(|t| &t.kind)
    }

    fn cur_line(&self) -> usize {
        self.peek()
            .or_else(|| self.tokens.last())
            .map_or(1, |t| t.line)
    }

    fn next(&mut self) -> Option<Token> {
        let tok = self.tokens.get(self.pos).cloned()?;
        self.pos += 1;
        Some(tok)
    }

    fn skip_newlines(&mut self) {
        while matches!(self.peek_kind(), Some(TokKind::Newline)) {
            self.pos += 1;
        }
    }

    fn skip_separators(&mut self) {
        while matches!(self.peek_kind(), Some(TokKind::Semi | TokKind::Newline)) {
            self.pos += 1;
        }
    }

    fn is_nested_tuple_ahead(&self) -> bool {
        if !matches!(self.peek_kind(), Some(TokKind::LParen)) {
            return false;
        }
        let mut i = self.pos + 1;
        while matches!(self.tokens.get(i).map(|t| &t.kind), Some(TokKind::Newline)) {
            i += 1;
        }
        matches!(self.tokens.get(i).map(|t| &t.kind), Some(TokKind::LParen))
    }

    fn expect(&mut self, expected: &TokKind, desc: &str) -> Result<(), String> {
        let line = self.cur_line();
        match self.next() {
            Some(tok) if &tok.kind == expected => Ok(()),
            Some(tok) => Err(format!(
                "line {}: expected {desc}, found {:?}",
                tok.line, tok.kind
            )),
            None => Err(format!("line {line}: expected {desc}, found end of input")),
        }
    }

    fn parse_program(&mut self) -> Result<Vec<Node>, String> {
        let mut nodes = Vec::new();
        self.skip_separators();
        while let Some(tok) = self.peek() {
            if tok.kind == TokKind::RBrace {
                return Err(format!("line {}: unexpected '}}'", tok.line));
            }
            nodes.push(self.parse_node()?);
            self.require_sep_or_end(false)?;
            self.skip_separators();
        }
        if nodes.is_empty() {
            return Err("empty TIPL program".to_string());
        }
        Ok(nodes)
    }

    fn parse_block(&mut self) -> Result<Vec<Node>, String> {
        self.skip_newlines();
        self.expect(&TokKind::LBrace, "'{'")?;
        let mut body = Vec::new();
        self.skip_separators();
        while self.peek_kind().is_some_and(|k| *k != TokKind::RBrace) {
            body.push(self.parse_node()?);
            self.require_sep_or_end(true)?;
            self.skip_separators();
        }
        self.expect(&TokKind::RBrace, "'}'")?;
        if body.is_empty() {
            return Err(format!(
                "line {}: CALL body must be non-empty",
                self.cur_line()
            ));
        }
        Ok(body)
    }

    fn require_sep_or_end(&self, allow_rbrace: bool) -> Result<(), String> {
        match self.peek_kind() {
            None | Some(TokKind::Semi | TokKind::Newline) => Ok(()),
            Some(TokKind::RBrace) if allow_rbrace => Ok(()),
            Some(other) => Err(format!(
                "line {}: expected ';' or newline between statements, found {other:?}",
                self.cur_line()
            )),
        }
    }

    fn parse_node(&mut self) -> Result<Node, String> {
        let line = self.cur_line();
        if matches!(self.peek_kind(), Some(TokKind::Call)) {
            return self.parse_call();
        }
        if self.is_nested_tuple_ahead() {
            let row = self.parse_tuple_row()?;
            validate_row(&row, false, line)?;
            return Ok(Node::Ordinary(row));
        }
        let sources = self.parse_var_list(false)?;
        let guards = if matches!(self.peek_kind(), Some(TokKind::Pipe)) {
            self.pos += 1;
            self.parse_var_list(true)?
        } else {
            SmallVec::new()
        };
        self.expect(&TokKind::Arrow, "'->'")?;
        let targets = self.parse_var_list(true)?;
        let row = Row::new(sources, guards, targets);
        validate_row(&row, false, line)?;
        Ok(Node::Ordinary(row))
    }

    fn parse_call(&mut self) -> Result<Node, String> {
        let line = self.cur_line();
        self.expect(&TokKind::Call, "'CALL'")?;
        let header = if self.is_nested_tuple_ahead() {
            self.parse_tuple_row()?
        } else {
            let sources = self.parse_var_list(false)?;
            let guards = if matches!(self.peek_kind(), Some(TokKind::Pipe)) {
                self.pos += 1;
                self.parse_var_list(true)?
            } else {
                SmallVec::new()
            };
            let targets = if matches!(self.peek_kind(), Some(TokKind::Arrow)) {
                self.pos += 1;
                self.parse_var_list(true)?
            } else {
                SmallVec::new()
            };
            Row::new(sources, guards, targets)
        };
        validate_row(&header, true, line)?;
        let body = self.parse_block()?;
        Ok(Node::Call { header, body })
    }

    fn parse_tuple_row(&mut self) -> Result<Row, String> {
        self.expect(&TokKind::LParen, "'('")?;
        self.skip_newlines();
        let sources = self.parse_paren_var_list()?;
        self.skip_newlines();
        self.expect(&TokKind::Comma, "','")?;
        self.skip_newlines();
        let guards = self.parse_paren_var_list()?;
        self.skip_newlines();
        self.expect(&TokKind::Comma, "','")?;
        self.skip_newlines();
        let targets = self.parse_paren_var_list()?;
        self.skip_newlines();
        if matches!(self.peek_kind(), Some(TokKind::Comma)) {
            self.pos += 1;
            self.skip_newlines();
        }
        self.expect(&TokKind::RParen, "')'")?;
        Ok(Row::new(sources, guards, targets))
    }

    fn parse_paren_var_list(&mut self) -> Result<SmallVec<[u32; 2]>, String> {
        self.expect(&TokKind::LParen, "'('")?;
        self.skip_newlines();
        let mut vars = SmallVec::new();
        if matches!(self.peek_kind(), Some(TokKind::RParen)) {
            self.pos += 1;
            return Ok(vars);
        }
        loop {
            let line = self.cur_line();
            match self.next() {
                Some(Token {
                    kind: TokKind::Var(v),
                    ..
                }) => vars.push(v),
                Some(tok) => {
                    return Err(format!(
                        "line {}: expected variable, found {:?}",
                        tok.line, tok.kind
                    ))
                }
                None => {
                    return Err(format!(
                        "line {line}: unexpected end of input inside '(...)'"
                    ))
                }
            }
            self.skip_newlines();
            if matches!(self.peek_kind(), Some(TokKind::Comma)) {
                self.pos += 1;
                self.skip_newlines();
                if matches!(self.peek_kind(), Some(TokKind::RParen)) {
                    break;
                }
            } else {
                break;
            }
        }
        self.expect(&TokKind::RParen, "')'")?;
        Ok(vars)
    }

    fn parse_var_list(&mut self, allow_empty: bool) -> Result<SmallVec<[u32; 2]>, String> {
        let line = self.cur_line();
        match self.peek_kind() {
            Some(TokKind::Underscore) => {
                if !allow_empty {
                    return Err(format!("line {line}: source role cannot be empty '_'"));
                }
                self.pos += 1;
                Ok(SmallVec::new())
            }
            Some(TokKind::LParen) => {
                let vars = self.parse_paren_var_list()?;
                if vars.is_empty() && !allow_empty {
                    return Err(format!("line {line}: source role cannot be empty '()'"));
                }
                Ok(vars)
            }
            Some(TokKind::Var(_)) => {
                let mut vars = SmallVec::new();
                loop {
                    if let Some(Token {
                        kind: TokKind::Var(v),
                        ..
                    }) = self.next()
                    {
                        vars.push(v);
                    }
                    if matches!(self.peek_kind(), Some(TokKind::Comma)) {
                        self.pos += 1;
                        if !matches!(self.peek_kind(), Some(TokKind::Var(_))) {
                            return Err(format!(
                                "line {}: expected variable after ','",
                                self.cur_line()
                            ));
                        }
                    } else {
                        break;
                    }
                }
                Ok(vars)
            }
            other => Err(format!(
                "line {line}: expected variable list, found {other:?}"
            )),
        }
    }
}

fn validate_row(row: &Row, is_call: bool, line: usize) -> Result<(), String> {
    if is_call {
        if row.sources.len() != 1 || row.guards.len() > 1 || row.targets.len() > 1 {
            return Err(format!(
                "line {line}: invalid CALL header arity (timer={}, guards={}, counter={})",
                row.sources.len(),
                row.guards.len(),
                row.targets.len()
            ));
        }
    } else if !(1..=2).contains(&row.sources.len()) || row.guards.len() > 2 || row.targets.len() > 2
    {
        return Err(format!(
            "line {line}: invalid op arity (sources={}, guards={}, targets={})",
            row.sources.len(),
            row.guards.len(),
            row.targets.len()
        ));
    }
    row.validate_disjoint()
        .map_err(|e| format!("line {line}: {e}"))
}

/// Parse readable TIPL source into a `blind_codec::Node` AST.
pub fn parse_tipl_source(source: &str) -> Result<Vec<Node>, String> {
    Parser::new(tokenize(source)?).parse_program()
}

fn fmt_tuple(vars: &[u32]) -> String {
    let inner = vars
        .iter()
        .map(u32::to_string)
        .collect::<Vec<_>>()
        .join(", ");
    format!("({inner})")
}

fn fmt_node(node: &Node, indent: usize, out: &mut String) {
    for _ in 0..indent {
        out.push_str("  ");
    }
    match node {
        Node::Ordinary(r) => {
            out.push_str(&fmt_tuple(&r.sources));
            if !r.guards.is_empty() {
                out.push_str(" | ");
                out.push_str(&fmt_tuple(&r.guards));
            }
            out.push_str(" -> ");
            out.push_str(&fmt_tuple(&r.targets));
        }
        Node::Call { header, body } => {
            out.push_str("CALL ");
            out.push_str(&fmt_tuple(&header.sources));
            if !header.guards.is_empty() {
                out.push_str(" | ");
                out.push_str(&fmt_tuple(&header.guards));
            }
            if !header.targets.is_empty() {
                out.push_str(" -> ");
                out.push_str(&fmt_tuple(&header.targets));
            }
            out.push_str(" {\n");
            for child in body {
                fmt_node(child, indent + 1, out);
                out.push('\n');
            }
            for _ in 0..indent {
                out.push_str("  ");
            }
            out.push('}');
        }
    }
}

/// Format a `Node` AST in canonical readable arrow TIPL syntax.
#[must_use]
pub fn format_tipl_nodes(nodes: &[Node]) -> String {
    let mut out = String::new();
    for (i, node) in nodes.iter().enumerate() {
        if i > 0 {
            out.push('\n');
        }
        fmt_node(node, 0, &mut out);
    }
    out
}

fn count_region_ops(region: &RegionIr) -> usize {
    region
        .items
        .iter()
        .map(|it| match it {
            RegionItem::FlatBlock(ops) => ops.len(),
            RegionItem::CallNode { child, .. } => 1 + count_region_ops(child),
        })
        .sum()
}

fn format_limits(limits: &Limits) -> String {
    if *limits == Limits::default() {
        "canonical".to_string()
    } else if *limits == Limits::l0() {
        "l0".to_string()
    } else if *limits == Limits::l1() {
        "l1".to_string()
    } else if *limits == Limits::d0() {
        "d0".to_string()
    } else {
        format!(
            "custom(depth={:?},deltas={:?},vars={:?},children={:?})",
            limits.max_depth, limits.max_deltas, limits.max_variables, limits.max_children
        )
    }
}

/// Parse readable TIPL source, encode to canonical `pid-tree-v1` under `limits`,
/// verify exact decode roundtrip, lower to `RegionIr`, and optionally run `L1 -> L0` reduction.
pub fn compile_tipl_source(
    source: &str,
    limits: &Limits,
    reduce_l1: bool,
) -> Result<TiplCompileReport, String> {
    let nodes = parse_tipl_source(source)?;
    let (pid, order) = encode(&nodes, limits).map_err(|e| format!("encode failed: {e}"))?;
    let decoded =
        decode(&pid, limits, None).map_err(|e| format!("roundtrip decode failed: {e}"))?;
    let (re_pid, _) =
        encode(&decoded, limits).map_err(|e| format!("roundtrip re-encode failed: {e}"))?;
    if re_pid != pid {
        return Err(format!(
            "roundtrip PID mismatch: {} != {}",
            pid.to_decimal_string(),
            re_pid.to_decimal_string()
        ));
    }
    let ir = lower_tree(&decoded).map_err(|e| format!("lower failed: {e}"))?;
    let l1_reduction = if reduce_l1 && ir.depth == 1 {
        reduce_l1_to_l0(&ir).map(|red| {
            let reduced_pid_width = red.pid_dec.as_deref().and_then(|p| {
                let p_nat = blind_bigint::Nat::from_decimal_str(p).ok()?;
                let p_nodes = decode(&p_nat, &Limits::l0(), None).ok()?;
                lower_tree(&p_nodes).ok().map(|flat_ir| flat_ir.width)
            });
            TiplL1ReductionSummary {
                regime: match red.regime {
                    L1ReduceRegime::DeadCallElim => "DeadCallElim",
                    L1ReduceRegime::IdempotentPreGuard => "IdempotentPreGuard",
                    L1ReduceRegime::IdempotentGuardRelay => "IdempotentGuardRelay",
                    L1ReduceRegime::StutteringFlatten => "StutteringFlatten",
                }
                .to_string(),
                pid: red.pid_dec.clone(),
                flat_width: red.flat_width,
                reduced_pid_width,
                extra_vars: red.extra_vars,
                orig_to_flat: red.orig_to_flat.clone(),
                is_exact_one_pass: red.is_exact_one_pass(),
                relay_var: red.relay_var(),
                phase_one_var: red.phase_one_var,
                phase_active_var: red.phase_active_var,
            }
        })
    } else {
        None
    };

    Ok(TiplCompileReport {
        pid: pid.to_decimal_string(),
        pid_bits: usize::try_from(pid.bit_len()).unwrap_or(usize::MAX),
        width: ir.width,
        depth: ir.depth,
        ops_count: count_region_ops(&ir),
        order,
        pretty: format_tipl_nodes(&decoded),
        limits: format_limits(limits),
        l1_reduction,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use blind_bigint::Nat;

    #[test]
    fn parses_flat_arrow_tuple_and_x_syntax() {
        let a = compile_tipl_source("# add\n(0) -> (1)\n", &Limits::default(), false).unwrap();
        let b = compile_tipl_source("((0,), (), (1,))", &Limits::default(), false).unwrap();
        let c = compile_tipl_source("x0 -> x1", &Limits::default(), false).unwrap();
        assert_eq!(a.pid, "7");
        assert_eq!(a.pid, b.pid);
        assert_eq!(a.pid, c.pid);
        assert_eq!((a.width, a.depth, a.ops_count), (2, 0, 1));

        let d1 = compile_tipl_source("(0, 1) | (2) -> (3)", &Limits::l0(), false).unwrap();
        let d2 = compile_tipl_source("((0, 1), (2,), (3,))", &Limits::l0(), false).unwrap();
        let d3 = compile_tipl_source("// delta\nx0, x1 | x2 -> x3;", &Limits::l0(), false).unwrap();
        assert_eq!(d1.pid, d2.pid);
        assert_eq!(d1.pid, d3.pid);
        assert_eq!(d1.width, 4);

        let e1 = compile_tipl_source("x0 | x1 -> _", &Limits::l0(), false).unwrap();
        let e2 = compile_tipl_source("(0) | (1) -> ()", &Limits::l0(), false).unwrap();
        assert_eq!(e1.pid, e2.pid);
    }

    #[test]
    fn parses_nested_call_and_roundtrips_canonical_pids() {
        let c19_a = compile_tipl_source(
            "CALL((0,), (), ()) { (1,) -> () }",
            &Limits::default(),
            false,
        )
        .unwrap();
        let c19_b =
            compile_tipl_source("CALL (0) { (1) -> () }", &Limits::default(), false).unwrap();
        assert_eq!(c19_a.pid, "19");
        assert_eq!(c19_b.pid, "19");
        assert_eq!((c19_a.depth, c19_a.ops_count), (1, 2));

        let c415 = compile_tipl_source(
            "CALL (0) { CALL (1) { (2) -> () } }",
            &Limits::default(),
            false,
        )
        .unwrap();
        assert_eq!(c415.pid, "415");
        assert_eq!((c415.depth, c415.width), (2, 3));

        let guarded = compile_tipl_source(
            "CALL (0) | (1) -> (2) { (3) -> (4); (4) -> (3) }",
            &Limits::default(),
            false,
        )
        .unwrap();
        let re = compile_tipl_source(&guarded.pretty, &Limits::default(), false).unwrap();
        assert_eq!(guarded.pid, re.pid);

        for pid in [1u64, 7, 19, 20, 415, 11151, 245319] {
            let decoded = decode(&Nat::from_u64(pid), &Limits::default(), None).unwrap();
            let rep = compile_tipl_source(&format_tipl_nodes(&decoded), &Limits::default(), false)
                .unwrap();
            assert_eq!(rep.pid, pid.to_string(), "roundtrip mismatch for PID {pid}");
        }
    }

    #[test]
    fn rejects_invalid_roles_arity_and_sublanguages() {
        for bad in [
            "(0, 0) -> (1)",
            "(0) | (0) -> (1)",
            "(0) -> (0)",
            "(0) | (1) -> (1)",
            "() -> (1)",
            "(0, 1, 2) -> (3)",
            "(0) | (1, 2, 3) -> ()",
            "(0) -> (1, 2, 3)",
            "CALL (0, 1) { (2) -> () }",
            "CALL (0) | (0) -> (1) { (2) -> () }",
            "CALL (0) { }",
            "CALL (0) { (0) -> (1) }",
        ] {
            assert!(
                compile_tipl_source(bad, &Limits::default(), false).is_err(),
                "expected error for {bad:?}"
            );
        }
        assert!(compile_tipl_source("CALL (0) { (1) -> () }", &Limits::l0(), false).is_err());
        assert!(compile_tipl_source("(0, 1) -> (2)", &Limits::d0(), false).is_err());
    }

    #[test]
    fn reduce_l1_on_call_19_and_call_20() {
        let n19 = decode(&Nat::from_u64(19), &Limits::default(), None).unwrap();
        let r19 = compile_tipl_source(&format_tipl_nodes(&n19), &Limits::default(), true).unwrap();
        assert_eq!(r19.pid, "19");
        let red19 = r19.l1_reduction.expect("CALL 19 should reduce");
        assert_eq!(red19.regime, "IdempotentPreGuard");
        assert_eq!(red19.extra_vars, 0);
        assert!(red19.pid.is_some());

        let n20 = decode(&Nat::from_u64(20), &Limits::default(), None).unwrap();
        let r20 = compile_tipl_source(&format_tipl_nodes(&n20), &Limits::default(), true).unwrap();
        assert_eq!(r20.pid, "20");
        let red20 = r20.l1_reduction.expect("CALL 20 should reduce");
        assert!(red20.pid.is_some());
    }
}
