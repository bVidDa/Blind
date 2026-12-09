//! `LeafMatrix v2` — Edge-Factored Matrix Decision Diagram (`EFMDD`) for wide `GuardedD0` (L5).
//!
//! Grounded in:
//! - Lai, Pedram & Vrudhula (`EVBDD`, IEEE TCAD 1996),
//! - Babar & Miner (`MEDDLY`, QEST 2010),
//! - Vinkhuijzen et al. (`LIMDD`, *Quantum* 2023).
//!
//! Strictly preserves `LeafMatrix` v1 (`leaf_matrix.rs` / `leaf_algebra.rs`) and `LeafMatrixHash`
//! bit-identical for `rel <= 8`. For wide guarded D0 programs (`k = 11..=64` independent or
//! chained additive guards where MTBDD v1 hits `2^k` leaves and aborts at `MAX_BDD_NODES = 2048`),
//! `EdgeDd` factors elementary sparse row-transfer operators onto diagram edges, compiling `k`
//! independent additive guards into `O(k)` nodes and `1` single terminal (`Identity`).

use blind_bigint::{BitBudget, Nat};
use blind_ir::{CompactOp, Hasher128};
use core::fmt::Write as _;
use rustc_hash::FxHashMap;
use smallvec::SmallVec;

use crate::d0::matrix::NatMatrix;
use crate::d0::support::MaskKey;
use crate::d0::synthesis::{
    encode_synthesis, finalize_ops_with_clear_and_pad, make_d0_op, MatrixSynthesis,
};
use crate::literal::check_state_budget;
use crate::types::EvalError;

/// Maximum internal nodes permitted in an `EdgeDd`.
pub const MAX_EDGE_DD_NODES: usize = 4096;
/// Terminal node index representing the identity matrix `I`.
pub const EDGE_DD_TERMINAL: u32 = 0;

/// Content-addressed 128-bit canonical hash of an `EdgeDd` (distinct namespace from `LeafMatrixHash`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct EdgeDdHash(pub [u8; 16]);

/// Elementary D0 transfer operator carried on an `EdgeDd` edge.
///
/// Represents an ordered sequence of unguarded D0 row-transfer ops `(src -> targets)` applied
/// sequentially (`op[0]`, then `op[1]`, ...). Empty slice = identity operator `I`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Default)]
pub struct EdgeOp {
    pub ops: SmallVec<[CompactOp; 2]>,
}

impl EdgeOp {
    #[must_use]
    pub fn identity() -> Self {
        Self {
            ops: SmallVec::new(),
        }
    }

    #[must_use]
    pub fn single(op: CompactOp) -> Self {
        let mut ops = SmallVec::new();
        ops.push(CompactOp::from_slices(
            op.src_slice(),
            &[],
            op.target_slice(),
        ));
        Self { ops }
    }

    #[inline]
    #[must_use]
    pub fn is_identity(&self) -> bool {
        self.ops.is_empty()
    }

    /// Compose `self` followed by `after` (`apply(self)`, then `apply(after)`).
    #[must_use]
    pub fn then(&self, after: &Self) -> Self {
        if self.is_identity() {
            return after.clone();
        }
        if after.is_identity() {
            return self.clone();
        }
        let mut ops = SmallVec::with_capacity(self.ops.len() + after.ops.len());
        ops.extend_from_slice(&self.ops);
        ops.extend_from_slice(&after.ops);
        Self { ops }
    }

    /// Apply this edge operator in-place to a `Nat` state vector.
    pub fn apply_state_in_place(&self, state: &mut [Nat]) {
        for op in &self.ops {
            let s = op.sources[0] as usize;
            let amt = std::mem::take(&mut state[s]);
            if !amt.is_zero() {
                for &t in op.target_slice() {
                    state[t as usize].add_assign_ref(&amt);
                }
            }
        }
    }

    /// Apply this edge operator in-place to a Boolean support mask (`width <= 128`).
    pub fn apply_mask_in_place(&self, mask: &mut MaskKey) {
        for op in &self.ops {
            let s = op.sources[0] as usize;
            if mask.test(s) {
                let word_idx = s / 64;
                if word_idx < mask.words.len() {
                    mask.words[word_idx] &= !(1u64 << (s % 64));
                }
                for &t in op.target_slice() {
                    mask.set(t as usize);
                }
            }
        }
    }

    /// Apply this edge operator in-place to dense matrix rows (`rows[r * w + c]`).
    fn apply_matrix_rows(&self, dense: &mut [Nat], width: usize) {
        for op in &self.ops {
            let s = op.sources[0] as usize;
            let src_row: Vec<Nat> = (0..width)
                .map(|c| std::mem::take(&mut dense[s * width + c]))
                .collect();
            for &t in op.target_slice() {
                let ti = t as usize;
                for (c, v) in src_row.iter().enumerate() {
                    if !v.is_zero() {
                        dense[ti * width + c].add_assign_ref(v);
                    }
                }
            }
        }
    }
}

/// Directed edge in an `EdgeDd`: applies `op` BEFORE descending to `target`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct EdgeRef {
    pub op: EdgeOp,
    pub target: u32,
}

/// Internal node of an `EdgeDd`.
///
/// Canonical invariant (`EVBDD` / `LIMDD`):
/// - `lo.op` is ALWAYS `EdgeOp::identity()` whenever `lo.op` and `hi.op` share a common prefix,
///   factoring common work upward onto incoming edges.
/// - `lo != hi` (no redundant decision nodes).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum EdgeNode {
    /// Single terminal node (index 0): represents the identity transformation `I`.
    Terminal,
    /// Decision on initial Boolean support of `var` (`state[var] == 0 => lo`, `> 0 => hi`).
    Branch { var: u32, lo: EdgeRef, hi: EdgeRef },
}

/// Edge-Factored Matrix Decision Diagram (`EFMDD`) representing a guarded D0 pass over `N^W`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EdgeDd {
    pub width: usize,
    pub nodes: Vec<EdgeNode>,
    pub root: EdgeRef,
    pub hash: EdgeDdHash,
}

impl EdgeDd {
    /// Number of nodes (including the single `Terminal` node).
    #[inline]
    #[must_use]
    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }

    /// Number of directed edges (1 root edge + 2 outgoing edges per internal branch node).
    #[inline]
    #[must_use]
    pub fn edge_count(&self) -> usize {
        1 + 2 * self.nodes.len().saturating_sub(1)
    }

    /// Evaluate one pass on `initial` in `O(path_len)` elementary ops without materializing `W x W` matrices.
    pub fn apply_state(&self, initial: &[Nat], budget: &BitBudget) -> Result<Vec<Nat>, EvalError> {
        let mask = MaskKey::from_state(initial);
        let mut state = initial.to_vec();
        let mut cur = &self.root;
        loop {
            cur.op.apply_state_in_place(&mut state);
            match &self.nodes[cur.target as usize] {
                EdgeNode::Terminal => break,
                EdgeNode::Branch { var, lo, hi } => {
                    cur = if mask.test(*var as usize) { hi } else { lo };
                }
            }
        }
        check_state_budget(&state, budget)?;
        Ok(state)
    }

    /// Propagate Boolean support mask in `O(path_len)`.
    #[must_use]
    pub fn eval_support(&self, initial_mask: &MaskKey) -> MaskKey {
        let mut cur_mask = initial_mask.clone();
        let mut cur = &self.root;
        loop {
            cur.op.apply_mask_in_place(&mut cur_mask);
            match &self.nodes[cur.target as usize] {
                EdgeNode::Terminal => break,
                EdgeNode::Branch { var, lo, hi } => {
                    cur = if initial_mask.test(*var as usize) {
                        hi
                    } else {
                        lo
                    };
                }
            }
        }
        cur_mask
    }

    /// Materialize the exact `NatMatrix` for a specific initial support `mask` in `O(path_len * W)`.
    #[must_use]
    pub fn eval_matrix(&self, initial_mask: &MaskKey) -> NatMatrix {
        let w = self.width;
        let mut dense = vec![Nat::ZERO; w * w];
        for i in 0..w {
            dense[i * w + i] = Nat::ONE;
        }
        let mut cur = &self.root;
        loop {
            cur.op.apply_matrix_rows(&mut dense, w);
            match &self.nodes[cur.target as usize] {
                EdgeNode::Terminal => break,
                EdgeNode::Branch { var, lo, hi } => {
                    cur = if initial_mask.test(*var as usize) {
                        hi
                    } else {
                        lo
                    };
                }
            }
        }
        NatMatrix::from_dense(w, w, dense)
    }
}

struct EdgeDdBuilder {
    width: usize,
    nodes: Vec<EdgeNode>,
    unique: FxHashMap<(u32, EdgeRef, EdgeRef), u32>,
    max_nodes: usize,
}

impl EdgeDdBuilder {
    fn new(width: usize, max_nodes: usize) -> Self {
        Self {
            width,
            nodes: vec![EdgeNode::Terminal],
            unique: FxHashMap::default(),
            max_nodes: max_nodes.max(2),
        }
    }

    /// Canonical EVBDD/LIMDD node constructor:
    /// - Factors the longest common prefix of `lo.op` and `hi.op` onto the returned `EdgeRef`.
    /// - Collapses `lo == hi` directly to `lo`.
    /// - Deduplicates structurally identical nodes via `unique`.
    fn mk(&mut self, var: u32, mut lo: EdgeRef, mut hi: EdgeRef) -> Option<EdgeRef> {
        // Factor longest common prefix of `lo.op` and `hi.op` upward.
        let common = lo
            .op
            .ops
            .iter()
            .zip(hi.op.ops.iter())
            .take_while(|(a, b)| a == b)
            .count();
        let mut prefix = EdgeOp::identity();
        if common > 0 {
            prefix.ops.extend_from_slice(&lo.op.ops[..common]);
            lo.op = EdgeOp {
                ops: SmallVec::from_slice(&lo.op.ops[common..]),
            };
            hi.op = EdgeOp {
                ops: SmallVec::from_slice(&hi.op.ops[common..]),
            };
        }
        if lo == hi {
            return Some(EdgeRef {
                op: prefix.then(&lo.op),
                target: lo.target,
            });
        }
        let key = (var, lo.clone(), hi.clone());
        let id = if let Some(&existing) = self.unique.get(&key) {
            existing
        } else {
            if self.nodes.len() >= self.max_nodes {
                return None;
            }
            let id = self.nodes.len() as u32;
            self.nodes.push(EdgeNode::Branch { var, lo, hi });
            self.unique.insert(key, id);
            id
        };
        Some(EdgeRef {
            op: prefix,
            target: id,
        })
    }

    fn finish(self, root: EdgeRef) -> EdgeDd {
        let hash = compute_edge_dd_hash(self.width, &self.nodes, &root);
        EdgeDd {
            width: self.width,
            nodes: self.nodes,
            root,
            hash,
        }
    }
}

fn compute_edge_dd_hash(width: usize, nodes: &[EdgeNode], root: &EdgeRef) -> EdgeDdHash {
    let mut h = Hasher128::new();
    h.write_bytes(b"blind-edge-dd-v2");
    h.write_u64(width as u64);
    h.write_u64(nodes.len() as u64);
    hash_edge_ref(&mut h, root);
    for node in nodes {
        match node {
            EdgeNode::Terminal => h.write_u8(0),
            EdgeNode::Branch { var, lo, hi } => {
                h.write_u8(1);
                h.write_u32(*var);
                hash_edge_ref(&mut h, lo);
                hash_edge_ref(&mut h, hi);
            }
        }
    }
    EdgeDdHash(h.finish().0)
}

fn hash_edge_ref(h: &mut Hasher128, e: &EdgeRef) {
    h.write_u32(e.target);
    h.write_u64(e.op.ops.len() as u64);
    for op in &e.op.ops {
        h.write_u8(op.nsrc);
        h.write_u8(op.ntarget);
        for &v in op.src_slice() {
            h.write_u32(v);
        }
        for &v in op.target_slice() {
            h.write_u32(v);
        }
    }
}

/// Compile a flat `GuardedD0` program into a canonical Edge-Factored Matrix Decision Diagram (`EdgeDd`).
///
/// Supports two exact modes:
/// 1. **Linear-size `O(L)` compilation** whenever every guard variable `g` is unmodified before
///    the instruction that reads it (covers all `k <= 64` independent or layered additive guards!).
/// 2. **Exact dynamic-guard compilation** (tracking Boolean support expressions through prior
///    mutations) when guards are written before being tested, subject to `max_nodes`.
///
/// Returns `None` if `ops` contains deltas or exceeds `max_nodes`.
#[must_use]
pub fn compile_edge_dd(
    ops: &[CompactOp],
    width: usize,
    max_nodes: Option<usize>,
) -> Option<EdgeDd> {
    if width == 0 || ops.iter().any(CompactOp::is_delta) {
        return None;
    }
    let cap = max_nodes.unwrap_or(MAX_EDGE_DD_NODES);
    let mut b = EdgeDdBuilder::new(width, cap);

    // Check whether every guard variable tested at step `i` is unmodified by ops `0..i`.
    let mut written_before = vec![false; width];
    let mut all_guards_initial = true;
    for op in ops {
        if op.guard_slice().iter().any(|&g| written_before[g as usize]) {
            all_guards_initial = false;
            break;
        }
        written_before[op.sources[0] as usize] = true;
        for &t in op.target_slice() {
            written_before[t as usize] = true;
        }
    }

    if all_guards_initial {
        // Reverse single-pass exact O(L) EFMDD compilation!
        // Each guarded op adds at most `nguard` (1 or 2) nodes and NEVER explodes into 2^k leaves!
        let mut cur = EdgeRef {
            op: EdgeOp::identity(),
            target: EDGE_DD_TERMINAL,
        };
        for op in ops.iter().rev() {
            let step_op = EdgeOp::single(*op);
            match op.nguard {
                0 => {
                    cur = EdgeRef {
                        op: step_op.then(&cur.op),
                        target: cur.target,
                    };
                }
                1 => {
                    let g0 = op.guards[0];
                    let lo = cur.clone();
                    let hi = EdgeRef {
                        op: step_op.then(&cur.op),
                        target: cur.target,
                    };
                    cur = b.mk(g0, lo, hi)?;
                }
                2 => {
                    let (g0, g1) = (op.guards[0], op.guards[1]);
                    let (v_hi, v_lo) = if g0 < g1 { (g0, g1) } else { (g1, g0) };
                    let inner_hi = EdgeRef {
                        op: step_op.then(&cur.op),
                        target: cur.target,
                    };
                    let inner = b.mk(v_lo, cur.clone(), inner_hi)?;
                    cur = b.mk(v_hi, cur, inner)?;
                }
                _ => return None,
            }
        }
        return Some(b.finish(cur));
    }

    // Dynamic-guard mode (when an op writes/clears a guard tested by a later op):
    // Track symbolic Boolean support of each variable via small DNF/BDD? For compact
    // dynamic-guard programs (distinct variables tested <= 12), recursively branch on
    // initial support of the first undecided variable affecting the active guard!
    let mut guard_vars_init: Vec<u32> = Vec::new();
    collect_guard_cone_vars(ops, width, &mut guard_vars_init);
    if guard_vars_init.len() > 12 {
        return None;
    }
    let mut fixed = vec![0i8; width]; // 0 = unknown, -1 = zero, +1 = positive
    let root = build_dynamic_edge_dd(&mut b, ops, &guard_vars_init, 0, &mut fixed)?;
    Some(b.finish(root))
}

fn collect_guard_cone_vars(ops: &[CompactOp], width: usize, out: &mut Vec<u32>) {
    let mut needed = vec![false; width];
    for op in ops.iter().rev() {
        let writes_needed =
            needed[op.sources[0] as usize] || op.target_slice().iter().any(|&t| needed[t as usize]);
        if writes_needed {
            needed[op.sources[0] as usize] = true;
            for &g in op.guard_slice() {
                needed[g as usize] = true;
            }
        }
        for &g in op.guard_slice() {
            needed[g as usize] = true;
        }
    }
    for (v, &n) in needed.iter().enumerate() {
        if n {
            out.push(v as u32);
        }
    }
}

fn build_dynamic_edge_dd(
    b: &mut EdgeDdBuilder,
    ops: &[CompactOp],
    vars: &[u32],
    idx: usize,
    fixed: &mut [i8],
) -> Option<EdgeRef> {
    if idx == vars.len() {
        // All guard-cone initial supports are fixed: trace exact Boolean support through `ops`
        // and collect the exact sequence of fired unguarded elementary ops!
        let mut pos = vec![false; b.width];
        for (v, &f) in fixed.iter().enumerate() {
            pos[v] = f > 0;
        }
        let mut fired = EdgeOp::identity();
        for op in ops {
            let ok = op.guard_slice().iter().all(|&g| pos[g as usize]);
            if ok {
                let s = op.sources[0] as usize;
                fired.ops.push(CompactOp::from_slices(
                    op.src_slice(),
                    &[],
                    op.target_slice(),
                ));
                if pos[s] {
                    pos[s] = false;
                    for &t in op.target_slice() {
                        pos[t as usize] = true;
                    }
                }
            }
        }
        return Some(EdgeRef {
            op: fired,
            target: EDGE_DD_TERMINAL,
        });
    }
    let v = vars[idx];
    fixed[v as usize] = -1;
    let lo = build_dynamic_edge_dd(b, ops, vars, idx + 1, fixed)?;
    fixed[v as usize] = 1;
    let hi = build_dynamic_edge_dd(b, ops, vars, idx + 1, fixed)?;
    fixed[v as usize] = 0;
    b.mk(v, lo, hi)
}

/// Count guard-relevant variables in a flat D0 op list (identical cone definition to `LeafMatrix` v1).
#[must_use]
pub fn count_relevant_guard_vars(ops: &[CompactOp], width: usize) -> usize {
    let mut rel = vec![false; width];
    for op in ops.iter().rev() {
        if op
            .target_slice()
            .iter()
            .any(|&t| (t as usize) < width && rel[t as usize])
        {
            for &s in op.src_slice() {
                if (s as usize) < width {
                    rel[s as usize] = true;
                }
            }
        }
        for &g in op.guard_slice() {
            if (g as usize) < width {
                rel[g as usize] = true;
            }
        }
    }
    rel.iter().filter(|&&b| b).count()
}

fn fmt_edge_ref(out: &mut String, e: &EdgeRef) {
    out.push_str("([");
    for (i, op) in e.op.ops.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(out, "{}->(", op.sources[0]);
        for (j, &t) in op.target_slice().iter().enumerate() {
            if j > 0 {
                out.push(',');
            }
            let _ = write!(out, "{t}");
        }
        out.push(')');
    }
    let _ = write!(out, "]@{})", e.target);
}

/// Format an `EdgeDd` into a canonical, lossless round-trip text representation.
#[must_use]
pub fn format_edge_dd(ed: &EdgeDd) -> String {
    let mut out = String::new();
    let _ = write!(out, "edgedd(width={}, root=", ed.width);
    fmt_edge_ref(&mut out, &ed.root);
    out.push_str(") {");
    for (idx, node) in ed.nodes.iter().enumerate().skip(1) {
        if let EdgeNode::Branch { var, lo, hi } = node {
            if idx > 1 {
                out.push(';');
            }
            let _ = write!(out, " {idx}:v{var}?");
            fmt_edge_ref(&mut out, hi);
            out.push(':');
            fmt_edge_ref(&mut out, lo);
        }
    }
    if ed.nodes.len() > 1 {
        out.push(' ');
    }
    out.push('}');
    out
}

fn parse_u32_tok(s: &str, label: &str) -> Result<u32, EvalError> {
    s.trim()
        .parse::<u32>()
        .map_err(|_| EvalError::InvalidInput(format!("invalid {label} in EdgeDd: {s:?}")))
}

fn parse_edge_ref(s: &str, width: usize, max_target: usize) -> Result<EdgeRef, EvalError> {
    let inner = s
        .trim()
        .strip_prefix("([")
        .and_then(|r| r.strip_suffix(')'))
        .ok_or_else(|| EvalError::InvalidInput(format!("invalid EdgeRef syntax: {s:?}")))?;
    let (ops_str, tgt_str) = inner
        .rsplit_once("]@")
        .ok_or_else(|| EvalError::InvalidInput(format!("missing ']@' in EdgeRef: {s:?}")))?;
    let target = parse_u32_tok(tgt_str, "target")?;
    if (target as usize) >= max_target {
        return Err(EvalError::InvalidInput(format!(
            "EdgeRef target {target} out of range (max {max_target})"
        )));
    }
    let mut ops = SmallVec::new();
    let mut rest = ops_str.trim();
    while !rest.is_empty() {
        let arrow = rest
            .find("->(")
            .ok_or_else(|| EvalError::InvalidInput(format!("missing '->(' in EdgeOp: {rest:?}")))?;
        let src = parse_u32_tok(&rest[..arrow], "source")?;
        if (src as usize) >= width {
            return Err(EvalError::InvalidInput(format!(
                "EdgeOp source {src} out of range for width {width}"
            )));
        }
        let after_arrow = &rest[arrow + 3..];
        let close = after_arrow
            .find(')')
            .ok_or_else(|| EvalError::InvalidInput("unclosed target list in EdgeOp".into()))?;
        let tgts_str = after_arrow[..close].trim();
        let mut tgts: SmallVec<[u32; 2]> = SmallVec::new();
        if !tgts_str.is_empty() {
            for tok in tgts_str.split(',') {
                let t = parse_u32_tok(tok, "target var")?;
                if (t as usize) >= width || tgts.len() >= 2 {
                    return Err(EvalError::InvalidInput(format!(
                        "invalid EdgeOp target {t} for width {width}"
                    )));
                }
                tgts.push(t);
            }
        }
        ops.push(make_d0_op(src, &[], &tgts));
        rest = after_arrow[close + 1..].trim();
        if let Some(next) = rest.strip_prefix(',') {
            rest = next.trim();
            if rest.is_empty() {
                return Err(EvalError::InvalidInput("trailing comma in EdgeOp".into()));
            }
        } else if !rest.is_empty() {
            return Err(EvalError::InvalidInput(format!(
                "unexpected trailing tokens in EdgeOp: {rest:?}"
            )));
        }
    }
    Ok(EdgeRef {
        op: EdgeOp { ops },
        target,
    })
}

/// Parse an `EdgeDd` formatted by [`format_edge_dd`].
pub fn parse_edge_dd(expr: &str) -> Result<EdgeDd, EvalError> {
    let s = expr.trim();
    let rest = s
        .strip_prefix("edgedd(")
        .ok_or_else(|| EvalError::InvalidInput("expected 'edgedd(' prefix".into()))?;
    let brace = rest
        .find('{')
        .ok_or_else(|| EvalError::InvalidInput("expected '{' in EdgeDd".into()))?;
    let header = rest[..brace]
        .trim()
        .strip_suffix(')')
        .ok_or_else(|| EvalError::InvalidInput("expected ')' before '{' in EdgeDd".into()))?;
    let body = rest[brace + 1..]
        .trim()
        .strip_suffix('}')
        .ok_or_else(|| EvalError::InvalidInput("expected closing '}' in EdgeDd".into()))?
        .trim();

    let (w_part, root_part) = header
        .split_once(", root=")
        .ok_or_else(|| EvalError::InvalidInput("expected 'width=W, root=...' header".into()))?;
    let width_str = w_part
        .trim()
        .strip_prefix("width=")
        .ok_or_else(|| EvalError::InvalidInput("expected 'width=' in EdgeDd header".into()))?;
    let width = width_str
        .trim()
        .parse::<usize>()
        .map_err(|_| EvalError::InvalidInput("invalid width in EdgeDd".into()))?;
    if width == 0 {
        return Err(EvalError::InvalidInput("EdgeDd width must be >= 1".into()));
    }

    let mut nodes = vec![EdgeNode::Terminal];
    if !body.is_empty() {
        for item in body.split(';') {
            let item = item.trim();
            if item.is_empty() {
                continue;
            }
            if nodes.len() >= MAX_EDGE_DD_NODES {
                return Err(EvalError::InvalidInput("EdgeDd exceeds node cap".into()));
            }
            let (id_part, rest_node) = item
                .split_once(":v")
                .ok_or_else(|| EvalError::InvalidInput(format!("expected 'id:v...' in {item:?}")))?;
            let id = parse_u32_tok(id_part, "node id")? as usize;
            if id != nodes.len() {
                return Err(EvalError::InvalidInput(format!(
                    "expected sequential EdgeDd node id {}, got {id}",
                    nodes.len()
                )));
            }
            let (var_str, edges_str) = rest_node
                .split_once('?')
                .ok_or_else(|| EvalError::InvalidInput(format!("expected '?' in {item:?}")))?;
            let var = parse_u32_tok(var_str, "branch var")?;
            if (var as usize) >= width {
                return Err(EvalError::InvalidInput(format!(
                    "branch var {var} out of range for width {width}"
                )));
            }
            let (hi_str, lo_str) = edges_str
                .split_once("):")
                .ok_or_else(|| EvalError::InvalidInput(format!("expected '):' in {item:?}")))?;
            let hi_owned = format!("{hi_str})");
            let hi = parse_edge_ref(&hi_owned, width, id)?;
            let lo = parse_edge_ref(lo_str, width, id)?;
            nodes.push(EdgeNode::Branch { var, lo, hi });
        }
    }
    let root = parse_edge_ref(root_part, width, nodes.len())?;
    let hash = compute_edge_dd_hash(width, &nodes, &root);
    Ok(EdgeDd {
        width,
        nodes,
        root,
        hash,
    })
}

fn mark_op_written(op: &CompactOp, written: &mut [bool]) {
    written[op.sources[0] as usize] = true;
    for &t in op.target_slice() {
        written[t as usize] = true;
    }
}

fn op_writes_var(op: &CompactOp, var: u32) -> bool {
    op.sources[0] == var || op.target_slice().contains(&var)
}

/// Fast-path zero-auxiliary `O(nodes)` chain decompiler for series-parallel `EdgeDd`s.
/// Preserves exact `EdgeDdHash` whenever `ops` touches all principal variables.
fn try_decompile_edge_dd_chain(ed: &EdgeDd) -> Option<Vec<CompactOp>> {
    let mut ops = Vec::new();
    let mut written = vec![false; ed.width];
    let mut cur = ed.root.clone();
    let mut steps = 0usize;
    loop {
        for &op in &cur.op.ops {
            ops.push(make_d0_op(op.sources[0], &[], op.target_slice()));
            mark_op_written(&op, &mut written);
        }
        if cur.target == EDGE_DD_TERMINAL {
            return Some(ops);
        }
        steps += 1;
        if steps > ed.nodes.len() {
            return None;
        }
        let EdgeNode::Branch { var: g, lo, hi } = &ed.nodes[cur.target as usize] else {
            return None;
        };
        let g = *g;
        // Pattern 1: 1-guard diamond `lo.target == hi.target` and `hi.op` ends with `lo.op`.
        if lo.target == hi.target
            && hi.op.ops.len() >= lo.op.ops.len()
            && !written[g as usize]
        {
            let diff = hi.op.ops.len() - lo.op.ops.len();
            if hi.op.ops[diff..] == lo.op.ops[..]
                && !hi.op.ops[..diff]
                    .iter()
                    .any(|o| op_writes_var(o, g))
            {
                for op in &hi.op.ops[..diff] {
                    ops.push(make_d0_op(op.sources[0], &[g], op.target_slice()));
                    mark_op_written(op, &mut written);
                }
                cur = lo.clone();
                continue;
            }
        }
        // Pattern 2: 2-guard diamond `hi = ([], Branch(g2, lo2 == lo, hi2))`.
        if hi.op.is_identity() && hi.target != EDGE_DD_TERMINAL && !written[g as usize] {
            if let EdgeNode::Branch {
                var: g2,
                lo: lo2,
                hi: hi2,
            } = &ed.nodes[hi.target as usize]
            {
                let g2 = *g2;
                if lo == lo2
                    && lo2.target == hi2.target
                    && hi2.op.ops.len() >= lo2.op.ops.len()
                    && !written[g2 as usize]
                {
                    let diff = hi2.op.ops.len() - lo2.op.ops.len();
                    if hi2.op.ops[diff..] == lo2.op.ops[..]
                        && !hi2.op.ops[..diff]
                            .iter()
                            .any(|o| op_writes_var(o, g) || op_writes_var(o, g2))
                    {
                        for op in &hi2.op.ops[..diff] {
                            ops.push(make_d0_op(op.sources[0], &[g, g2], op.target_slice()));
                            mark_op_written(op, &mut written);
                        }
                        cur = lo.clone();
                        continue;
                    }
                }
            }
        }
        return None;
    }
}

fn collect_topo_branch_nodes(ed: &EdgeDd) -> Vec<u32> {
    let mut visited = vec![false; ed.nodes.len()];
    let mut post = Vec::new();
    fn dfs(ed: &EdgeDd, u: u32, visited: &mut [bool], post: &mut Vec<u32>) {
        if u == EDGE_DD_TERMINAL || visited[u as usize] {
            return;
        }
        visited[u as usize] = true;
        if let EdgeNode::Branch { lo, hi, .. } = &ed.nodes[u as usize] {
            dfs(ed, lo.target, visited, post);
            dfs(ed, hi.target, visited, post);
        }
        post.push(u);
    }
    dfs(ed, ed.root.target, &mut visited, &mut post);
    post.reverse();
    post
}

/// General `O(nodes + edge_ops)` DAG compiler for arbitrary `EdgeDd`s using strictly clean D0
/// auxiliary path/guard flags (zero `2^k` leaf explosion).
fn compile_edge_dd_dag_ops(ed: &EdgeDd) -> Vec<CompactOp> {
    let w = ed.width;
    let topo = collect_topo_branch_nodes(ed);
    let mut ops = Vec::new();
    if topo.is_empty() {
        for &op in &ed.root.op.ops {
            ops.push(make_d0_op(op.sources[0], &[], op.target_slice()));
        }
        return ops;
    }

    let mut next_aux = w as u32;
    let mut alloc = || {
        let id = next_aux;
        next_aux += 1;
        id
    };
    let tok = alloc();
    let tmp = alloc();

    let mut branch_vars: Vec<u32> = Vec::new();
    for &u in &topo {
        if let EdgeNode::Branch { var, .. } = ed.nodes[u as usize] {
            branch_vars.push(var);
        }
    }
    branch_vars.sort_unstable();
    branch_vars.dedup();

    let mut pos_flag: FxHashMap<u32, u32> = FxHashMap::default();
    let mut neg_flag: FxHashMap<u32, u32> = FxHashMap::default();
    for &v in &branch_vars {
        pos_flag.insert(v, alloc());
        neg_flag.insert(v, alloc());
    }
    let mut reach: FxHashMap<u32, u32> = FxHashMap::default();
    for &u in &topo {
        reach.insert(u, alloc());
    }

    // 1. Snapshot total positive token `tok = sum x_v` and `pos_flag[v] = initial[v]`.
    for v in 0..w as u32 {
        ops.push(make_d0_op(v, &[], &[tmp, tok]));
        if let Some(&pf) = pos_flag.get(&v) {
            ops.push(make_d0_op(tmp, &[], &[v, pf]));
        } else {
            ops.push(make_d0_op(tmp, &[], &[v]));
        }
    }
    // 2. Build `neg_flag[v] > 0 iff initial[v] == 0 && tok > 0`.
    for &v in &branch_vars {
        let pf = pos_flag[&v];
        let nf = neg_flag[&v];
        ops.push(make_d0_op(tok, &[], &[tmp, nf]));
        ops.push(make_d0_op(tmp, &[], &[tok]));
        ops.push(make_d0_op(nf, &[pf], &[]));
    }
    // 3. Execute root edge ops unconditionally, then activate `reach[root.target]`.
    for &op in &ed.root.op.ops {
        ops.push(make_d0_op(op.sources[0], &[], op.target_slice()));
    }
    ops.push(make_d0_op(tok, &[], &[reach[&ed.root.target]]));

    // 4. Execute each branch node in topological order from root down to Terminal.
    for &u in &topo {
        let EdgeNode::Branch { var, lo, hi } = &ed.nodes[u as usize] else {
            continue;
        };
        let ru = reach[&u];
        let nf = neg_flag[var];
        let pf = pos_flag[var];

        for &op in &lo.op.ops {
            ops.push(make_d0_op(op.sources[0], &[ru, nf], op.target_slice()));
        }
        if lo.target != EDGE_DD_TERMINAL {
            ops.push(make_d0_op(ru, &[nf], &[reach[&lo.target]]));
        } else {
            ops.push(make_d0_op(ru, &[nf], &[]));
        }

        for &op in &hi.op.ops {
            ops.push(make_d0_op(op.sources[0], &[ru, pf], op.target_slice()));
        }
        if hi.target != EDGE_DD_TERMINAL {
            ops.push(make_d0_op(ru, &[pf], &[reach[&hi.target]]));
        } else {
            ops.push(make_d0_op(ru, &[pf], &[]));
        }
    }

    // 5. Clean all persistent flag auxiliaries back to 0 for exact multi-step equivalence.
    for &v in &branch_vars {
        ops.push(make_d0_op(pos_flag[&v], &[], &[]));
        ops.push(make_d0_op(neg_flag[&v], &[], &[]));
    }
    ops
}

/// Resynthesize an `EdgeDd` directly into a compact guarded D0 program (`MatrixSynthesis`) in
/// `O(nodes + edge_ops)` without exploding to `2^k` leaves.
pub fn resynthesize_edge_dd(
    ed: &EdgeDd,
    max_ops: Option<usize>,
) -> Result<MatrixSynthesis, EvalError> {
    if ed.width == 0 {
        return Err(EvalError::InvalidInput("EdgeDd width must be >= 1".into()));
    }
    let raw_ops = try_decompile_edge_dd_chain(ed).unwrap_or_else(|| compile_edge_dd_dag_ops(ed));
    let (final_ops, final_width) = finalize_ops_with_clear_and_pad(&raw_ops, ed.width);
    encode_synthesis(final_ops, ed.width, final_width, max_ops)
}
