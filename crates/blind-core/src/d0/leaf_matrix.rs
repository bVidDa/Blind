use blind_bigint::{Nat, SignedInt};
use blind_ir::{CompactOp, Hasher128};
use core::fmt::{self, Write as _};
use rustc_hash::FxHashMap;
use smallvec::SmallVec;
use std::collections::BTreeMap;

use crate::d0::leaf_synth::synthesize_leaf_matrix_impl;
use crate::d0::matrix::{MatrixHash, NatMatrix};
use crate::d0::synthesis::{make_d0_op, nat_bit, MatrixSynthesis};
use crate::types::EvalError;

/// Inspect matrices to determine whether binary doubling (`s0, s1`) or fanout (`fan`) scratches are needed.
pub(crate) fn matrix_scratch_needs(mats: &[&NatMatrix]) -> (bool, bool) {
    let (mut need_doubling, mut need_fan) = (false, false);
    for mat in mats {
        for c in 0..mat.cols {
            let mb = (0..mat.rows)
                .map(|r| mat.get(r, c).bit_len() as usize)
                .max()
                .unwrap_or(0);
            need_doubling |= mb >= 2;
            for b in 0..mb {
                let ones = (0..mat.rows)
                    .filter(|&r| nat_bit(mat.get(r, c), b as u64))
                    .count();
                need_fan |= ones + if b + 1 < mb { 2 } else { 0 } >= 3;
            }
        }
    }
    (need_doubling, need_fan)
}

/// Destructively add `src` into every register in `dsts`, leaving `src == 0` and `fan == 0`.
pub(crate) fn emit_fanout_move(ops: &mut Vec<CompactOp>, src: u32, dsts: &[u32], fan: Option<u32>) {
    match dsts.len() {
        0 => ops.push(make_d0_op(src, &[], &[])),
        1 => ops.push(make_d0_op(src, &[], &[dsts[0]])),
        2 => ops.push(make_d0_op(src, &[], &[dsts[0], dsts[1]])),
        len => {
            let (mut cur, mut alt) = (src, fan.expect("fan scratch required"));
            for &d in &dsts[..len - 2] {
                ops.push(make_d0_op(cur, &[], &[d, alt]));
                core::mem::swap(&mut cur, &mut alt);
            }
            ops.push(make_d0_op(cur, &[], &[dsts[len - 2], dsts[len - 1]]));
        }
    }
}

/// Add `mat[:, col] * x[src]` into `dst_offset..dst_offset + mat.rows` via O(log M) binary doubling.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_col_binary_doubling(
    ops: &mut Vec<CompactOp>,
    src: u32,
    mat: &NatMatrix,
    col: usize,
    dst_offset: u32,
    s0: Option<u32>,
    s1: Option<u32>,
    fan: Option<u32>,
) {
    let mb = (0..mat.rows)
        .map(|r| mat.get(r, col).bit_len() as usize)
        .max()
        .unwrap_or(0);
    if mb == 0 {
        ops.push(make_d0_op(src, &[], &[]));
        return;
    }
    let mut targets = Vec::with_capacity(mat.rows + 2);
    for b in 0..mb {
        targets.clear();
        for r in 0..mat.rows {
            if nat_bit(mat.get(r, col), b as u64) {
                targets.push(dst_offset + r as u32);
            }
        }
        if b + 1 < mb {
            let (r0, r1) = (s0.expect("s0"), s1.expect("s1"));
            targets.extend([r0, r1]);
            emit_fanout_move(ops, src, &targets, fan);
            ops.push(make_d0_op(r0, &[], &[src]));
            ops.push(make_d0_op(r1, &[], &[src]));
        } else {
            emit_fanout_move(ops, src, &targets, fan);
        }
    }
}

/// Deterministic 128-bit canonical hash of a reduced ordered [`LeafMatrix`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct LeafMatrixHash(pub [u8; 16]);

impl fmt::Debug for LeafMatrixHash {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for b in self.0 {
            write!(f, "{b:02x}")?;
        }
        Ok(())
    }
}

/// Node in a canonical reduced ordered BDD mapping positivity masks to [`NatMatrix`] leaves.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LeafNode {
    Leaf {
        mat_hash: MatrixHash,
        mat: NatMatrix,
    },
    Branch {
        var: u32,
        if_zero: usize,
        if_pos: usize,
    },
}

/// Canonical "Matriz con Hojas" (ROBDD of guarded D0 transition matrices).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LeafMatrix {
    pub width: usize,
    pub root: usize,
    pub nodes: Vec<LeafNode>,
    pub hash: LeafMatrixHash,
}

impl LeafMatrix {
    fn eval_by(&self, mut is_pos: impl FnMut(u32) -> bool) -> &NatMatrix {
        let mut cur = self.root;
        loop {
            match &self.nodes[cur] {
                LeafNode::Leaf { mat, .. } => return mat,
                LeafNode::Branch {
                    var,
                    if_zero,
                    if_pos,
                } => {
                    cur = if is_pos(*var) { *if_pos } else { *if_zero };
                }
            }
        }
    }

    /// Evaluate the leaf matrix selected by `mask_bits` (`true` => variable > 0).
    #[must_use]
    pub fn eval_mask(&self, mask_bits: &[bool]) -> &NatMatrix {
        self.eval_by(|v| mask_bits.get(v as usize).copied().unwrap_or(false))
    }

    /// Evaluate the leaf matrix selected by bitmask `mask` (for `width <= 64`).
    #[must_use]
    pub fn eval_u64_mask(&self, mask: u64) -> &NatMatrix {
        self.eval_by(|v| v < 64 && ((mask >> v) & 1) != 0)
    }
}

pub(crate) struct BddBuilder {
    pub(crate) width: usize,
    nodes: Vec<LeafNode>,
    leaf_intern: FxHashMap<MatrixHash, SmallVec<[usize; 1]>>,
    branch_intern: FxHashMap<(u32, usize, usize), usize>,
}

impl BddBuilder {
    pub(crate) fn new(width: usize) -> Self {
        Self {
            width,
            nodes: Vec::new(),
            leaf_intern: FxHashMap::default(),
            branch_intern: FxHashMap::default(),
        }
    }

    #[inline]
    pub(crate) fn node_count(&self) -> usize {
        self.nodes.len()
    }

    pub(crate) fn mk_leaf(&mut self, mat: NatMatrix) -> usize {
        if let Some(bucket) = self.leaf_intern.get(&mat.hash) {
            for &id in bucket {
                if matches!(&self.nodes[id], LeafNode::Leaf { mat: e, .. } if e == &mat) {
                    return id;
                }
            }
        }
        let (mat_hash, id) = (mat.hash, self.nodes.len());
        self.nodes.push(LeafNode::Leaf { mat_hash, mat });
        self.leaf_intern.entry(mat_hash).or_default().push(id);
        id
    }

    pub(crate) fn mk_branch(&mut self, var: u32, if_zero: usize, if_pos: usize) -> usize {
        if if_zero == if_pos {
            return if_zero;
        }
        let key = (var, if_zero, if_pos);
        if let Some(&id) = self.branch_intern.get(&key) {
            return id;
        }
        let id = self.nodes.len();
        self.nodes.push(LeafNode::Branch {
            var,
            if_zero,
            if_pos,
        });
        self.branch_intern.insert(key, id);
        id
    }

    pub(crate) fn top_var(&self, node: usize) -> u32 {
        match self.nodes[node] {
            LeafNode::Branch { var, .. } => var,
            LeafNode::Leaf { .. } => u32::MAX,
        }
    }

    pub(crate) fn cofactor(&self, node: usize, var: u32) -> (usize, usize) {
        match self.nodes[node] {
            LeafNode::Branch {
                var: v,
                if_zero,
                if_pos,
            } if v == var => (if_zero, if_pos),
            _ => (node, node),
        }
    }

    /// Ordered ROBDD branch insertion supporting arbitrary input variable ordering.
    fn bdd_branch(&mut self, var: u32, if_zero: usize, if_pos: usize) -> usize {
        if if_zero == if_pos {
            return if_zero;
        }
        let top = self.top_var(if_zero).min(self.top_var(if_pos));
        if var < top {
            return self.mk_branch(var, if_zero, if_pos);
        }
        let (z0, z1) = self.cofactor(if_zero, top);
        let (p0, p1) = self.cofactor(if_pos, top);
        let c0 = if top == var {
            z0
        } else {
            self.bdd_branch(var, z0, p0)
        };
        let c1 = if top == var {
            p1
        } else {
            self.bdd_branch(var, z1, p1)
        };
        self.mk_branch(top, c0, c1)
    }

    /// Re-number reachable nodes in deterministic post-order (`if_zero` before `if_pos`).
    pub(crate) fn canonicalize(self, root: usize) -> LeafMatrix {
        let mut remap = vec![usize::MAX; self.nodes.len()];
        let mut out_nodes = Vec::new();
        let mut stack = vec![(root, false)];
        while let Some((idx, expanded)) = stack.pop() {
            if remap[idx] != usize::MAX {
                continue;
            }
            if expanded {
                let node = match &self.nodes[idx] {
                    LeafNode::Leaf { mat_hash, mat } => LeafNode::Leaf {
                        mat_hash: *mat_hash,
                        mat: mat.clone(),
                    },
                    LeafNode::Branch {
                        var,
                        if_zero,
                        if_pos,
                    } => LeafNode::Branch {
                        var: *var,
                        if_zero: remap[*if_zero],
                        if_pos: remap[*if_pos],
                    },
                };
                remap[idx] = out_nodes.len();
                out_nodes.push(node);
            } else {
                stack.push((idx, true));
                if let LeafNode::Branch {
                    if_zero, if_pos, ..
                } = self.nodes[idx]
                {
                    if remap[if_pos] == usize::MAX {
                        stack.push((if_pos, false));
                    }
                    if remap[if_zero] == usize::MAX {
                        stack.push((if_zero, false));
                    }
                }
            }
        }
        out_nodes.shrink_to_fit();
        let canon_root = remap[root];
        let hash = compute_leaf_matrix_hash(self.width, canon_root, &out_nodes);
        LeafMatrix {
            width: self.width,
            root: canon_root,
            nodes: out_nodes,
            hash,
        }
    }
}

fn compute_leaf_matrix_hash(width: usize, root: usize, nodes: &[LeafNode]) -> LeafMatrixHash {
    let mut h = Hasher128::new();
    h.write_u64(width as u64);
    h.write_u64(root as u64);
    h.write_u64(nodes.len() as u64);
    for node in nodes {
        match node {
            LeafNode::Leaf { mat_hash, .. } => {
                h.write_u8(0);
                h.write_bytes(&mat_hash.0);
            }
            LeafNode::Branch {
                var,
                if_zero,
                if_pos,
            } => {
                h.write_u8(1);
                h.write_u32(*var);
                h.write_u64(*if_zero as u64);
                h.write_u64(*if_pos as u64);
            }
        }
    }
    LeafMatrixHash(h.finish().0)
}

/// Compile a guarded D0 pass (`ops`, `width`) into its canonical ROBDD `LeafMatrix`.
#[must_use]
pub fn compile_leaf_matrix(
    ops: &[CompactOp],
    width: usize,
    max_relevant_vars: usize,
) -> Option<LeafMatrix> {
    if width == 0 || ops.iter().any(CompactOp::is_delta) {
        return None;
    }
    let in_bounds = ops.iter().all(|op| {
        op.src_slice()
            .iter()
            .chain(op.guard_slice())
            .chain(op.target_slice())
            .all(|&v| (v as usize) < width)
    });
    if !in_bounds {
        return None;
    }

    let mut rel = vec![false; width];
    for op in ops.iter().rev() {
        if op.target_slice().iter().any(|&t| rel[t as usize]) {
            for &s in op.src_slice() {
                rel[s as usize] = true;
            }
        }
        for &g in op.guard_slice() {
            rel[g as usize] = true;
        }
    }
    let relevant: Vec<u32> = (0..width).filter(|&i| rel[i]).map(|i| i as u32).collect();
    if relevant.len() > max_relevant_vars
        || relevant.len() > crate::d0::leaf_algebra::MAX_SYMBOLIC_LEAF_REL_VARS
    {
        return None;
    }
    if relevant.len() > 8 {
        return crate::d0::leaf_algebra::compile_leaf_matrix_symbolic(
            ops,
            width,
            max_relevant_vars,
            crate::d0::leaf_algebra::MAX_BDD_NODES,
        );
    }

    let mut builder = BddBuilder::new(width);
    if relevant.is_empty() {
        let leaf = builder.mk_leaf(NatMatrix::from_d0_ops(ops, width));
        return Some(builder.canonicalize(leaf));
    }

    let (r, total_masks, words) = (
        relevant.len(),
        1usize << relevant.len(),
        ops.len().div_ceil(64).max(1),
    );
    let mut sig_cache: FxHashMap<Vec<u64>, usize> = FxHashMap::default();
    let mut layer = Vec::with_capacity(total_masks);
    let mut pos = vec![false; width];
    let mut active = Vec::with_capacity(ops.len());

    for mask in 0..total_masks {
        pos.fill(false);
        for (i, &var) in relevant.iter().enumerate() {
            pos[var as usize] = ((mask >> (r - 1 - i)) & 1) != 0;
        }
        let mut sig = vec![0u64; words];
        active.clear();
        for (idx, op) in ops.iter().enumerate() {
            if op.guard_slice().iter().all(|&g| pos[g as usize]) {
                sig[idx / 64] |= 1u64 << (idx % 64);
                if core::mem::replace(&mut pos[op.sources[0] as usize], false) {
                    for &d in op.target_slice() {
                        pos[d as usize] = true;
                    }
                }
                active.push(CompactOp::from_slices(
                    op.src_slice(),
                    &[],
                    op.target_slice(),
                ));
            }
        }
        let leaf_id = if let Some(&cached) = sig_cache.get(&sig) {
            cached
        } else {
            let id = builder.mk_leaf(NatMatrix::from_d0_ops(&active, width));
            sig_cache.insert(sig, id);
            id
        };
        layer.push(leaf_id);
    }

    for &var in relevant.iter().rev() {
        layer = (0..layer.len() / 2)
            .map(|k| builder.mk_branch(var, layer[2 * k], layer[2 * k + 1]))
            .collect();
    }
    Some(builder.canonicalize(layer[0]))
}

fn format_nat_matrix(out: &mut String, mat: &NatMatrix) {
    out.push('[');
    for r in 0..mat.rows {
        if r > 0 {
            out.push(',');
        }
        out.push('[');
        for c in 0..mat.cols {
            if c > 0 {
                out.push(',');
            }
            let _ = write!(out, "{}", mat.get(r, c).to_decimal_string());
        }
        out.push(']');
    }
    out.push(']');
}

fn format_node_ref(lm: &LeafMatrix, idx: usize, names: &[Option<String>], out: &mut String) {
    if let Some(name) = &names[idx] {
        out.push_str(name);
        return;
    }
    let LeafNode::Branch {
        var,
        if_zero,
        if_pos,
    } = lm.nodes[idx]
    else {
        unreachable!("all leaves receive let names");
    };
    let _ = write!(out, "(if v{var} ? ");
    format_node_ref(lm, if_pos, names, out);
    out.push_str(" : ");
    format_node_ref(lm, if_zero, names, out);
    out.push(')');
}

/// Format a [`LeafMatrix`] in compact canonical closed-language syntax.
#[must_use]
pub fn format_leaf_matrix(lm: &LeafMatrix) -> String {
    let mut out = format!("lm(width={}) {{ ", lm.width);
    if let LeafNode::Leaf { mat, .. } = &lm.nodes[lm.root] {
        format_nat_matrix(&mut out, mat);
        out.push_str(" }");
        return out;
    }

    let mut parents = vec![0usize; lm.nodes.len()];
    for node in &lm.nodes {
        if let LeafNode::Branch {
            if_zero, if_pos, ..
        } = *node
        {
            parents[if_zero] += 1;
            parents[if_pos] += 1;
        }
    }

    let mut names: Vec<Option<String>> = vec![None; lm.nodes.len()];
    let (mut lc, mut bc) = (0usize, 0usize);
    for (idx, node) in lm.nodes.iter().enumerate() {
        match node {
            LeafNode::Leaf { mat, .. } => {
                let name = format!("L{lc}");
                lc += 1;
                let _ = write!(out, "let {name} = ");
                format_nat_matrix(&mut out, mat);
                out.push_str("; ");
                names[idx] = Some(name);
            }
            LeafNode::Branch {
                var,
                if_zero,
                if_pos,
            } if idx != lm.root && parents[idx] >= 2 => {
                let name = format!("B{bc}");
                bc += 1;
                let _ = write!(out, "let {name} = if v{var} ? ");
                format_node_ref(lm, *if_pos, &names, &mut out);
                out.push_str(" : ");
                format_node_ref(lm, *if_zero, &names, &mut out);
                out.push_str("; ");
                names[idx] = Some(name);
            }
            LeafNode::Branch { .. } => {}
        }
    }

    if let LeafNode::Branch {
        var,
        if_zero,
        if_pos,
    } = lm.nodes[lm.root]
    {
        let _ = write!(out, "if v{var} ? ");
        format_node_ref(lm, if_pos, &names, &mut out);
        out.push_str(" : ");
        format_node_ref(lm, if_zero, &names, &mut out);
    }
    out.push_str(" }");
    out
}

struct Parser<'a> {
    s: &'a str,
    width: usize,
    builder: BddBuilder,
    env: FxHashMap<String, usize>,
}

impl<'a> Parser<'a> {
    fn err(&self, msg: impl Into<String>) -> EvalError {
        EvalError::InvalidInput(format!(
            "near {:?}: {}",
            &self.s[..self.s.len().min(24)],
            msg.into()
        ))
    }

    fn eat(&mut self, tok: &str) -> bool {
        self.s = self.s.trim_start();
        if let Some(rest) = self.s.strip_prefix(tok) {
            self.s = rest;
            true
        } else {
            false
        }
    }

    fn expect(&mut self, tok: &str) -> Result<(), EvalError> {
        if self.eat(tok) {
            Ok(())
        } else {
            Err(self.err(format!("expected '{tok}'")))
        }
    }

    fn eat_kw(&mut self, kw: &str) -> bool {
        self.s = self.s.trim_start();
        if let Some(rest) = self.s.strip_prefix(kw) {
            if rest.is_empty() || !rest.starts_with(|c: char| c.is_ascii_alphanumeric() || c == '_')
            {
                self.s = rest;
                return true;
            }
        }
        false
    }

    fn take_ident(&mut self) -> Result<&'a str, EvalError> {
        self.s = self.s.trim_start();
        let end = self
            .s
            .find(|c: char| !c.is_ascii_alphanumeric() && c != '_')
            .unwrap_or(self.s.len());
        if end == 0 {
            return Err(self.err("expected identifier"));
        }
        let (head, tail) = self.s.split_at(end);
        self.s = tail;
        Ok(head)
    }

    fn parse_nat(&mut self) -> Result<Nat, EvalError> {
        self.s = self.s.trim_start();
        let end = self
            .s
            .find(|c: char| !c.is_ascii_digit())
            .unwrap_or(self.s.len());
        let (head, tail) = self.s.split_at(end);
        self.s = tail;
        Nat::from_decimal_str(head).map_err(|e| self.err(e))
    }

    fn parse_matrix(&mut self) -> Result<usize, EvalError> {
        self.expect("[")?;
        let mut data = Vec::with_capacity(self.width * self.width);
        for r in 0..self.width {
            if r > 0 {
                self.expect(",")?;
            }
            self.expect("[")?;
            for c in 0..self.width {
                if c > 0 {
                    self.expect(",")?;
                }
                data.push(self.parse_nat()?);
            }
            self.expect("]")?;
        }
        self.expect("]")?;
        Ok(self
            .builder
            .mk_leaf(NatMatrix::from_dense(self.width, self.width, data)))
    }

    fn parse_expr(&mut self) -> Result<usize, EvalError> {
        if self.eat("(") {
            let inner = self.parse_expr()?;
            self.expect(")")?;
            return Ok(inner);
        }
        if self.s.trim_start().starts_with('[') {
            return self.parse_matrix();
        }
        if self.eat_kw("if") {
            let tok = self.take_ident()?;
            let var: u32 = tok
                .strip_prefix('v')
                .and_then(|s| s.parse().ok())
                .ok_or_else(|| self.err(format!("expected 'vK', got '{tok}'")))?;
            if (var as usize) >= self.width {
                return Err(self.err(format!("v{var} out of range for width {}", self.width)));
            }
            self.expect("?")?;
            let if_pos = self.parse_expr()?;
            self.expect(":")?;
            let if_zero = self.parse_expr()?;
            return Ok(self.builder.bdd_branch(var, if_zero, if_pos));
        }
        let ident = self.take_ident()?;
        self.env
            .get(ident)
            .copied()
            .ok_or_else(|| self.err(format!("undefined binding '{ident}'")))
    }
}

/// Parse a closed-language [`LeafMatrix`] and normalize it to its canonical ROBDD.
pub fn parse_leaf_matrix(input: &str) -> Result<LeafMatrix, EvalError> {
    let mut p = Parser {
        s: input,
        width: 0,
        builder: BddBuilder::new(0),
        env: FxHashMap::default(),
    };
    if !p.eat_kw("lm") {
        return Err(p.err("expected 'lm'"));
    }
    p.expect("(")?;
    if !p.eat_kw("width") {
        return Err(p.err("expected 'width'"));
    }
    p.expect("=")?;
    let width = p
        .parse_nat()?
        .to_usize()
        .filter(|&w| w >= 1)
        .ok_or_else(|| p.err("width must be >= 1"))?;
    p.width = width;
    p.builder.width = width;
    p.expect(")")?;
    p.expect("{")?;
    while p.eat_kw("let") {
        let name = p.take_ident()?.to_owned();
        p.expect("=")?;
        let val = p.parse_expr()?;
        p.expect(";")?;
        p.env.insert(name, val);
    }
    let root = p.parse_expr()?;
    p.expect("}")?;
    if !p.s.trim().is_empty() {
        return Err(p.err("unexpected trailing tokens"));
    }
    Ok(p.builder.canonicalize(root))
}

pub(crate) fn collect_topo_reachable(lm: &LeafMatrix) -> Result<Vec<usize>, EvalError> {
    if lm.width == 0 || lm.root >= lm.nodes.len() {
        return Err(EvalError::InvalidInput(
            "invalid LeafMatrix root or width".to_string(),
        ));
    }
    let mut seen = vec![false; lm.nodes.len()];
    let mut post = Vec::new();
    let mut stack = vec![(lm.root, false)];
    while let Some((idx, expanded)) = stack.pop() {
        if idx >= lm.nodes.len() {
            return Err(EvalError::InvalidInput(
                "LeafMatrix node out of bounds".to_string(),
            ));
        }
        if seen[idx] {
            continue;
        }
        if expanded {
            seen[idx] = true;
            post.push(idx);
        } else {
            stack.push((idx, true));
            match &lm.nodes[idx] {
                LeafNode::Leaf { mat, .. } if mat.rows != lm.width || mat.cols != lm.width => {
                    return Err(EvalError::InvalidInput(
                        "leaf matrix dimension mismatch".to_string(),
                    ));
                }
                LeafNode::Leaf { .. } => {}
                LeafNode::Branch {
                    var,
                    if_zero,
                    if_pos,
                } => {
                    if (*var as usize) >= lm.width || *if_zero == *if_pos {
                        return Err(EvalError::InvalidInput("invalid branch node".to_string()));
                    }
                    stack.push((*if_pos, false));
                    stack.push((*if_zero, false));
                }
            }
        }
    }
    post.reverse();
    Ok(post)
}

/// Inverse synthesis: produce a canonical guarded D0 program + PID realizing `lm` on `0..lm.width`.
pub fn synthesize_leaf_matrix(
    lm: &LeafMatrix,
    max_ops: Option<usize>,
) -> Result<MatrixSynthesis, EvalError> {
    synthesize_leaf_matrix_impl(lm, max_ops)
}

pub(crate) fn abs_nat(v: &SignedInt) -> Nat {
    if v.is_negative() {
        v.neg_ref().to_nat().unwrap()
    } else {
        v.to_nat().unwrap()
    }
}

pub(crate) fn feasible_regions(mut cs: Vec<(Vec<SignedInt>, bool)>) -> bool {
    loop {
        let mut distinct: BTreeMap<Vec<SignedInt>, bool> = BTreeMap::new();
        for (c, strict) in cs {
            let g = c.iter().filter(|a| !a.is_zero()).fold(Nat::ZERO, |acc, a| {
                if acc.is_zero() {
                    abs_nat(a)
                } else {
                    acc.gcd(&abs_nat(a))
                }
            });
            if g.is_zero() {
                if strict {
                    return false;
                }
                continue;
            }
            let row = if g.is_one() {
                c
            } else {
                let gs = SignedInt::from_nat(&g);
                c.into_iter().map(|v| v.div_floor(&gs)).collect()
            };
            distinct
                .entry(row)
                .and_modify(|s| *s |= strict)
                .or_insert(strict);
        }
        if distinct.is_empty() {
            return true;
        }
        cs = distinct.into_iter().collect();
        let col = (0..cs[0].0.len())
            .min_by_key(|&j| {
                cs.iter().filter(|(r, _)| r[j].is_positive()).count()
                    * cs.iter().filter(|(r, _)| r[j].is_negative()).count()
            })
            .unwrap_or(0);
        let (mut pos, mut neg, mut next) = (Vec::new(), Vec::new(), Vec::new());
        for (mut r, strict) in cs {
            let a = r.remove(col);
            if a.is_zero() {
                next.push((r, strict));
            } else if a.is_positive() {
                pos.push((r, strict, a));
            } else {
                neg.push((r, strict, a));
            }
        }
        for (p, ps, pa) in &pos {
            for (q, qs, qa) in &neg {
                next.push((
                    p.iter()
                        .zip(q)
                        .map(|(pj, qj)| pa.mul_ref(qj).sub_ref(&qa.mul_ref(pj)))
                        .collect(),
                    *ps || *qs,
                ));
            }
        }
        cs = next;
    }
}

pub(crate) fn push_cone(
    reg: &[(Vec<SignedInt>, bool)],
    mut v: Vec<SignedInt>,
    neg: bool,
    strict: bool,
) -> Option<Vec<(Vec<SignedInt>, bool)>> {
    if neg {
        for x in &mut v {
            *x = x.neg_ref();
        }
    }
    let mut out = reg.to_vec();
    out.push((v, strict));
    feasible_regions(out.clone()).then_some(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use blind_bigint::BitBudget;
    use blind_codec::{decode, Limits};
    use blind_ir::lower_tree;

    use crate::literal::eval_region_literal;

    fn verify_leaf_synthesis(lm: &LeafMatrix, syn: &MatrixSynthesis) {
        let n = lm.width;
        assert_eq!(syn.indexmap.len(), n);
        assert_eq!(syn.width, n + syn.auxiliaries);
        let ir = lower_tree(&decode(&syn.pid, &Limits::d0(), None).unwrap()).unwrap();
        assert_eq!(ir.width, syn.width);
        let budget = BitBudget::default();

        for mask in 0..(1usize << n) {
            let mask_bits: Vec<bool> = (0..n).map(|k| ((mask >> k) & 1) != 0).collect();
            let x_nat: Vec<Nat> = (0..n)
                .map(|k| {
                    if mask_bits[k] {
                        Nat::from_u64(3 + k as u64 * 2)
                    } else {
                        Nat::ZERO
                    }
                })
                .collect();
            let expected = lm.eval_mask(&mask_bits).mul_vec(&x_nat, &budget).unwrap();
            assert_eq!(lm.eval_u64_mask(mask as u64), lm.eval_mask(&mask_bits));
            let mut state = vec![Nat::from_u64(53); syn.width];
            for k in 0..n {
                state[syn.indexmap[k] as usize] = x_nat[k].clone();
            }
            let res = eval_region_literal(&ir, &state, &Nat::ONE, None, &budget).unwrap();
            for k in 0..n {
                assert_eq!(
                    res.values[syn.indexmap[k] as usize], expected[k],
                    "mask={mask:#b} k={k}"
                );
            }
            for (v, val) in res.values.iter().enumerate() {
                if !syn.indexmap.contains(&(v as u32)) {
                    assert!(val.is_zero(), "aux {v} nonzero: {val}");
                }
            }
        }
    }

    #[test]
    fn canonical_robdd_equivalence_across_different_guarded_programs() {
        let ops_a = vec![
            CompactOp::from_slices(&[1], &[0], &[2]),
            CompactOp::from_slices(&[2], &[0], &[1]),
        ];
        // Adds a redundant guard on v3 whose effect is subsumed by (1 | 0 | 2).
        let ops_b = vec![
            CompactOp::from_slices(&[1], &[0, 3], &[2]),
            CompactOp::from_slices(&[1], &[0], &[2]),
            CompactOp::from_slices(&[2], &[0], &[1]),
        ];
        let lm_a = compile_leaf_matrix(&ops_a, 4, 10).unwrap();
        let lm_b = compile_leaf_matrix(&ops_b, 4, 10).unwrap();
        assert_eq!(lm_a.hash, lm_b.hash);
        assert_eq!(lm_a, lm_b);

        let ops_c = vec![
            CompactOp::from_slices(&[0], &[1], &[2]),
            CompactOp::from_slices(&[2], &[3], &[0]),
        ];
        assert!(compile_leaf_matrix(&ops_c, 4, 1).is_none());
        assert!(compile_leaf_matrix(&ops_c, 4, 4).is_some());
    }

    #[test]
    fn closed_language_roundtrip_and_out_of_order_normalization() {
        let lm = compile_leaf_matrix(
            &[
                CompactOp::from_slices(&[0], &[1], &[2]),
                CompactOp::from_slices(&[1], &[2], &[0]),
            ],
            3,
            10,
        )
        .unwrap();
        let parsed = parse_leaf_matrix(&format_leaf_matrix(&lm)).unwrap();
        assert_eq!((&parsed, parsed.hash), (&lm, lm.hash));
        let lm_s = compile_leaf_matrix(&[CompactOp::from_slices(&[0], &[], &[1])], 2, 10).unwrap();
        assert_eq!(parse_leaf_matrix(&format_leaf_matrix(&lm_s)).unwrap(), lm_s);
        let unord = "lm(width=2) { let A = [[1,0],[0,1]]; let B = [[0,2],[3,1]]; if v1 ? (if v0 ? B : B) : (if v0 ? A : A) }";
        let (lm_u, lm_o) = (
            parse_leaf_matrix(unord).unwrap(),
            parse_leaf_matrix("lm(width=2) { if v1 ? [[0,2],[3,1]] : [[1,0],[0,1]] }").unwrap(),
        );
        assert_eq!((&lm_u, lm_u.hash), (&lm_o, lm_o.hash));
        assert!(parse_leaf_matrix("lm(width=0) { [[1]] }").is_err());
        assert!(
            parse_leaf_matrix("lm(width=2) { if v2 ? [[1,0],[0,1]] : [[1,0],[0,1]] }").is_err()
        );
    }

    #[test]
    fn synthesize_leaf_matrix_matches_literal_across_all_masks() {
        let spec = "lm(width=3) { let Z = [[0,0,0],[0,0,0],[0,0,0]]; let F = [[0,1,0],[1,1,0],[0,0,5]]; let G = [[2,0,10],[0,3,0],[1,0,1]]; if v0 ? (if v1 ? F : G) : (if v2 ? G : Z) }";
        let lm = parse_leaf_matrix(spec).unwrap();
        verify_leaf_synthesis(&lm, &synthesize_leaf_matrix(&lm, None).unwrap());
        let ops = vec![
            CompactOp::from_slices(&[0], &[1], &[2]),
            CompactOp::from_slices(&[1], &[2], &[0]),
            CompactOp::from_slices(&[2], &[0, 1], &[3]),
        ];
        let lm2 = compile_leaf_matrix(&ops, 4, 10).unwrap();
        verify_leaf_synthesis(&lm2, &synthesize_leaf_matrix(&lm2, None).unwrap());
        let lm1 = parse_leaf_matrix("lm(width=2) { [[0, 100], [1, 1]] }").unwrap();
        verify_leaf_synthesis(&lm1, &synthesize_leaf_matrix(&lm1, None).unwrap());
    }
}
