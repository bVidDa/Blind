//! `EdgeDd v3` — 256-Guard Edge-Factored Matrix Decision Diagram (`EFMDD`) over `Mask256`.
//!
//! Scales [`crate::d0::edge_dd::EdgeDd`] to `rel <= 256` active guard variables (`2^256` linear
//! regions) while keeping `LeafMatrix` v1 (`rel <= 8`) and `LeafMatrixHash` untouched.

use blind_bigint::{BitBudget, Nat};
use blind_ir::CompactOp;
use core::fmt::{self, Write as _};
use rustc_hash::FxHashMap;
use serde::{Deserialize, Serialize};
use smallvec::SmallVec;

use crate::d0::edge_dd::{EdgeOp, EdgeRef};
use crate::d0::matrix::NatMatrix;
use crate::d0::synthesis::{
    encode_synthesis, finalize_ops_with_clear_and_pad, make_d0_op, MatrixSynthesis,
};
use crate::literal::check_state_budget;
use crate::types::EvalError;

/// Maximum active guard variables supported by `EdgeDdV3`.
pub const MAX_EDGE_DD_V3_GUARDS: usize = 256;
/// Default maximum internal nodes permitted in an `EdgeDdV3`.
pub const MAX_EDGE_DD_V3_NODES: usize = 16_384;
/// Terminal node index representing the identity transformation `I`.
pub const EDGE_DD_V3_TERMINAL: u32 = 0;

/// Exact 256-bit guard/support bitset backed by `[u64; 4]` (zero heap allocations).
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Default, Serialize, Deserialize)]
pub struct Mask256(pub [u64; 4]);

impl Mask256 {
    pub const ZERO: Self = Self([0, 0, 0, 0]);

    #[inline]
    #[must_use]
    pub const fn bit(i: usize) -> Self {
        let mut w = [0u64; 4];
        if i < MAX_EDGE_DD_V3_GUARDS {
            w[i / 64] = 1u64 << (i % 64);
        }
        Self(w)
    }

    #[inline]
    #[must_use]
    pub const fn from_words(words: [u64; 4]) -> Self {
        Self(words)
    }

    #[inline]
    #[must_use]
    pub const fn from_u64(lo: u64) -> Self {
        Self([lo, 0, 0, 0])
    }

    #[inline]
    pub fn set(&mut self, i: usize) {
        if i < MAX_EDGE_DD_V3_GUARDS {
            self.0[i / 64] |= 1u64 << (i % 64);
        }
    }

    #[inline]
    pub fn clear(&mut self, i: usize) {
        if i < MAX_EDGE_DD_V3_GUARDS {
            self.0[i / 64] &= !(1u64 << (i % 64));
        }
    }

    #[inline]
    #[must_use]
    pub const fn get(&self, i: usize) -> bool {
        i < MAX_EDGE_DD_V3_GUARDS && ((self.0[i / 64] >> (i % 64)) & 1) != 0
    }

    #[inline]
    #[must_use]
    pub const fn union(self, other: Self) -> Self {
        Self([
            self.0[0] | other.0[0],
            self.0[1] | other.0[1],
            self.0[2] | other.0[2],
            self.0[3] | other.0[3],
        ])
    }

    #[inline]
    #[must_use]
    pub const fn intersect(self, other: Self) -> Self {
        Self([
            self.0[0] & other.0[0],
            self.0[1] & other.0[1],
            self.0[2] & other.0[2],
            self.0[3] & other.0[3],
        ])
    }

    #[inline]
    #[must_use]
    pub const fn difference(self, other: Self) -> Self {
        Self([
            self.0[0] & !other.0[0],
            self.0[1] & !other.0[1],
            self.0[2] & !other.0[2],
            self.0[3] & !other.0[3],
        ])
    }

    #[inline]
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.0[0] == 0 && self.0[1] == 0 && self.0[2] == 0 && self.0[3] == 0
    }

    #[inline]
    #[must_use]
    pub const fn count_ones(&self) -> u32 {
        self.0[0].count_ones()
            + self.0[1].count_ones()
            + self.0[2].count_ones()
            + self.0[3].count_ones()
    }

    #[inline]
    #[must_use]
    pub fn iter_ones(&self) -> Mask256Ones {
        Mask256Ones { words: self.0, word_idx: 0 }
    }

    #[must_use]
    pub fn from_state(state: &[Nat]) -> Self {
        let mut m = Self::ZERO;
        for (i, v) in state.iter().enumerate().take(MAX_EDGE_DD_V3_GUARDS) {
            if !v.is_zero() {
                m.set(i);
            }
        }
        m
    }

    #[must_use]
    pub fn from_state_vars(state: &[Nat], vars: &[u32]) -> Self {
        let mut m = Self::ZERO;
        for (slot, &v) in vars.iter().enumerate().take(MAX_EDGE_DD_V3_GUARDS) {
            if (v as usize) < state.len() && !state[v as usize].is_zero() {
                m.set(slot);
            }
        }
        m
    }

    #[must_use]
    pub fn to_hex(&self) -> String {
        let mut s = String::with_capacity(64);
        for w in self.0.iter().rev() {
            let _ = write!(s, "{w:016x}");
        }
        s
    }
}

impl fmt::Debug for Mask256 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Mask256(0x{})", self.to_hex())
    }
}

/// Ascending iterator over set bit indices in a [`Mask256`].
#[derive(Debug, Clone)]
pub struct Mask256Ones {
    words: [u64; 4],
    word_idx: usize,
}

impl Iterator for Mask256Ones {
    type Item = usize;

    #[inline]
    fn next(&mut self) -> Option<usize> {
        while self.word_idx < 4 {
            let w = self.words[self.word_idx];
            if w != 0 {
                let tz = w.trailing_zeros() as usize;
                self.words[self.word_idx] = w & (w - 1);
                return Some(self.word_idx * 64 + tz);
            }
            self.word_idx += 1;
        }
        None
    }
}

/// Content-addressed 256-bit canonical SHA-256 digest of an [`EdgeDdV3`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct EdgeDdV3Hash(pub [u8; 32]);

impl EdgeDdV3Hash {
    #[must_use]
    pub fn to_hex(&self) -> String {
        let mut s = String::with_capacity(64);
        for b in self.0 {
            let _ = write!(s, "{b:02x}");
        }
        s
    }
}

impl fmt::Debug for EdgeDdV3Hash {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "EdgeDdV3Hash({})", self.to_hex())
    }
}

impl fmt::Display for EdgeDdV3Hash {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_hex())
    }
}

/// Internal node of an [`EdgeDdV3`].
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum EdgeNodeV3 {
    Terminal,
    Branch { var: u32, guard_slot: u8, lo: EdgeRef, hi: EdgeRef },
}

/// Serializable summary of an [`EdgeDdV3`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EdgeDdV3Summary {
    pub relevant_guards: usize,
    pub node_count: usize,
    pub quotient_hash: String,
    pub supports_256: bool,
    pub ops_count: usize,
}

/// 256-guard Edge-Factored Matrix Decision Diagram (`EdgeDd v3`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EdgeDdV3 {
    pub width: usize,
    pub guard_vars: Vec<u32>,
    pub nodes: Vec<EdgeNodeV3>,
    pub root: EdgeRef,
    pub ops_count: usize,
    pub hash: EdgeDdV3Hash,
}

impl EdgeDdV3 {
    #[inline]
    #[must_use]
    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }

    #[inline]
    #[must_use]
    pub fn edge_count(&self) -> usize {
        1 + 2 * self.nodes.len().saturating_sub(1)
    }

    #[inline]
    #[must_use]
    pub fn relevant_guards(&self) -> usize {
        self.guard_vars.len()
    }

    #[must_use]
    pub fn quotient_hash(&self) -> String {
        self.hash.to_hex()
    }

    #[must_use]
    pub fn summary(&self) -> EdgeDdV3Summary {
        EdgeDdV3Summary {
            relevant_guards: self.guard_vars.len(),
            node_count: self.nodes.len(),
            quotient_hash: self.hash.to_hex(),
            supports_256: true,
            ops_count: self.ops_count,
        }
    }

    #[inline]
    #[must_use]
    pub fn mask_from_state(&self, initial: &[Nat]) -> Mask256 {
        Mask256::from_state_vars(initial, &self.guard_vars)
    }

    #[must_use]
    pub fn eval_ops_at_mask(&self, guard_mask: Mask256) -> Vec<CompactOp> {
        let mut fired = Vec::new();
        let mut cur = &self.root;
        loop {
            fired.extend_from_slice(&cur.op.ops);
            match &self.nodes[cur.target as usize] {
                EdgeNodeV3::Terminal => break,
                EdgeNodeV3::Branch { guard_slot, lo, hi, .. } => {
                    cur = if guard_mask.get(*guard_slot as usize) { hi } else { lo };
                }
            }
        }
        fired
    }

    pub fn evaluate_at_mask(
        &self,
        guard_mask: Mask256,
        initial: &[Nat],
        budget: &BitBudget,
    ) -> Result<Vec<Nat>, EvalError> {
        if initial.len() < self.width {
            return Err(EvalError::InvalidInput(format!(
                "EdgeDdV3 state len {} < width {}",
                initial.len(),
                self.width
            )));
        }
        let mut state = initial.to_vec();
        let mut cur = &self.root;
        loop {
            cur.op.apply_state_in_place(&mut state);
            match &self.nodes[cur.target as usize] {
                EdgeNodeV3::Terminal => break,
                EdgeNodeV3::Branch { guard_slot, lo, hi, .. } => {
                    cur = if guard_mask.get(*guard_slot as usize) { hi } else { lo };
                }
            }
        }
        check_state_budget(&state, budget)?;
        Ok(state)
    }

    pub fn apply_state(&self, initial: &[Nat], budget: &BitBudget) -> Result<Vec<Nat>, EvalError> {
        self.evaluate_at_mask(self.mask_from_state(initial), initial, budget)
    }

    #[must_use]
    pub fn eval_matrix_at_mask(&self, guard_mask: Mask256) -> NatMatrix {
        let w = self.width;
        let mut dense = vec![Nat::ZERO; w * w];
        for i in 0..w {
            dense[i * w + i] = Nat::ONE;
        }
        let mut cur = &self.root;
        loop {
            for op in &cur.op.ops {
                let s = op.sources[0] as usize;
                let src_row: Vec<Nat> =
                    (0..w).map(|c| core::mem::take(&mut dense[s * w + c])).collect();
                for &t in op.target_slice() {
                    let ti = t as usize;
                    for (c, v) in src_row.iter().enumerate() {
                        if !v.is_zero() {
                            dense[ti * w + c].add_assign_ref(v);
                        }
                    }
                }
            }
            match &self.nodes[cur.target as usize] {
                EdgeNodeV3::Terminal => break,
                EdgeNodeV3::Branch { guard_slot, lo, hi, .. } => {
                    cur = if guard_mask.get(*guard_slot as usize) { hi } else { lo };
                }
            }
        }
        NatMatrix::from_dense(w, w, dense)
    }
}

struct EdgeDdV3Builder {
    width: usize,
    guard_vars: Vec<u32>,
    var_to_slot: FxHashMap<u32, u8>,
    nodes: Vec<EdgeNodeV3>,
    unique: FxHashMap<(u32, EdgeRef, EdgeRef), u32>,
    max_nodes: usize,
}

impl EdgeDdV3Builder {
    fn new(width: usize, guard_vars: Vec<u32>, max_nodes: usize) -> Self {
        let mut var_to_slot = FxHashMap::default();
        for (idx, &v) in guard_vars.iter().enumerate() {
            var_to_slot.insert(v, idx as u8);
        }
        Self {
            width,
            guard_vars,
            var_to_slot,
            nodes: vec![EdgeNodeV3::Terminal],
            unique: FxHashMap::default(),
            max_nodes: max_nodes.max(2),
        }
    }

    fn mk(&mut self, var: u32, mut lo: EdgeRef, mut hi: EdgeRef) -> Option<EdgeRef> {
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
            lo.op = EdgeOp { ops: SmallVec::from_slice(&lo.op.ops[common..]) };
            hi.op = EdgeOp { ops: SmallVec::from_slice(&hi.op.ops[common..]) };
        }
        if lo == hi {
            return Some(EdgeRef { op: prefix.then(&lo.op), target: lo.target });
        }
        let guard_slot = *self.var_to_slot.get(&var)?;
        let key = (var, lo.clone(), hi.clone());
        let id = if let Some(&existing) = self.unique.get(&key) {
            existing
        } else {
            if self.nodes.len() >= self.max_nodes {
                return None;
            }
            let id = self.nodes.len() as u32;
            self.nodes.push(EdgeNodeV3::Branch { var, guard_slot, lo, hi });
            self.unique.insert(key, id);
            id
        };
        Some(EdgeRef { op: prefix, target: id })
    }

    fn finish(self, root: EdgeRef, ops_count: usize) -> EdgeDdV3 {
        let hash = compute_edge_dd_v3_hash(self.width, &self.guard_vars, &self.nodes, &root);
        EdgeDdV3 {
            width: self.width,
            guard_vars: self.guard_vars,
            nodes: self.nodes,
            root,
            ops_count,
            hash,
        }
    }
}

/// Compile a flat guarded D0 program (`rel <= 256`) into a canonical [`EdgeDdV3`].
#[must_use]
pub fn compile_edge_dd_v3(
    ops: &[CompactOp],
    width: usize,
    max_nodes: Option<usize>,
) -> Option<EdgeDdV3> {
    if width == 0 || ops.iter().any(CompactOp::is_delta) {
        return None;
    }
    let cap = max_nodes.unwrap_or(MAX_EDGE_DD_V3_NODES);
    let mut written_before = vec![false; width];
    let mut is_guard = vec![false; width];
    let mut all_guards_initial = true;
    for op in ops {
        let s = op.sources[0] as usize;
        if s >= width {
            return None;
        }
        for &g in op.guard_slice() {
            let gi = g as usize;
            if gi >= width {
                return None;
            }
            is_guard[gi] = true;
            if written_before[gi] {
                all_guards_initial = false;
            }
        }
        if op.target_slice().iter().any(|&t| (t as usize) >= width) {
            return None;
        }
        written_before[s] = true;
        for &t in op.target_slice() {
            written_before[t as usize] = true;
        }
    }

    if all_guards_initial {
        let guard_vars: Vec<u32> = is_guard
            .iter()
            .enumerate()
            .filter_map(|(i, &flag)| flag.then_some(i as u32))
            .collect();
        if guard_vars.len() > MAX_EDGE_DD_V3_GUARDS {
            return None;
        }
        let mut b = EdgeDdV3Builder::new(width, guard_vars, cap);
        let mut cur = EdgeRef { op: EdgeOp::identity(), target: EDGE_DD_V3_TERMINAL };
        for op in ops.iter().rev() {
            let step_op = EdgeOp::single(*op);
            match op.nguard {
                0 => cur = EdgeRef { op: step_op.then(&cur.op), target: cur.target },
                1 => {
                    let hi = EdgeRef { op: step_op.then(&cur.op), target: cur.target };
                    cur = b.mk(op.guards[0], cur, hi)?;
                }
                2 => {
                    let (g0, g1) = (op.guards[0], op.guards[1]);
                    let (v_hi, v_lo) = if g0 < g1 { (g0, g1) } else { (g1, g0) };
                    let inner_hi = EdgeRef { op: step_op.then(&cur.op), target: cur.target };
                    let inner = b.mk(v_lo, cur.clone(), inner_hi)?;
                    cur = b.mk(v_hi, cur, inner)?;
                }
                _ => return None,
            }
        }
        return Some(b.finish(cur, ops.len()));
    }

    let mut cone_vars = Vec::new();
    collect_guard_cone_vars_v3(ops, width, &mut cone_vars);
    if cone_vars.len() > 12 {
        return None;
    }
    let mut b = EdgeDdV3Builder::new(width, cone_vars.clone(), cap);
    let mut fixed = vec![0i8; width];
    let root = build_dynamic_v3(&mut b, ops, &cone_vars, 0, &mut fixed)?;
    Some(b.finish(root, ops.len()))
}

/// Alias entrypoint matching the Wave 47 `leaf_matrix_v3` naming.
#[inline]
#[must_use]
pub fn leaf_matrix_v3(
    ops: &[CompactOp],
    width: usize,
    max_nodes: Option<usize>,
) -> Option<EdgeDdV3> {
    compile_edge_dd_v3(ops, width, max_nodes)
}

fn collect_guard_cone_vars_v3(ops: &[CompactOp], width: usize, out: &mut Vec<u32>) {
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

fn build_dynamic_v3(
    b: &mut EdgeDdV3Builder,
    ops: &[CompactOp],
    vars: &[u32],
    idx: usize,
    fixed: &mut [i8],
) -> Option<EdgeRef> {
    if idx == vars.len() {
        let mut pos: Vec<bool> = fixed.iter().map(|&f| f > 0).collect();
        let mut fired = EdgeOp::identity();
        for op in ops {
            if op.guard_slice().iter().all(|&g| pos[g as usize]) {
                let s = op.sources[0] as usize;
                fired.ops.push(CompactOp::from_slices(op.src_slice(), &[], op.target_slice()));
                if pos[s] {
                    pos[s] = false;
                    for &t in op.target_slice() {
                        pos[t as usize] = true;
                    }
                }
            }
        }
        return Some(EdgeRef { op: fired, target: EDGE_DD_V3_TERMINAL });
    }
    let v = vars[idx];
    fixed[v as usize] = -1;
    let lo = build_dynamic_v3(b, ops, vars, idx + 1, fixed)?;
    fixed[v as usize] = 1;
    let hi = build_dynamic_v3(b, ops, vars, idx + 1, fixed)?;
    fixed[v as usize] = 0;
    b.mk(v, lo, hi)
}

/// Build a `k`-neuron ReLU gate layer (`width = 3*k`, `k` guards, `2^k` regions).
#[must_use]
pub fn build_relu_layer_ops(k: usize) -> (Vec<CompactOp>, usize) {
    let ops = (0..k)
        .map(|i| make_d0_op(i as u32, &[(k + i) as u32], &[(2 * k + i) as u32]))
        .collect();
    (ops, 3 * k)
}

/// Build a `k`-guard additive fan-in system (`width = 2*k + 1`, `k` guards, `2^k` regions).
#[must_use]
pub fn build_fanin_ops(k: usize) -> (Vec<CompactOp>, usize) {
    let sink = (2 * k) as u32;
    let ops = (0..k).map(|i| make_d0_op(i as u32, &[(k + i) as u32], &[sink])).collect();
    (ops, 2 * k + 1)
}

/// Build a `k`-stage switched linear cascade (`width = 2*k + 1`, `k` guards, `2^k` regions).
#[must_use]
pub fn build_cascade_ops(k: usize) -> (Vec<CompactOp>, usize) {
    let ops = (0..k)
        .map(|i| make_d0_op(i as u32, &[(k + 1 + i) as u32], &[(i + 1) as u32]))
        .collect();
    (ops, 2 * k + 1)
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

fn try_decompile_v3_chain(ed: &EdgeDdV3) -> Option<Vec<CompactOp>> {
    let mut ops = Vec::new();
    let mut written = vec![false; ed.width];
    let mut cur = ed.root.clone();
    for _ in 0..=ed.nodes.len() {
        for &op in &cur.op.ops {
            ops.push(make_d0_op(op.sources[0], &[], op.target_slice()));
            mark_op_written(&op, &mut written);
        }
        if cur.target == EDGE_DD_V3_TERMINAL {
            return Some(ops);
        }
        let EdgeNodeV3::Branch { var: g, lo, hi, .. } = &ed.nodes[cur.target as usize] else {
            return None;
        };
        let g = *g;
        if lo.target == hi.target && hi.op.ops.len() >= lo.op.ops.len() && !written[g as usize] {
            let diff = hi.op.ops.len() - lo.op.ops.len();
            if hi.op.ops[diff..] == lo.op.ops[..]
                && !hi.op.ops[..diff].iter().any(|o| op_writes_var(o, g))
            {
                for op in &hi.op.ops[..diff] {
                    ops.push(make_d0_op(op.sources[0], &[g], op.target_slice()));
                    mark_op_written(op, &mut written);
                }
                cur = lo.clone();
                continue;
            }
        }
        if hi.op.is_identity() && hi.target != EDGE_DD_V3_TERMINAL && !written[g as usize] {
            if let EdgeNodeV3::Branch { var: g2, lo: lo2, hi: hi2, .. } =
                &ed.nodes[hi.target as usize]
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
    None
}

fn collect_topo_v3(ed: &EdgeDdV3) -> Vec<u32> {
    let mut visited = vec![false; ed.nodes.len()];
    let mut post = Vec::new();
    fn dfs(ed: &EdgeDdV3, u: u32, visited: &mut [bool], post: &mut Vec<u32>) {
        if u == EDGE_DD_V3_TERMINAL || visited[u as usize] {
            return;
        }
        visited[u as usize] = true;
        if let EdgeNodeV3::Branch { lo, hi, .. } = &ed.nodes[u as usize] {
            dfs(ed, lo.target, visited, post);
            dfs(ed, hi.target, visited, post);
        }
        post.push(u);
    }
    dfs(ed, ed.root.target, &mut visited, &mut post);
    post.reverse();
    post
}

fn compile_v3_dag_ops(ed: &EdgeDdV3) -> Vec<CompactOp> {
    let w = ed.width;
    let topo = collect_topo_v3(ed);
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
    let (tok, tmp) = (alloc(), alloc());
    let mut branch_vars: Vec<u32> = topo
        .iter()
        .filter_map(|&u| match ed.nodes[u as usize] {
            EdgeNodeV3::Branch { var, .. } => Some(var),
            EdgeNodeV3::Terminal => None,
        })
        .collect();
    branch_vars.sort_unstable();
    branch_vars.dedup();
    let mut pos_flag = FxHashMap::default();
    let mut neg_flag = FxHashMap::default();
    for &v in &branch_vars {
        pos_flag.insert(v, alloc());
        neg_flag.insert(v, alloc());
    }
    let mut reach = FxHashMap::default();
    for &u in &topo {
        reach.insert(u, alloc());
    }
    for v in 0..w as u32 {
        ops.push(make_d0_op(v, &[], &[tmp, tok]));
        if let Some(&pf) = pos_flag.get(&v) {
            ops.push(make_d0_op(tmp, &[], &[v, pf]));
        } else {
            ops.push(make_d0_op(tmp, &[], &[v]));
        }
    }
    for &v in &branch_vars {
        let (pf, nf) = (pos_flag[&v], neg_flag[&v]);
        ops.push(make_d0_op(tok, &[], &[tmp, nf]));
        ops.push(make_d0_op(tmp, &[], &[tok]));
        ops.push(make_d0_op(nf, &[pf], &[]));
    }
    for &op in &ed.root.op.ops {
        ops.push(make_d0_op(op.sources[0], &[], op.target_slice()));
    }
    ops.push(make_d0_op(tok, &[], &[reach[&ed.root.target]]));
    for &u in &topo {
        let EdgeNodeV3::Branch { var, lo, hi, .. } = &ed.nodes[u as usize] else {
            continue;
        };
        let (ru, nf, pf) = (reach[&u], neg_flag[var], pos_flag[var]);
        for (edge, flag) in [(lo, nf), (hi, pf)] {
            for &op in &edge.op.ops {
                ops.push(make_d0_op(op.sources[0], &[ru, flag], op.target_slice()));
            }
            if edge.target != EDGE_DD_V3_TERMINAL {
                ops.push(make_d0_op(ru, &[flag], &[reach[&edge.target]]));
            } else {
                ops.push(make_d0_op(ru, &[flag], &[]));
            }
        }
    }
    for &v in &branch_vars {
        ops.push(make_d0_op(pos_flag[&v], &[], &[]));
        ops.push(make_d0_op(neg_flag[&v], &[], &[]));
    }
    ops
}

/// Decompile an [`EdgeDdV3`] directly into an `O(nodes + edge_ops)` guarded D0 op list.
#[must_use]
pub fn decompile_edge_dd_v3_ops(ed: &EdgeDdV3) -> Vec<CompactOp> {
    try_decompile_v3_chain(ed).unwrap_or_else(|| compile_v3_dag_ops(ed))
}

/// Resynthesize an [`EdgeDdV3`] into a compact guarded D0 program ([`MatrixSynthesis`]).
pub fn synthesize_v3(ed: &EdgeDdV3, max_ops: Option<usize>) -> Result<MatrixSynthesis, EvalError> {
    if ed.width == 0 {
        return Err(EvalError::InvalidInput("EdgeDdV3 width must be >= 1".into()));
    }
    let raw_ops = decompile_edge_dd_v3_ops(ed);
    let (final_ops, final_width) = finalize_ops_with_clear_and_pad(&raw_ops, ed.width);
    encode_synthesis(final_ops, ed.width, final_width, max_ops)
}

// Pure-integer FIPS 180-4 SHA-256 for canonical 256-bit `EdgeDdV3Hash`
const SHA256_K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

struct Sha256 {
    state: [u32; 8],
    buf: [u8; 64],
    buf_len: usize,
    total_len: u64,
}

impl Sha256 {
    const fn new() -> Self {
        Self {
            state: [
                0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
                0x5be0cd19,
            ],
            buf: [0u8; 64],
            buf_len: 0,
            total_len: 0,
        }
    }

    fn update(&mut self, mut data: &[u8]) {
        self.total_len = self.total_len.wrapping_add(data.len() as u64);
        if self.buf_len > 0 {
            let take = (64 - self.buf_len).min(data.len());
            self.buf[self.buf_len..self.buf_len + take].copy_from_slice(&data[..take]);
            self.buf_len += take;
            data = &data[take..];
            if self.buf_len == 64 {
                let block = self.buf;
                self.compress(&block);
                self.buf_len = 0;
            }
        }
        while data.len() >= 64 {
            let mut block = [0u8; 64];
            block.copy_from_slice(&data[..64]);
            self.compress(&block);
            data = &data[64..];
        }
        if !data.is_empty() {
            self.buf[..data.len()].copy_from_slice(data);
            self.buf_len = data.len();
        }
    }

    fn compress(&mut self, block: &[u8; 64]) {
        let mut w = [0u32; 64];
        for (i, chunk) in block.as_chunks::<4>().0.iter().enumerate() {
            w[i] = u32::from_be_bytes(*chunk);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = self.state;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = h.wrapping_add(s1).wrapping_add(ch).wrapping_add(SHA256_K[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            h = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        for (s, dv) in self.state.iter_mut().zip([a, b, c, d, e, f, g, h]) {
            *s = s.wrapping_add(dv);
        }
    }

    fn finalize(mut self) -> [u8; 32] {
        let bit_len = self.total_len.wrapping_mul(8);
        self.update(&[0x80]);
        if self.buf_len > 56 {
            self.buf[self.buf_len..64].fill(0);
            let block = self.buf;
            self.compress(&block);
            self.buf_len = 0;
        }
        self.buf[self.buf_len..56].fill(0);
        self.buf[56..64].copy_from_slice(&bit_len.to_be_bytes());
        let block = self.buf;
        self.compress(&block);
        let mut out = [0u8; 32];
        for (i, word) in self.state.iter().enumerate() {
            out[4 * i..4 * i + 4].copy_from_slice(&word.to_be_bytes());
        }
        out
    }
}

fn hash_edge_ref_sha(h: &mut Sha256, e: &EdgeRef) {
    h.update(&e.target.to_le_bytes());
    h.update(&(e.op.ops.len() as u64).to_le_bytes());
    for op in &e.op.ops {
        h.update(&[op.nsrc, op.ntarget]);
        for &v in op.src_slice() {
            h.update(&v.to_le_bytes());
        }
        for &v in op.target_slice() {
            h.update(&v.to_le_bytes());
        }
    }
}

fn compute_edge_dd_v3_hash(
    width: usize,
    guard_vars: &[u32],
    nodes: &[EdgeNodeV3],
    root: &EdgeRef,
) -> EdgeDdV3Hash {
    let mut h = Sha256::new();
    h.update(b"blind-edge-dd-v3");
    h.update(&(width as u64).to_le_bytes());
    h.update(&(guard_vars.len() as u64).to_le_bytes());
    for &g in guard_vars {
        h.update(&g.to_le_bytes());
    }
    h.update(&(nodes.len() as u64).to_le_bytes());
    hash_edge_ref_sha(&mut h, root);
    for node in nodes {
        match node {
            EdgeNodeV3::Terminal => h.update(&[0]),
            EdgeNodeV3::Branch { var, guard_slot, lo, hi } => {
                h.update(&[1]);
                h.update(&var.to_le_bytes());
                h.update(&[*guard_slot]);
                hash_edge_ref_sha(&mut h, lo);
                hash_edge_ref_sha(&mut h, hi);
            }
        }
    }
    EdgeDdV3Hash(h.finalize())
}
