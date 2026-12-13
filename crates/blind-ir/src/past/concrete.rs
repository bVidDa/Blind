//! Exact 1-step and multi-step concrete backward pre-image engine `P^{-1}(y)`,
//! backward ancestor trees, and box Garden-of-Eden density for flat TIPL programs.
//!
//! Zero floating-point arithmetic, zero `blind-core` dependency, `wasm32`-clean.

use blind_bigint::Nat;
use blind_cone::mixed::{check_mixed_feasible_default, MixedFeas};
use rustc_hash::FxHashSet;
use serde::Serialize;

use crate::ir::CompactOp;
use crate::past::symbolic::{enumerate_forward_pieces, ForwardPiece, PastCone, MAX_PAST_VARS};

const EXACT_COUNT_STEP_BUDGET: usize = 8_192;
const SINK_PROBE_MAX_D: u64 = 64;
const BOX_EXACT_MAX_STATES: u64 = 4_096;
const BOX_SAMPLE_COUNT: u64 = 512;

/// Exact classification of the in-degree `|P^{-1}(y)|` of a concrete state `y ∈ N^W`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize)]
pub enum InDegreeKind {
    /// Zero predecessors (`|P^{-1}(y)| == 0`): `y` cannot be reached from any state in 1 step.
    GardenOfEden,
    /// Strictly positive finite number of predecessors (`1 <= |P^{-1}(y)| < +infinity`).
    Finite,
    /// Infinitely many predecessors via a dissipation/sink ray (`|P^{-1}(y)| == +infinity`).
    InfiniteRay,
}

/// Exact concrete 1-pass pre-image summary for a concrete post-state `y ∈ N^W`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PastCellInfo {
    pub kind: InDegreeKind,
    pub exact_count: Option<u64>,
    pub truncated: bool,
    pub predecessors: Vec<Vec<Nat>>,
    pub has_sink_op: bool,
}

/// Result of a bounded backward BFS ancestor tree rooted at `root`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct PastTreeResult {
    pub layer_counts: Vec<usize>,
    pub saturated: bool,
    pub hit_infinite_ray: bool,
    pub total_nodes: usize,
}

/// Execute a single TIPL `CompactOp` forward in place on an exact `Nat` state vector.
pub fn step_op_nat(op: &CompactOp, state: &mut [Nat]) {
    if op.nsrc == 0 {
        return;
    }
    for &g in op.guard_slice() {
        if state[g as usize].is_zero() {
            return;
        }
    }
    let d = if !op.is_delta() {
        let s0 = op.sources[0] as usize;
        if state[s0].is_zero() {
            return;
        }
        core::mem::replace(&mut state[s0], Nat::ZERO)
    } else {
        let s0 = op.sources[0] as usize;
        let s1 = op.sources[1] as usize;
        if state[s0].is_zero() || state[s1].is_zero() {
            return;
        }
        if state[s0] <= state[s1] {
            let amt = core::mem::replace(&mut state[s0], Nat::ZERO);
            state[s1] = state[s1]
                .sub_checked(&amt)
                .expect("s0 <= s1 guarantees non-negative remainder");
            amt
        } else {
            let amt = core::mem::replace(&mut state[s1], Nat::ZERO);
            state[s0] = state[s0]
                .sub_checked(&amt)
                .expect("s1 < s0 guarantees non-negative remainder");
            amt
        }
    };
    for &t in op.target_slice() {
        state[t as usize].add_assign_ref(&d);
    }
}

/// Execute a flat sequence of TIPL `CompactOp`s forward in place on `state`.
pub fn step_ops_nat_in_place(ops: &[CompactOp], state: &mut [Nat]) {
    for op in ops {
        step_op_nat(op, state);
    }
}

/// Execute a flat sequence of TIPL `CompactOp`s forward and return the resulting state.
#[must_use]
pub fn step_ops_nat(ops: &[CompactOp], state: &[Nat]) -> Vec<Nat> {
    let mut out = state.to_vec();
    step_ops_nat_in_place(ops, &mut out);
    out
}

/// Returns `true` iff `ops` has no pure sink instruction (`nsrc > 0 && ntarget == 0`).
#[must_use]
pub fn is_conservative_ops(ops: &[CompactOp]) -> bool {
    ops.iter().all(|op| op.nsrc == 0 || op.ntarget > 0)
}

struct InvAcc {
    max_preds: usize,
    preds: Vec<Vec<Nat>>,
    exact_count: Option<u64>,
    truncated: bool,
    infinite_ray: bool,
    found_any: bool,
    steps: usize,
    step_budget: usize,
    has_sink_op: bool,
    stop_after_first: bool,
}

impl InvAcc {
    fn new(max_preds: usize, has_sink_op: bool, stop_after_first: bool) -> Self {
        Self {
            max_preds,
            preds: Vec::with_capacity(max_preds.min(64)),
            exact_count: Some(0),
            truncated: false,
            infinite_ray: false,
            found_any: false,
            steps: 0,
            step_budget: max_preds.saturating_add(EXACT_COUNT_STEP_BUDGET),
            has_sink_op,
            stop_after_first,
        }
    }

    #[inline]
    fn push_one(&mut self, state: &[Nat]) {
        self.found_any = true;
        if let Some(c) = self.exact_count {
            self.exact_count = c.checked_add(1);
        }
        if self.preds.len() < self.max_preds {
            self.preds.push(state.to_vec());
        } else {
            self.truncated = true;
        }
    }

    #[inline]
    fn should_stop(&mut self) -> bool {
        if self.stop_after_first && self.found_any {
            return true;
        }
        if self.infinite_ray && self.preds.len() >= self.max_preds {
            return true;
        }
        if !self.has_sink_op
            && self.found_any
            && self.preds.len() >= self.max_preds
            && (self.exact_count.is_none() || self.steps >= self.step_budget)
        {
            self.exact_count = None;
            self.truncated = true;
            return true;
        }
        false
    }
}

fn op_mentions_any(ops: &[CompactOp], vars: &[u32]) -> bool {
    for op in ops {
        if op.src_slice().iter().any(|v| vars.contains(v))
            || op.guard_slice().iter().any(|v| vars.contains(v))
            || op.target_slice().iter().any(|v| vars.contains(v))
        {
            return true;
        }
    }
    false
}

fn build_predecessor(op: &CompactOp, y: &[Nat], d: &Nat) -> Vec<Nat> {
    let mut x = y.to_vec();
    if d.is_zero() {
        return x;
    }
    for &s in op.src_slice() {
        x[s as usize].add_assign_ref(d);
    }
    for &t in op.target_slice() {
        x[t as usize] = x[t as usize]
            .sub_checked(d)
            .expect("d <= min(targets) guarantees non-negative target predecessor");
    }
    x
}

fn add_ray_u64(base: &[Nat], srcs: &[u32], d: u64) -> Vec<Nat> {
    let mut x = base.to_vec();
    if d == 0 {
        return x;
    }
    for &s in srcs {
        x[s as usize] = x[s as usize].add_u64(d);
    }
    x
}

enum SinkRayAnalysis {
    /// Every valid `d` for `y + d * e_srcs` is bounded above by `max_d`.
    Bounded(u64),
    /// Some forward piece(s) have a non-zero recession ray; `bounded_cap` bounds all other pieces.
    HasRecession {
        recession_cones: Vec<PastCone>,
        bounded_cap: u64,
        bounded_truncated: bool,
    },
    /// Analysis exceeded symbolic limits; use conservative concrete probing.
    Fallback,
}

fn push_eq_pair<const N: usize>(rows: &mut Vec<([i128; N], bool)>, r: [i128; N], width: usize) {
    if r[..width].iter().all(|&v| v == 0) {
        return;
    }
    let mut neg_r = [0i128; N];
    for (dst, &src) in neg_r.iter_mut().zip(r.iter()).take(width) {
        *dst = -src;
    }
    rows.push((r, false));
    rows.push((neg_r, false));
}

fn piece_has_sink_recession(piece: &ForwardPiece, width: usize, srcs: &[u32]) -> bool {
    let mut rows: Vec<([i128; MAX_PAST_VARS], bool)> = Vec::new();
    for &(u, _) in &piece.cone.ineqs {
        let mut r = [0i128; MAX_PAST_VARS];
        for (slot, &c) in r.iter_mut().zip(u.c.iter()).take(width) {
            *slot = i128::from(c);
        }
        rows.push((r, false));
    }
    for (v, val_v) in piece.vals.iter().enumerate().take(width) {
        if srcs.contains(&(v as u32)) {
            continue;
        }
        let mut r = [0i128; MAX_PAST_VARS];
        for (slot, &c) in r.iter_mut().zip(val_v.c.iter()).take(width) {
            *slot = i128::from(c);
        }
        push_eq_pair(&mut rows, r, width);
    }
    if srcs.len() == 2 {
        let (s0, s1) = (srcs[0] as usize, srcs[1] as usize);
        let mut r = [0i128; MAX_PAST_VARS];
        for (i, slot) in r.iter_mut().enumerate().take(width) {
            *slot = i128::from(piece.vals[s0].c[i]) - i128::from(piece.vals[s1].c[i]);
        }
        push_eq_pair(&mut rows, r, width);
    }
    let mut sum_r = [0i128; MAX_PAST_VARS];
    sum_r[..width].fill(1);
    rows.push((sum_r, true));

    let refs: Vec<(&[i128], bool)> = rows.iter().map(|(r, st)| (&r[..width], *st)).collect();
    check_mixed_feasible_default(width, u64::from(piece.cone.zero_mask), 0, &refs) == MixedFeas::Sat
}

/// Exact rational upper bound on `d = vals[s0] · x - y[s0]` over a bounded forward piece.
/// Returns `None` if `y` doesn't fit in `i64` or bound exceeds `u64` search cap.
fn bounded_piece_max_d(
    piece: &ForwardPiece,
    width: usize,
    srcs: &[u32],
    y: &[Nat],
) -> Option<Option<u64>> {
    const MAX_HOM_VARS: usize = MAX_PAST_VARS + 1;
    let mut y_i128 = [0i128; MAX_PAST_VARS];
    for (slot, yv) in y_i128.iter_mut().zip(y.iter()).take(width) {
        let v = yv.to_u64()?;
        if v > (1u64 << 50) {
            return None;
        }
        *slot = i128::from(v);
    }

    let dim = width + 1; // coordinate `width` is homogenizing constant `t > 0`.
    let zero_mask = u64::from(piece.cone.zero_mask);
    let pos_mask = u64::from(piece.cone.pos_mask) | (1u64 << width);

    let mut base_rows: Vec<([i128; MAX_HOM_VARS], bool)> = Vec::new();
    for &(u, st) in &piece.cone.ineqs {
        let mut r = [0i128; MAX_HOM_VARS];
        for (slot, &c) in r.iter_mut().zip(u.c.iter()).take(width) {
            *slot = i128::from(c);
        }
        base_rows.push((r, st));
    }
    for (v, val_v) in piece.vals.iter().enumerate().take(width) {
        if srcs.contains(&(v as u32)) {
            continue;
        }
        let mut r = [0i128; MAX_HOM_VARS];
        for (slot, &c) in r.iter_mut().zip(val_v.c.iter()).take(width) {
            *slot = i128::from(c);
        }
        r[width] = -y_i128[v];
        push_eq_pair(&mut base_rows, r, dim);
    }
    let s0 = srcs[0] as usize;
    if srcs.len() == 2 {
        let s1 = srcs[1] as usize;
        let mut r = [0i128; MAX_HOM_VARS];
        for (i, slot) in r.iter_mut().enumerate().take(width) {
            *slot = i128::from(piece.vals[s0].c[i]) - i128::from(piece.vals[s1].c[i]);
        }
        r[width] = -(y_i128[s0] - y_i128[s1]);
        push_eq_pair(&mut base_rows, r, dim);
    }

    let test_d_ge = |d_val: u64| -> bool {
        let mut rows = base_rows.clone();
        let mut r = [0i128; MAX_HOM_VARS];
        for i in 0..width {
            r[i] = i128::from(piece.vals[s0].c[i]);
        }
        r[width] = -(y_i128[s0] + i128::from(d_val));
        rows.push((r, false));
        let refs: Vec<(&[i128], bool)> = rows.iter().map(|(row, st)| (&row[..dim], *st)).collect();
        check_mixed_feasible_default(dim, zero_mask, pos_mask, &refs) == MixedFeas::Sat
    };

    if !test_d_ge(0) {
        return Some(None); // This piece has no solution even for d >= 0.
    }
    let mut hi = 1u64;
    while test_d_ge(hi) {
        if hi >= (1u64 << 40) {
            return None;
        }
        hi <<= 1;
    }
    let mut lo = hi >> 1;
    // Invariant: test_d_ge(lo) == true, test_d_ge(hi) == false.
    while lo + 1 < hi {
        let mid = lo + (hi - lo) / 2;
        if test_d_ge(mid) {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    Some(Some(lo))
}

fn analyze_interacting_sink(
    prefix: &[CompactOp],
    width: usize,
    srcs: &[u32],
    y: &[Nat],
) -> SinkRayAnalysis {
    let Some(pieces) = enumerate_forward_pieces(prefix, width, 64) else {
        return SinkRayAnalysis::Fallback;
    };
    let mut recession_cones = Vec::new();
    let mut bounded_max: u64 = 0;
    let mut bounded_failed = false;

    for piece in &pieces {
        if piece_has_sink_recession(piece, width, srcs) {
            recession_cones.push(piece.cone.clone());
        } else {
            match bounded_piece_max_d(piece, width, srcs, y) {
                Some(Some(d_hi)) => {
                    if d_hi > bounded_max {
                        bounded_max = d_hi;
                    }
                }
                Some(None) => {}
                None => {
                    bounded_failed = true;
                }
            }
        }
    }

    if !recession_cones.is_empty() {
        return SinkRayAnalysis::HasRecession {
            recession_cones,
            bounded_cap: bounded_max.min(SINK_PROBE_MAX_D),
            bounded_truncated: bounded_failed || bounded_max > SINK_PROBE_MAX_D,
        };
    }
    if bounded_failed {
        return SinkRayAnalysis::Fallback;
    }
    SinkRayAnalysis::Bounded(bounded_max)
}

fn inv_rec(ops: &[CompactOp], width: usize, idx: usize, y: &[Nat], acc: &mut InvAcc) {
    if acc.should_stop() {
        return;
    }
    acc.steps = acc.steps.saturating_add(1);
    let op = &ops[idx];

    if op.nsrc == 0 {
        if idx == 0 {
            acc.push_one(y);
        } else {
            inv_rec(ops, width, idx - 1, y, acc);
        }
        return;
    }

    let guard_zero = op.guard_slice().iter().any(|&g| y[g as usize].is_zero());
    let src_zero = op.src_slice().iter().any(|&s| y[s as usize].is_zero());

    if !guard_zero && !src_zero {
        // Garden of Eden for this op.
        return;
    }

    if guard_zero {
        // Only Case 1 (NoFire, d = 0) is valid.
        if idx == 0 {
            acc.push_one(y);
        } else {
            inv_rec(ops, width, idx - 1, y, acc);
        }
        return;
    }

    // Here `!guard_zero && src_zero`: both d = 0 (NoFire) and d >= 1 (Fire) are enabled.
    if op.ntarget > 0 {
        let tgts = op.target_slice();
        let max_d = if tgts.len() == 1 {
            &y[tgts[0] as usize]
        } else {
            (&y[tgts[0] as usize]).min(&y[tgts[1] as usize])
        };

        if idx == 0 {
            acc.found_any = true;
            if let Some(m) = max_d.to_u64() {
                let count_add = m.checked_add(1);
                acc.exact_count = match (acc.exact_count, count_add) {
                    (Some(a), Some(b)) => a.checked_add(b),
                    _ => None,
                };
                let room = acc.max_preds.saturating_sub(acc.preds.len()) as u64;
                let emit = match count_add {
                    Some(total) => {
                        if total > room {
                            acc.truncated = true;
                        }
                        total.min(room)
                    }
                    None => {
                        acc.truncated = true;
                        room
                    }
                };
                for d in 0..emit {
                    acc.preds.push(build_predecessor(op, y, &Nat::from_u64(d)));
                }
            } else {
                acc.exact_count = None;
                acc.truncated = true;
                let room = acc.max_preds.saturating_sub(acc.preds.len()) as u64;
                for d in 0..room {
                    acc.preds.push(build_predecessor(op, y, &Nat::from_u64(d)));
                }
            }
            return;
        }

        // Internal node (`idx > 0`): iterate d = 0..=max_d.
        let mut d = Nat::ZERO;
        loop {
            let x = build_predecessor(op, y, &d);
            inv_rec(ops, width, idx - 1, &x, acc);
            if acc.should_stop() || d >= *max_d {
                break;
            }
            d = d.add_u64(1);
        }
        return;
    }

    // Pure sink op (`ntarget == 0`) with `!guard_zero && src_zero`.
    let srcs = op.src_slice();
    if idx == 0 {
        acc.infinite_ray = true;
        acc.found_any = true;
        acc.exact_count = None;
        acc.truncated = true;
        let room = acc.max_preds.saturating_sub(acc.preds.len()) as u64;
        for d in 0..room {
            acc.preds.push(add_ray_u64(y, srcs, d));
        }
        return;
    }

    let prefix = &ops[..idx];
    if !op_mentions_any(prefix, srcs) {
        // Fast path: earlier ops are completely independent of `srcs`.
        let need = acc.max_preds.saturating_sub(acc.preds.len()).max(1);
        let mut sub = InvAcc::new(need, acc.has_sink_op, acc.stop_after_first);
        inv_rec(ops, width, idx - 1, y, &mut sub);
        if sub.found_any || sub.infinite_ray {
            acc.infinite_ray = true;
            acc.found_any = true;
            acc.exact_count = None;
            acc.truncated = true;
            if let Some(base) = sub.preds.first() {
                let mut d = 0u64;
                while acc.preds.len() < acc.max_preds {
                    acc.preds.push(add_ray_u64(base, srcs, d));
                    d += 1;
                }
            }
        }
        return;
    }

    // Interacting sink: earlier ops touch `srcs`. Decide exact boundedness vs recession ray.
    match analyze_interacting_sink(prefix, width, srcs, y) {
        SinkRayAnalysis::Bounded(max_d) => {
            for d in 0..=max_d {
                let x = add_ray_u64(y, srcs, d);
                inv_rec(ops, width, idx - 1, &x, acc);
                if acc.should_stop() {
                    break;
                }
            }
        }
        SinkRayAnalysis::HasRecession {
            recession_cones,
            bounded_cap,
            bounded_truncated,
        } => {
            if bounded_truncated {
                acc.truncated = true;
                acc.exact_count = None;
            }
            let probe_max = SINK_PROBE_MAX_D.max(bounded_cap);
            for d in 0..=probe_max {
                let x = add_ray_u64(y, srcs, d);
                let prev_len = acc.preds.len();
                let mut sub = InvAcc::new(
                    acc.max_preds.saturating_sub(prev_len).max(1),
                    acc.has_sink_op,
                    false,
                );
                inv_rec(ops, width, idx - 1, &x, &mut sub);
                if sub.infinite_ray {
                    acc.infinite_ray = true;
                    acc.found_any = true;
                    acc.exact_count = None;
                    acc.truncated = true;
                }
                for p in sub.preds {
                    if !acc.infinite_ray && recession_cones.iter().any(|c| c.contains_nat(&p)) {
                        acc.infinite_ray = true;
                        acc.exact_count = None;
                        acc.truncated = true;
                    }
                    acc.found_any = true;
                    if acc.preds.len() < acc.max_preds {
                        acc.preds.push(p);
                    } else {
                        acc.truncated = true;
                    }
                }
                if !acc.infinite_ray {
                    acc.exact_count = match (acc.exact_count, sub.exact_count) {
                        (Some(a), Some(b)) => a.checked_add(b),
                        _ => None,
                    };
                    acc.truncated |= sub.truncated;
                }
                if acc.should_stop() {
                    break;
                }
            }
        }
        SinkRayAnalysis::Fallback => {
            let mut hits_positive_d = 0u64;
            for d in 0..=SINK_PROBE_MAX_D {
                let x = add_ray_u64(y, srcs, d);
                let prev_found = acc.found_any;
                let prev_preds = acc.preds.len();
                let prev_count = acc.exact_count;
                inv_rec(ops, width, idx - 1, &x, acc);
                if d > 0
                    && (acc.preds.len() > prev_preds
                        || (!prev_found && acc.found_any)
                        || acc.exact_count != prev_count)
                {
                    hits_positive_d += 1;
                    if hits_positive_d >= 4 && d >= 16 {
                        acc.infinite_ray = true;
                        acc.exact_count = None;
                        acc.truncated = true;
                    }
                }
                if acc.should_stop() {
                    break;
                }
            }
        }
    }
}

/// Exact 1-pass concrete backward pre-image `P^{-1}(y)` of a state `y ∈ N^width`.
///
/// Chaining backwards over `ops.iter().rev()`, returns up to `max_preds` concrete predecessors,
/// the exact `InDegreeKind` (`GardenOfEden`, `Finite`, or `InfiniteRay`), exact predecessor
/// count when finite and untruncated, and whether `ops` contains a pure sink op.
#[must_use]
pub fn inv_prog_concrete(
    ops: &[CompactOp],
    width: usize,
    y: &[Nat],
    max_preds: usize,
) -> PastCellInfo {
    assert_eq!(y.len(), width, "state length must equal program width");
    let has_sink_op = !is_conservative_ops(ops);
    if ops.is_empty() {
        return PastCellInfo {
            kind: InDegreeKind::Finite,
            exact_count: Some(1),
            truncated: max_preds == 0,
            predecessors: if max_preds > 0 {
                vec![y.to_vec()]
            } else {
                Vec::new()
            },
            has_sink_op: false,
        };
    }

    let mut acc = InvAcc::new(max_preds, has_sink_op, false);
    inv_rec(ops, width, ops.len() - 1, y, &mut acc);

    if acc.infinite_ray {
        PastCellInfo {
            kind: InDegreeKind::InfiniteRay,
            exact_count: None,
            truncated: true,
            predecessors: acc.preds,
            has_sink_op,
        }
    } else if !acc.found_any {
        PastCellInfo {
            kind: InDegreeKind::GardenOfEden,
            exact_count: Some(0),
            truncated: false,
            predecessors: Vec::new(),
            has_sink_op,
        }
    } else {
        PastCellInfo {
            kind: InDegreeKind::Finite,
            exact_count: acc.exact_count,
            truncated: acc.truncated,
            predecessors: acc.preds,
            has_sink_op,
        }
    }
}

/// Fast exact check: does `y` have at least one concrete predecessor under `ops`?
#[must_use]
pub fn has_concrete_predecessor(ops: &[CompactOp], width: usize, y: &[Nat]) -> bool {
    assert_eq!(y.len(), width, "state length must equal program width");
    if ops.is_empty() {
        return true;
    }
    let has_sink_op = !is_conservative_ops(ops);
    let mut acc = InvAcc::new(1, has_sink_op, true);
    inv_rec(ops, width, ops.len() - 1, y, &mut acc);
    acc.found_any || acc.infinite_ray
}

/// BFS backward ancestor tree rooted at `root`, bounded by `max_depth` and `max_nodes`.
///
/// When `stop_var == Some(sv)`, predecessors at depth `>= 1` must satisfy `x[sv] > 0`
/// (valid running states that transition to the next layer under TIPL loop semantics).
#[must_use]
pub fn past_ancestor_tree(
    ops: &[CompactOp],
    width: usize,
    root: &[Nat],
    max_depth: usize,
    max_nodes: usize,
    stop_var: Option<usize>,
) -> PastTreeResult {
    assert_eq!(root.len(), width, "root length must equal program width");
    if max_nodes == 0 {
        return PastTreeResult {
            layer_counts: Vec::new(),
            saturated: false,
            hit_infinite_ray: false,
            total_nodes: 0,
        };
    }

    let mut visited: FxHashSet<Vec<Nat>> = FxHashSet::default();
    let root_vec = root.to_vec();
    visited.insert(root_vec.clone());
    let mut frontier = vec![root_vec];
    let mut layer_counts = vec![1usize];
    let mut total_nodes = 1usize;
    let mut hit_infinite_ray = false;
    let mut saturated = false;

    for _depth in 1..=max_depth {
        let mut next_frontier: Vec<Vec<Nat>> = Vec::new();
        let mut any_truncated = false;
        let mut hit_budget = false;

        for node in &frontier {
            let remaining = max_nodes.saturating_sub(total_nodes);
            let req = remaining.saturating_add(4).min(max_nodes.max(16));
            let info = inv_prog_concrete(ops, width, node, req);
            if info.kind == InDegreeKind::InfiniteRay {
                let ray_runs = match stop_var {
                    None => true,
                    Some(sv) => info.predecessors.iter().any(|p| !p[sv].is_zero()),
                };
                if ray_runs {
                    hit_infinite_ray = true;
                }
            }
            if info.truncated {
                any_truncated = true;
            }
            for pred in info.predecessors {
                if let Some(sv) = stop_var {
                    if pred[sv].is_zero() {
                        continue;
                    }
                }
                if total_nodes >= max_nodes {
                    hit_budget = true;
                    break;
                }
                if visited.insert(pred.clone()) {
                    total_nodes += 1;
                    next_frontier.push(pred);
                }
            }
            if hit_budget {
                break;
            }
        }

        if next_frontier.is_empty() {
            if !hit_infinite_ray && !any_truncated && !hit_budget {
                saturated = true;
            }
            break;
        }
        layer_counts.push(next_frontier.len());
        frontier = next_frontier;
        if hit_budget || total_nodes >= max_nodes {
            break;
        }
    }

    PastTreeResult {
        layer_counts,
        saturated,
        hit_infinite_ray,
        total_nodes,
    }
}

#[inline]
fn splitmix64(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

/// Exact (for small boxes `w <= 4`, `(bound+1)^w <= 4096`) or deterministic canonical grid
/// Garden-of-Eden density in permille (`0..=1000`), paired with `is_conservative: bool`.
#[must_use]
pub fn box_goe_permille(ops: &[CompactOp], width: usize, bound: u64) -> (u32, bool) {
    let is_cons = is_conservative_ops(ops);
    if width == 0 {
        return (0, is_cons);
    }
    let side = bound.saturating_add(1);
    let exact_total = if width <= 4 {
        side.checked_pow(width as u32)
            .filter(|&n| n <= BOX_EXACT_MAX_STATES)
    } else {
        None
    };

    if let Some(total) = exact_total {
        let mut goe = 0u64;
        let mut state = vec![Nat::ZERO; width];
        for idx in 0..total {
            let mut rem = idx;
            for slot in &mut state {
                *slot = Nat::from_u64(rem % side);
                rem /= side;
            }
            if !has_concrete_predecessor(ops, width, &state) {
                goe += 1;
            }
        }
        let permille = ((u128::from(goe) * 1000) / u128::from(total)) as u32;
        return (permille, is_cons);
    }

    // Deterministic sample over [0..=bound]^width.
    let mut rng = 0x51A7_E9C3_B04D_2211u64 ^ ((width as u64) << 32) ^ bound;
    let mut goe = 0u64;
    let mut state = vec![Nat::ZERO; width];
    for s in 0..BOX_SAMPLE_COUNT {
        match s {
            0 => state.fill(Nat::ZERO),
            1 => state.fill(Nat::from_u64(1.min(bound))),
            2 => state.fill(Nat::from_u64(bound)),
            _ => {
                for slot in &mut state {
                    *slot = Nat::from_u64(splitmix64(&mut rng) % side);
                }
            }
        }
        if !has_concrete_predecessor(ops, width, &state) {
            goe += 1;
        }
    }
    let permille = ((u128::from(goe) * 1000) / u128::from(BOX_SAMPLE_COUNT)) as u32;
    (permille, is_cons)
}
