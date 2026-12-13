//! Exact homogeneous-cone dead-op & dead-branch pruning for flat L0 / `.xd` programs.
//!
//! Unlike `prune_dead_at_cut` (unary `must_zero` only) and `cook_coexistence` / `prime_sieve`
//! (boolean rank-<=4 non-coexistence), this pass tracks exact homogeneous linear relations over
//! the full non-negative orthant `N^W` (including zero faces!) backed by `blind-cone::mixed`:
//!
//! 1. **Pass-1 exact dead-op & dead-branch elimination (`prune_cone_dead_ops`)**:
//!    Eliminates every instruction whose sources or guards are provably `0` across 100% of `N^W`
//!    (e.g. a delta `(a, b || t)` where arithmetic inequalities force `a >= b`, leaving `b' = 0`
//!    and killing downstream consumers/guards of `b`), and reports every delta branch
//!    (`a < b`, `a == b`, `a > b`) that is arithmetically unreachable.
//! 2. **Inductive Post-Pass-1 pruning (`prune_cone_dead_ops_post_pass1`)**:
//!    Generalizes `post_pass1_mz_inv` from unary `x_i == 0` facts to the greatest inductive
//!    invariant combining `x_i == 0` AND pairwise linear inequalities `x_a >= x_b` preserved across
//!    every pass `t >= 2`, pruning instructions that can never fire after Pass 1.

use blind_cone::mixed::{MixedCone, MixedSign};
use serde::Serialize;
use smallvec::SmallVec;

use crate::ir::CompactOp;

/// Maximum active (source/guard) variables tracked by the exact cone-pruning pass.
pub const MAX_PRUNE_VARS: usize = 12;
const MAX_PRUNE_LEAVES: usize = 64;
const MAX_PRUNE_INEQS: usize = 20;

/// Exact reachability of the 3 comparison outcomes `(a < b, a == b, a > b)` for a delta op
/// across all reachable execution paths on `N^W` (when the delta actually fires or compares).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default, Serialize)]
pub struct BranchReachability {
    pub can_lt: bool,
    pub can_eq: bool,
    pub can_gt: bool,
}

impl BranchReachability {
    /// True iff at least one of the 3 branches is unreachable while at least one is reachable.
    #[must_use]
    pub const fn has_dead_branch(self) -> bool {
        let count = (self.can_lt as u8) + (self.can_eq as u8) + (self.can_gt as u8);
        count > 0 && count < 3
    }

    /// True iff no branch ever executes with positive transfer (delta is dead).
    #[must_use]
    pub const fn is_dead(self) -> bool {
        !self.can_lt && !self.can_eq && !self.can_gt
    }
}

/// Result of exact `N^W`-equivalent homogeneous-cone dead-op & dead-branch analysis.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ConePruneReport {
    /// Surviving instructions after exact Pass-1 dead-op elimination (bit-identical on all `N^W`).
    pub ops: Vec<CompactOp>,
    /// Original instruction indices (`0..input.len()`) proved dead on 100% of `N^W`.
    pub dead_op_indices: Vec<usize>,
    /// Delta instruction indices (in original numbering) that have at least one unreachable branch.
    pub forced_deltas: Vec<(usize, BranchReachability)>,
    /// Total symbolic leaves explored during the pass.
    pub leaves_explored: usize,
    /// True iff analysis completed within budget (`MAX_PRUNE_VARS`, `MAX_PRUNE_LEAVES`).
    /// When `false`, no instructions are pruned (`ops == input`).
    pub complete: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct PruneExpr {
    c: [i64; MAX_PRUNE_VARS],
}

impl PruneExpr {
    const ZERO: Self = Self {
        c: [0; MAX_PRUNE_VARS],
    };

    #[inline]
    fn unit(i: usize) -> Self {
        let mut c = [0i64; MAX_PRUNE_VARS];
        c[i] = 1;
        Self { c }
    }

    #[inline]
    fn is_zero(&self, k: usize) -> bool {
        self.c[..k].iter().all(|&v| v == 0)
    }

    fn add(&self, rhs: &Self, k: usize) -> Option<Self> {
        let mut out = [0i64; MAX_PRUNE_VARS];
        for i in 0..k {
            out[i] = self.c[i].checked_add(rhs.c[i])?;
        }
        Some(Self { c: out })
    }

    fn sub(&self, rhs: &Self, k: usize) -> Option<Self> {
        let mut out = [0i64; MAX_PRUNE_VARS];
        for i in 0..k {
            out[i] = self.c[i].checked_sub(rhs.c[i])?;
        }
        Some(Self { c: out })
    }

    fn neg(&self, k: usize) -> Option<Self> {
        let mut out = [0i64; MAX_PRUNE_VARS];
        for i in 0..k {
            out[i] = self.c[i].checked_neg()?;
        }
        Some(Self { c: out })
    }

    fn mask_zeros(&self, zero_mask: u16, k: usize) -> Self {
        let mut out = *self;
        for (i, slot) in out.c.iter_mut().enumerate().take(k) {
            if (zero_mask >> i) & 1 != 0 {
                *slot = 0;
            }
        }
        out
    }

    fn normalize(&self, k: usize) -> Self {
        let mut g = 0u64;
        for &v in &self.c[..k] {
            let av = v.unsigned_abs();
            if av == 1 {
                return *self;
            }
            if av > 1 {
                g = gcd_u64(g, av);
                if g == 1 {
                    return *self;
                }
            }
        }
        if g <= 1 {
            return *self;
        }
        let gi = g as i64;
        let mut out = [0i64; MAX_PRUNE_VARS];
        for i in 0..k {
            out[i] = self.c[i] / gi;
        }
        Self { c: out }
    }
}

#[inline]
fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

/// Homogeneous mixed cone on `R^k_{>= 0}` supporting zero faces (`zero_mask`),
/// strict variables (`pos_mask`), and mixed inequalities `(e, strict)` backed by
/// an incremental `MixedCone` (zero stateless DD rebuilds).
#[derive(Clone, Debug)]
struct PruneCone {
    k: usize,
    zero_mask: u16,
    pos_mask: u16,
    ineqs: SmallVec<[(PruneExpr, bool); MAX_PRUNE_INEQS]>,
    mixed: Option<MixedCone>,
}

impl PruneCone {
    fn full_nonneg(k: usize) -> Self {
        Self {
            k,
            zero_mask: 0,
            pos_mask: 0,
            ineqs: SmallVec::new(),
            mixed: None,
        }
    }

    #[inline]
    fn expr_i128(&self, e: &PruneExpr) -> [i128; MAX_PRUNE_VARS] {
        let mut r = [0i128; MAX_PRUNE_VARS];
        for (slot, &c) in r.iter_mut().zip(e.c.iter()).take(self.k) {
            *slot = i128::from(c);
        }
        r
    }

    fn rebuild_mixed(&mut self) -> bool {
        if (self.zero_mask & self.pos_mask) != 0 {
            self.mixed = None;
            return false;
        }
        if self.ineqs.is_empty() {
            self.mixed = None;
            return true;
        }
        let mut mc =
            MixedCone::nonneg_orthant(self.k, u64::from(self.zero_mask), u64::from(self.pos_mask));
        for &(u, st) in &self.ineqs {
            let r = self.expr_i128(&u);
            if !mc.cut_in_place(&r[..self.k], st) {
                self.mixed = Some(mc);
                return false;
            }
        }
        let ok = mc.is_feasible();
        self.mixed = Some(mc);
        ok
    }

    fn is_feasible(&self) -> bool {
        if (self.zero_mask & self.pos_mask) != 0 {
            return false;
        }
        if self.ineqs.is_empty() {
            return true;
        }
        if let Some(ref mc) = self.mixed {
            return mc.is_feasible();
        }
        let mut mc =
            MixedCone::nonneg_orthant(self.k, u64::from(self.zero_mask), u64::from(self.pos_mask));
        for &(u, st) in &self.ineqs {
            let r = self.expr_i128(&u);
            if !mc.cut_in_place(&r[..self.k], st) {
                return false;
            }
        }
        mc.is_feasible()
    }

    fn classify_sign(&self, raw: &PruneExpr) -> MixedSign {
        let e = raw.mask_zeros(self.zero_mask, self.k);
        if e.is_zero(self.k) {
            return MixedSign::Zero;
        }
        let mut all_ge = true;
        let mut all_le = true;
        let mut has_pos_var = false;
        let mut has_neg_var = false;
        for (i, &c) in e.c.iter().enumerate().take(self.k) {
            if c > 0 {
                all_le = false;
                if (self.pos_mask >> i) & 1 != 0 {
                    has_pos_var = true;
                }
            } else if c < 0 {
                all_ge = false;
                if (self.pos_mask >> i) & 1 != 0 {
                    has_neg_var = true;
                }
            }
        }
        if all_ge {
            if has_pos_var {
                return MixedSign::Pos;
            }
            if self.ineqs.is_empty() {
                return MixedSign::NonNeg;
            }
        }
        if all_le {
            if has_neg_var {
                return MixedSign::Neg;
            }
            if self.ineqs.is_empty() {
                return MixedSign::NonPos;
            }
        }
        if self.ineqs.is_empty() {
            return MixedSign::Unknown;
        }

        let expr_i128 = self.expr_i128(&e);
        if let Some(ref mc) = self.mixed {
            return if mc.is_feasible() {
                mc.classify_sign(&expr_i128[..self.k])
            } else {
                MixedSign::Zero
            };
        }
        let mut mc =
            MixedCone::nonneg_orthant(self.k, u64::from(self.zero_mask), u64::from(self.pos_mask));
        for &(u, st) in &self.ineqs {
            let r = self.expr_i128(&u);
            if !mc.cut_in_place(&r[..self.k], st) {
                return MixedSign::Zero;
            }
        }
        mc.classify_sign(&expr_i128[..self.k])
    }

    /// Add `raw >= 0` (`strict=false`) or `raw > 0` (`strict=true`).
    /// Returns `Ok(None)` if infeasible, `Err(())` if inequality cap hit.
    fn with_ineq(&self, raw: PruneExpr, strict: bool) -> Result<Option<Self>, ()> {
        let e = raw.mask_zeros(self.zero_mask, self.k).normalize(self.k);
        if e.is_zero(self.k) {
            return Ok((!strict).then(|| self.clone()));
        }
        match (self.classify_sign(&e), strict) {
            (MixedSign::Pos, _) | (MixedSign::NonNeg | MixedSign::Zero, false) => {
                return Ok(Some(self.clone()));
            }
            (MixedSign::Neg, _) | (MixedSign::Zero | MixedSign::NonPos, true) => {
                return Ok(None);
            }
            (MixedSign::NonPos, false) => {
                return self.with_eq_zero(e);
            }
            (MixedSign::NonNeg, true) | (MixedSign::Unknown, _) => {}
        }
        let mut nz_count = 0usize;
        let mut nz_idx = 0usize;
        let mut nz_val = 0i64;
        for (i, &c) in e.c.iter().enumerate().take(self.k) {
            if c != 0 {
                nz_count += 1;
                nz_idx = i;
                nz_val = c;
            }
        }
        if nz_count == 1 {
            if nz_val > 0 {
                let mut next = self.clone();
                if strict {
                    if (next.zero_mask >> nz_idx) & 1 != 0 {
                        return Ok(None);
                    }
                    next.pos_mask |= 1 << nz_idx;
                    if let Some(ref mut mc) = next.mixed {
                        let mut u = [0i128; MAX_PRUNE_VARS];
                        u[nz_idx] = 1;
                        if !mc.cut_in_place(&u[..self.k], true) {
                            return Ok(None);
                        }
                        return Ok(Some(next));
                    }
                }
                return Ok(next.is_feasible().then_some(next));
            } else {
                if strict {
                    return Ok(None);
                }
                return self.with_eq_zero(PruneExpr::unit(nz_idx));
            }
        }
        if self.ineqs.len() >= MAX_PRUNE_INEQS {
            return Err(());
        }
        let mut next = self.clone();
        if let Some(pos) = next.ineqs.iter().position(|&(u, _)| u == e) {
            next.ineqs[pos].1 |= strict;
        } else {
            next.ineqs.push((e, strict));
        }
        let r = self.expr_i128(&e);
        if let Some(ref mut mc) = next.mixed {
            let ok = mc.cut_in_place(&r[..self.k], strict);
            return Ok(ok.then_some(next));
        }
        Ok(next.rebuild_mixed().then_some(next))
    }

    /// Add `raw == 0`. Returns `Ok(None)` if infeasible, `Err(())` if cap hit.
    fn with_eq_zero(&self, raw: PruneExpr) -> Result<Option<Self>, ()> {
        let e = raw.mask_zeros(self.zero_mask, self.k).normalize(self.k);
        if e.is_zero(self.k) {
            return Ok(Some(self.clone()));
        }
        let all_ge = e.c[..self.k].iter().all(|&v| v >= 0);
        let all_le = e.c[..self.k].iter().all(|&v| v <= 0);
        if all_ge || all_le {
            let mut next = self.clone();
            for (i, &c) in e.c.iter().enumerate().take(self.k) {
                if c != 0 {
                    if (next.pos_mask >> i) & 1 != 0 {
                        return Ok(None);
                    }
                    next.zero_mask |= 1 << i;
                }
            }
            if !next.ineqs.is_empty() {
                let mut cleaned = SmallVec::new();
                for (u, st) in next.ineqs.iter().copied() {
                    let u2 = u.mask_zeros(next.zero_mask, next.k).normalize(next.k);
                    if u2.is_zero(next.k) {
                        if st {
                            return Ok(None);
                        }
                        continue;
                    }
                    cleaned.push((u2, st));
                }
                next.ineqs = cleaned;
            }
            return Ok(next.rebuild_mixed().then_some(next));
        }
        if self.ineqs.len() + 2 > MAX_PRUNE_INEQS {
            return Err(());
        }
        let Some(ne) = e.neg(self.k) else {
            return Err(());
        };
        let mut next = self.clone();
        next.ineqs.push((e, false));
        next.ineqs.push((ne, false));
        if let Some(ref mc) = next.mixed {
            let r = next.expr_i128(&e);
            if let Some(mc2) = mc.with_eq_zero(&r[..self.k]) {
                next.mixed = Some(mc2);
                return Ok(Some(next));
            }
            return Ok(None);
        }
        Ok(next.rebuild_mixed().then_some(next))
    }
}

struct LeafOut {
    cone: PruneCone,
    vals: [PruneExpr; MAX_PRUNE_VARS],
}

struct PassCtx<'a> {
    ops: &'a [CompactOp],
    core_idx: &'a [Option<usize>],
    can_fire: Vec<bool>,
    delta_reach: Vec<BranchReachability>,
    leaves: Vec<LeafOut>,
}

fn add_targets(
    op: &CompactOp,
    amt: &PruneExpr,
    k: usize,
    core_idx: &[Option<usize>],
    vals: &mut [PruneExpr; MAX_PRUNE_VARS],
) -> Option<()> {
    if amt.is_zero(k) {
        return Some(());
    }
    for &t in op.target_slice() {
        if let Some(ct) = core_idx[t as usize] {
            vals[ct] = vals[ct].add(amt, k)?;
        }
    }
    Some(())
}

/// Exhaustively step `ops[pc..]` from `(cone, vals)` over ALL of `N^k` (including zero faces).
/// Returns `None` iff budget (`MAX_PRUNE_LEAVES`, `MAX_PRUNE_INEQS`, or `i64` overflow) is exceeded.
fn step_prune_ops(
    ctx: &mut PassCtx<'_>,
    pc: usize,
    guard_pos: usize,
    cone: PruneCone,
    mut vals: [PruneExpr; MAX_PRUNE_VARS],
) -> Option<()> {
    if ctx.leaves.len() >= MAX_PRUNE_LEAVES {
        return None;
    }
    let k = cone.k;
    for i in pc..ctx.ops.len() {
        let op = ctx.ops[i];
        if op.nsrc == 0 {
            continue;
        }
        let g_start = if i == pc { guard_pos } else { 0 };
        let guards = op.guard_slice();
        let mut guard_dead = false;
        for (gi, &gv) in guards.iter().enumerate().skip(g_start) {
            let gc = ctx.core_idx[gv as usize]?;
            match cone.classify_sign(&vals[gc]) {
                MixedSign::Zero => {
                    guard_dead = true;
                    break;
                }
                MixedSign::Pos => {}
                MixedSign::NonNeg => {
                    // Split exhaustively: guard == 0 (skip op) vs guard > 0 (continue guards).
                    if let Some(c_zero) = cone.with_eq_zero(vals[gc]).ok()? {
                        step_prune_ops(ctx, i + 1, 0, c_zero, vals)?;
                    }
                    if let Some(c_pos) = cone.with_ineq(vals[gc], true).ok()? {
                        return step_prune_ops(ctx, i, gi + 1, c_pos, vals);
                    }
                    return Some(());
                }
                MixedSign::Neg | MixedSign::NonPos | MixedSign::Unknown => {
                    // All variable values are >= 0 on `N^k`; defensive fallback.
                    return None;
                }
            }
        }
        if guard_dead {
            continue;
        }

        // All guards are satisfied (> 0) in this cone.
        if op.nsrc == 1 || op.sources[0] == op.sources[1] {
            let sc = ctx.core_idx[op.sources[0] as usize]?;
            match cone.classify_sign(&vals[sc]) {
                MixedSign::Zero => {}
                MixedSign::Pos | MixedSign::NonNeg => {
                    ctx.can_fire[i] = true;
                    let amt = vals[sc];
                    vals[sc] = PruneExpr::ZERO;
                    add_targets(&op, &amt, k, ctx.core_idx, &mut vals)?;
                }
                _ => return None,
            }
            continue;
        }

        // 2-source delta op `(s0, s1 | G | T)`.
        let s0 = ctx.core_idx[op.sources[0] as usize]?;
        let s1 = ctx.core_idx[op.sources[1] as usize]?;
        let sig0 = cone.classify_sign(&vals[s0]);
        let sig1 = cone.classify_sign(&vals[s1]);
        if sig0 == MixedSign::Zero || sig1 == MixedSign::Zero {
            continue;
        }
        let diff = vals[s1].sub(&vals[s0], k)?; // diff = s1 - s0
        match cone.classify_sign(&diff) {
            MixedSign::Zero => {
                // s0 == s1 across entire cone; since neither is identically 0, op can fire with eq.
                ctx.can_fire[i] = true;
                ctx.delta_reach[i].can_eq = true;
                let amt = vals[s0];
                vals[s0] = PruneExpr::ZERO;
                vals[s1] = PruneExpr::ZERO;
                add_targets(&op, &amt, k, ctx.core_idx, &mut vals)?;
            }
            MixedSign::Pos => {
                // s1 > s0 strictly across entire cone.
                ctx.can_fire[i] = true;
                ctx.delta_reach[i].can_lt = true;
                let amt = vals[s0];
                vals[s0] = PruneExpr::ZERO;
                vals[s1] = diff;
                add_targets(&op, &amt, k, ctx.core_idx, &mut vals)?;
            }
            MixedSign::NonNeg => {
                // s1 >= s0 across entire cone (no branching needed: min(s0, s1) == s0 identically!).
                ctx.can_fire[i] = true;
                ctx.delta_reach[i].can_lt = true;
                ctx.delta_reach[i].can_eq = true;
                let amt = vals[s0];
                vals[s0] = PruneExpr::ZERO;
                vals[s1] = diff;
                add_targets(&op, &amt, k, ctx.core_idx, &mut vals)?;
            }
            MixedSign::Neg => {
                // s0 > s1 strictly across entire cone.
                ctx.can_fire[i] = true;
                ctx.delta_reach[i].can_gt = true;
                let amt = vals[s1];
                vals[s1] = PruneExpr::ZERO;
                vals[s0] = diff.neg(k)?;
                add_targets(&op, &amt, k, ctx.core_idx, &mut vals)?;
            }
            MixedSign::NonPos => {
                // s0 >= s1 across entire cone (no branching needed: min(s0, s1) == s1 identically!).
                ctx.can_fire[i] = true;
                ctx.delta_reach[i].can_gt = true;
                ctx.delta_reach[i].can_eq = true;
                let amt = vals[s1];
                vals[s1] = PruneExpr::ZERO;
                vals[s0] = diff.neg(k)?;
                add_targets(&op, &amt, k, ctx.core_idx, &mut vals)?;
            }
            MixedSign::Unknown => {
                // Both `s0 <= s1` and `s0 > s1` are feasible: split exhaustively!
                if let Some(c_le) = cone.with_ineq(diff, false).ok()? {
                    let s0_sig = c_le.classify_sign(&vals[s0]);
                    if s0_sig != MixedSign::Zero {
                        ctx.can_fire[i] = true;
                        match c_le.classify_sign(&diff) {
                            MixedSign::Zero => ctx.delta_reach[i].can_eq = true,
                            MixedSign::Pos => ctx.delta_reach[i].can_lt = true,
                            _ => {
                                ctx.delta_reach[i].can_lt = true;
                                ctx.delta_reach[i].can_eq = true;
                            }
                        }
                    }
                    let mut v_le = vals;
                    let amt = v_le[s0];
                    v_le[s0] = PruneExpr::ZERO;
                    v_le[s1] = diff;
                    add_targets(&op, &amt, k, ctx.core_idx, &mut v_le)?;
                    step_prune_ops(ctx, i + 1, 0, c_le, v_le)?;
                }
                let nd = diff.neg(k)?;
                if let Some(c_gt) = cone.with_ineq(nd, true).ok()? {
                    let s1_sig = c_gt.classify_sign(&vals[s1]);
                    if s1_sig != MixedSign::Zero {
                        ctx.can_fire[i] = true;
                        ctx.delta_reach[i].can_gt = true;
                    }
                    let amt = vals[s1];
                    vals[s1] = PruneExpr::ZERO;
                    vals[s0] = nd;
                    add_targets(&op, &amt, k, ctx.core_idx, &mut vals)?;
                    return step_prune_ops(ctx, i + 1, 0, c_gt, vals);
                }
                return Some(());
            }
        }
    }
    if ctx.leaves.len() >= MAX_PRUNE_LEAVES {
        return None;
    }
    ctx.leaves.push(LeafOut { cone, vals });
    Some(())
}

fn collect_core_vars(ops: &[CompactOp], width: usize) -> Option<(Vec<usize>, Vec<Option<usize>>)> {
    let mut is_core = vec![false; width];
    for op in ops {
        for &v in op.src_slice().iter().chain(op.guard_slice()) {
            let vu = v as usize;
            if vu >= width {
                return None;
            }
            is_core[vu] = true;
        }
        for &v in op.target_slice() {
            if (v as usize) >= width {
                return None;
            }
        }
    }
    let core_vars: Vec<usize> = (0..width).filter(|&v| is_core[v]).collect();
    if core_vars.is_empty() || core_vars.len() > MAX_PRUNE_VARS {
        return None;
    }
    let mut core_idx = vec![None; width];
    for (ci, &v) in core_vars.iter().enumerate() {
        core_idx[v] = Some(ci);
    }
    Some((core_vars, core_idx))
}

fn identity_vals(k: usize) -> [PruneExpr; MAX_PRUNE_VARS] {
    let mut vals = [PruneExpr::ZERO; MAX_PRUNE_VARS];
    for (i, slot) in vals.iter_mut().enumerate().take(k) {
        *slot = PruneExpr::unit(i);
    }
    vals
}

/// Exact `N^W`-equivalent homogeneous-cone dead-op & dead-branch pruning pass.
///
/// Guarantees bit-for-bit identical semantics on ALL inputs `x ∈ N^W` (for `apply`, `evaluate`,
/// and `STOP`). If the program exceeds `MAX_PRUNE_VARS` (12) or `MAX_PRUNE_LEAVES` (64), returns
/// the original ops untouched with `complete = false`.
#[must_use]
pub fn prune_cone_dead_ops(ops: &[CompactOp], width: usize) -> ConePruneReport {
    let unchanged = |complete: bool| ConePruneReport {
        ops: ops.to_vec(),
        dead_op_indices: Vec::new(),
        forced_deltas: Vec::new(),
        leaves_explored: 0,
        complete,
    };
    if ops.is_empty() || width == 0 {
        return unchanged(true);
    }
    let Some((core_vars, core_idx)) = collect_core_vars(ops, width) else {
        return unchanged(false);
    };
    let k = core_vars.len();
    let mut ctx = PassCtx {
        ops,
        core_idx: &core_idx,
        can_fire: vec![false; ops.len()],
        delta_reach: vec![BranchReachability::default(); ops.len()],
        leaves: Vec::new(),
    };
    if step_prune_ops(&mut ctx, 0, 0, PruneCone::full_nonneg(k), identity_vals(k)).is_none() {
        return unchanged(false);
    }
    let mut surviving = Vec::with_capacity(ops.len());
    let mut dead_op_indices = Vec::new();
    let mut forced_deltas = Vec::new();
    for (pc, &op) in ops.iter().enumerate() {
        if ctx.can_fire[pc] {
            surviving.push(op);
            if op.is_delta() && ctx.delta_reach[pc].has_dead_branch() {
                forced_deltas.push((pc, ctx.delta_reach[pc]));
            }
        } else {
            dead_op_indices.push(pc);
        }
    }
    ConePruneReport {
        ops: surviving,
        dead_op_indices,
        forced_deltas,
        leaves_explored: ctx.leaves.len(),
        complete: true,
    }
}

/// Inductive Post-Pass-1 homogeneous-cone dead-op pruning (`t >= 2`).
///
/// Computes the greatest inductive invariant `(zero_mask, pairwise x_a >= x_b)` valid at the
/// exit of Pass 1 and preserved across every subsequent pass `t >= 2`. Returns `Some(surviving)`
/// iff strictly fewer ops survive after Pass 1.
#[must_use]
pub fn prune_cone_dead_ops_post_pass1(ops: &[CompactOp], width: usize) -> Option<Vec<CompactOp>> {
    if ops.is_empty() || width == 0 {
        return None;
    }
    let (core_vars, core_idx) = collect_core_vars(ops, width)?;
    let k = core_vars.len();
    let p1 = prune_cone_dead_ops(ops, width);
    if !p1.complete {
        return None;
    }
    let ops_p1 = &p1.ops;
    let mut ctx0 = PassCtx {
        ops: ops_p1,
        core_idx: &core_idx,
        can_fire: vec![false; ops_p1.len()],
        delta_reach: vec![BranchReachability::default(); ops_p1.len()],
        leaves: Vec::new(),
    };
    step_prune_ops(&mut ctx0, 0, 0, PruneCone::full_nonneg(k), identity_vals(k))?;
    if ctx0.leaves.is_empty() {
        return None;
    }

    // Collect candidate invariants holding on ALL Pass-1 output leaves:
    // (1) `zero_mask`: core vars identically 0 after Pass 1.
    // (2) `pair_ge`: ordered pairs `(a, b)` with `vals[a] >= vals[b]` on ALL Pass-1 leaves.
    let mut zero_mask = 0u16;
    for ci in 0..k {
        if ctx0
            .leaves
            .iter()
            .all(|lf| lf.cone.classify_sign(&lf.vals[ci]) == MixedSign::Zero)
        {
            zero_mask |= 1 << ci;
        }
    }
    let mut pair_ge: Vec<(usize, usize)> = Vec::new();
    for a in 0..k {
        if (zero_mask >> a) & 1 != 0 {
            continue;
        }
        for b in 0..k {
            if a == b || (zero_mask >> b) & 1 != 0 {
                continue;
            }
            let all_ge = ctx0.leaves.iter().all(|lf| {
                lf.vals[a].sub(&lf.vals[b], k).is_some_and(|d| {
                    matches!(
                        lf.cone.classify_sign(&d),
                        MixedSign::Zero | MixedSign::NonNeg | MixedSign::Pos
                    )
                })
            });
            if all_ge && pair_ge.len() < MAX_PRUNE_INEQS {
                pair_ge.push((a, b));
            }
        }
    }
    if zero_mask == 0 && pair_ge.is_empty() {
        return (ops_p1.len() < ops.len()).then(|| ops_p1.clone());
    }

    // Greatest-fixpoint refinement: keep only facts preserved across every pass starting in `C_inv`.
    loop {
        let mut c_inv = PruneCone::full_nonneg(k);
        c_inv.zero_mask = zero_mask;
        for &(a, b) in &pair_ge {
            let mut e = PruneExpr::ZERO;
            e.c[a] = 1;
            e.c[b] = -1;
            c_inv.ineqs.push((e, false));
        }
        if !c_inv.rebuild_mixed() {
            return None;
        }
        let mut ctx = PassCtx {
            ops: ops_p1,
            core_idx: &core_idx,
            can_fire: vec![false; ops_p1.len()],
            delta_reach: vec![BranchReachability::default(); ops_p1.len()],
            leaves: Vec::new(),
        };
        step_prune_ops(&mut ctx, 0, 0, c_inv, identity_vals(k))?;
        let mut shrunk = false;
        for ci in 0..k {
            if (zero_mask >> ci) & 1 != 0
                && !ctx
                    .leaves
                    .iter()
                    .all(|lf| lf.cone.classify_sign(&lf.vals[ci]) == MixedSign::Zero)
            {
                zero_mask &= !(1 << ci);
                shrunk = true;
            }
        }
        let before_pairs = pair_ge.len();
        pair_ge.retain(|&(a, b)| {
            if (zero_mask >> a) & 1 != 0 || (zero_mask >> b) & 1 != 0 {
                return false;
            }
            ctx.leaves.iter().all(|lf| {
                lf.vals[a].sub(&lf.vals[b], k).is_some_and(|d| {
                    matches!(
                        lf.cone.classify_sign(&d),
                        MixedSign::Zero | MixedSign::NonNeg | MixedSign::Pos
                    )
                })
            })
        });
        if pair_ge.len() < before_pairs {
            shrunk = true;
        }
        if !shrunk {
            let surviving: Vec<CompactOp> = ops_p1
                .iter()
                .enumerate()
                .filter_map(|(pc, &op)| ctx.can_fire[pc].then_some(op))
                .collect();
            return (surviving.len() < ops.len()).then_some(surviving);
        }
    }
}
