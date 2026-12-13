//! Bit-exact Morton Z-order de-interleave/re-interleave over `Nat` limbs and
//! hypercube interval analysis collapsing nonlinear L0 rows into 1- or 2-branch affine maps.

use blind_bigint::{Nat, SignedInt};
use blind_core::literal::{step_ops_nat, try_step_ops_u128, try_step_ops_u64};
use blind_ir::CompactOp;

use crate::classify::{
    classify_transition_nat, classify_transition_u128, classify_transition_u64, mag_nat, mag_u128,
    CellCode,
};
pub use crate::morton_zorder::{
    morton_deinterleave, morton_deinterleave_u64, morton_reinterleave, MortonChunk, MortonWidthPlan,
};

const MAX_AFFINE_WIDTH: usize = 32;

/// Symbolic affine expression `base + sum_k coeffs[k] * dx_k`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct SymExpr {
    pub(crate) base: SignedInt,
    pub(crate) coeffs: Vec<i64>,
}

impl SymExpr {
    pub(crate) fn zero(width: usize) -> Self {
        Self {
            base: SignedInt::ZERO,
            coeffs: vec![0; width],
        }
    }

    pub(crate) fn identity_vars(base: &[Nat]) -> Vec<Self> {
        let width = base.len();
        (0..width)
            .map(|v| {
                let mut coeffs = vec![0i64; width];
                coeffs[v] = 1;
                Self {
                    base: SignedInt::from_nat(&base[v]),
                    coeffs,
                }
            })
            .collect()
    }

    fn add_assign_checked(&mut self, rhs: &Self) -> bool {
        self.base = self.base.add_ref(&rhs.base);
        for (a, &b) in self.coeffs.iter_mut().zip(rhs.coeffs.iter()) {
            let Some(sum) = a.checked_add(b) else {
                return false;
            };
            *a = sum;
        }
        true
    }

    fn sub_checked(&self, rhs: &Self) -> Option<Self> {
        let base = self.base.sub_ref(&rhs.base);
        let mut coeffs = Vec::with_capacity(self.coeffs.len());
        for (&a, &b) in self.coeffs.iter().zip(rhs.coeffs.iter()) {
            coeffs.push(a.checked_sub(b)?);
        }
        Some(Self { base, coeffs })
    }

    fn sub_assign_checked(&mut self, rhs: &Self) -> bool {
        self.base = self.base.sub_ref(&rhs.base);
        for (a, &b) in self.coeffs.iter_mut().zip(rhs.coeffs.iter()) {
            let Some(diff) = a.checked_sub(b) else {
                return false;
            };
            *a = diff;
        }
        true
    }

    /// Exact interval `[lo, hi]` over the box `0 <= dx_k <= r[k]`.
    pub(crate) fn interval(&self, r: &[u64]) -> Option<(SignedInt, SignedInt)> {
        let mut neg_sum: i128 = 0;
        let mut pos_sum: i128 = 0;
        for (&c, &rk) in self.coeffs.iter().zip(r.iter()) {
            if c == 0 || rk == 0 {
                continue;
            }
            let term = (c as i128).checked_mul(rk as i128)?;
            if term < 0 {
                neg_sum = neg_sum.checked_add(term)?;
            } else {
                pos_sum = pos_sum.checked_add(term)?;
            }
        }
        let lo = self.base.add_ref(&SignedInt::from_i128(neg_sum));
        let hi = self.base.add_ref(&SignedInt::from_i128(pos_sum));
        Some((lo, hi))
    }
}

#[derive(Clone, Debug)]
pub enum BranchPredicate {
    /// True iff `expr(dx) > 0`.
    IsPos(CompiledExpr),
    /// True iff `diff(dx) <= 0`.
    LeZero(CompiledExpr),
}

#[derive(Clone, Debug)]
pub struct CompiledExpr {
    base_i128: Option<i128>,
    base_big: SignedInt,
    coeffs: Vec<i64>,
}

impl CompiledExpr {
    fn from_sym(e: SymExpr) -> Self {
        let base_i128 = match &e.base {
            SignedInt::Small(v) => Some(*v),
            SignedInt::Big(_) => None,
        };
        Self {
            base_i128,
            base_big: e.base,
            coeffs: e.coeffs,
        }
    }

    #[inline]
    fn eval_sign(&self, dx: &[u64]) -> core::cmp::Ordering {
        let mut dot: i128 = 0;
        let mut dot_ok = true;
        for (&c, &d) in self.coeffs.iter().zip(dx.iter()) {
            if c != 0 && d != 0 {
                if let Some(p) = (c as i128).checked_mul(d as i128) {
                    if let Some(s) = dot.checked_add(p) {
                        dot = s;
                    } else {
                        dot_ok = false;
                        break;
                    }
                } else {
                    dot_ok = false;
                    break;
                }
            }
        }
        if dot_ok {
            if let Some(b) = self.base_i128 {
                if let Some(val) = b.checked_add(dot) {
                    return val.cmp(&0);
                }
            }
            let val = self.base_big.add_ref(&SignedInt::from_i128(dot));
            return val.cmp(&SignedInt::ZERO);
        }
        let mut val = self.base_big.clone();
        for (&c, &d) in self.coeffs.iter().zip(dx.iter()) {
            if c != 0 && d != 0 {
                let term = SignedInt::from_i64(c).mul_ref(&SignedInt::from_nat(&Nat::from_u64(d)));
                val = val.add_ref(&term);
            }
        }
        val.cmp(&SignedInt::ZERO)
    }
}

impl BranchPredicate {
    #[inline]
    pub(crate) fn eval(&self, dx: &[u64]) -> bool {
        match self {
            Self::IsPos(e) => e.eval_sign(dx) == core::cmp::Ordering::Greater,
            Self::LeZero(e) => e.eval_sign(dx) != core::cmp::Ordering::Greater,
        }
    }
}

/// Compiled exact affine branch `y(dx) = y_base + A * dx` for a Morton chunk.
#[derive(Clone, Debug)]
pub struct CompiledAffineBranch {
    width: usize,
    pub(crate) is_constant_identity: bool,
    pub(crate) y0_always_zero: bool,
    pub(crate) never_identity: bool,
    can_be_all_zero_out: bool,
    /// Fast `i128` path when every `y_base` and `delta_base` fits safely in `i64` range.
    fast_i128: Option<FastAffineI128>,
    /// General exact `SignedInt` representation for huge bases (e.g. `s0 = 10^300, W = 2`).
    y_base: Vec<SignedInt>,
    delta_base: Vec<SignedInt>,
    /// Active nonzero entries `(k, coeff)` per variable for fast sparse dot products.
    sparse_d: Vec<Vec<(usize, i64)>>,
    sparse_a: Vec<Vec<(usize, i64)>>,
}

#[derive(Clone, Debug)]
struct FastAffineI128 {
    y_base: Vec<i128>,
    delta_base: Vec<i128>,
    sum_delta_base: i128,
    sum_delta_coeffs: Vec<i64>,
}

impl CompiledAffineBranch {
    fn build(vars: Vec<SymExpr>, chunk: &MortonChunk) -> Option<Self> {
        let width = chunk.width;
        let mut is_constant_identity = true;
        let mut y0_always_zero = false;
        let mut never_identity = false;
        let mut can_be_all_zero_out = true;
        let mut y_base = Vec::with_capacity(width);
        let mut delta_base = Vec::with_capacity(width);
        let mut sparse_d = Vec::with_capacity(width);
        let mut sparse_a = Vec::with_capacity(width);

        let mut fast_ok = true;
        let mut y_base_i128 = Vec::with_capacity(width);
        let mut delta_base_i128 = Vec::with_capacity(width);
        let mut sum_delta_base: i128 = 0;
        let mut sum_delta_coeffs = vec![0i64; width];

        for (v, expr) in vars.into_iter().enumerate() {
            let (lo, hi) = expr.interval(&chunk.r)?;
            if lo.is_positive() {
                can_be_all_zero_out = false;
            }
            if v == 0 && lo.is_zero() && hi.is_zero() {
                y0_always_zero = true;
            }
            let bv = SignedInt::from_nat(&chunk.base[v]);
            let db = expr.base.sub_ref(&bv);
            if !db.is_zero() {
                is_constant_identity = false;
            }

            if fast_ok {
                match (&expr.base, &db) {
                    (SignedInt::Small(yb), SignedInt::Small(dbi))
                        if yb.unsigned_abs() < (1u128 << 110)
                            && dbi.unsigned_abs() < (1u128 << 110) =>
                    {
                        y_base_i128.push(*yb);
                        delta_base_i128.push(*dbi);
                        if let Some(s) = sum_delta_base.checked_add(*dbi) {
                            sum_delta_base = s;
                        } else {
                            fast_ok = false;
                        }
                    }
                    _ => fast_ok = false,
                }
            }

            let mut sd = Vec::new();
            let mut sa = Vec::new();
            let mut d_coeffs = vec![0i64; width];
            for k in 0..width {
                let ak = expr.coeffs[k];
                let dk = if k == v { ak.checked_sub(1)? } else { ak };
                d_coeffs[k] = dk;
                if dk != 0 {
                    is_constant_identity = false;
                    sd.push((k, dk));
                    if fast_ok {
                        if let Some(sc) = sum_delta_coeffs[k].checked_add(dk) {
                            sum_delta_coeffs[k] = sc;
                        } else {
                            fast_ok = false;
                        }
                    }
                }
                if ak != 0 {
                    sa.push((k, ak));
                }
            }
            if !never_identity {
                let d_expr = SymExpr {
                    base: db.clone(),
                    coeffs: d_coeffs,
                };
                if let Some((dlo, dhi)) = d_expr.interval(&chunk.r) {
                    if dlo.is_positive() || dhi.is_negative() {
                        never_identity = true;
                    }
                }
            }
            sparse_d.push(sd);
            sparse_a.push(sa);
            y_base.push(expr.base);
            delta_base.push(db);
        }

        // Also ensure dot-product accumulation fits in i128 without overflow.
        if fast_ok {
            for row_d in &sparse_d {
                let mut max_abs: u128 = 0;
                for &(k, dk) in row_d {
                    let term = (dk.unsigned_abs() as u128).checked_mul(chunk.r[k] as u128);
                    match term.and_then(|t| max_abs.checked_add(t)) {
                        Some(m) if m < (1u128 << 110) => max_abs = m,
                        _ => {
                            fast_ok = false;
                            break;
                        }
                    }
                }
                if !fast_ok {
                    break;
                }
            }
        }

        let fast_i128 = fast_ok.then_some(FastAffineI128 {
            y_base: y_base_i128,
            delta_base: delta_base_i128,
            sum_delta_base,
            sum_delta_coeffs,
        });

        Some(Self {
            width,
            is_constant_identity,
            y0_always_zero,
            never_identity,
            can_be_all_zero_out,
            fast_i128,
            y_base,
            delta_base,
            sparse_d,
            sparse_a,
        })
    }

    #[inline]
    pub(crate) fn is_identity_at(&self, dx: &[u64]) -> bool {
        if self.is_constant_identity {
            return true;
        }
        if self.never_identity {
            return false;
        }
        if let Some(fast) = &self.fast_i128 {
            return (0..self.width).all(|v| {
                let mut dv = fast.delta_base[v];
                for &(k, c) in &self.sparse_d[v] {
                    dv += (c as i128) * (dx[k] as i128);
                }
                dv == 0
            });
        }
        (0..self.width).all(|v| {
            let mut dot: i128 = 0;
            for &(k, c) in &self.sparse_d[v] {
                dot += (c as i128) * (dx[k] as i128);
            }
            self.delta_base[v]
                .add_ref(&SignedInt::from_i128(dot))
                .is_zero()
        })
    }

    #[inline]
    fn eval_cell(&self, dx: &[u64], base: &[Nat]) -> (u8, u8) {
        if self.is_constant_identity {
            return (CellCode::Identity.as_u8(), 0);
        }
        if let Some(fast) = &self.fast_i128 {
            return self.eval_cell_i128(fast, dx);
        }
        self.eval_cell_big(dx, base)
    }

    #[inline]
    fn eval_cell_i128(&self, fast: &FastAffineI128, dx: &[u64]) -> (u8, u8) {
        let mut is_id = true;
        let mut all_zero_out = self.can_be_all_zero_out;
        let mut pos_sum: u128 = 0;
        let mut neg_sum: u128 = 0;

        for v in 0..self.width {
            let mut dv = fast.delta_base[v];
            for &(k, c) in &self.sparse_d[v] {
                dv += (c as i128) * (dx[k] as i128);
            }
            if dv != 0 {
                is_id = false;
                if dv > 0 {
                    pos_sum += dv as u128;
                } else {
                    neg_sum += (-dv) as u128;
                }
            }
            if all_zero_out {
                let mut yv = fast.y_base[v];
                for &(k, c) in &self.sparse_a[v] {
                    yv += (c as i128) * (dx[k] as i128);
                }
                if yv != 0 {
                    all_zero_out = false;
                }
            }
        }
        if is_id {
            return (CellCode::Identity.as_u8(), 0);
        }
        if all_zero_out {
            // Since y == 0, delta[v] = -x[v], so neg_sum == sum(x) exactly!
            return (CellCode::HaltOrZero.as_u8(), mag_u128(neg_sum));
        }
        let mut net = fast.sum_delta_base;
        for (k, &sc) in fast.sum_delta_coeffs.iter().enumerate() {
            if sc != 0 {
                net += (sc as i128) * (dx[k] as i128);
            }
        }
        if net > 0 {
            (CellCode::Grow.as_u8(), mag_u128(net as u128))
        } else if net < 0 {
            (CellCode::Shrink.as_u8(), mag_u128((-net) as u128))
        } else {
            (CellCode::BalancedShift.as_u8(), mag_u128(pos_sum))
        }
    }

    fn eval_cell_big(&self, dx: &[u64], base: &[Nat]) -> (u8, u8) {
        let _ = base;
        let mut is_id = true;
        let mut all_zero_out = self.can_be_all_zero_out;
        let mut pos_sum = Nat::ZERO;
        let mut neg_sum = Nat::ZERO;

        for v in 0..self.width {
            let mut dot: i128 = 0;
            for &(k, c) in &self.sparse_d[v] {
                dot += (c as i128) * (dx[k] as i128);
            }
            let dv = self.delta_base[v].add_ref(&SignedInt::from_i128(dot));
            if !dv.is_zero() {
                is_id = false;
                if dv.is_positive() {
                    pos_sum.add_assign_val(dv.to_nat().unwrap());
                } else {
                    neg_sum.add_assign_val(dv.neg_ref().to_nat().unwrap());
                }
            }
            if all_zero_out {
                let mut dot_a: i128 = 0;
                for &(k, c) in &self.sparse_a[v] {
                    dot_a += (c as i128) * (dx[k] as i128);
                }
                let yv = self.y_base[v].add_ref(&SignedInt::from_i128(dot_a));
                if !yv.is_zero() {
                    all_zero_out = false;
                }
            }
        }
        if is_id {
            return (CellCode::Identity.as_u8(), 0);
        }
        if all_zero_out {
            return (CellCode::HaltOrZero.as_u8(), mag_nat(&neg_sum));
        }
        match pos_sum.cmp(&neg_sum) {
            core::cmp::Ordering::Greater => (
                CellCode::Grow.as_u8(),
                mag_nat(&pos_sum.sub_checked(&neg_sum).unwrap()),
            ),
            core::cmp::Ordering::Less => (
                CellCode::Shrink.as_u8(),
                mag_nat(&neg_sum.sub_checked(&pos_sum).unwrap()),
            ),
            core::cmp::Ordering::Equal => (CellCode::BalancedShift.as_u8(), mag_nat(&pos_sum)),
        }
    }
}

/// Compiled 1-branch or 2-branch exact affine plan for one Morton chunk.
#[derive(Clone, Debug)]
pub enum AffineChunkPlan {
    Single(CompiledAffineBranch),
    TwoBranch {
        pred: BranchPredicate,
        on_true: Box<CompiledAffineBranch>,
        on_false: Box<CompiledAffineBranch>,
    },
}

pub(crate) enum SymExecResult {
    Single(Vec<SymExpr>),
    Split {
        pred: BranchPredicate,
        on_true: Vec<SymExpr>,
        on_false: Vec<SymExpr>,
    },
}

#[inline]
fn apply_single_src(vars: &mut [SymExpr], s: usize, targets: &[u32], width: usize) -> bool {
    let amt = core::mem::replace(&mut vars[s], SymExpr::zero(width));
    targets
        .iter()
        .all(|&d| vars[d as usize].add_assign_checked(&amt))
}

#[inline]
fn apply_delta_min(
    vars: &mut [SymExpr],
    min_src: usize,
    other_src: usize,
    targets: &[u32],
    width: usize,
) -> bool {
    let amt = core::mem::replace(&mut vars[min_src], SymExpr::zero(width));
    vars[other_src].sub_assign_checked(&amt)
        && targets
            .iter()
            .all(|&d| vars[d as usize].add_assign_checked(&amt))
}

pub(crate) fn sym_exec_ops(
    ops: &[CompactOp],
    mut vars: Vec<SymExpr>,
    r: &[u64],
    allow_split: bool,
) -> Option<SymExecResult> {
    let width = vars.len();
    for (idx, op) in ops.iter().enumerate() {
        if op.nsrc == 0 {
            continue;
        }
        let mut op_always_false = false;
        let mut undecided_guard: Option<usize> = None;
        for &g in op.guard_slice() {
            let g_idx = g as usize;
            let (lo, hi) = vars[g_idx].interval(r)?;
            if !hi.is_positive() {
                op_always_false = true;
                break;
            }
            if !lo.is_positive() {
                undecided_guard = Some(g_idx);
            }
        }
        if op_always_false {
            continue;
        }
        if let Some(g_idx) = undecided_guard {
            if !allow_split {
                return None;
            }
            for &g in op.guard_slice() {
                let gi = g as usize;
                if gi != g_idx && !vars[gi].interval(r)?.0.is_positive() {
                    return None;
                }
            }
            let pred = BranchPredicate::IsPos(CompiledExpr::from_sym(vars[g_idx].clone()));
            let SymExecResult::Single(on_false) =
                sym_exec_ops(&ops[idx + 1..], vars.clone(), r, false)?
            else {
                return None;
            };
            let mut true_vars = vars;
            if !sym_exec_op_unguarded(op, &mut true_vars, r, width) {
                return None;
            }
            let SymExecResult::Single(on_true) =
                sym_exec_ops(&ops[idx + 1..], true_vars, r, false)?
            else {
                return None;
            };
            return Some(SymExecResult::Split {
                pred,
                on_true,
                on_false,
            });
        }

        if op.nsrc == 1 || op.sources[0] == op.sources[1] {
            if !apply_single_src(&mut vars, op.sources[0] as usize, op.target_slice(), width) {
                return None;
            }
        } else {
            let (s0, s1) = (op.sources[0] as usize, op.sources[1] as usize);
            let diff = vars[s0].sub_checked(&vars[s1])?;
            let (d_lo, d_hi) = diff.interval(r)?;
            if !d_hi.is_positive() {
                if !apply_delta_min(&mut vars, s0, s1, op.target_slice(), width) {
                    return None;
                }
            } else if !d_lo.is_negative() {
                if !apply_delta_min(&mut vars, s1, s0, op.target_slice(), width) {
                    return None;
                }
            } else {
                if !allow_split {
                    return None;
                }
                let pred = BranchPredicate::LeZero(CompiledExpr::from_sym(diff));
                let mut t_vars = vars.clone();
                if !apply_delta_min(&mut t_vars, s0, s1, op.target_slice(), width) {
                    return None;
                }
                let SymExecResult::Single(on_true) =
                    sym_exec_ops(&ops[idx + 1..], t_vars, r, false)?
                else {
                    return None;
                };
                let mut f_vars = vars;
                if !apply_delta_min(&mut f_vars, s1, s0, op.target_slice(), width) {
                    return None;
                }
                let SymExecResult::Single(on_false) =
                    sym_exec_ops(&ops[idx + 1..], f_vars, r, false)?
                else {
                    return None;
                };
                return Some(SymExecResult::Split {
                    pred,
                    on_true,
                    on_false,
                });
            }
        }
    }
    Some(SymExecResult::Single(vars))
}

fn sym_exec_op_unguarded(op: &CompactOp, vars: &mut [SymExpr], r: &[u64], width: usize) -> bool {
    if op.nsrc == 1 || op.sources[0] == op.sources[1] {
        return apply_single_src(vars, op.sources[0] as usize, op.target_slice(), width);
    }
    let (s0, s1) = (op.sources[0] as usize, op.sources[1] as usize);
    let Some(diff) = vars[s0].sub_checked(&vars[s1]) else {
        return false;
    };
    let Some((d_lo, d_hi)) = diff.interval(r) else {
        return false;
    };
    if !d_hi.is_positive() {
        apply_delta_min(vars, s0, s1, op.target_slice(), width)
    } else if !d_lo.is_negative() {
        apply_delta_min(vars, s1, s0, op.target_slice(), width)
    } else {
        false
    }
}

/// Attempt to compile a flat L0 program on a Morton chunk into an exact 1- or 2-branch affine map.
#[must_use]
pub fn try_compile_morton_affine(
    ops: &[CompactOp],
    chunk: &MortonChunk,
) -> Option<AffineChunkPlan> {
    let width = chunk.width;
    if width == 0 || width > MAX_AFFINE_WIDTH {
        return None;
    }
    let vars = SymExpr::identity_vars(&chunk.base);
    match sym_exec_ops(ops, vars, &chunk.r, true)? {
        SymExecResult::Single(out_vars) => {
            let branch = CompiledAffineBranch::build(out_vars, chunk)?;
            Some(AffineChunkPlan::Single(branch))
        }
        SymExecResult::Split {
            pred,
            on_true,
            on_false,
        } => {
            let b_true = CompiledAffineBranch::build(on_true, chunk)?;
            let b_false = CompiledAffineBranch::build(on_false, chunk)?;
            Some(AffineChunkPlan::TwoBranch {
                pred,
                on_true: Box::new(b_true),
                on_false: Box::new(b_false),
            })
        }
    }
}

/// Evaluate an entire row for `OneStep` in Morton mode using affine compilation per chunk with
/// automatic bit-exact fallback. Returns `(used_affine_on_all_chunks, noop_count)`.
pub fn eval_morton_row_onestep(
    ops: &[CompactOp],
    plan: &MortonWidthPlan,
    codes_out: &mut [u8],
    mags_out: &mut [u8],
) -> (bool, u64) {
    let width = plan.width;
    if width == 0 || ops.is_empty() {
        codes_out.fill(CellCode::Identity.as_u8());
        mags_out.fill(0);
        return (true, codes_out.len() as u64);
    }

    let mut all_affine = !plan.chunks.is_empty();
    let mut noops = 0u64;

    for chunk in &plan.chunks {
        let c_start = chunk.col_start;
        let c_end = c_start + chunk.len;
        let row_codes = &mut codes_out[c_start..c_end];
        let row_mags = &mut mags_out[c_start..c_end];

        if let Some(affine) = try_compile_morton_affine(ops, chunk) {
            match affine {
                AffineChunkPlan::Single(branch) => {
                    if branch.is_constant_identity {
                        row_codes.fill(CellCode::Identity.as_u8());
                        row_mags.fill(0);
                        noops += chunk.len as u64;
                    } else {
                        for local in 0..chunk.len {
                            let dx = &chunk.dx[local * width..(local + 1) * width];
                            let (c, m) = branch.eval_cell(dx, &chunk.base);
                            row_codes[local] = c;
                            row_mags[local] = m;
                            if c == CellCode::Identity.as_u8() {
                                noops += 1;
                            }
                        }
                    }
                }
                AffineChunkPlan::TwoBranch {
                    pred,
                    on_true,
                    on_false,
                } => {
                    for local in 0..chunk.len {
                        let dx = &chunk.dx[local * width..(local + 1) * width];
                        let (c, m) = if pred.eval(dx) {
                            on_true.eval_cell(dx, &chunk.base)
                        } else {
                            on_false.eval_cell(dx, &chunk.base)
                        };
                        row_codes[local] = c;
                        row_mags[local] = m;
                        if c == CellCode::Identity.as_u8() {
                            noops += 1;
                        }
                    }
                }
            }
        } else {
            all_affine = false;
            noops += eval_morton_chunk_exact_onestep(ops, chunk, row_codes, row_mags);
        }
    }

    (all_affine, noops)
}

/// Bit-exact per-column fallback for a Morton chunk (`u64 -> u128 -> Nat`).
fn eval_morton_chunk_exact_onestep(
    ops: &[CompactOp],
    chunk: &MortonChunk,
    codes_out: &mut [u8],
    mags_out: &mut [u8],
) -> u64 {
    let width = chunk.width;
    let mut noops = 0u64;

    if let Some(base64) = &chunk.base_u64 {
        let can_u64 = base64
            .iter()
            .zip(chunk.r.iter())
            .all(|(&b, &rk)| b.checked_add(rk).is_some());
        if can_u64 {
            let mut x_buf = vec![0u64; width];
            let mut y_buf = vec![0u64; width];
            for local in 0..chunk.len {
                let dx = &chunk.dx[local * width..(local + 1) * width];
                for v in 0..width {
                    let xv = base64[v] + dx[v];
                    x_buf[v] = xv;
                    y_buf[v] = xv;
                }
                let (c, m) = if try_step_ops_u64(ops, &mut y_buf) {
                    classify_transition_u64(&x_buf, &y_buf)
                } else {
                    let x128: Vec<u128> = x_buf.iter().copied().map(u128::from).collect();
                    let mut y128 = x128.clone();
                    if try_step_ops_u128(ops, &mut y128) {
                        classify_transition_u128(&x128, &y128)
                    } else {
                        let xn: Vec<Nat> = x_buf.iter().copied().map(Nat::from_u64).collect();
                        let mut yn = xn.clone();
                        step_ops_nat(ops, &mut yn);
                        classify_transition_nat(&xn, &yn)
                    }
                };
                codes_out[local] = c;
                mags_out[local] = m;
                if c == CellCode::Identity.as_u8() {
                    noops += 1;
                }
            }
            return noops;
        }
    }

    let mut x_nat = vec![Nat::ZERO; width];
    let mut y_nat = vec![Nat::ZERO; width];
    for local in 0..chunk.len {
        let dx = &chunk.dx[local * width..(local + 1) * width];
        for v in 0..width {
            let xv = chunk.base[v].add_u64(dx[v]);
            x_nat[v] = xv.clone();
            y_nat[v] = xv;
        }
        step_ops_nat(ops, &mut y_nat);
        let (c, m) = classify_transition_nat(&x_nat, &y_nat);
        codes_out[local] = c;
        mags_out[local] = m;
        if c == CellCode::Identity.as_u8() {
            noops += 1;
        }
    }
    noops
}
