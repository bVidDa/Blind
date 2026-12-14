use std::cell::Cell;

use blind_bigint::Nat;
use blind_ir::CompactOp;
use smallvec::SmallVec;

use super::Cone;
use crate::d0::matrix::NatMatrix;

pub(in crate::l0) const MAX_CORE_VARS: usize = 8;
pub(in crate::l0) const MAX_INEQS: usize = 24;

/// Homogeneous linear form `sum_{i=0..k} c[i] * x_i` over initial core coordinates (`i64`, zero floats).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::l0) struct LinExpr {
    pub c: [i64; MAX_CORE_VARS],
}

impl LinExpr {
    pub const ZERO: Self = Self {
        c: [0; MAX_CORE_VARS],
    };

    #[inline]
    pub fn unit(i: usize) -> Self {
        let mut c = [0i64; MAX_CORE_VARS];
        c[i] = 1;
        Self { c }
    }

    #[inline]
    pub fn is_zero(&self, k: usize) -> bool {
        self.c[..k].iter().all(|&v| v == 0)
    }

    #[inline]
    pub fn mask_zeros(mut self, zero_mask: u8, k: usize) -> Self {
        for (i, slot) in self.c.iter_mut().enumerate().take(k) {
            if (zero_mask >> i) & 1 != 0 {
                *slot = 0;
            }
        }
        self
    }

    pub fn add(&self, rhs: &Self, k: usize) -> Option<Self> {
        let mut out = [0i64; MAX_CORE_VARS];
        for i in 0..k {
            out[i] = self.c[i].checked_add(rhs.c[i])?;
        }
        Some(Self { c: out })
    }

    pub fn sub(&self, rhs: &Self, k: usize) -> Option<Self> {
        let mut out = [0i64; MAX_CORE_VARS];
        for i in 0..k {
            out[i] = self.c[i].checked_sub(rhs.c[i])?;
        }
        Some(Self { c: out })
    }

    pub fn neg(&self, k: usize) -> Option<Self> {
        let mut out = [0i64; MAX_CORE_VARS];
        for i in 0..k {
            out[i] = self.c[i].checked_neg()?;
        }
        Some(Self { c: out })
    }

    pub fn normalize(&self, k: usize) -> Self {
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
        let mut out = [0i64; MAX_CORE_VARS];
        for i in 0..k {
            out[i] = self.c[i] / gi;
        }
        Self { c: out }
    }

    /// Compose `self(state)`: substitute `x_i -> state[i]`.
    pub fn compose(&self, state: &[LinExpr], k: usize) -> Option<Self> {
        let mut acc = [0i64; MAX_CORE_VARS];
        for (i, st) in state.iter().enumerate().take(k) {
            let coef = self.c[i];
            if coef == 0 {
                continue;
            }
            for (slot, &sv) in acc[..k].iter_mut().zip(&st.c[..k]) {
                if sv != 0 {
                    *slot = slot.checked_add(coef.checked_mul(sv)?)?;
                }
            }
        }
        Some(Self { c: acc })
    }

    /// Evaluate exact sign of `self(x)` on a concrete `Nat` core vector: `(-1, 0, +1)` + `|val|`.
    pub fn eval_nat_sign(&self, x: &[Nat]) -> (i8, Nat) {
        let (mut pos, mut neg) = (Nat::ZERO, Nat::ZERO);
        for (&coef, val) in self.c.iter().zip(x) {
            if coef == 0 || val.is_zero() {
                continue;
            }
            let term = val.mul_ref(&Nat::from_u64(coef.unsigned_abs()));
            if coef > 0 {
                pos = pos.add_ref(&term);
            } else {
                neg = neg.add_ref(&term);
            }
        }
        if pos > neg {
            (1, pos.sub_checked(&neg).unwrap())
        } else if neg > pos {
            (-1, neg.sub_checked(&pos).unwrap())
        } else {
            (0, Nat::ZERO)
        }
    }

    pub fn eval_nat_nonneg(&self, x: &[Nat]) -> Option<Nat> {
        let (s, mag) = self.eval_nat_sign(x);
        (s >= 0).then_some(mag)
    }
}

#[inline]
pub(in crate::l0) fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    if a == 0 {
        return b;
    }
    if b == 0 {
        return a;
    }
    let shift = (a | b).trailing_zeros();
    a >>= a.trailing_zeros();
    loop {
        b >>= b.trailing_zeros();
        if a > b {
            std::mem::swap(&mut a, &mut b);
        }
        b -= a;
        if b == 0 {
            return a << shift;
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::l0) enum Sign {
    Zero,
    Pos,
    NonNeg,
    Neg,
    NonPos,
    Unknown,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::l0) enum Feas {
    Sat,
    Unsat,
    Unknown,
}

thread_local! {
    static CONE_WORK_BUDGET: Cell<u32> = const { Cell::new(u32::MAX) };
}

pub(in crate::l0) fn swap_work_budget(new_budget: u32) -> u32 {
    CONE_WORK_BUDGET.with(|b| b.replace(new_budget))
}

pub(in crate::l0) fn work_budget_exhausted() -> bool {
    CONE_WORK_BUDGET.with(|b| b.get() == 0)
}

#[inline]
pub(in crate::l0) fn consume_work(cost: u32) -> bool {
    CONE_WORK_BUDGET.with(|b| {
        let rem = b.get();
        if rem == 0 {
            false
        } else {
            if rem != u32::MAX {
                b.set(rem.saturating_sub(cost));
            }
            true
        }
    })
}

pub(in crate::l0) struct PassOut {
    pub cone: Cone,
    pub core: SmallVec<[LinExpr; MAX_CORE_VARS]>,
    pub sinks: Vec<LinExpr>,
}

fn add_amt_to_targets(
    op: &CompactOp,
    amt: &LinExpr,
    k: usize,
    core_idx: &[Option<usize>],
    sink_idx: &[Option<usize>],
    core: &mut [LinExpr],
    sinks: &mut [LinExpr],
) -> Option<()> {
    for &t in op.target_slice() {
        if let Some(ct) = core_idx[t as usize] {
            core[ct] = core[ct].add(amt, k)?;
        } else if let Some(st) = sink_idx[t as usize] {
            sinks[st] = sinks[st].add(amt, k)?;
        }
    }
    Some(())
}

/// Symbolically execute `ops` for one pass from `(cone, core, sinks)`, branching on undecided guards/deltas.
#[allow(clippy::too_many_arguments)]
pub(in crate::l0) fn step_symbolic_ops(
    ops: &[CompactOp],
    pc: usize,
    guard_start: usize,
    core_idx: &[Option<usize>],
    sink_idx: &[Option<usize>],
    cone: Cone,
    mut core: SmallVec<[LinExpr; MAX_CORE_VARS]>,
    mut sinks: Vec<LinExpr>,
    out: &mut Vec<PassOut>,
    max_leaves: usize,
) -> Option<()> {
    if out.len() >= max_leaves || work_budget_exhausted() {
        return None;
    }
    let k = cone.k;
    for i in pc..ops.len() {
        let op = ops[i];
        let gs = if i == pc { guard_start } else { 0 };
        let mut op_dead = false;
        for (g_idx, &g) in op.guard_slice().iter().enumerate().skip(gs) {
            let ci = core_idx[g as usize]?;
            match cone.classify_sign(&core[ci]) {
                Sign::Zero => {
                    op_dead = true;
                    break;
                }
                Sign::Pos => {}
                Sign::NonNeg | Sign::Unknown => {
                    if cone.ineqs.len() >= MAX_INEQS || work_budget_exhausted() {
                        return None;
                    }
                    if let Some(c0) = cone.with_eq_zero_known_sat(core[ci], false) {
                        step_symbolic_ops(
                            ops,
                            i + 1,
                            0,
                            core_idx,
                            sink_idx,
                            c0,
                            core.clone(),
                            sinks.clone(),
                            out,
                            max_leaves,
                        )?;
                    }
                    let Some(c1) = cone.push_ineq_known_sat(core[ci], true, false) else {
                        return Some(());
                    };
                    return step_symbolic_ops(
                        ops,
                        i,
                        g_idx + 1,
                        core_idx,
                        sink_idx,
                        c1,
                        core,
                        sinks,
                        out,
                        max_leaves,
                    );
                }
                Sign::Neg | Sign::NonPos => return None,
            }
        }
        if op_dead {
            continue;
        }
        if !op.is_delta() {
            let s0 = core_idx[op.sources[0] as usize]?;
            let amt = core[s0];
            core[s0] = LinExpr::ZERO;
            add_amt_to_targets(&op, &amt, k, core_idx, sink_idx, &mut core, &mut sinks)?;
        } else {
            let s0 = core_idx[op.sources[0] as usize]?;
            let s1 = core_idx[op.sources[1] as usize]?;
            let diff = core[s1].sub(&core[s0], k)?;
            match cone.classify_sign(&diff) {
                Sign::Zero | Sign::Pos | Sign::NonNeg => {
                    let amt = core[s0];
                    core[s0] = LinExpr::ZERO;
                    core[s1] = diff;
                    add_amt_to_targets(&op, &amt, k, core_idx, sink_idx, &mut core, &mut sinks)?;
                }
                Sign::Neg | Sign::NonPos => {
                    let amt = core[s1];
                    core[s1] = LinExpr::ZERO;
                    core[s0] = diff.neg(k)?;
                    add_amt_to_targets(&op, &amt, k, core_idx, sink_idx, &mut core, &mut sinks)?;
                }
                Sign::Unknown => {
                    if cone.ineqs.len() >= MAX_INEQS || work_budget_exhausted() {
                        return None;
                    }
                    if let Some(ca) = cone.push_ineq_known_sat(diff, false, false) {
                        let (mut c_a, mut s_a) = (core.clone(), sinks.clone());
                        let amt = c_a[s0];
                        c_a[s0] = LinExpr::ZERO;
                        c_a[s1] = diff;
                        add_amt_to_targets(&op, &amt, k, core_idx, sink_idx, &mut c_a, &mut s_a)?;
                        step_symbolic_ops(
                            ops,
                            i + 1,
                            0,
                            core_idx,
                            sink_idx,
                            ca,
                            c_a,
                            s_a,
                            out,
                            max_leaves,
                        )?;
                    }
                    let nd = diff.neg(k)?;
                    if let Some(cb) = cone.push_ineq_known_sat(nd, true, false) {
                        let amt = core[s1];
                        core[s1] = LinExpr::ZERO;
                        core[s0] = nd;
                        add_amt_to_targets(
                            &op, &amt, k, core_idx, sink_idx, &mut core, &mut sinks,
                        )?;
                        return step_symbolic_ops(
                            ops,
                            i + 1,
                            0,
                            core_idx,
                            sink_idx,
                            cb,
                            core,
                            sinks,
                            out,
                            max_leaves,
                        );
                    }
                    return Some(());
                }
            }
        }
    }
    if out.len() >= max_leaves || !consume_work(1) {
        return None;
    }
    out.push(PassOut { cone, core, sinks });
    Some(())
}

pub(in crate::l0) fn split_core_and_sinks(
    ops: &[CompactOp],
    width: usize,
) -> (SmallVec<[usize; MAX_CORE_VARS]>, Vec<usize>, u8) {
    let mut is_src = vec![false; width];
    let mut is_guard = vec![false; width];
    let mut is_written = vec![false; width];
    for op in ops {
        for &v in op.src_slice() {
            is_src[v as usize] = true;
        }
        for &g in op.guard_slice() {
            is_guard[g as usize] = true;
        }
        for &t in op.target_slice() {
            is_written[t as usize] = true;
        }
    }
    let (mut core, mut sinks, mut never_src_mask) = (SmallVec::new(), Vec::new(), 0u8);
    for v in 0..width {
        if is_src[v] || is_guard[v] {
            if !is_src[v] && core.len() < MAX_CORE_VARS {
                never_src_mask |= 1 << core.len();
            }
            core.push(v);
        } else if is_written[v] {
            sinks.push(v);
        }
    }
    (core, sinks, never_src_mask)
}

pub(in crate::l0) fn build_full_nat_matrix(
    width: usize,
    core_vars: &[usize],
    sink_vars: &[usize],
    core_out: &[LinExpr],
    sink_out: &[LinExpr],
) -> Option<NatMatrix> {
    let k = core_vars.len();
    let mut data = vec![Nat::ZERO; width * width];
    let mut is_core = vec![false; width];
    for &gv in core_vars {
        is_core[gv] = true;
    }
    for (ci, &gv) in core_vars.iter().enumerate() {
        for (cj, &cv) in core_vars.iter().enumerate().take(k) {
            let coef = core_out[ci].c[cj];
            if coef < 0 {
                return None;
            }
            if coef > 0 {
                data[gv * width + cv] = Nat::from_u64(coef as u64);
            }
        }
    }
    for (si, &sv) in sink_vars.iter().enumerate() {
        data[sv * width + sv] = Nat::ONE;
        for (cj, &cv) in core_vars.iter().enumerate().take(k) {
            let coef = sink_out[si].c[cj];
            if coef < 0 {
                return None;
            }
            if coef > 0 {
                data[sv * width + cv] = Nat::from_u64(coef as u64);
            }
        }
    }
    for v in 0..width {
        if !is_core[v] && !sink_vars.contains(&v) {
            data[v * width + v] = Nat::ONE;
        }
    }
    Some(NatMatrix::from_dense(width, width, data))
}
