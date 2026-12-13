//! Wide homogeneous open cones (`d <= 12`) and symbolic 1-pass partition engine.

use blind_bigint::Nat;
use blind_cone::{resolve_delta_sign, Branch, DeltaSign, PathCone, PathConstraint, ResolveOptions};
use blind_ir::CompactOp;
use smallvec::SmallVec;

use super::order::extract_pair_order;
use super::{
    cone_interior_witness_nat, gcd_u64, MAX_DECOMP_DIM, MAX_WIDE_DELTAS, MAX_WIDE_INEQS,
    MAX_WIDE_LEAVES,
};
use crate::l0::ehrhart::LinearHalfspace;

/// Homogeneous linear form `sum_{i=0..k} c[i] * x_i` over `1 <= k <= 12` core coordinates (`i64`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::l0) struct WideExpr {
    pub c: [i64; MAX_DECOMP_DIM],
}

impl WideExpr {
    pub const ZERO: Self = Self {
        c: [0; MAX_DECOMP_DIM],
    };

    #[inline]
    pub fn unit(i: usize) -> Self {
        let mut c = [0i64; MAX_DECOMP_DIM];
        c[i] = 1;
        Self { c }
    }

    #[inline]
    pub fn is_zero(&self, k: usize) -> bool {
        self.c[..k].iter().all(|&v| v == 0)
    }

    pub fn add(&self, rhs: &Self, k: usize) -> Option<Self> {
        let mut out = [0i64; MAX_DECOMP_DIM];
        for i in 0..k {
            out[i] = self.c[i].checked_add(rhs.c[i])?;
        }
        Some(Self { c: out })
    }

    pub fn sub(&self, rhs: &Self, k: usize) -> Option<Self> {
        let mut out = [0i64; MAX_DECOMP_DIM];
        for i in 0..k {
            out[i] = self.c[i].checked_sub(rhs.c[i])?;
        }
        Some(Self { c: out })
    }

    pub fn neg(&self, k: usize) -> Option<Self> {
        let mut out = [0i64; MAX_DECOMP_DIM];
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
        let mut out = [0i64; MAX_DECOMP_DIM];
        for i in 0..k {
            out[i] = self.c[i] / g as i64;
        }
        Self { c: out }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::l0) enum WideSign {
    Zero,
    Pos,
    Neg,
    Unknown,
}

/// Strict open homogeneous cone `{ x in (0, inf)^k : forall u in ineqs, u(x) > 0 }` (`k <= 12`)
/// with O(1) transitive pairwise order cycle pruning (`gt_mask`) and lazy incremental `PathCone`
/// once `has_non_order && ineqs.len() >= 2` (zero stateless DD rebuilds).
#[derive(Clone, Debug)]
pub(in crate::l0) struct WideCone {
    pub k: usize,
    pub ineqs: Vec<WideExpr>,
    pub gt_mask: [u16; MAX_DECOMP_DIM],
    /// True iff at least one stored inequality is NOT a pure pairwise order `x_hi > x_lo`.
    pub has_non_order: bool,
    /// Lazy incremental `PathCone`, initialized once `has_non_order && ineqs.len() >= 2`.
    path_cone: Option<PathCone>,
}

impl WideCone {
    pub fn all_pos(k: usize) -> Self {
        Self {
            k,
            ineqs: Vec::new(),
            gt_mask: [0u16; MAX_DECOMP_DIM],
            has_non_order: false,
            path_cone: None,
        }
    }

    #[inline]
    fn expr_i128(&self, e: &WideExpr) -> [i128; MAX_DECOMP_DIM] {
        let mut r = [0i128; MAX_DECOMP_DIM];
        for (slot, &c) in r.iter_mut().zip(e.c.iter()).take(self.k) {
            *slot = i128::from(c);
        }
        r
    }

    pub fn halfspaces(&self) -> Vec<LinearHalfspace> {
        self.ineqs
            .iter()
            .map(|e| LinearHalfspace {
                coeffs: e.c[..self.k].to_vec(),
                rhs: 0,
            })
            .collect()
    }

    /// Free strictly-interior primitive `Nat` witness `x* = (1/g) * sum_i r_i` via `blind-cone`.
    pub fn interior_witness_nat(&self, width: usize, core_vars: &[usize]) -> Option<Vec<Nat>> {
        if let Some(ref pc) = self.path_cone {
            if core_vars.len() != self.k {
                return None;
            }
            let wit_big = pc.interior_point_big()?;
            let mut full = vec![Nat::ONE; width];
            for (ci, &pv) in core_vars.iter().enumerate() {
                if pv >= width {
                    return None;
                }
                let val = Nat::from_decimal_str(&wit_big[ci].to_str_radix(10)).ok()?;
                if val.is_zero() {
                    return None;
                }
                full[pv] = val;
            }
            return Some(full);
        }
        cone_interior_witness_nat(self.k, &self.halfspaces(), width, core_vars)
    }

    fn dominated_by_one(&self, e: &WideExpr, u: &WideExpr) -> bool {
        let (mut lo_n, mut lo_d, mut hi): (u128, u128, Option<(u128, u128)>) = (0, 1, None);
        for i in 0..self.k {
            let (ei, ui) = (e.c[i], u.c[i]);
            if ui >= 0 && ei < 0 {
                return false;
            }
            if ui > 0 {
                let (en, ud) = (ei as u128, ui as u128);
                if let Some((hn, hd)) = hi {
                    let (Some(l), Some(r)) = (en.checked_mul(hd), hn.checked_mul(ud)) else {
                        return false;
                    };
                    if l < r {
                        hi = Some((en, ud));
                    }
                } else {
                    hi = Some((en, ud));
                }
            } else if ui < 0 && ei < 0 {
                let (en, ud) = (u128::from(ei.unsigned_abs()), u128::from(ui.unsigned_abs()));
                let (Some(l), Some(r)) = (en.checked_mul(lo_d), lo_n.checked_mul(ud)) else {
                    return false;
                };
                if l > r {
                    (lo_n, lo_d) = (en, ud);
                }
            }
        }
        hi.is_none_or(|(hn, hd)| {
            hn > 0
                && lo_n
                    .checked_mul(hd)
                    .zip(hn.checked_mul(lo_d))
                    .is_some_and(|(l, r)| l <= r)
        })
    }

    pub fn classify_sign(&self, e: &WideExpr) -> WideSign {
        if e.is_zero(self.k) {
            return WideSign::Zero;
        }
        if e.c[..self.k].iter().all(|&v| v >= 0) {
            return WideSign::Pos;
        }
        if e.c[..self.k].iter().all(|&v| v <= 0) {
            return WideSign::Neg;
        }
        if let Some((hi, lo)) = extract_pair_order(&e.c[..self.k]) {
            if ((self.gt_mask[hi] >> lo) & 1) != 0 {
                return WideSign::Pos;
            }
            if ((self.gt_mask[lo] >> hi) & 1) != 0 {
                return WideSign::Neg;
            }
        }
        let neg_e = e.neg(self.k);
        for u in &self.ineqs {
            if self.dominated_by_one(e, u) {
                return WideSign::Pos;
            }
            if neg_e
                .as_ref()
                .is_some_and(|ne| self.dominated_by_one(ne, u))
            {
                return WideSign::Neg;
            }
        }
        // Exact multi-row fallback via incremental `PathCone` (or stateless for pure order cones).
        if self.ineqs.len() >= 2 {
            let d = self.expr_i128(e);
            if let Some(ref pc) = self.path_cone {
                let poss = pc.query_sign(&d[..self.k]);
                if poss.is_empty() {
                    return WideSign::Zero;
                }
                return match poss.forced_branch() {
                    Some(Branch::Gt) => WideSign::Pos,
                    Some(Branch::Lt) => WideSign::Neg,
                    Some(Branch::Eq) => WideSign::Zero,
                    None => WideSign::Unknown,
                };
            }
            let rows: SmallVec<[[i128; MAX_DECOMP_DIM]; MAX_WIDE_INEQS]> =
                self.ineqs.iter().map(|u| self.expr_i128(u)).collect();
            let pcs: SmallVec<[PathConstraint<'_>; MAX_WIDE_INEQS]> = rows
                .iter()
                .map(|r| PathConstraint::new(&r[..self.k], Branch::Gt))
                .collect();
            match resolve_delta_sign(&d[..self.k], &pcs, ResolveOptions::default()) {
                DeltaSign::Forced(Branch::Gt) => return WideSign::Pos,
                DeltaSign::Forced(Branch::Lt) => return WideSign::Neg,
                DeltaSign::Forced(Branch::Eq) | DeltaSign::InfeasiblePath => return WideSign::Zero,
                DeltaSign::Unforced => {}
            }
        }
        WideSign::Unknown
    }

    /// Push strict inequality `raw_e(x) > 0`; `Ok(None)` = pruned infeasible, `Err(())` = cap hit.
    pub fn with_strict_pos(&self, raw_e: WideExpr) -> Result<Option<Self>, ()> {
        let e = raw_e.normalize(self.k);
        match self.classify_sign(&e) {
            WideSign::Pos => return Ok(Some(self.clone())),
            WideSign::Zero | WideSign::Neg => return Ok(None),
            WideSign::Unknown => {}
        }
        let pair = extract_pair_order(&e.c[..self.k]);
        if pair.is_some_and(|(hi, lo)| ((self.gt_mask[lo] >> hi) & 1) != 0) {
            return Ok(None);
        }
        if self.ineqs.iter().any(|u| {
            u.add(&e, self.k)
                .is_some_and(|s| s.c[..self.k].iter().all(|&v| v <= 0))
        }) {
            return Ok(None);
        }
        if self.ineqs.len() >= MAX_WIDE_INEQS {
            return Err(());
        }
        let mut next = self.clone();
        next.ineqs.push(e);
        if let Some((hi, lo)) = pair {
            let reach = (1u16 << lo) | next.gt_mask[lo];
            for (u, slot) in next.gt_mask.iter_mut().enumerate().take(self.k) {
                if u == hi || ((*slot >> hi) & 1) != 0 {
                    *slot |= reach;
                }
            }
        } else {
            next.has_non_order = true;
        }
        if next.has_non_order && next.ineqs.len() >= 2 {
            let k = self.k;
            if let Some(ref mut pc) = next.path_cone {
                let r = self.expr_i128(&e);
                pc.intersect_in_place(&r[..k], Branch::Gt);
                if pc.is_empty() {
                    return Ok(None);
                }
            } else {
                let mut pc = PathCone::positive_orthant(k);
                for u in &next.ineqs {
                    let r = self.expr_i128(u);
                    pc.intersect_in_place(&r[..k], Branch::Gt);
                    if pc.is_empty() {
                        return Ok(None);
                    }
                }
                next.path_cone = Some(pc);
            }
        }
        Ok(Some(next))
    }
}

pub(in crate::l0) struct WidePassOut {
    pub cone: WideCone,
    pub core: Vec<WideExpr>,
    pub sinks: Vec<WideExpr>,
}

/// Split variables into core (source or guard) and sink (target-only) for `d <= 12`.
pub(in crate::l0) fn split_core_and_sinks_wide(
    ops: &[CompactOp],
    width: usize,
) -> (Vec<usize>, Vec<usize>, u16) {
    let (mut is_src, mut is_guard, mut is_written) =
        (vec![false; width], vec![false; width], vec![false; width]);
    for op in ops {
        for &v in op.src_slice() {
            if (v as usize) < width {
                is_src[v as usize] = true;
            }
        }
        for &g in op.guard_slice() {
            if (g as usize) < width {
                is_guard[g as usize] = true;
            }
        }
        for &t in op.target_slice() {
            if (t as usize) < width {
                is_written[t as usize] = true;
            }
        }
    }
    let (mut core, mut sinks, mut never_src_mask) = (Vec::new(), Vec::new(), 0u16);
    for v in 0..width {
        if is_src[v] || is_guard[v] {
            if !is_src[v] && core.len() < MAX_DECOMP_DIM {
                never_src_mask |= 1u16 << core.len();
            }
            core.push(v);
        } else if is_written[v] {
            sinks.push(v);
        }
    }
    (core, sinks, never_src_mask)
}

fn add_wide_targets(
    op: &CompactOp,
    amt: &WideExpr,
    k: usize,
    core_idx: &[Option<usize>],
    sink_idx: &[Option<usize>],
    core: &mut [WideExpr],
    sinks: &mut [WideExpr],
) -> Option<()> {
    if amt.is_zero(k) {
        return Some(());
    }
    for &t in op.target_slice() {
        if let Some(ct) = core_idx[t as usize] {
            core[ct] = core[ct].add(amt, k)?;
        } else if let Some(st) = sink_idx[t as usize] {
            sinks[st] = sinks[st].add(amt, k)?;
        }
    }
    Some(())
}

#[allow(clippy::too_many_arguments)]
fn step_wide_ops(
    ops: &[CompactOp],
    pc: usize,
    core_idx: &[Option<usize>],
    sink_idx: &[Option<usize>],
    cone: WideCone,
    mut core: Vec<WideExpr>,
    mut sinks: Vec<WideExpr>,
    out: &mut Vec<WidePassOut>,
    max_leaves: usize,
) -> Option<()> {
    if out.len() >= max_leaves {
        return None;
    }
    let k = cone.k;
    for (i, &op) in ops.iter().enumerate().skip(pc) {
        if op
            .guard_slice()
            .iter()
            .any(|&g| core_idx[g as usize].is_none_or(|ci| core[ci].is_zero(k)))
        {
            continue;
        }
        if !op.is_delta() {
            let s0 = core_idx[op.sources[0] as usize]?;
            let amt = core[s0];
            core[s0] = WideExpr::ZERO;
            add_wide_targets(&op, &amt, k, core_idx, sink_idx, &mut core, &mut sinks)?;
            continue;
        }
        let (s0, s1) = (
            core_idx[op.sources[0] as usize]?,
            core_idx[op.sources[1] as usize]?,
        );
        if core[s0].is_zero(k) || core[s1].is_zero(k) {
            continue;
        }
        let diff = core[s1].sub(&core[s0], k)?;
        match cone.classify_sign(&diff) {
            WideSign::Zero => {
                let amt = core[s0];
                (core[s0], core[s1]) = (WideExpr::ZERO, WideExpr::ZERO);
                add_wide_targets(&op, &amt, k, core_idx, sink_idx, &mut core, &mut sinks)?;
            }
            WideSign::Pos => {
                let amt = core[s0];
                (core[s0], core[s1]) = (WideExpr::ZERO, diff);
                add_wide_targets(&op, &amt, k, core_idx, sink_idx, &mut core, &mut sinks)?;
            }
            WideSign::Neg => {
                let amt = core[s1];
                (core[s1], core[s0]) = (WideExpr::ZERO, diff.neg(k)?);
                add_wide_targets(&op, &amt, k, core_idx, sink_idx, &mut core, &mut sinks)?;
            }
            WideSign::Unknown => {
                if let Some(ca) = cone.with_strict_pos(diff).ok()? {
                    let (mut c_a, mut s_a) = (core.clone(), sinks.clone());
                    let amt = c_a[s0];
                    (c_a[s0], c_a[s1]) = (WideExpr::ZERO, diff);
                    add_wide_targets(&op, &amt, k, core_idx, sink_idx, &mut c_a, &mut s_a)?;
                    step_wide_ops(
                        ops,
                        i + 1,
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
                if let Some(cb) = cone.with_strict_pos(nd).ok()? {
                    let amt = core[s1];
                    (core[s1], core[s0]) = (WideExpr::ZERO, nd);
                    add_wide_targets(&op, &amt, k, core_idx, sink_idx, &mut core, &mut sinks)?;
                    return step_wide_ops(
                        ops,
                        i + 1,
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
    if out.len() >= max_leaves {
        return None;
    }
    out.push(WidePassOut { cone, core, sinks });
    Some(())
}

/// Build the exact 1-pass open-cone partition for any flat L0 program (`1 <= k <= 12`, `<= 512` leaves).
pub(in crate::l0) fn build_wide_cone_partition(
    ops: &[CompactOp],
    width: usize,
    core_vars: &[usize],
    sink_vars: &[usize],
) -> Option<Vec<WidePassOut>> {
    let k = core_vars.len();
    if ops.is_empty()
        || width == 0
        || k == 0
        || k > MAX_DECOMP_DIM
        || ops.iter().filter(|op| op.is_delta()).count() > MAX_WIDE_DELTAS
        || !ops.iter().all(|op| {
            op.src_slice()
                .iter()
                .chain(op.guard_slice())
                .chain(op.target_slice())
                .all(|&v| (v as usize) < width)
        })
    {
        return None;
    }
    let (mut core_idx, mut sink_idx) = (vec![None; width], vec![None; width]);
    for (ci, &gv) in core_vars.iter().enumerate() {
        core_idx[gv] = Some(ci);
    }
    for (si, &sv) in sink_vars.iter().enumerate() {
        sink_idx[sv] = Some(si);
    }
    let mut out = Vec::new();
    step_wide_ops(
        ops,
        0,
        &core_idx,
        &sink_idx,
        WideCone::all_pos(k),
        (0..k).map(WideExpr::unit).collect(),
        vec![WideExpr::ZERO; sink_vars.len()],
        &mut out,
        MAX_WIDE_LEAVES,
    )?;
    Some(out)
}

/// Execute `steps` unbranched passes on `cone`, returning `None` if any delta branches or `sv_c` drops to 0.
pub(in crate::l0) fn step_wide_unbranched(
    ops: &[CompactOp],
    core_idx: &[Option<usize>],
    sink_idx: &[Option<usize>],
    sink_len: usize,
    cone: &WideCone,
    steps: usize,
    sv_c: usize,
) -> Option<(Vec<WideExpr>, Vec<WideExpr>)> {
    let (mut core, mut sinks) = (
        (0..cone.k).map(WideExpr::unit).collect::<Vec<_>>(),
        vec![WideExpr::ZERO; sink_len],
    );
    for _ in 0..steps {
        if !matches!(cone.classify_sign(&core[sv_c]), WideSign::Pos) {
            return None;
        }
        let mut stepped = Vec::new();
        step_wide_ops(
            ops,
            0,
            core_idx,
            sink_idx,
            cone.clone(),
            core,
            sinks,
            &mut stepped,
            2,
        )?;
        if stepped.len() != 1 || stepped[0].cone.ineqs.len() != cone.ineqs.len() {
            return None;
        }
        let out = stepped.pop().unwrap();
        (core, sinks) = (out.core, out.sinks);
    }
    matches!(cone.classify_sign(&core[sv_c]), WideSign::Pos).then_some((core, sinks))
}
