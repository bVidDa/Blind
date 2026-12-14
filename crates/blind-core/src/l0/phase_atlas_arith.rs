//! Exact zero-float modular / arithmetic congruence & divisibility subcone refinement for `PhaseAtlas`.
//!
//! Closes non-polyhedral open cones (`L_div(x) | L_num(x)` and `0 < (L_num(x) mod L_div(x)) <= L_bound(x)`)
//! via sound constant-step linear drain analysis (`wasm32`-clean, zero floats).

use blind_bigint::{Nat, SignedInt};
use blind_ir::past::PastCone;
use serde::{Serialize, Serializer};
use smallvec::{smallvec, SmallVec};

use super::cone_algebra::{Cone, Feas, LinExpr, Sign, MAX_CORE_VARS, MAX_INEQS};
use super::ehrhart::{core_cone_to_past_cone, LinearHalfspace, Rat};
use super::ehrhart_decomp::polytope_volume_and_witness_decomp;
use super::phase_atlas::classify::AtlasCtx;
use super::phase_atlas_euclid::{
    cone_with_ineq, eval_exit_cone, id_core_masked, image_enters_cone_exact, step_one_pass,
};
use super::{PhaseCertKind, PhaseKind};

const MAX_ARITH_DEPTH: usize = 6;
const MAX_ARITH_SUBCONES: usize = 48;

fn ser_coeffs<S: Serializer>(v: &SmallVec<[i64; 8]>, s: S) -> Result<S::Ok, S::Error> {
    v.as_slice().serialize(s)
}

/// Exact zero-float arithmetic filter refining a polyhedral `PastCone` in `N^W`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub enum ArithFilter {
    /// Fixed-modulus congruence: `(sum_i coeffs[i] * x_i) mod modulus == remainder` (inverted if `negated`).
    LinearCongruence {
        #[serde(serialize_with = "ser_coeffs")]
        coeffs: SmallVec<[i64; 8]>,
        modulus: u64,
        remainder: u64,
        negated: bool,
    },
    /// Parametric divisibility: `divisor(x) > 0` and `(dividend(x) rem_euclid divisor(x)) == 0` (`!= 0` if `negated`).
    LinearDivisibility {
        #[serde(serialize_with = "ser_coeffs")]
        dividend: SmallVec<[i64; 8]>,
        #[serde(serialize_with = "ser_coeffs")]
        divisor: SmallVec<[i64; 8]>,
        negated: bool,
    },
    /// Parametric modular band: `divisor(x) > 0` and `r = dividend(x) rem_euclid divisor(x)` satisfies
    /// `(!strict_lo || r > 0) && r <= bound(x)` (inverted when `negated`).
    ModBound {
        #[serde(serialize_with = "ser_coeffs")]
        dividend: SmallVec<[i64; 8]>,
        #[serde(serialize_with = "ser_coeffs")]
        divisor: SmallVec<[i64; 8]>,
        #[serde(serialize_with = "ser_coeffs")]
        bound: SmallVec<[i64; 8]>,
        strict_lo: bool,
        negated: bool,
    },
    /// Logical conjunction of arithmetic filters.
    And(Vec<ArithFilter>),
}

fn eval_i128(cs: &[i64], st: &[Nat]) -> Option<i128> {
    let mut acc = 0i128;
    for (x, &c) in st.iter().zip(cs) {
        if c != 0 && !x.is_zero() {
            acc = acc.checked_add(i128::from(c).checked_mul(i128::from(x.to_u64()?))?)?;
        }
    }
    Some(acc)
}

fn eval_signed(cs: &[i64], st: &[Nat]) -> SignedInt {
    let mut acc = SignedInt::ZERO;
    for (x, &c) in st.iter().zip(cs) {
        if c != 0 && !x.is_zero() {
            acc = acc.add_ref(&SignedInt::from_i64(c).mul_ref(&SignedInt::from_nat(x)));
        }
    }
    acc
}

fn eval_rem(nc: &[i64], dc: &[i64], st: &[Nat]) -> Option<Nat> {
    if let (Some(n), Some(d)) = (eval_i128(nc, st), eval_i128(dc, st)) {
        return (d > 0).then(|| Nat::from_u128(n.rem_euclid(d) as u128));
    }
    let d = eval_signed(dc, st);
    if !d.is_positive() {
        return None;
    }
    let (dn, n) = (d.to_nat()?, eval_signed(nc, st));
    if !n.is_negative() {
        return Some(n.to_nat().unwrap_or(Nat::ZERO).div_rem(&dn).1);
    }
    let r = n.neg_ref().to_nat().unwrap_or(Nat::ZERO).div_rem(&dn).1;
    Some(if r.is_zero() {
        Nat::ZERO
    } else {
        dn.sub_checked(&r).unwrap_or(Nat::ZERO)
    })
}

fn proj_c(flat: &[i64], w: usize, map: &[usize]) -> SmallVec<[i64; 8]> {
    let mut out: SmallVec<[i64; 8]> = smallvec![0i64; w];
    for (o, &f) in map.iter().enumerate().take(w) {
        if let Some(&c) = flat.get(f) {
            out[o] = c;
        }
    }
    out
}

impl ArithFilter {
    /// Exact membership test on `Nat` states (zero-alloc `i128` fast path on `u64`-sized coordinates).
    #[must_use]
    pub fn matches(&self, st: &[Nat]) -> bool {
        match self {
            Self::LinearCongruence {
                coeffs: cs,
                modulus: m0,
                remainder: rem,
                negated: neg,
            } => {
                if *m0 == 0 {
                    return false;
                }
                let (m, mut acc) = (u128::from(*m0), 0u128);
                for (x, &c) in st.iter().zip(cs) {
                    if c == 0 || x.is_zero() {
                        continue;
                    }
                    let xm =
                        u128::from(x.to_u64().map_or_else(|| x.div_rem_u64(*m0).1, |v| v % *m0));
                    let cm = if c >= 0 {
                        u128::from((c as u64) % *m0)
                    } else {
                        let nm = u128::from(c.unsigned_abs() % *m0);
                        if nm == 0 {
                            0
                        } else {
                            m - nm
                        }
                    };
                    acc = (acc + (cm * xm) % m) % m;
                }
                (acc == u128::from(*rem % *m0)) ^ *neg
            }
            Self::LinearDivisibility {
                dividend: n,
                divisor: d,
                negated: neg,
            } => eval_rem(n, d, st).is_some_and(|r| r.is_zero() ^ *neg),
            Self::ModBound {
                dividend: n,
                divisor: d,
                bound: b,
                strict_lo: sl,
                negated: neg,
            } => {
                let Some(r) = eval_rem(n, d, st) else {
                    return false;
                };
                let le = match (r.to_u64(), eval_i128(b, st)) {
                    (Some(ri), Some(bi)) => i128::from(ri) <= bi,
                    _ => SignedInt::from_nat(&r) <= eval_signed(b, st),
                };
                ((!*sl || !r.is_zero()) && le) ^ *neg
            }
            Self::And(ps) => ps.iter().all(|p| p.matches(st)),
        }
    }

    /// Exact rational asymptotic density factor `(num, den)` (`den > 0`) on a full-dimensional cone.
    #[must_use]
    pub fn density_factor(&self) -> (u64, u64) {
        match self {
            Self::LinearCongruence {
                modulus: m0,
                negated: neg,
                ..
            } => {
                let m = (*m0).max(1);
                if *neg {
                    (m.saturating_sub(1), m)
                } else {
                    (1, m)
                }
            }
            Self::LinearDivisibility { negated, .. } => (u64::from(*negated), 1),
            Self::ModBound { .. } => (0, 1),
            Self::And(ps) => ps.iter().fold((1, 1), |(n, d), p| {
                let (pn, pd) = p.density_factor();
                (n.saturating_mul(pn), d.saturating_mul(pd).max(1))
            }),
        }
    }

    /// Approximate heap bytes owned by this filter for `PhaseAtlas::approx_bytes`.
    #[must_use]
    pub fn approx_heap_bytes(&self) -> usize {
        let sv = |c: &SmallVec<[i64; 8]>| if c.spilled() { c.capacity() * 8 } else { 0 };
        match self {
            Self::LinearCongruence { coeffs: c, .. } => sv(c),
            Self::LinearDivisibility {
                dividend: a,
                divisor: b,
                ..
            } => sv(a) + sv(b),
            Self::ModBound {
                dividend: a,
                divisor: b,
                bound: c,
                ..
            } => sv(a) + sv(b) + sv(c),
            Self::And(ps) => {
                ps.capacity() * core::mem::size_of::<Self>()
                    + ps.iter().map(Self::approx_heap_bytes).sum::<usize>()
            }
        }
    }

    /// Project a flat-coordinate filter back into original variable coordinates (`orig_to_flat`).
    #[must_use]
    pub fn project_from_flat(&self, w: usize, map: &[usize]) -> Self {
        match self {
            Self::LinearCongruence {
                coeffs,
                modulus,
                remainder,
                negated,
            } => Self::LinearCongruence {
                coeffs: proj_c(coeffs, w, map),
                modulus: *modulus,
                remainder: *remainder,
                negated: *negated,
            },
            Self::LinearDivisibility {
                dividend,
                divisor,
                negated,
            } => Self::LinearDivisibility {
                dividend: proj_c(dividend, w, map),
                divisor: proj_c(divisor, w, map),
                negated: *negated,
            },
            Self::ModBound {
                dividend,
                divisor,
                bound,
                strict_lo,
                negated,
            } => Self::ModBound {
                dividend: proj_c(dividend, w, map),
                divisor: proj_c(divisor, w, map),
                bound: proj_c(bound, w, map),
                strict_lo: *strict_lo,
                negated: *negated,
            },
            Self::And(ps) => Self::And(ps.iter().map(|p| p.project_from_flat(w, map)).collect()),
        }
    }
}

pub(super) struct ArithSubRegion {
    pub cone: PastCone,
    pub phase: PhaseKind,
    pub density: Rat,
    pub cert_kind: PhaseCertKind,
    pub arith_filter: Option<ArithFilter>,
}

enum DrainResult {
    Uniform(PhaseKind),
    Div(LinExpr, LinExpr, PhaseKind, PhaseKind),
    Band(LinExpr, LinExpr, LinExpr, bool, PhaseKind, PhaseKind),
    Split(LinExpr),
    Open,
}

fn past_to_core_cone(pc: &PastCone, ctx: &AtlasCtx<'_>) -> Option<Cone> {
    let k = ctx.core_vars.len();
    if k == 0 || k > MAX_CORE_VARS || pc.k != ctx.width {
        return None;
    }
    let (mut zm, mut pm) = (0u8, 0u8);
    for (ci, &gv) in ctx.core_vars.iter().enumerate() {
        zm |= (((pc.zero_mask >> gv) & 1) as u8) << ci;
        pm |= (((pc.pos_mask >> gv) & 1) as u8) << ci;
    }
    let mut ineqs: SmallVec<[(LinExpr, bool); 10]> = SmallVec::new();
    for &(pe, strict) in &pc.ineqs {
        if (0..ctx.width).any(|v| pe.c[v] != 0 && ctx.core_idx[v].is_none()) {
            return None;
        }
        let mut c = [0i64; MAX_CORE_VARS];
        for (ci, &gv) in ctx.core_vars.iter().enumerate() {
            c[ci] = pe.c[gv];
        }
        let le = LinExpr { c }.mask_zeros(zm, k).normalize(k);
        if le.is_zero(k) {
            if strict {
                return None;
            }
            continue;
        }
        if let Some(pos) = ineqs.iter().position(|&(u, _)| u == le) {
            ineqs[pos].1 |= strict;
        } else if ineqs.len() < MAX_INEQS {
            ineqs.push((le, strict));
        } else {
            return None;
        }
    }
    let has_eq = ineqs
        .iter()
        .any(|&(e, s)| !s && e.neg(k).is_some_and(|n| ineqs.contains(&(n, false))));
    Some(Cone::from_parts(k, zm, pm & !zm, has_eq, ineqs))
}

fn to_global(e: &LinExpr, ctx: &AtlasCtx<'_>) -> SmallVec<[i64; 8]> {
    let mut out: SmallVec<[i64; 8]> = smallvec![0i64; ctx.width];
    for (ci, &gv) in ctx.core_vars.iter().enumerate() {
        out[gv] = e.c[ci];
    }
    out
}

#[inline]
fn eval_p(ctx: &AtlasCtx<'_>, cone: &Cone) -> Option<PhaseKind> {
    eval_exit_cone(ctx, cone).to_phase()
}

fn eval_top_open(
    ctx: &AtlasCtx<'_>,
    base: &Cone,
    yv: LinExpr,
    sy: LinExpr,
    nx: LinExpr,
    sx: LinExpr,
) -> Option<DrainResult> {
    let k = base.k;
    let f_top = eval_p(ctx, &base.with_eq_zero(yv.sub(&sy, k)?)?)?;
    let f_open = eval_p(ctx, &cone_with_ineq(base, sy.sub(&yv, k)?, true)?)?;
    Some(if f_top == f_open {
        DrainResult::Uniform(f_open)
    } else {
        DrainResult::Div(nx, sx, f_top, f_open)
    })
}

fn build_base(cone: &Cone, ye: &[LinExpr], dc: &Cone, delta: &[LinExpr]) -> Option<Cone> {
    let k = cone.k;
    let mut lb = Cone::from_masks(k, dc.zero_mask, 0);
    for (i, di) in delta.iter().enumerate().take(k) {
        if (dc.zero_mask >> i) & 1 == 0
            && matches!(dc.classify_sign(di), Sign::Zero | Sign::Pos | Sign::NonNeg)
            && matches!(cone.classify_sign(&ye[i]), Sign::Pos)
        {
            lb.pos_mask |= 1u8 << i;
        }
    }
    for &(iq, st) in &dc.ineqs {
        if matches!(
            dc.classify_sign(&iq.compose(delta, k)?),
            Sign::Zero | Sign::Pos | Sign::NonNeg
        ) {
            lb = cone_with_ineq(&lb, iq, st)?;
        }
    }
    Some(lb)
}

fn verify_thr(dc: &Cone, lb: &Cone, dvs: &[usize], sy: &LinExpr, sv_c: usize) -> bool {
    let (k, mut chk) = (dc.k, lb.clone());
    for &dv in dvs {
        let Some(n) = LinExpr::unit(dv)
            .sub(sy, k)
            .and_then(|e| cone_with_ineq(&chk, e, true))
        else {
            return false;
        };
        chk = n;
    }
    matches!(chk.classify_sign(&LinExpr::unit(sv_c)), Sign::Pos)
        && (0..k).all(|i| {
            (dc.pos_mask >> i) & 1 == 0 || matches!(chk.classify_sign(&LinExpr::unit(i)), Sign::Pos)
        })
        && dc.ineqs.iter().all(|&(iq, st)| {
            matches!(
                (st, chk.classify_sign(&iq)),
                (true, Sign::Pos) | (false, Sign::Pos | Sign::NonNeg | Sign::Zero)
            )
        })
}

fn analyze_single(
    ctx: &AtlasCtx<'_>,
    ye: &[LinExpr],
    lb: &Cone,
    i: usize,
    sy: LinExpr,
) -> Option<DrainResult> {
    let (k, yi, sx, nx) = (lb.k, LinExpr::unit(i), sy.compose(ye, lb.k)?, ye[i]);
    let base = cone_with_ineq(&cone_with_ineq(lb, yi, true)?, sy.sub(&yi, k)?, false)?;
    if let Some(res) = eval_top_open(ctx, &base, yi, sy, nx, sx) {
        return Some(res);
    }
    if sy.c[..k].iter().any(|&v| v % 2 != 0) {
        return None;
    }
    let mut hc = [0i64; MAX_CORE_VARS];
    for j in 0..k {
        hc[j] = sy.c[j] / 2;
    }
    let (hy, open) = (
        LinExpr { c: hc },
        cone_with_ineq(&base, sy.sub(&yi, k)?, true)?,
    );
    let (f_top, hx) = (
        eval_p(ctx, &base.with_eq_zero(yi.sub(&sy, k)?)?)?,
        hy.compose(ye, k)?,
    );
    let f_lo = eval_p(ctx, &cone_with_ineq(&open, hy.sub(&yi, k)?, true)?)?;
    let f_mid = eval_p(ctx, &open.with_eq_zero(yi.sub(&hy, k)?)?)?;
    let f_hi = eval_p(ctx, &cone_with_ineq(&open, yi.sub(&hy, k)?, true)?)?;
    (f_lo == f_hi && f_hi == f_top).then(|| {
        if f_mid == f_top {
            DrainResult::Uniform(f_top)
        } else {
            DrainResult::Div(nx.sub(&hx, k).unwrap_or(nx), sx, f_mid, f_top)
        }
    })
}

fn analyze_pair(
    ctx: &AtlasCtx<'_>,
    cone: &Cone,
    ye: &[LinExpr],
    lb: &Cone,
    mut i1: usize,
    mut i2: usize,
    sy: LinExpr,
) -> Option<DrainResult> {
    let (k, sx) = (cone.k, sy.compose(ye, cone.k)?);
    let mut dx = ye[i1].sub(&ye[i2], k)?;
    match cone.classify_sign(&dx) {
        Sign::Unknown | Sign::NonNeg | Sign::NonPos => {
            let c = dx.mask_zeros(cone.zero_mask, k).normalize(k);
            return (!c.is_zero(k)).then_some(DrainResult::Split(c));
        }
        Sign::Neg => {
            core::mem::swap(&mut i1, &mut i2);
            dx = dx.neg(k)?;
        }
        Sign::Zero | Sign::Pos => {}
    }
    let (y1, y2) = (LinExpr::unit(i1), LinExpr::unit(i2));
    if matches!(cone.classify_sign(&dx), Sign::Zero) {
        let mut b = lb.with_eq_zero(y1.sub(&y2, k)?)?;
        b = cone_with_ineq(&cone_with_ineq(&b, y1, true)?, sy.sub(&y1, k)?, false)?;
        return eval_top_open(ctx, &b, y1, sy, ye[i1], sx);
    }
    let gx = dx.sub(&sx, k)?;
    let gap_y = y1.sub(&y2, k)?.sub(&sy, k)?;
    match cone.classify_sign(&gx) {
        Sign::Unknown | Sign::NonNeg | Sign::NonPos => {
            let c = gx.mask_zeros(cone.zero_mask, k).normalize(k);
            return (!c.is_zero(k)).then_some(DrainResult::Split(c));
        }
        Sign::Zero | Sign::Pos => {
            let b0 = cone_with_ineq(&cone_with_ineq(lb, y2, true)?, sy.sub(&y2, k)?, false)?;
            let b = if matches!(cone.classify_sign(&gx), Sign::Zero) {
                b0.with_eq_zero(gap_y)?
            } else {
                cone_with_ineq(&b0, gap_y, true)?
            };
            return eval_top_open(ctx, &b, y2, sy, ye[i2], sx);
        }
        Sign::Neg => {}
    }
    let mut b = cone_with_ineq(&cone_with_ineq(lb, y2, true)?, sy.sub(&y2, k)?, false)?;
    b = cone_with_ineq(
        &cone_with_ineq(&b, y1.sub(&y2, k)?, true)?,
        y2.add(&sy, k)?.sub(&y1, k)?,
        true,
    )?;
    let (f_top, f_mid) = (
        eval_p(ctx, &b.with_eq_zero(y2.sub(&sy, k)?)?)?,
        eval_p(ctx, &b.with_eq_zero(y1.sub(&sy, k)?)?)?,
    );
    let f_lo = eval_p(ctx, &cone_with_ineq(&b, sy.sub(&y1, k)?, true)?)?;
    let f_hi = eval_p(
        ctx,
        &cone_with_ineq(
            &cone_with_ineq(&b, sy.sub(&y2, k)?, true)?,
            y1.sub(&sy, k)?,
            true,
        )?,
    )?;
    if f_lo == f_mid && f_mid == f_hi && f_hi == f_top {
        Some(DrainResult::Uniform(f_lo))
    } else if f_lo == f_hi && f_hi == f_top && f_mid != f_lo {
        Some(DrainResult::Div(ye[i1], sx, f_mid, f_lo))
    } else if f_lo == f_hi && f_hi == f_mid && f_top != f_lo {
        Some(DrainResult::Div(ye[i2], sx, f_top, f_lo))
    } else if f_lo == f_mid && f_hi == f_top && f_lo != f_hi {
        Some(DrainResult::Band(
            ye[i2],
            sx,
            sx.sub(&dx, k)?,
            true,
            f_lo,
            f_hi,
        ))
    } else {
        None
    }
}

fn try_drain_at(
    ctx: &AtlasCtx<'_>,
    cone: &Cone,
    ye: &[LinExpr],
    sv_c: usize,
) -> Option<DrainResult> {
    let (k, mut zm, mut pm) = (cone.k, 0u8, 0u8);
    for (i, e) in ye.iter().enumerate().take(k) {
        match cone.classify_sign(e) {
            Sign::Zero => zm |= 1 << i,
            Sign::Pos => pm |= 1 << i,
            _ => {}
        }
    }
    let y_id = id_core_masked(k, zm);
    let yls = step_one_pass(
        ctx,
        Cone::from_masks(k, zm, pm),
        y_id.clone(),
        vec![LinExpr::ZERO; ctx.sink_vars.len()],
        16,
    )?;
    let dl = yls
        .iter()
        .find(|gl| image_enters_cone_exact(cone, ye, &gl.cone))?;
    let (dc, mut delta, mut dvs) = (
        &dl.cone,
        SmallVec::<[LinExpr; MAX_CORE_VARS]>::with_capacity(k),
        SmallVec::<[usize; MAX_CORE_VARS]>::new(),
    );
    for i in 0..k {
        let di = dl.core[i].sub(&y_id[i], k)?.mask_zeros(dc.zero_mask, k);
        if ((dc.zero_mask >> i) & 1 != 0 && !di.is_zero(k))
            || !dc.exprs_equal(&di.compose(&dl.core, k)?, &di)
        {
            return None;
        }
        if matches!(dc.classify_sign(&di), Sign::Neg) {
            dvs.push(i);
        }
        delta.push(di);
    }
    if dvs.is_empty() || dvs.len() > 2 {
        return None;
    }
    let sy = delta[dvs[0]].neg(k)?;
    if dvs.len() == 2 && !dc.exprs_equal(&delta[dvs[0]], &delta[dvs[1]]) {
        return None;
    }
    let lb = build_base(cone, ye, dc, &delta)?;
    if !verify_thr(dc, &lb, &dvs, &sy, sv_c) {
        return None;
    }
    if dvs.len() == 1 {
        analyze_single(ctx, ye, &lb, dvs[0], sy)
    } else {
        analyze_pair(ctx, cone, ye, &lb, dvs[0], dvs[1], sy)
    }
}

fn analyze_drain(ctx: &AtlasCtx<'_>, cone: &Cone) -> Option<DrainResult> {
    let (k, sv_c) = (cone.k, ctx.core_idx[ctx.stop_var]?);
    let (mut cur, mut sinks) = (
        id_core_masked(k, cone.zero_mask),
        vec![LinExpr::ZERO; ctx.sink_vars.len()],
    );
    for t0 in 0..=2usize {
        match cone.classify_sign(&cur[sv_c]) {
            Sign::Zero => {
                return Some(DrainResult::Uniform(PhaseKind::Halts {
                    exact_bound: Some(t0 as u64),
                }))
            }
            Sign::NonNeg => {
                let c = cur[sv_c].mask_zeros(cone.zero_mask, k).normalize(k);
                return (!c.is_zero(k)).then_some(DrainResult::Split(c));
            }
            Sign::Pos => {}
            _ => return None,
        }
        if let Some(res) = try_drain_at(ctx, cone, &cur, sv_c) {
            return Some(res);
        }
        let mut st = step_one_pass(ctx, cone.clone(), cur, sinks, 2)?;
        if st.len() != 1 {
            return None;
        }
        let o = st.pop()?;
        (cur, sinks) = (o.core, o.sinks);
    }
    None
}

fn split_three(
    ctx: &AtlasCtx<'_>,
    cone: &Cone,
    cand: LinExpr,
    d: usize,
    out: &mut Vec<(Cone, DrainResult)>,
) -> bool {
    if d >= MAX_ARITH_DEPTH || cone.ineqs.len() + 2 > MAX_INEQS {
        return false;
    }
    let Some(nc) = cand.neg(cone.k) else {
        return false;
    };
    let subs = [
        cone_with_ineq(cone, cand, true),
        cone.with_eq_zero(cand),
        cone_with_ineq(cone, nc, true),
    ];
    if subs.iter().filter(|s| s.is_some()).count() < 2 {
        return false;
    }
    for s in subs.into_iter().flatten() {
        refine_rec(ctx, &s, d + 1, out);
    }
    true
}

fn refine_rec(ctx: &AtlasCtx<'_>, cone: &Cone, d: usize, out: &mut Vec<(Cone, DrainResult)>) {
    if out.len() >= MAX_ARITH_SUBCONES {
        out.push((cone.clone(), DrainResult::Open));
        return;
    }
    if let Some(pk) = eval_p(ctx, cone) {
        out.push((cone.clone(), DrainResult::Uniform(pk)));
        return;
    }
    if let Some(res) = analyze_drain(ctx, cone) {
        match res {
            DrainResult::Split(c) => {
                if split_three(ctx, cone, c, d, out) {
                    return;
                }
            }
            other => {
                out.push((cone.clone(), other));
                return;
            }
        }
    }
    if d >= MAX_ARITH_DEPTH || cone.ineqs.len() + 2 > MAX_INEQS {
        out.push((cone.clone(), DrainResult::Open));
        return;
    }
    let (mut cur, mut sinks) = (
        id_core_masked(cone.k, cone.zero_mask),
        vec![LinExpr::ZERO; ctx.sink_vars.len()],
    );
    for _ in 0..3 {
        let Some(mut st) = step_one_pass(ctx, cone.clone(), cur.clone(), sinks.clone(), 8) else {
            break;
        };
        if st.len() == 1 {
            let o = st.pop().unwrap();
            if let Some(sv) = ctx.core_idx[ctx.stop_var] {
                if matches!(cone.classify_sign(&o.core[sv]), Sign::NonNeg) {
                    let c = o.core[sv]
                        .mask_zeros(cone.zero_mask, cone.k)
                        .normalize(cone.k);
                    if !c.is_zero(cone.k) && split_three(ctx, cone, c, d, out) {
                        return;
                    }
                }
            }
            (cur, sinks) = (o.core, o.sinks);
            continue;
        }
        if st.len() >= 2 && out.len() + st.len() <= MAX_ARITH_SUBCONES {
            for o in st {
                if o.cone.is_feasible() != Feas::Unsat {
                    refine_rec(ctx, &o.cone, d + 1, out);
                }
            }
            return;
        }
        break;
    }
    out.push((cone.clone(), DrainResult::Open));
}

fn cone_vol(cone: &Cone, k: usize) -> Option<Rat> {
    if cone.zero_mask != 0 || cone.has_eq {
        return Some(Rat::zero());
    }
    let hs: Vec<LinearHalfspace> = cone
        .ineqs
        .iter()
        .map(|(e, _)| LinearHalfspace {
            coeffs: e.c[..k].to_vec(),
            rhs: 0,
        })
        .collect();
    Some(polytope_volume_and_witness_decomp(k, &hs, false)?.0)
}

/// Refine a remaining `PhaseKind::Open` `PastCone` via sound modular-drain analysis.
pub(super) fn refine_open_region_arith(
    ctx: &AtlasCtx<'_>,
    past_cone: &PastCone,
    parent_density: &Rat,
) -> Option<(Vec<ArithSubRegion>, Rat)> {
    let mut start = past_to_core_cone(past_cone, ctx)?;
    if let Some(sv) = ctx.core_idx[ctx.stop_var] {
        if (start.zero_mask >> sv) & 1 == 0 {
            start.pos_mask |= 1u8 << sv;
        }
    }
    let mut leaves = Vec::new();
    refine_rec(ctx, &start, 0, &mut leaves);
    if leaves.is_empty() || leaves.iter().all(|(_, r)| matches!(r, DrainResult::Open)) {
        return None;
    }
    let (mut out, mut vsum, mut irr) = (
        Vec::with_capacity(leaves.len() * 2),
        Rat::zero(),
        Rat::zero(),
    );
    for (cone, res) in leaves {
        let (vol, pc) = (
            cone_vol(&cone, start.k)?,
            core_cone_to_past_cone(&cone, ctx.width, ctx.core_vars, false)?,
        );
        vsum = vsum.add(&vol);
        let mk = |c, p, d, k, f| ArithSubRegion {
            cone: c,
            phase: p,
            density: d,
            cert_kind: k,
            arith_filter: f,
        };
        match res {
            DrainResult::Uniform(p) => {
                out.push(mk(pc, p, vol, PhaseCertKind::EuclideanReflect, None))
            }
            DrainResult::Div(n, d, pd, pn) => {
                let (nc, dc) = (to_global(&n, ctx), to_global(&d, ctx));
                let f = |neg| {
                    Some(ArithFilter::LinearDivisibility {
                        dividend: nc.clone(),
                        divisor: dc.clone(),
                        negated: neg,
                    })
                };
                out.push(mk(
                    pc.clone(),
                    pd,
                    Rat::zero(),
                    PhaseCertKind::ArithModSubCone,
                    f(false),
                ));
                out.push(mk(pc, pn, vol, PhaseCertKind::ArithModSubCone, f(true)));
            }
            DrainResult::Band(n, d, b, sl, pi, po) => {
                irr = irr.add(&vol);
                let (nc, dc, bc) = (to_global(&n, ctx), to_global(&d, ctx), to_global(&b, ctx));
                let f = |neg| {
                    Some(ArithFilter::ModBound {
                        dividend: nc.clone(),
                        divisor: dc.clone(),
                        bound: bc.clone(),
                        strict_lo: sl,
                        negated: neg,
                    })
                };
                out.push(mk(
                    pc.clone(),
                    pi,
                    Rat::zero(),
                    PhaseCertKind::ArithModSubCone,
                    f(false),
                ));
                out.push(mk(
                    pc,
                    po,
                    Rat::zero(),
                    PhaseCertKind::ArithModSubCone,
                    f(true),
                ));
            }
            DrainResult::Split(_) | DrainResult::Open => {
                out.push(mk(pc, PhaseKind::Open, vol, PhaseCertKind::Open, None))
            }
        }
    }
    (vsum == *parent_density).then_some((out, irr))
}
