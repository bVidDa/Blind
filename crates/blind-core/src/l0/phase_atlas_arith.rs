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
    cone_with_ineq, eval_exit_cone, find_entry_leaf, id_core_masked, step_one_pass,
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

    /// Exact density on any full-dimensional cone. None means that a
    /// cone-independent rational factor is unknown or too expensive to compute.
    /// In particular, variable divisors and modular bands depend on the cone.
    #[must_use]
    pub fn density_factor(&self) -> Option<(u64, u64)> {
        fn gcd(mut a: u64, mut b: u64) -> u64 {
            while b != 0 {
                (a, b) = (b, a % b);
            }
            a
        }
        match self {
            Self::LinearCongruence { modulus: 0, .. } => Some((0, 1)),
            Self::LinearCongruence {
                coeffs,
                modulus,
                remainder,
                negated,
            } => {
                // The linear form maps onto the subgroup of multiples of g.
                let g = coeffs
                    .iter()
                    .fold(*modulus, |d, c| gcd(d, c.unsigned_abs()));
                if remainder % g != 0 {
                    return Some((u64::from(*negated), 1));
                }
                let d = modulus / g;
                Some((if *negated { d - 1 } else { 1 }, d))
            }
            Self::And(ps) => {
                let Some(first) = ps.first() else {
                    return Some((1, 1));
                };
                if ps.iter().all(|p| p == first) {
                    return first.density_factor();
                }
                // Dependent predicates require a joint period. Enumerate only
                // small fundamental cells, with checked lcm per coordinate.
                let mut periods = [1u64; blind_ir::past::MAX_PAST_VARS];
                for p in ps {
                    let Self::LinearCongruence {
                        coeffs, modulus, ..
                    } = p
                    else {
                        return None;
                    };
                    if *modulus == 0 {
                        return Some((0, 1));
                    }
                    for (i, c) in coeffs.iter().enumerate() {
                        let period = modulus / gcd(*modulus, c.unsigned_abs());
                        let d = periods.get_mut(i)?;
                        *d = d.checked_mul(period / gcd(*d, period))?;
                    }
                }
                let size = periods.iter().try_fold(1u64, |a, b| a.checked_mul(*b))?;
                if size > 4096 {
                    return None;
                }
                let mut x = [const { Nat::ZERO }; blind_ir::past::MAX_PAST_VARS];
                let mut hits = 0;
                for mut k in 0..size {
                    for (xi, period) in x.iter_mut().zip(periods) {
                        *xi = Nat::from_u64(k % period);
                        k /= period;
                    }
                    hits += u64::from(self.matches(&x));
                }
                let g = gcd(hits, size);
                Some((hits / g, size / g))
            }
            Self::LinearDivisibility { .. } | Self::ModBound { .. } => None,
        }
    }

    /// Approximate heap bytes owned by this filter for `PhaseAtlas::approx_bytes`.
    #[must_use]
    pub fn approx_heap_bytes(&self) -> usize {
        let sv = |c: &SmallVec<[i64; 8]>| usize::from(c.spilled()) * c.capacity() * 8;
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
                modulus: m,
                remainder: r,
                negated: n,
            } => Self::LinearCongruence {
                coeffs: proj_c(coeffs, w, map),
                modulus: *m,
                remainder: *r,
                negated: *n,
            },
            Self::LinearDivisibility {
                dividend: a,
                divisor: b,
                negated: n,
            } => Self::LinearDivisibility {
                dividend: proj_c(a, w, map),
                divisor: proj_c(b, w, map),
                negated: *n,
            },
            Self::ModBound {
                dividend: a,
                divisor: b,
                bound: c,
                strict_lo: s,
                negated: n,
            } => Self::ModBound {
                dividend: proj_c(a, w, map),
                divisor: proj_c(b, w, map),
                bound: proj_c(c, w, map),
                strict_lo: *s,
                negated: *n,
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
    DivFrac(LinExpr, LinExpr, i64, PhaseKind, PhaseKind, PhaseKind),
    Band(LinExpr, LinExpr, LinExpr, bool, PhaseKind, PhaseKind),
    MidBand(LinExpr, LinExpr, LinExpr, PhaseKind, PhaseKind),
    Split(LinExpr),
    Open,
}

fn scale_expr(e: &LinExpr, m: i64, k: usize) -> Option<LinExpr> {
    let mut c = [0i64; MAX_CORE_VARS];
    for (slot, &v) in c.iter_mut().zip(&e.c).take(k) {
        *slot = v.checked_mul(m)?;
    }
    Some(LinExpr { c })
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

#[inline]
fn eval_gt(ctx: &AtlasCtx<'_>, base: &Cone, e: LinExpr) -> Option<PhaseKind> {
    eval_p(ctx, &cone_with_ineq(base, e, true)?)
}

#[inline]
fn eval_eq(ctx: &AtlasCtx<'_>, base: &Cone, e: LinExpr) -> Option<PhaseKind> {
    eval_p(ctx, &base.with_eq_zero(e)?)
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
    let f_top = eval_eq(ctx, base, yv.sub(&sy, k)?)?;
    let f_open = eval_gt(ctx, base, sy.sub(&yv, k)?)?;
    Some(if f_top == f_open {
        DrainResult::Uniform(f_open)
    } else {
        DrainResult::Div(nx, sx, f_top, f_open)
    })
}

fn build_base(cone: &Cone, ye: &[LinExpr], dc: &Cone, delta: &[LinExpr]) -> Option<Cone> {
    let (k, mut lb) = (cone.k, Cone::from_masks(cone.k, dc.zero_mask, 0));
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
    for i in 0..k {
        for j in (i + 1)..k {
            if ((dc.zero_mask >> i) | (dc.zero_mask >> j)) & 1 != 0
                || !dc.exprs_equal(&delta[i], &delta[j])
            {
                continue;
            }
            let diff = LinExpr::unit(i).sub(&LinExpr::unit(j), k)?;
            lb = match cone.classify_sign(&diff.compose(ye, k)?) {
                Sign::Pos => cone_with_ineq(&lb, diff, true)?,
                Sign::NonNeg => cone_with_ineq(&lb, diff, false)?,
                Sign::Neg => cone_with_ineq(&lb, diff.neg(k)?, true)?,
                Sign::NonPos => cone_with_ineq(&lb, diff.neg(k)?, false)?,
                Sign::Zero => lb.with_eq_zero(diff)?,
                Sign::Unknown => lb,
            };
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
    cone: &Cone,
    ye: &[LinExpr],
    lb: &Cone,
    i: usize,
    sy: LinExpr,
    delta: &[LinExpr],
) -> Option<DrainResult> {
    let (k, yi, sx, nx) = (lb.k, LinExpr::unit(i), sy.compose(ye, lb.k)?, ye[i]);
    let base = cone_with_ineq(&cone_with_ineq(lb, yi, true)?, sy.sub(&yi, k)?, false)?;
    if let Some(res) = eval_top_open(ctx, &base, yi, sy, nx, sx) {
        return Some(res);
    }
    let open = cone_with_ineq(&base, sy.sub(&yi, k)?, true)?;
    let f_top = eval_eq(ctx, &base, yi.sub(&sy, k)?)?;
    let y2 = scale_expr(&yi, 2, k)?;
    if let (Some(f_lo), Some(f_mid), Some(f_hi)) = (
        eval_gt(ctx, &open, sy.sub(&y2, k)?),
        eval_eq(ctx, &open, y2.sub(&sy, k)?),
        eval_gt(ctx, &open, y2.sub(&sy, k)?),
    ) {
        if f_lo == f_hi {
            return Some(if f_mid == f_lo && f_top == f_lo {
                DrainResult::Uniform(f_lo)
            } else if f_mid == f_top {
                DrainResult::Div(scale_expr(&nx, 2, k)?, sx, f_top, f_lo)
            } else {
                DrainResult::DivFrac(nx, sx, 2, f_top, f_mid, f_lo)
            });
        }
    }
    if let (Some(y3), Some(s2)) = (scale_expr(&yi, 3, k), scale_expr(&sy, 2, k)) {
        let mid_c = cone_with_ineq(&open, y3.sub(&sy, k)?, true)
            .and_then(|c| cone_with_ineq(&c, s2.sub(&y3, k)?, true));
        if let (Some(f0), Some(fm1), Some(f1), Some(fm2), Some(f2)) = (
            eval_gt(ctx, &open, sy.sub(&y3, k)?),
            eval_eq(ctx, &open, y3.sub(&sy, k)?),
            mid_c.and_then(|c| eval_p(ctx, &c)),
            eval_eq(ctx, &open, y3.sub(&s2, k)?),
            eval_gt(ctx, &open, y3.sub(&s2, k)?),
        ) {
            if f0 == f1 && f1 == f2 && fm1 == fm2 {
                return Some(if fm1 == f0 && f_top == f0 {
                    DrainResult::Uniform(f0)
                } else if fm1 == f_top {
                    DrainResult::Div(scale_expr(&nx, 3, k)?, sx, f_top, f0)
                } else {
                    DrainResult::DivFrac(nx, sx, 3, f_top, fm1, f0)
                });
            }
        }
    }
    for j in 0..k {
        if j == i || !delta[j].is_zero(k) {
            continue;
        }
        let (yj, gap_x) = (LinExpr::unit(j), sx.sub(&ye[j], k)?);
        if !matches!(cone.classify_sign(&ye[j]), Sign::Pos)
            || !matches!(cone.classify_sign(&gap_x), Sign::Pos)
        {
            continue;
        }
        let Some(ob) = cone_with_ineq(&open, sy.sub(&yj, k)?, true) else {
            continue;
        };
        let (Some(f_lo), Some(f_mid), Some(f_hi)) = (
            eval_gt(ctx, &ob, yj.sub(&yi, k)?),
            eval_eq(ctx, &ob, yi.sub(&yj, k)?),
            eval_gt(ctx, &ob, yi.sub(&yj, k)?),
        ) else {
            continue;
        };
        return Some(if f_lo == f_mid && f_mid == f_hi && f_hi == f_top {
            DrainResult::Uniform(f_lo)
        } else if f_lo == f_mid && f_mid == f_top && f_hi != f_top {
            DrainResult::Band(nx, sx, ye[j], false, f_top, f_hi)
        } else if f_lo == f_mid && f_hi == f_top && f_lo != f_hi {
            DrainResult::Band(nx, sx, ye[j], true, f_lo, f_hi)
        } else if f_lo == f_top && f_mid == f_hi && f_lo != f_hi {
            DrainResult::Band(nx.neg(k)?, sx, gap_x, true, f_hi, f_lo)
        } else {
            continue;
        });
    }
    None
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
        Sign::Unknown | Sign::NonNeg | Sign::NonPos => return split_if_nz(cone, dx),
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
        Sign::Unknown | Sign::NonNeg | Sign::NonPos => return split_if_nz(cone, gx),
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
    let (f_top, f_mid, f_lo) = (
        eval_eq(ctx, &b, y2.sub(&sy, k)?)?,
        eval_eq(ctx, &b, y1.sub(&sy, k)?)?,
        eval_gt(ctx, &b, sy.sub(&y1, k)?)?,
    );
    let b_hi = cone_with_ineq(
        &cone_with_ineq(&b, sy.sub(&y2, k)?, true)?,
        y1.sub(&sy, k)?,
        true,
    )?;
    if let Some(f_hi) = eval_p(ctx, &b_hi) {
        return Some(if f_lo == f_mid && f_mid == f_hi && f_hi == f_top {
            DrainResult::Uniform(f_lo)
        } else if f_lo == f_hi && f_hi == f_top && f_mid != f_lo {
            DrainResult::Div(ye[i1], sx, f_mid, f_lo)
        } else if f_lo == f_hi && f_hi == f_mid && f_top != f_lo {
            DrainResult::Div(ye[i2], sx, f_top, f_lo)
        } else if f_lo == f_mid && f_hi == f_top && f_lo != f_hi {
            DrainResult::Band(ye[i2], sx, sx.sub(&dx, k)?, true, f_lo, f_hi)
        } else if f_lo == f_top && f_mid == f_hi && f_lo != f_mid {
            DrainResult::Band(ye[i2].neg(k)?, sx, dx, true, f_mid, f_lo)
        } else {
            return None;
        });
    }
    let h2x = scale_expr(&dx, 2, k)?.sub(&sx, k)?;
    match cone.classify_sign(&h2x) {
        Sign::Unknown | Sign::NonNeg | Sign::NonPos => split_if_nz(cone, h2x),
        Sign::Neg | Sign::Zero => {
            let h2y = scale_expr(&y1.sub(&y2, k)?, 2, k)?.sub(&sy, k)?;
            let f_hi = if matches!(cone.classify_sign(&h2x), Sign::Zero) {
                eval_eq(ctx, &b_hi, h2y)?
            } else {
                eval_gt(ctx, &b_hi, h2y.neg(k)?)?
            };
            (f_lo == f_mid && f_mid == f_hi && f_hi == f_top).then_some(DrainResult::Uniform(f_lo))
        }
        Sign::Pos => {
            let pivot = scale_expr(&y2, 2, k)?.sub(&y1, k)?;
            let (f_hi1, f_hie, f_hi2) = (
                eval_gt(ctx, &b_hi, pivot.neg(k)?)?,
                eval_eq(ctx, &b_hi, pivot)?,
                eval_gt(ctx, &b_hi, pivot)?,
            );
            if f_lo == f_mid && f_mid == f_top && f_top == f_hie && f_hie == f_hi2 && f_hi1 != f_lo
            {
                Some(DrainResult::MidBand(
                    ye[i2],
                    sx,
                    sx.sub(&dx, k)?,
                    f_lo,
                    f_hi1,
                ))
            } else {
                None
            }
        }
    }
}

fn split_if_nz(cone: &Cone, e: LinExpr) -> Option<DrainResult> {
    let c = e.mask_zeros(cone.zero_mask, cone.k).normalize(cone.k);
    (!c.is_zero(cone.k)).then_some(DrainResult::Split(c))
}

fn try_drain_at(
    ctx: &AtlasCtx<'_>,
    cone: &Cone,
    ye: &[LinExpr],
    sv_c: usize,
) -> Option<DrainResult> {
    let (k, (y_id, dl)) = (cone.k, find_entry_leaf(ctx, cone, ye)?);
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
    if !dvs.iter().all(|&v| (dc.zero_mask >> v) & 1 == 0) {
        return None;
    }
    let lb = build_base(cone, ye, dc, &delta)?;
    if !verify_thr(dc, &lb, &dvs, &sy, sv_c) {
        return None;
    }
    if dvs.len() == 1 {
        analyze_single(ctx, cone, ye, &lb, dvs[0], sy, &delta)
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
            Sign::NonNeg => return split_if_nz(cone, cur[sv_c]),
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
        let mut push_m =
            |c, p, d, f| out.push(mk(c, p, d, PhaseCertKind::ArithModSubCone, Some(f)));
        let mk_div = |a: &LinExpr, b: &LinExpr, negated| ArithFilter::LinearDivisibility {
            dividend: to_global(a, ctx),
            divisor: to_global(b, ctx),
            negated,
        };
        let mk_mb =
            |a: &LinExpr, b: &LinExpr, bd: &LinExpr, strict_lo, negated| ArithFilter::ModBound {
                dividend: to_global(a, ctx),
                divisor: to_global(b, ctx),
                bound: to_global(bd, ctx),
                strict_lo,
                negated,
            };
        match res {
            DrainResult::Uniform(p) => {
                out.push(mk(pc, p, vol, PhaseCertKind::EuclideanReflect, None))
            }
            DrainResult::Div(n, d, pd, pn) => {
                push_m(pc.clone(), pd, Rat::zero(), mk_div(&n, &d, false));
                push_m(pc, pn, vol, mk_div(&n, &d, true));
            }
            DrainResult::DivFrac(n, d, m, p_top, p_mid, p_open) => {
                let nm = scale_expr(&n, m, start.k)?;
                push_m(pc.clone(), p_top, Rat::zero(), mk_div(&n, &d, false));
                push_m(
                    pc.clone(),
                    p_mid,
                    Rat::zero(),
                    ArithFilter::And(vec![mk_div(&n, &d, true), mk_div(&nm, &d, false)]),
                );
                push_m(pc, p_open, vol, mk_div(&nm, &d, true));
            }
            DrainResult::MidBand(n, d, b, p_out, p_mid) => {
                let nn = n.neg(start.k)?;
                irr = irr.add(&vol);
                push_m(
                    pc.clone(),
                    p_out,
                    Rat::zero(),
                    mk_mb(&n, &d, &b, true, false),
                );
                push_m(
                    pc.clone(),
                    p_out,
                    Rat::zero(),
                    mk_mb(&nn, &d, &b, false, false),
                );
                push_m(
                    pc,
                    p_mid,
                    Rat::zero(),
                    ArithFilter::And(vec![
                        mk_mb(&n, &d, &b, true, true),
                        mk_mb(&nn, &d, &b, false, true),
                    ]),
                );
            }
            DrainResult::Band(n, d, b, sl, pi, po) => {
                irr = irr.add(&vol);
                push_m(pc.clone(), pi, Rat::zero(), mk_mb(&n, &d, &b, sl, false));
                push_m(pc, po, Rat::zero(), mk_mb(&n, &d, &b, sl, true));
            }
            DrainResult::Split(_) | DrainResult::Open => {
                out.push(mk(pc, PhaseKind::Open, vol, PhaseCertKind::Open, None))
            }
        }
    }
    (vsum == *parent_density).then_some((out, irr))
}
