//! Exact homogeneous mixed strict/non-strict cone feasibility, 6-way sign classification,
//! and incremental stateful `MixedCone` over `x ∈ R^k_{>= 0}`.
//!
//! 4 layered exact fast paths before general DD (`i128 -> BigInt -> Bland Simplex`):
//! - Layer a: Fixed-point zero/pos tightening + connected-component variable projection (`u64`/`u128`).
//! - Layer b: Exact equality detection (`h >= 0` & `-h >= 0`) & `i128` subspace elimination.
//! - Layer c: Exact `dim == 1` scalar & `dim == 2` projective slope interval (`< 20 ns`).
//! - Layer d: Exact `dim == 3` 2-simplex mixed polygon clipper (`O(|V|)` per cut, zero heap).

mod cone;
mod dd;
mod fast;

use num_bigint::BigInt;
use num_traits::Zero;
use smallvec::SmallVec;

use crate::arith::{gcd_u128, proportional_sign_i128};
use crate::dd::DdAbort;
use crate::DEFAULT_MAX_RAYS;

pub use cone::MixedCone;
pub use dd::is_mixed_feasible_simplex_big;
use dd::{classify_mixed_simplex_big, MixedDdI128};
use fast::{MixedDim1, MixedDim2I128, MixedPoly3I128, Poly3Abort};

/// 6-way exact sign classification matching `blind_core::l0::cone_algebra::Sign`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MixedSign {
    Zero,
    Pos,
    NonNeg,
    Neg,
    NonPos,
    Unknown,
}

impl MixedSign {
    /// Exact Minkowski sum of 1D homogeneous cone ranges across independent connected components.
    #[inline]
    pub const fn add(self, rhs: Self) -> Self {
        use MixedSign::{Neg, NonNeg, NonPos, Pos, Unknown, Zero};
        match (self, rhs) {
            (Zero, x) | (x, Zero) => x,
            (Pos, Pos | NonNeg) | (NonNeg, Pos) => Pos,
            (NonNeg, NonNeg) => NonNeg,
            (Neg, Neg | NonPos) | (NonPos, Neg) => Neg,
            (NonPos, NonPos) => NonPos,
            _ => Unknown,
        }
    }
}

/// Exact feasibility of a mixed cone.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MixedFeas {
    Sat,
    Unsat,
}

struct MixedProjection {
    active: SmallVec<[usize; 8]>,
    pos_flags: SmallVec<[bool; 8]>,
    ineqs: SmallVec<[(SmallVec<[i128; 8]>, bool); 24]>,
}

/// Fixed-point zero/pos tightening and projection onto active (non-zero) variables.
fn project_mixed(
    k: usize,
    zero_mask: u64,
    pos_mask: u64,
    ineqs: &[(&[i128], bool)],
) -> Option<MixedProjection> {
    let valid_mask = if k >= 64 { u64::MAX } else { (1u64 << k) - 1 };
    let zm = zero_mask & valid_mask;
    let pm = pos_mask & valid_mask;
    if (zm & pm) != 0 {
        return None;
    }

    let mut is_zero: SmallVec<[bool; 16]> = SmallVec::with_capacity(k);
    let mut is_pos: SmallVec<[bool; 16]> = SmallVec::with_capacity(k);
    for i in 0..k {
        is_zero.push(i < 64 && ((zm >> i) & 1 != 0));
        is_pos.push(i < 64 && ((pm >> i) & 1 != 0));
    }

    let mut row_dead: SmallVec<[bool; 32]> = SmallVec::from_elem(false, ineqs.len());
    loop {
        let mut changed = false;
        for (ri, &(row, strict)) in ineqs.iter().enumerate() {
            if row_dead[ri] {
                continue;
            }
            let mut pos_cnt = 0usize;
            let mut neg_cnt = 0usize;
            let mut last_pos = 0usize;
            for i in 0..k {
                if is_zero[i] {
                    continue;
                }
                let c = row[i];
                if c > 0 {
                    pos_cnt += 1;
                    last_pos = i;
                } else if c < 0 {
                    neg_cnt += 1;
                }
            }
            if pos_cnt == 0 {
                if strict {
                    return None;
                }
                if neg_cnt > 0 {
                    for i in 0..k {
                        if !is_zero[i] && row[i] < 0 {
                            if is_pos[i] {
                                return None;
                            }
                            is_zero[i] = true;
                            changed = true;
                        }
                    }
                }
                row_dead[ri] = true;
            } else if neg_cnt == 0 {
                if !strict {
                    row_dead[ri] = true;
                } else if pos_cnt == 1 {
                    if !is_pos[last_pos] {
                        is_pos[last_pos] = true;
                        changed = true;
                    }
                    row_dead[ri] = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    let mut active: SmallVec<[usize; 8]> = SmallVec::with_capacity(k);
    let mut pos_flags: SmallVec<[bool; 8]> = SmallVec::with_capacity(k);
    for i in 0..k {
        if !is_zero[i] {
            active.push(i);
            pos_flags.push(is_pos[i]);
        }
    }

    let mut proj_ineqs: SmallVec<[(SmallVec<[i128; 8]>, bool); 24]> =
        SmallVec::with_capacity(ineqs.len());
    for (ri, &(row, strict)) in ineqs.iter().enumerate() {
        if row_dead[ri] {
            continue;
        }
        let mut v: SmallVec<[i128; 8]> = SmallVec::with_capacity(active.len());
        for &ai in &active {
            v.push(row[ai]);
        }
        proj_ineqs.push((v, strict));
    }

    Some(MixedProjection {
        active,
        pos_flags,
        ineqs: proj_ineqs,
    })
}

/// Normalize a signed `i128` slice in place by its GCD.
#[inline]
fn normalize_signed_i128(v: &mut [i128]) {
    let mut g = 0u128;
    for &x in v.iter() {
        if x != 0 {
            g = gcd_u128(g, x.unsigned_abs());
            if g == 1 {
                return;
            }
        }
    }
    if g > 1 {
        let gi = g as i128;
        for x in v.iter_mut() {
            *x /= gi;
        }
    }
}

/// Eliminate a single detected equality `eq · x == 0` in `i128` for mixed cones.
/// Returns `None` on `i128` overflow, `Some(None)` if infeasible, `Some(Some(..))` on success.
#[allow(clippy::type_complexity)]
fn try_elim_mixed_eq_i128(
    pos_flags: &[bool],
    ineqs: &[(SmallVec<[i128; 8]>, bool)],
    eq_row: &[i128],
    skip_a: usize,
    skip_b: usize,
    opt_expr: Option<&[i128]>,
) -> Option<
    Option<(
        SmallVec<[bool; 8]>,
        SmallVec<[(SmallVec<[i128; 8]>, bool); 24]>,
        Option<SmallVec<[i128; 8]>>,
    )>,
> {
    let dim = pos_flags.len();
    // Pick pivot preferring |a_p| == 1 to avoid coefficient blowup.
    let p = eq_row
        .iter()
        .enumerate()
        .find(|(_, &v)| v == 1 || v == -1)
        .or_else(|| eq_row.iter().enumerate().find(|(_, &v)| v != 0))?
        .0;
    let raw_ap = eq_row[p];
    let flip = raw_ap < 0;
    let ap = if flip { raw_ap.checked_neg()? } else { raw_ap };
    let new_dim = dim - 1;

    // a_p * x_p = sum_{j != p} b_raw[j] * y_j
    let mut b_raw: SmallVec<[i128; 8]> = SmallVec::with_capacity(new_dim);
    let mut new_pos: SmallVec<[bool; 8]> = SmallVec::with_capacity(new_dim);
    for (i, &raw_v) in eq_row.iter().enumerate() {
        if i == p {
            continue;
        }
        let oriented = if flip { raw_v.checked_neg()? } else { raw_v };
        b_raw.push(oriented.checked_neg()?);
        new_pos.push(pos_flags[i]);
    }

    let mut new_ineqs: SmallVec<[(SmallVec<[i128; 8]>, bool); 24]> =
        SmallVec::with_capacity(ineqs.len());

    // Constraint for eliminated pivot coordinate x_p >= 0 (or x_p > 0 if pos_flags[p]).
    let mut b_norm = b_raw.clone();
    normalize_signed_i128(&mut b_norm);
    new_ineqs.push((b_norm, pos_flags[p]));

    let project_form = |h: &[i128]| -> Option<SmallVec<[i128; 8]>> {
        let hp = h[p];
        let mut proj: SmallVec<[i128; 8]> = SmallVec::with_capacity(new_dim);
        let mut j = 0usize;
        for (i, &hi) in h.iter().enumerate() {
            if i == p {
                continue;
            }
            let t1 = ap.checked_mul(hi)?;
            let t2 = hp.checked_mul(b_raw[j])?;
            proj.push(t1.checked_add(t2)?);
            j += 1;
        }
        normalize_signed_i128(&mut proj);
        Some(proj)
    };

    for (idx, (row, strict)) in ineqs.iter().enumerate() {
        if idx == skip_a || idx == skip_b {
            continue;
        }
        let proj = project_form(row)?;
        new_ineqs.push((proj, *strict));
    }

    let new_expr = match opt_expr {
        Some(e) => Some(project_form(e)?),
        None => None,
    };

    // Tighten any newly exposed trivial / all-non-positive rows in `new_ineqs`.
    let mut is_zero: SmallVec<[bool; 16]> = SmallVec::from_elem(false, new_dim);
    let mut row_dead: SmallVec<[bool; 32]> = SmallVec::from_elem(false, new_ineqs.len());
    loop {
        let mut changed = false;
        for (ri, (row, strict)) in new_ineqs.iter().enumerate() {
            if row_dead[ri] {
                continue;
            }
            let mut pos_cnt = 0usize;
            let mut neg_cnt = 0usize;
            let mut last_pos = 0usize;
            for i in 0..new_dim {
                if is_zero[i] {
                    continue;
                }
                let c = row[i];
                if c > 0 {
                    pos_cnt += 1;
                    last_pos = i;
                } else if c < 0 {
                    neg_cnt += 1;
                }
            }
            if pos_cnt == 0 {
                if *strict {
                    return Some(None);
                }
                if neg_cnt > 0 {
                    for i in 0..new_dim {
                        if !is_zero[i] && row[i] < 0 {
                            if new_pos[i] {
                                return Some(None);
                            }
                            is_zero[i] = true;
                            changed = true;
                        }
                    }
                }
                row_dead[ri] = true;
            } else if neg_cnt == 0 {
                if !*strict {
                    row_dead[ri] = true;
                } else if pos_cnt == 1 {
                    if !new_pos[last_pos] {
                        new_pos[last_pos] = true;
                        changed = true;
                    }
                    row_dead[ri] = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    // Compact surviving active variables.
    let mut kept_vars: SmallVec<[usize; 8]> = SmallVec::with_capacity(new_dim);
    let mut final_pos: SmallVec<[bool; 8]> = SmallVec::with_capacity(new_dim);
    for i in 0..new_dim {
        if !is_zero[i] {
            kept_vars.push(i);
            final_pos.push(new_pos[i]);
        }
    }
    let mut final_ineqs: SmallVec<[(SmallVec<[i128; 8]>, bool); 24]> =
        SmallVec::with_capacity(new_ineqs.len());
    for (ri, (row, strict)) in new_ineqs.iter().enumerate() {
        if row_dead[ri] {
            continue;
        }
        let mut v: SmallVec<[i128; 8]> = SmallVec::with_capacity(kept_vars.len());
        for &vi in &kept_vars {
            v.push(row[vi]);
        }
        final_ineqs.push((v, *strict));
    }
    let final_expr = new_expr.map(|e| kept_vars.iter().map(|&vi| e[vi]).collect());

    Some(Some((final_pos, final_ineqs, final_expr)))
}

fn build_simplex_rows(
    dim: usize,
    pos_flags: &[bool],
    ineqs: &[(SmallVec<[i128; 8]>, bool)],
) -> (Vec<Vec<BigInt>>, Vec<Vec<BigInt>>) {
    let mut ge_rows = Vec::new();
    let mut gt_rows = Vec::new();
    for (i, &p) in pos_flags.iter().enumerate() {
        if p {
            let mut u = vec![BigInt::zero(); dim];
            u[i] = BigInt::from(1u8);
            gt_rows.push(u);
        }
    }
    for (row, strict) in ineqs {
        let bv: Vec<BigInt> = row.iter().map(|&c| BigInt::from(c)).collect();
        if *strict {
            gt_rows.push(bv);
        } else {
            ge_rows.push(bv);
        }
    }
    (ge_rows, gt_rows)
}

/// Solve a single connected mixed component through Layers b -> c -> d -> DD -> Simplex.
/// Returns `None` if infeasible, `Some(sign)` if feasible (`Zero` when `opt_expr` is `None`).
fn solve_component_mixed(
    mut pos_flags: SmallVec<[bool; 8]>,
    mut ineqs: SmallVec<[(SmallVec<[i128; 8]>, bool); 24]>,
    mut opt_expr: Option<SmallVec<[i128; 8]>>,
    max_rays: usize,
) -> Option<MixedSign> {
    // Layer b: detect paired non-strict opposite inequalities (`h >= 0` & `-h >= 0`) and eliminate!
    while pos_flags.len() >= 2 && ineqs.len() >= 2 {
        let mut eq_pair: Option<(usize, usize)> = None;
        'outer: for i in 0..ineqs.len() {
            if ineqs[i].1 {
                continue;
            }
            for j in (i + 1)..ineqs.len() {
                if ineqs[j].1 {
                    continue;
                }
                if proportional_sign_i128(&ineqs[i].0, &ineqs[j].0) == Some(true) {
                    eq_pair = Some((i, j));
                    break 'outer;
                }
            }
        }
        let Some((i, j)) = eq_pair else {
            break;
        };
        let eq_row = ineqs[i].0.clone();
        match try_elim_mixed_eq_i128(&pos_flags, &ineqs, &eq_row, i, j, opt_expr.as_deref()) {
            Some(Some((np, ni, ne))) => {
                pos_flags = np;
                ineqs = ni;
                opt_expr = ne;
            }
            Some(None) => return None, // Infeasible
            None => break,             // i128 overflow -> proceed directly to DD/BigInt
        }
    }

    let dim = pos_flags.len();
    if dim == 0 {
        return if ineqs.iter().any(|&(_, st)| st) {
            None
        } else {
            Some(MixedSign::Zero)
        };
    }

    // Layer c1: exact dim == 1 scalar fast lane.
    if dim == 1 {
        let mut c = MixedDim1::new(pos_flags[0]);
        for (row, strict) in &ineqs {
            if !c.cut(row[0], *strict) {
                return None;
            }
        }
        return Some(match opt_expr {
            Some(e) => c.classify(e[0]),
            None => MixedSign::Zero,
        });
    }

    // Layer c2: exact dim == 2 projective slope interval fast lane (< 20 ns!).
    if dim == 2 {
        let mut c = MixedDim2I128::new(pos_flags[0], pos_flags[1]);
        let mut overflow_at: Option<usize> = None;
        for (idx, (row, strict)) in ineqs.iter().enumerate() {
            match c.cut(row[0], row[1], *strict) {
                Some(true) => {}
                Some(false) => return None,
                None => {
                    overflow_at = Some(idx);
                    break;
                }
            }
        }
        if overflow_at.is_none() {
            if let Some(ref e) = opt_expr {
                if let Some(sig) = c.classify(e[0], e[1]) {
                    return Some(sig);
                }
                return Some(
                    c.to_big()
                        .classify(&BigInt::from(e[0]), &BigInt::from(e[1])),
                );
            }
            return Some(MixedSign::Zero);
        }
        let mut cb = c.to_big();
        for (row, strict) in &ineqs[overflow_at.unwrap()..] {
            if !cb.cut(&BigInt::from(row[0]), &BigInt::from(row[1]), *strict) {
                return None;
            }
        }
        return Some(match opt_expr {
            Some(e) => cb.classify(&BigInt::from(e[0]), &BigInt::from(e[1])),
            None => MixedSign::Zero,
        });
    }

    // Layer d: exact dim == 3 2-simplex mixed polygon clipper!
    if dim == 3 {
        let mut poly = MixedPoly3I128::nonneg_orthant(pos_flags[0], pos_flags[1], pos_flags[2]);
        let mut abort: Option<(usize, Poly3Abort)> = None;
        for (idx, (row, strict)) in ineqs.iter().enumerate() {
            match poly.cut([row[0], row[1], row[2]], *strict) {
                Ok(true) => {}
                Ok(false) => return None,
                Err(reason) => {
                    abort = Some((idx, reason));
                    break;
                }
            }
        }
        if abort.is_none() {
            if !poly.is_feasible() {
                return None;
            }
            if let Some(ref e) = opt_expr {
                match poly.classify([e[0], e[1], e[2]]) {
                    Ok(sig) => return Some(sig),
                    Err(_) => {
                        let eb: Vec<BigInt> = e.iter().map(|&v| BigInt::from(v)).collect();
                        return Some(poly.to_dd_big().classify(&eb));
                    }
                }
            }
            return Some(MixedSign::Zero);
        }
        // Promote cleanly to MixedDdBig on overflow or >64 hyperplanes.
        let (start, _) = abort.unwrap();
        let mut big = poly.to_dd_big();
        let mut ray_limit = false;
        for (row, strict) in &ineqs[start..] {
            let hb: Vec<BigInt> = row.iter().map(|&v| BigInt::from(v)).collect();
            match big.cut(&hb, *strict, max_rays) {
                Ok(true) => {}
                Ok(false) => return None,
                Err(_) => {
                    ray_limit = true;
                    break;
                }
            }
        }
        if !ray_limit {
            if !big.is_feasible() {
                return None;
            }
            return Some(match opt_expr {
                Some(e) => {
                    let eb: Vec<BigInt> = e.iter().map(|&v| BigInt::from(v)).collect();
                    big.classify(&eb)
                }
                None => MixedSign::Zero,
            });
        }
        let (ge_rows, gt_rows) = build_simplex_rows(dim, &pos_flags, &ineqs);
        if !is_mixed_feasible_simplex_big(dim, &ge_rows, &gt_rows) {
            return None;
        }
        return Some(match opt_expr {
            Some(e) => {
                let eb: Vec<BigInt> = e.iter().map(|&v| BigInt::from(v)).collect();
                classify_mixed_simplex_big(dim, &ge_rows, &gt_rows, &eb)
            }
            None => MixedSign::Zero,
        });
    }

    // General d >= 4: MixedDdI128 -> MixedDdBig -> Bland Simplex.
    let mut cone = MixedDdI128::nonneg_orthant(dim, &pos_flags);
    let mut overflow_at: Option<usize> = None;
    let mut ray_limit = false;

    for (idx, (row, strict)) in ineqs.iter().enumerate() {
        match cone.cut(row, *strict, max_rays) {
            Ok(true) => {}
            Ok(false) => return None,
            Err(DdAbort::Overflow) => {
                overflow_at = Some(idx);
                break;
            }
            Err(DdAbort::RayLimitExceeded) => {
                ray_limit = true;
                break;
            }
        }
    }

    if !ray_limit && overflow_at.is_none() {
        if !cone.is_feasible() {
            return None;
        }
        if let Some(ref e) = opt_expr {
            match cone.classify(e) {
                Ok(s) => return Some(s),
                Err(DdAbort::Overflow) => overflow_at = Some(ineqs.len()),
                Err(DdAbort::RayLimitExceeded) => ray_limit = true,
            }
        } else {
            return Some(MixedSign::Zero);
        }
    }

    if let Some(start) = overflow_at {
        let mut big = cone.to_big();
        for (row, strict) in &ineqs[start..] {
            let hb: Vec<BigInt> = row.iter().map(|&c| BigInt::from(c)).collect();
            match big.cut(&hb, *strict, max_rays) {
                Ok(true) => {}
                Ok(false) => return None,
                Err(_) => {
                    ray_limit = true;
                    break;
                }
            }
        }
        if !ray_limit {
            if !big.is_feasible() {
                return None;
            }
            return Some(match opt_expr {
                Some(e) => {
                    let eb: Vec<BigInt> = e.iter().map(|&c| BigInt::from(c)).collect();
                    big.classify(&eb)
                }
                None => MixedSign::Zero,
            });
        }
    }

    let (ge_rows, gt_rows) = build_simplex_rows(dim, &pos_flags, &ineqs);
    if !is_mixed_feasible_simplex_big(dim, &ge_rows, &gt_rows) {
        return None;
    }
    Some(match opt_expr {
        Some(e) => {
            let eb: Vec<BigInt> = e.iter().map(|&c| BigInt::from(c)).collect();
            classify_mixed_simplex_big(dim, &ge_rows, &gt_rows, &eb)
        }
        None => MixedSign::Zero,
    })
}

/// Partition projected variables and inequalities into connected components and solve each
/// component independently (Layer a).
fn solve_decomposed_mixed(
    proj: MixedProjection,
    opt_full_expr: Option<&[i128]>,
    max_rays: usize,
) -> Option<MixedSign> {
    let dim = proj.active.len();
    let proj_e: Option<SmallVec<[i128; 8]>> =
        opt_full_expr.map(|e| proj.active.iter().map(|&ai| e[ai]).collect());

    if dim == 0 {
        return if proj.ineqs.iter().any(|&(_, st)| st) {
            None
        } else {
            Some(MixedSign::Zero)
        };
    }

    if proj.ineqs.is_empty() {
        let Some(ref pe) = proj_e else {
            return Some(MixedSign::Zero);
        };
        let mut total = MixedSign::Zero;
        for (i, &c) in pe.iter().enumerate() {
            let s = if c == 0 {
                MixedSign::Zero
            } else if c > 0 {
                if proj.pos_flags[i] {
                    MixedSign::Pos
                } else {
                    MixedSign::NonNeg
                }
            } else if proj.pos_flags[i] {
                MixedSign::Neg
            } else {
                MixedSign::NonPos
            };
            total = total.add(s);
        }
        return Some(total);
    }

    // Fast u128 bitmask connected-component decomposition for dim <= 128.
    if dim <= 128 {
        let mut row_masks: SmallVec<[u128; 24]> = SmallVec::with_capacity(proj.ineqs.len());
        let mut all_touched = 0u128;
        for (row, _) in &proj.ineqs {
            let mut m = 0u128;
            for (i, &c) in row.iter().enumerate() {
                if c != 0 {
                    m |= 1u128 << i;
                }
            }
            all_touched |= m;
            row_masks.push(m);
        }

        // Accumulate unconstrained (singleton) variables in O(dim).
        let mut total = MixedSign::Zero;
        if let Some(ref pe) = proj_e {
            for (i, &c) in pe.iter().enumerate() {
                if ((all_touched >> i) & 1) == 0 && c != 0 {
                    let s = if c > 0 {
                        if proj.pos_flags[i] {
                            MixedSign::Pos
                        } else {
                            MixedSign::NonNeg
                        }
                    } else if proj.pos_flags[i] {
                        MixedSign::Neg
                    } else {
                        MixedSign::NonPos
                    };
                    total = total.add(s);
                }
            }
        }

        let mut consumed: SmallVec<[bool; 24]> = SmallVec::from_elem(false, proj.ineqs.len());
        for start in 0..proj.ineqs.len() {
            if consumed[start] {
                continue;
            }
            consumed[start] = true;
            let mut comp_mask = row_masks[start];
            let mut comp_rows: SmallVec<[usize; 24]> = SmallVec::new();
            comp_rows.push(start);
            if comp_mask == 0 {
                if proj.ineqs[start].1 {
                    return None;
                }
                continue;
            }
            let mut changed = true;
            while changed {
                changed = false;
                for (idx, &rm) in row_masks.iter().enumerate() {
                    if !consumed[idx] && (rm & comp_mask) != 0 {
                        consumed[idx] = true;
                        comp_rows.push(idx);
                        if (rm & !comp_mask) != 0 {
                            comp_mask |= rm;
                            changed = true;
                        }
                    }
                }
            }

            let mut vars: SmallVec<[usize; 8]> = SmallVec::new();
            let mut bits = comp_mask;
            while bits != 0 {
                let tz = bits.trailing_zeros() as usize;
                vars.push(tz);
                bits &= bits - 1;
            }
            let c_pos: SmallVec<[bool; 8]> = vars.iter().map(|&vi| proj.pos_flags[vi]).collect();
            let mut c_ineqs: SmallVec<[(SmallVec<[i128; 8]>, bool); 24]> =
                SmallVec::with_capacity(comp_rows.len());
            for &ri in &comp_rows {
                let mut v: SmallVec<[i128; 8]> = SmallVec::with_capacity(vars.len());
                for &vi in &vars {
                    v.push(proj.ineqs[ri].0[vi]);
                }
                c_ineqs.push((v, proj.ineqs[ri].1));
            }
            let c_expr = proj_e.as_ref().and_then(|pe| {
                let mut ce: SmallVec<[i128; 8]> = SmallVec::with_capacity(vars.len());
                let mut any_nz = false;
                for &vi in &vars {
                    let v = pe[vi];
                    if v != 0 {
                        any_nz = true;
                    }
                    ce.push(v);
                }
                any_nz.then_some(ce)
            });

            let comp_sig = solve_component_mixed(c_pos, c_ineqs, c_expr, max_rays)?;
            total = total.add(comp_sig);
        }

        return Some(total);
    }

    // Fallback for dim > 128 without bitmask splitting.
    solve_component_mixed(proj.pos_flags, proj.ineqs, proj_e, max_rays)
}

/// Zero-copy fast path when at most 2 active variables survive `zero_mask` (`k <= 64`).
/// Returns `Some(result)` if handled directly without `project_mixed` / BFS allocation.
#[inline]
fn try_fast_small_dim(
    k: usize,
    zero_mask: u64,
    pos_mask: u64,
    ineqs: &[(&[i128], bool)],
    opt_expr: Option<&[i128]>,
) -> Option<Option<MixedSign>> {
    if k > 64 {
        return None;
    }
    let valid_mask = if k == 64 { u64::MAX } else { (1u64 << k) - 1 };
    let zm = zero_mask & valid_mask;
    let pm = pos_mask & valid_mask;
    if (zm & pm) != 0 {
        return Some(None);
    }
    let active_mask = valid_mask & !zm;
    let n_active = active_mask.count_ones();
    if n_active > 2 {
        return None;
    }
    if n_active == 0 {
        let unsat = ineqs.iter().any(|&(_, st)| st);
        return Some(if unsat { None } else { Some(MixedSign::Zero) });
    }
    if n_active == 1 {
        let v0 = active_mask.trailing_zeros() as usize;
        let mut c = MixedDim1::new(((pm >> v0) & 1) != 0);
        for &(row, strict) in ineqs {
            if !c.cut(row[v0], strict) {
                return Some(None);
            }
        }
        return Some(Some(match opt_expr {
            Some(e) => c.classify(e[v0]),
            None => MixedSign::Zero,
        }));
    }
    // n_active == 2: exact projective slope interval directly on slices (zero copies!).
    let v0 = active_mask.trailing_zeros() as usize;
    let v1 = (active_mask & (active_mask - 1)).trailing_zeros() as usize;
    let mut c = MixedDim2I128::new(((pm >> v0) & 1) != 0, ((pm >> v1) & 1) != 0);
    for &(row, strict) in ineqs {
        match c.cut(row[v0], row[v1], strict) {
            Some(true) => {}
            Some(false) => return Some(None),
            None => return None, // i128::MIN -> fall through to BigInt path
        }
    }
    if let Some(e) = opt_expr {
        let sig = c.classify(e[v0], e[v1])?;
        Some(Some(sig))
    } else {
        Some(Some(MixedSign::Zero))
    }
}

/// Exact feasibility of a homogeneous mixed cone over `x ∈ R^k_{>= 0}` (zero floats, zero false Unknown).
pub fn check_mixed_feasible(
    k: usize,
    zero_mask: u64,
    pos_mask: u64,
    ineqs: &[(&[i128], bool)],
    max_rays: usize,
) -> MixedFeas {
    if let Some(res) = try_fast_small_dim(k, zero_mask, pos_mask, ineqs, None) {
        return if res.is_some() {
            MixedFeas::Sat
        } else {
            MixedFeas::Unsat
        };
    }
    let Some(proj) = project_mixed(k, zero_mask, pos_mask, ineqs) else {
        return MixedFeas::Unsat;
    };
    if solve_decomposed_mixed(proj, None, max_rays).is_some() {
        MixedFeas::Sat
    } else {
        MixedFeas::Unsat
    }
}

/// Exact 6-way sign classification of `expr` over a feasible mixed homogeneous cone in ONE cone pass.
/// Returns `None` if the mixed cone itself is infeasible.
pub fn classify_mixed_sign(
    k: usize,
    zero_mask: u64,
    pos_mask: u64,
    ineqs: &[(&[i128], bool)],
    expr: &[i128],
    max_rays: usize,
) -> Option<MixedSign> {
    if let Some(res) = try_fast_small_dim(k, zero_mask, pos_mask, ineqs, Some(expr)) {
        return res;
    }
    let proj = project_mixed(k, zero_mask, pos_mask, ineqs)?;
    solve_decomposed_mixed(proj, Some(expr), max_rays)
}

/// Convenience helper using `DEFAULT_MAX_RAYS`.
#[inline]
pub fn check_mixed_feasible_default(
    k: usize,
    zero_mask: u64,
    pos_mask: u64,
    ineqs: &[(&[i128], bool)],
) -> MixedFeas {
    check_mixed_feasible(k, zero_mask, pos_mask, ineqs, DEFAULT_MAX_RAYS)
}

/// Convenience helper using `DEFAULT_MAX_RAYS`.
#[inline]
pub fn classify_mixed_sign_default(
    k: usize,
    zero_mask: u64,
    pos_mask: u64,
    ineqs: &[(&[i128], bool)],
    expr: &[i128],
) -> Option<MixedSign> {
    classify_mixed_sign(k, zero_mask, pos_mask, ineqs, expr, DEFAULT_MAX_RAYS)
}
