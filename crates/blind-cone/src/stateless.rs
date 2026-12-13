//! Stateless layered homogeneous sign resolver over `x ∈ R^n_{> 0}`.

use num_bigint::BigInt;
use num_traits::{Signed, Zero};
use smallvec::SmallVec;

use crate::arith::proportional_sign_i128;
use crate::dd::{DdAbort, DdConeBig, DdConeI128};
use crate::dim2::{solve_dim2_big, solve_dim2_i128};
use crate::dim3::{solve_dim3_big, solve_dim3_i128};
use crate::eq_reduce::{reduce_equalities, try_reduce_single_eq_i128, EqReduction};
use crate::simplex::query_sign_simplex_big;
use crate::{Branch, DeltaSign, PathConstraint, ResolveOptions, SignPossibilities};

/// Trivial sign of `v · x` over `x ∈ R^n_{> 0}` (`None` if mixed signs).
#[inline]
pub(crate) fn trivial_sign_i128(v: &[i128]) -> Option<Branch> {
    let mut has_pos = false;
    let mut has_neg = false;
    for &x in v {
        if x > 0 {
            has_pos = true;
            if has_neg {
                return None;
            }
        } else if x < 0 {
            has_neg = true;
            if has_pos {
                return None;
            }
        }
    }
    Some(match (has_neg, has_pos) {
        (false, false) => Branch::Eq,
        (true, false) => Branch::Lt,
        (false, true) => Branch::Gt,
        (true, true) => unreachable!(),
    })
}

#[inline]
pub(crate) fn trivial_sign_big(v: &[BigInt]) -> Option<Branch> {
    let mut has_pos = false;
    let mut has_neg = false;
    for x in v {
        if x.is_positive() {
            has_pos = true;
            if has_neg {
                return None;
            }
        } else if x.is_negative() {
            has_neg = true;
            if has_pos {
                return None;
            }
        }
    }
    Some(match (has_neg, has_pos) {
        (false, false) => Branch::Eq,
        (true, false) => Branch::Lt,
        (false, true) => Branch::Gt,
        (true, true) => unreachable!(),
    })
}

/// Solve a reduced system with NO equalities (`strict_gt`: `h · y > 0` over `y > 0`) in `i128`
/// using stack-backed `SmallVec` rows (zero heap allocations for typical dimensions).
fn solve_strict_i128_sv(
    dim: usize,
    strict_gt: &[SmallVec<[i128; 8]>],
    delta: &[i128],
    max_rays: usize,
) -> SignPossibilities {
    if dim == 0 {
        return SignPossibilities::EMPTY;
    }

    if dim == 1 {
        for h in strict_gt {
            if h[0] <= 0 {
                return SignPossibilities::EMPTY;
            }
        }
        return match delta[0].cmp(&0) {
            std::cmp::Ordering::Less => SignPossibilities::ONLY_LT,
            std::cmp::Ordering::Equal => SignPossibilities::ONLY_EQ,
            std::cmp::Ordering::Greater => SignPossibilities::ONLY_GT,
        };
    }

    if dim == 2 {
        let mut h2: SmallVec<[[i128; 2]; 24]> = SmallVec::with_capacity(strict_gt.len());
        for h in strict_gt {
            h2.push([h[0], h[1]]);
        }
        if let Some(res) = solve_dim2_i128(&h2, [delta[0], delta[1]]) {
            return res;
        }
        let h2_big: Vec<[BigInt; 2]> = strict_gt
            .iter()
            .map(|h| [BigInt::from(h[0]), BigInt::from(h[1])])
            .collect();
        let d2_big = [BigInt::from(delta[0]), BigInt::from(delta[1])];
        return solve_dim2_big(&h2_big, &d2_big);
    }

    if dim == 3 {
        let mut h3: SmallVec<[[i128; 3]; 24]> = SmallVec::with_capacity(strict_gt.len());
        for h in strict_gt {
            h3.push([h[0], h[1], h[2]]);
        }
        if let Some(res) = solve_dim3_i128(&h3, [delta[0], delta[1], delta[2]]) {
            return res;
        }
        let h3_big: Vec<[BigInt; 3]> = strict_gt
            .iter()
            .map(|h| [BigInt::from(h[0]), BigInt::from(h[1]), BigInt::from(h[2])])
            .collect();
        let d3_big = [
            BigInt::from(delta[0]),
            BigInt::from(delta[1]),
            BigInt::from(delta[2]),
        ];
        return solve_dim3_big(&h3_big, &d3_big);
    }

    let mut cone = DdConeI128::positive_orthant(dim);
    let mut overflow_at: Option<usize> = None;
    let mut ray_limit_hit = false;

    for (idx, h) in strict_gt.iter().enumerate() {
        match cone.intersect_in_place(h, Branch::Gt, max_rays) {
            Ok(()) => {
                if cone.is_empty() {
                    return SignPossibilities::EMPTY;
                }
            }
            Err(DdAbort::Overflow) => {
                overflow_at = Some(idx);
                break;
            }
            Err(DdAbort::RayLimitExceeded) => {
                ray_limit_hit = true;
                break;
            }
        }
    }

    if !ray_limit_hit && overflow_at.is_none() {
        match cone.query_sign(delta) {
            Ok(res) => return res,
            Err(DdAbort::Overflow) => overflow_at = Some(strict_gt.len()),
            Err(DdAbort::RayLimitExceeded) => ray_limit_hit = true,
        }
    }

    if let Some(start_idx) = overflow_at {
        let mut big_cone = cone.to_big();
        for h in &strict_gt[start_idx..] {
            let hb: Vec<BigInt> = h.iter().map(|&v| BigInt::from(v)).collect();
            match big_cone.intersect_in_place(&hb, Branch::Gt, max_rays) {
                Ok(()) => {
                    if big_cone.is_empty() {
                        return SignPossibilities::EMPTY;
                    }
                }
                Err(DdAbort::RayLimitExceeded) | Err(DdAbort::Overflow) => {
                    ray_limit_hit = true;
                    break;
                }
            }
        }
        if !ray_limit_hit {
            let db: Vec<BigInt> = delta.iter().map(|&v| BigInt::from(v)).collect();
            return big_cone.query_sign(&db);
        }
    }

    let gt_big: Vec<Vec<BigInt>> = strict_gt
        .iter()
        .map(|h| h.iter().map(|&v| BigInt::from(v)).collect())
        .collect();
    let d_big: Vec<BigInt> = delta.iter().map(|&v| BigInt::from(v)).collect();
    query_sign_simplex_big(dim, &[], &gt_big, &d_big)
}

fn solve_strict_i128(
    dim: usize,
    strict_gt: &[Vec<i128>],
    delta: &[i128],
    max_rays: usize,
) -> SignPossibilities {
    let sv: SmallVec<[SmallVec<[i128; 8]>; 24]> =
        strict_gt.iter().map(|r| SmallVec::from_slice(r)).collect();
    solve_strict_i128_sv(dim, &sv, delta, max_rays)
}

/// Solve a reduced system with NO equalities in `BigInt`.
fn solve_strict_big(
    dim: usize,
    strict_gt: &[Vec<BigInt>],
    delta: &[BigInt],
    max_rays: usize,
) -> SignPossibilities {
    if dim == 0 {
        return SignPossibilities::EMPTY;
    }
    if dim == 1 {
        for h in strict_gt {
            if !h[0].is_positive() {
                return SignPossibilities::EMPTY;
            }
        }
        return if delta[0].is_negative() {
            SignPossibilities::ONLY_LT
        } else if delta[0].is_positive() {
            SignPossibilities::ONLY_GT
        } else {
            SignPossibilities::ONLY_EQ
        };
    }
    if dim == 2 {
        let h2: Vec<[BigInt; 2]> = strict_gt
            .iter()
            .map(|h| [h[0].clone(), h[1].clone()])
            .collect();
        return solve_dim2_big(&h2, &[delta[0].clone(), delta[1].clone()]);
    }
    if dim == 3 {
        let h3: Vec<[BigInt; 3]> = strict_gt
            .iter()
            .map(|h| [h[0].clone(), h[1].clone(), h[2].clone()])
            .collect();
        return solve_dim3_big(&h3, &[delta[0].clone(), delta[1].clone(), delta[2].clone()]);
    }

    let mut cone = DdConeBig::positive_orthant(dim);
    for h in strict_gt {
        match cone.intersect_in_place(h, Branch::Gt, max_rays) {
            Ok(()) => {
                if cone.is_empty() {
                    return SignPossibilities::EMPTY;
                }
            }
            Err(_) => {
                return query_sign_simplex_big(dim, &[], strict_gt, delta);
            }
        }
    }
    cone.query_sign(delta)
}

/// Solve a single projected connected component directly from `(vars, rows)` with zero heap Vec-of-Vecs!
fn solve_projected_component(
    vars: &[usize],
    rows: &[usize],
    path: &[PathConstraint<'_>],
    delta_full: &[i128],
    assume_feasible: bool,
    max_rays: usize,
) -> SignPossibilities {
    let dim = vars.len();
    if dim == 0 {
        return SignPossibilities::EMPTY;
    }

    let mut delta: SmallVec<[i128; 8]> = SmallVec::with_capacity(dim);
    for &vi in vars {
        delta.push(delta_full[vi]);
    }

    if rows.is_empty() {
        return match trivial_sign_i128(&delta) {
            Some(Branch::Lt) => SignPossibilities::ONLY_LT,
            Some(Branch::Eq) => SignPossibilities::ONLY_EQ,
            Some(Branch::Gt) => SignPossibilities::ONLY_GT,
            None => SignPossibilities::ALL,
        };
    }

    if dim == 2 && rows.iter().all(|&ri| path[ri].branch != Branch::Eq) {
        let (v0, v1) = (vars[0], vars[1]);
        let mut h2: SmallVec<[[i128; 2]; 24]> = SmallVec::with_capacity(rows.len());
        let mut ok = true;
        for &ri in rows {
            let c = path[ri];
            let (a, b) = (c.delta[v0], c.delta[v1]);
            if c.branch == Branch::Gt {
                h2.push([a, b]);
            } else if let (Some(na), Some(nb)) = (a.checked_neg(), b.checked_neg()) {
                h2.push([na, nb]);
            } else {
                ok = false;
                break;
            }
        }
        if ok {
            if let Some(res) = solve_dim2_i128(&h2, [delta[0], delta[1]]) {
                return res;
            }
        }
    }

    if dim == 3 && rows.iter().all(|&ri| path[ri].branch != Branch::Eq) {
        let (v0, v1, v2) = (vars[0], vars[1], vars[2]);
        let mut h3: SmallVec<[[i128; 3]; 24]> = SmallVec::with_capacity(rows.len());
        let mut ok = true;
        for &ri in rows {
            let c = path[ri];
            let (a, b, e) = (c.delta[v0], c.delta[v1], c.delta[v2]);
            if c.branch == Branch::Gt {
                h3.push([a, b, e]);
            } else if let (Some(na), Some(nb), Some(ne)) =
                (a.checked_neg(), b.checked_neg(), e.checked_neg())
            {
                h3.push([na, nb, ne]);
            } else {
                ok = false;
                break;
            }
        }
        if ok {
            if let Some(res) = solve_dim3_i128(&h3, [delta[0], delta[1], delta[2]]) {
                return res;
            }
        }
    }

    let mut eq_rows: SmallVec<[SmallVec<[i128; 8]>; 4]> = SmallVec::new();
    let mut strict_gt: SmallVec<[SmallVec<[i128; 8]>; 24]> = SmallVec::new();
    let mut needs_big_gt = false;

    for &ri in rows {
        let c = path[ri];
        let mut d: SmallVec<[i128; 8]> = SmallVec::with_capacity(dim);
        for &vi in vars {
            d.push(c.delta[vi]);
        }
        match c.branch {
            Branch::Eq => match trivial_sign_i128(&d) {
                Some(Branch::Eq) => continue,
                Some(Branch::Lt) | Some(Branch::Gt) => return SignPossibilities::EMPTY,
                None => eq_rows.push(d),
            },
            Branch::Gt => match trivial_sign_i128(&d) {
                Some(Branch::Gt) => continue,
                Some(Branch::Lt) | Some(Branch::Eq) => return SignPossibilities::EMPTY,
                None => strict_gt.push(d),
            },
            Branch::Lt => match trivial_sign_i128(&d) {
                Some(Branch::Lt) => continue,
                Some(Branch::Gt) | Some(Branch::Eq) => return SignPossibilities::EMPTY,
                None => {
                    for x in &mut d {
                        if let Some(nx) = x.checked_neg() {
                            *x = nx;
                        } else {
                            needs_big_gt = true;
                            break;
                        }
                    }
                    if !needs_big_gt {
                        strict_gt.push(d);
                    }
                }
            },
        }
    }

    if needs_big_gt {
        let eq_big: Vec<Vec<BigInt>> = rows
            .iter()
            .filter(|&&ri| path[ri].branch == Branch::Eq)
            .map(|&ri| {
                vars.iter()
                    .map(|&vi| BigInt::from(path[ri].delta[vi]))
                    .collect()
            })
            .collect();
        let gt_big: Vec<Vec<BigInt>> = rows
            .iter()
            .filter(|&&ri| path[ri].branch != Branch::Eq)
            .map(|&ri| {
                let c = path[ri];
                if c.branch == Branch::Gt {
                    vars.iter().map(|&vi| BigInt::from(c.delta[vi])).collect()
                } else {
                    vars.iter().map(|&vi| -BigInt::from(c.delta[vi])).collect()
                }
            })
            .collect();
        let d_big: Vec<BigInt> = delta.iter().map(|&v| BigInt::from(v)).collect();
        return query_sign_simplex_big(dim, &eq_big, &gt_big, &d_big);
    }

    if !eq_rows.is_empty() {
        if eq_rows.len() == 1 {
            if let Some(res) = try_reduce_single_eq_i128(dim, &eq_rows[0], &strict_gt, &delta) {
                let Some(red) = res else {
                    return SignPossibilities::EMPTY;
                };
                let (rdim, rgt, rdelta) = (red.dim, red.strict_gt, red.delta);
                if let Some(triv) = trivial_sign_i128(&rdelta) {
                    if assume_feasible || rgt.is_empty() {
                        return match triv {
                            Branch::Lt => SignPossibilities::ONLY_LT,
                            Branch::Eq => SignPossibilities::ONLY_EQ,
                            Branch::Gt => SignPossibilities::ONLY_GT,
                        };
                    }
                    let zero_d: SmallVec<[i128; 8]> = SmallVec::from_elem(0, rdim);
                    let feas = !solve_strict_i128_sv(rdim, &rgt, &zero_d, max_rays).is_empty();
                    return if feas {
                        match triv {
                            Branch::Lt => SignPossibilities::ONLY_LT,
                            Branch::Eq => SignPossibilities::ONLY_EQ,
                            Branch::Gt => SignPossibilities::ONLY_GT,
                        }
                    } else {
                        SignPossibilities::EMPTY
                    };
                }
                return solve_strict_i128_sv(rdim, &rgt, &rdelta, max_rays);
            }
        }

        let eq_vecs: Vec<Vec<i128>> = eq_rows.iter().map(|r| r.to_vec()).collect();
        let gt_vecs: Vec<Vec<i128>> = strict_gt.iter().map(|r| r.to_vec()).collect();
        return match reduce_equalities(dim, &eq_vecs, &gt_vecs, &delta) {
            EqReduction::Infeasible => SignPossibilities::EMPTY,
            EqReduction::ReducedI128 {
                dim: rdim,
                strict_gt: rgt,
                delta: rdelta,
            } => {
                if let Some(triv) = trivial_sign_i128(&rdelta) {
                    if assume_feasible || rgt.is_empty() {
                        return match triv {
                            Branch::Lt => SignPossibilities::ONLY_LT,
                            Branch::Eq => SignPossibilities::ONLY_EQ,
                            Branch::Gt => SignPossibilities::ONLY_GT,
                        };
                    }
                    let feas = !solve_strict_i128(rdim, &rgt, &vec![0; rdim], max_rays).is_empty();
                    return if feas {
                        match triv {
                            Branch::Lt => SignPossibilities::ONLY_LT,
                            Branch::Eq => SignPossibilities::ONLY_EQ,
                            Branch::Gt => SignPossibilities::ONLY_GT,
                        }
                    } else {
                        SignPossibilities::EMPTY
                    };
                }
                solve_strict_i128(rdim, &rgt, &rdelta, max_rays)
            }
            EqReduction::ReducedBig {
                dim: rdim,
                strict_gt: rgt,
                delta: rdelta,
            } => {
                if let Some(triv) = trivial_sign_big(&rdelta) {
                    if assume_feasible || rgt.is_empty() {
                        return match triv {
                            Branch::Lt => SignPossibilities::ONLY_LT,
                            Branch::Eq => SignPossibilities::ONLY_EQ,
                            Branch::Gt => SignPossibilities::ONLY_GT,
                        };
                    }
                    let zero_d = vec![BigInt::zero(); rdim];
                    let feas = !solve_strict_big(rdim, &rgt, &zero_d, max_rays).is_empty();
                    return if feas {
                        match triv {
                            Branch::Lt => SignPossibilities::ONLY_LT,
                            Branch::Eq => SignPossibilities::ONLY_EQ,
                            Branch::Gt => SignPossibilities::ONLY_GT,
                        }
                    } else {
                        SignPossibilities::EMPTY
                    };
                }
                solve_strict_big(rdim, &rgt, &rdelta, max_rays)
            }
        };
    }

    if let Some(triv) = trivial_sign_i128(&delta) {
        if assume_feasible || strict_gt.is_empty() {
            return match triv {
                Branch::Lt => SignPossibilities::ONLY_LT,
                Branch::Eq => SignPossibilities::ONLY_EQ,
                Branch::Gt => SignPossibilities::ONLY_GT,
            };
        }
    }

    solve_strict_i128_sv(dim, &strict_gt, &delta, max_rays)
}

/// Extract connected component of variables & constraints starting from `used_mask` (`n <= 128`).
fn collect_component_small(
    n: usize,
    mut used_mask: u128,
    path: &[PathConstraint<'_>],
    consumed: &mut [bool],
) -> (SmallVec<[usize; 16]>, SmallVec<[usize; 32]>) {
    let mut row_masks: SmallVec<[u128; 32]> = SmallVec::with_capacity(path.len());
    for c in path {
        let mut m = 0u128;
        for (i, &v) in c.delta.iter().enumerate() {
            if v != 0 {
                m |= 1u128 << i;
            }
        }
        row_masks.push(m);
    }

    let mut chosen_rows: SmallVec<[usize; 32]> = SmallVec::new();
    let mut changed = true;
    while changed {
        changed = false;
        for (idx, &rm) in row_masks.iter().enumerate() {
            if consumed[idx] {
                continue;
            }
            if (rm & used_mask) != 0 {
                consumed[idx] = true;
                chosen_rows.push(idx);
                if (rm & !used_mask) != 0 {
                    used_mask |= rm;
                    changed = true;
                }
            }
        }
    }

    let mut vars: SmallVec<[usize; 16]> = SmallVec::new();
    let mut bits = used_mask;
    while bits != 0 {
        let tz = bits.trailing_zeros() as usize;
        if tz < n {
            vars.push(tz);
        }
        bits &= bits - 1;
    }
    (vars, chosen_rows)
}

/// Generic connected-component collector for arbitrary `n > 128`.
fn collect_component_large(
    n: usize,
    mut used: Vec<bool>,
    path: &[PathConstraint<'_>],
    consumed: &mut [bool],
) -> (Vec<usize>, Vec<usize>) {
    let mut chosen_rows = Vec::new();
    let mut changed = true;
    while changed {
        changed = false;
        for (idx, c) in path.iter().enumerate() {
            if consumed[idx] {
                continue;
            }
            let touches = c.delta.iter().enumerate().any(|(i, &v)| v != 0 && used[i]);
            if touches {
                consumed[idx] = true;
                chosen_rows.push(idx);
                for (i, &v) in c.delta.iter().enumerate() {
                    if v != 0 && !used[i] {
                        used[i] = true;
                        changed = true;
                    }
                }
            }
        }
    }
    let vars: Vec<usize> = (0..n).filter(|&i| used[i]).collect();
    (vars, chosen_rows)
}

/// Check exact strict feasibility of a homogeneous `path` over `x ∈ R^n_{> 0}`.
pub fn path_is_feasible(dim: usize, path: &[PathConstraint<'_>], max_rays: usize) -> bool {
    if dim == 0 {
        return false;
    }
    if path.is_empty() {
        return true;
    }
    let mut consumed = vec![false; path.len()];
    for start_idx in 0..path.len() {
        if consumed[start_idx] {
            continue;
        }
        let c0 = path[start_idx];
        if c0.delta.iter().all(|&v| v == 0) {
            consumed[start_idx] = true;
            if c0.branch != Branch::Eq {
                return false;
            }
            continue;
        }
        let (vars, rows): (Vec<usize>, Vec<usize>) = if dim <= 128 {
            let mut seed = 0u128;
            for (i, &v) in c0.delta.iter().enumerate() {
                if v != 0 {
                    seed |= 1u128 << i;
                }
            }
            let (v, r) = collect_component_small(dim, seed, path, &mut consumed);
            (v.into_vec(), r.into_vec())
        } else {
            let mut seed = vec![false; dim];
            for (i, &v) in c0.delta.iter().enumerate() {
                if v != 0 {
                    seed[i] = true;
                }
            }
            collect_component_large(dim, seed, path, &mut consumed)
        };
        let zero_full = vec![0i128; dim];
        if solve_projected_component(&vars, &rows, path, &zero_full, false, max_rays).is_empty() {
            return false;
        }
    }
    true
}

/// Exact stateless query for `(can_lt, can_eq, can_gt)` of `delta · x` given `path` over `x > 0`.
pub fn query_sign_possibilities(
    delta: &[i128],
    path: &[PathConstraint<'_>],
    options: ResolveOptions,
) -> SignPossibilities {
    let n = delta.len();
    if n == 0 {
        return SignPossibilities::EMPTY;
    }

    if path.is_empty() {
        return match trivial_sign_i128(delta) {
            Some(Branch::Lt) => SignPossibilities::ONLY_LT,
            Some(Branch::Eq) => SignPossibilities::ONLY_EQ,
            Some(Branch::Gt) => SignPossibilities::ONLY_GT,
            None => SignPossibilities::ALL,
        };
    }

    if options.assume_path_feasible {
        if let Some(triv) = trivial_sign_i128(delta) {
            return match triv {
                Branch::Lt => SignPossibilities::ONLY_LT,
                Branch::Eq => SignPossibilities::ONLY_EQ,
                Branch::Gt => SignPossibilities::ONLY_GT,
            };
        }

        for c in path.iter().rev() {
            if let Some(flipped) = proportional_sign_i128(delta, c.delta) {
                let effective = if flipped { c.branch.flip() } else { c.branch };
                return match effective {
                    Branch::Lt => SignPossibilities::ONLY_LT,
                    Branch::Eq => SignPossibilities::ONLY_EQ,
                    Branch::Gt => SignPossibilities::ONLY_GT,
                };
            }
        }
    }

    let mut consumed: SmallVec<[bool; 32]> = SmallVec::from_elem(false, path.len());
    let (vars_sv, rows_sv): (SmallVec<[usize; 16]>, SmallVec<[usize; 32]>) = if n <= 128 {
        let mut seed = 0u128;
        for (i, &v) in delta.iter().enumerate() {
            if v != 0 {
                seed |= 1u128 << i;
            }
        }
        collect_component_small(n, seed, path, &mut consumed)
    } else {
        let mut seed = vec![false; n];
        for (i, &v) in delta.iter().enumerate() {
            if v != 0 {
                seed[i] = true;
            }
        }
        let (v, r) = collect_component_large(n, seed, path, &mut consumed);
        (SmallVec::from_vec(v), SmallVec::from_vec(r))
    };

    if !options.assume_path_feasible {
        let mut zero_full: SmallVec<[i128; 16]> = SmallVec::from_elem(0, n);
        if zero_full.len() < n {
            zero_full.resize(n, 0);
        }
        for idx in 0..path.len() {
            if consumed[idx] {
                continue;
            }
            let c0 = path[idx];
            if c0.delta.iter().all(|&v| v == 0) {
                consumed[idx] = true;
                if c0.branch != Branch::Eq {
                    return SignPossibilities::EMPTY;
                }
                continue;
            }
            let (ovars, orows): (SmallVec<[usize; 16]>, SmallVec<[usize; 32]>) = if n <= 128 {
                let mut seed = 0u128;
                for (i, &v) in c0.delta.iter().enumerate() {
                    if v != 0 {
                        seed |= 1u128 << i;
                    }
                }
                collect_component_small(n, seed, path, &mut consumed)
            } else {
                let mut seed = vec![false; n];
                for (i, &v) in c0.delta.iter().enumerate() {
                    if v != 0 {
                        seed[i] = true;
                    }
                }
                let (v, r) = collect_component_large(n, seed, path, &mut consumed);
                (SmallVec::from_vec(v), SmallVec::from_vec(r))
            };
            if solve_projected_component(&ovars, &orows, path, &zero_full, false, options.max_rays)
                .is_empty()
            {
                return SignPossibilities::EMPTY;
            }
        }
    }

    if vars_sv.is_empty() {
        return SignPossibilities::ONLY_EQ;
    }

    if rows_sv.is_empty() {
        return match trivial_sign_i128(delta) {
            Some(Branch::Lt) => SignPossibilities::ONLY_LT,
            Some(Branch::Eq) => SignPossibilities::ONLY_EQ,
            Some(Branch::Gt) => SignPossibilities::ONLY_GT,
            None => SignPossibilities::ALL,
        };
    }

    solve_projected_component(
        &vars_sv,
        &rows_sv,
        path,
        delta,
        options.assume_path_feasible,
        options.max_rays,
    )
}

/// Drop-in replacement for `legacy_pid_system.analyze._delta_sign(delta_key, path)`.
#[inline]
pub fn resolve_delta_sign(
    delta: &[i128],
    path: &[PathConstraint<'_>],
    options: ResolveOptions,
) -> DeltaSign {
    let poss = query_sign_possibilities(delta, path, options);
    if poss.is_empty() {
        DeltaSign::InfeasiblePath
    } else if let Some(b) = poss.forced_branch() {
        DeltaSign::Forced(b)
    } else {
        DeltaSign::Unforced
    }
}
