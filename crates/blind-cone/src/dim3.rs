//! Exact `d == 3` homogeneous cone solver over `x0, x1, x2 > 0`.
//!
//! Projectively, a pointed full-dimensional cone in `R^3_{>= 0}` is a convex 2D polygon
//! inside the standard 2-simplex. Clipping by each strict halfspace `h · x > 0` is an
//! `O(|V|)` cyclic Sutherland–Hodgman pass with zero adjacency matrix overhead.

use num_bigint::BigInt;
use num_traits::{Signed, Zero};
use smallvec::SmallVec;

use crate::arith::{checked_combine_pos_i128, checked_dot_i128, combine_pos_big, dot_big};
use crate::SignPossibilities;

/// Solve `d == 3` strict homogeneous inequalities `h · x > 0` and query `delta`.
/// Returns `None` on `i128` overflow (caller falls back to `solve_dim3_big`).
pub fn solve_dim3_i128(strict_gt: &[[i128; 3]], delta: [i128; 3]) -> Option<SignPossibilities> {
    let mut poly: SmallVec<[[i128; 3]; 16]> = SmallVec::new();
    poly.push([1, 0, 0]);
    poly.push([0, 1, 0]);
    poly.push([0, 0, 1]);

    let mut signs: SmallVec<[i128; 16]> = SmallVec::new();
    let mut next: SmallVec<[[i128; 3]; 16]> = SmallVec::new();

    for h in strict_gt {
        signs.clear();
        let mut has_pos = false;
        let mut has_neg = false;
        for v in &poly {
            let s = checked_dot_i128(h, v)?;
            if s > 0 {
                has_pos = true;
            } else if s < 0 {
                has_neg = true;
            }
            signs.push(s);
        }
        if !has_pos {
            return Some(SignPossibilities::EMPTY);
        }
        if !has_neg {
            continue;
        }
        next.clear();
        let m = poly.len();
        for i in 0..m {
            let j = if i + 1 == m { 0 } else { i + 1 };
            let si = signs[i];
            let sj = signs[j];
            if si >= 0 {
                next.push(poly[i]);
            }
            if si > 0 && sj < 0 {
                let mut edge = [0i128; 3];
                let neg_sj = sj.checked_neg()?;
                checked_combine_pos_i128(si, &poly[j], neg_sj, &poly[i], &mut edge)?;
                next.push(edge);
            } else if si < 0 && sj > 0 {
                let mut edge = [0i128; 3];
                let neg_si = si.checked_neg()?;
                checked_combine_pos_i128(sj, &poly[i], neg_si, &poly[j], &mut edge)?;
                next.push(edge);
            }
        }
        std::mem::swap(&mut poly, &mut next);
        debug_assert!(poly.len() >= 3);
    }

    let mut has_pos = false;
    let mut has_neg = false;
    for v in &poly {
        let s = checked_dot_i128(&delta, v)?;
        if s > 0 {
            has_pos = true;
        } else if s < 0 {
            has_neg = true;
        }
        if has_pos && has_neg {
            return Some(SignPossibilities::ALL);
        }
    }
    Some(match (has_neg, has_pos) {
        (true, true) => SignPossibilities::ALL,
        (true, false) => SignPossibilities::ONLY_LT,
        (false, true) => SignPossibilities::ONLY_GT,
        (false, false) => SignPossibilities::ONLY_EQ,
    })
}

/// Exact `BigInt` fallback for `d == 3`.
pub fn solve_dim3_big(strict_gt: &[[BigInt; 3]], delta: &[BigInt; 3]) -> SignPossibilities {
    let z = BigInt::zero();
    let o = BigInt::from(1u8);
    let mut poly: Vec<[BigInt; 3]> = vec![
        [o.clone(), z.clone(), z.clone()],
        [z.clone(), o.clone(), z.clone()],
        [z.clone(), z, o],
    ];

    for h in strict_gt {
        let mut signs: Vec<BigInt> = Vec::with_capacity(poly.len());
        let mut has_pos = false;
        let mut has_neg = false;
        for v in &poly {
            let s = dot_big(h, v);
            if s.is_positive() {
                has_pos = true;
            } else if s.is_negative() {
                has_neg = true;
            }
            signs.push(s);
        }
        if !has_pos {
            return SignPossibilities::EMPTY;
        }
        if !has_neg {
            continue;
        }
        let m = poly.len();
        let mut next: Vec<[BigInt; 3]> = Vec::with_capacity(m + 2);
        for i in 0..m {
            let j = if i + 1 == m { 0 } else { i + 1 };
            let si = &signs[i];
            let sj = &signs[j];
            if !si.is_negative() {
                next.push(poly[i].clone());
            }
            if si.is_positive() && sj.is_negative() {
                let neg_sj = -sj;
                let v = combine_pos_big(si, &poly[j], &neg_sj, &poly[i]);
                next.push([v[0].clone(), v[1].clone(), v[2].clone()]);
            } else if si.is_negative() && sj.is_positive() {
                let neg_si = -si;
                let v = combine_pos_big(sj, &poly[i], &neg_si, &poly[j]);
                next.push([v[0].clone(), v[1].clone(), v[2].clone()]);
            }
        }
        poly = next;
    }

    let mut has_pos = false;
    let mut has_neg = false;
    for v in &poly {
        let s = dot_big(delta, v);
        if s.is_positive() {
            has_pos = true;
        } else if s.is_negative() {
            has_neg = true;
        }
        if has_pos && has_neg {
            return SignPossibilities::ALL;
        }
    }
    match (has_neg, has_pos) {
        (true, true) => SignPossibilities::ALL,
        (true, false) => SignPossibilities::ONLY_LT,
        (false, true) => SignPossibilities::ONLY_GT,
        (false, false) => SignPossibilities::ONLY_EQ,
    }
}
