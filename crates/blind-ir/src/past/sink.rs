//! Exact constraints on the amount removed by an interacting sink.
//! A recession direction may leave the removed amount constant, so a
//! bound on that amount and a bound on the number of inputs are distinct.

use super::concrete::{EXACT_COUNT_STEP_BUDGET, SINK_PROBE_MAX_D};
use super::symbolic::{enumerate_forward_pieces, ForwardPiece, MAX_PAST_VARS};
use crate::ir::CompactOp;
use blind_bigint::Nat;
use blind_cone::mixed::{check_mixed_feasible_default, MixedFeas};

pub(super) enum SinkRayAnalysis {
    /// Equality with an untouched output fixes d. Negative d is infeasible.
    Fixed(Option<Nat>),
    /// Every valid `d` for `y + d * e_srcs` is bounded above by `max_d`.
    Bounded(u64),
    /// Some pieces have a non-zero recession direction.
    HasRecession {
        recession: Vec<ForwardPiece>,
        bounded_truncated: bool,
    },
    /// Analysis exceeded symbolic limits; use conservative concrete probing.
    Fallback { finite: bool },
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
    // A fixed nonnegative output bounds each input with a positive
    // coefficient in that row. If these rows cover every input, there
    // cannot be a nonzero recession direction. Avoid building an LP.
    let mut bounded = u64::from(piece.cone.zero_mask);
    for (v, val) in piece.vals[..width].iter().enumerate() {
        let row = &val.c[..width];
        if !srcs.contains(&(v as u32)) && row.iter().all(|&c| c >= 0) {
            for (i, &c) in row.iter().enumerate() {
                bounded |= u64::from(c > 0) << i;
            }
        }
    }
    if bounded == (1 << width) - 1 {
        return false;
    }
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

const MAX_HOM_VARS: usize = MAX_PAST_VARS + 1;

// Evaluate a query against the same homogenized constraints for both
// the prepared u64 path and arbitrary-precision inversion.
fn with_bound<T>(
    piece: &ForwardPiece,
    width: usize,
    srcs: &[u32],
    y_i128: &[i128],
    query: impl FnOnce(&dyn Fn(u64) -> bool) -> T,
) -> T {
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
        let mut r = [0i128; MAX_HOM_VARS];
        for i in 0..width {
            r[i] = i128::from(piece.vals[s0].c[i]);
        }
        r[width] = -(y_i128[s0] + i128::from(d_val));
        let mut refs: Vec<(&[i128], bool)> = Vec::with_capacity(base_rows.len() + 1);
        refs.extend(base_rows.iter().map(|(row, st)| (&row[..dim], *st)));
        refs.push((&r[..dim], false));
        check_mixed_feasible_default(dim, zero_mask, pos_mask, &refs) == MixedFeas::Sat
    };

    query(&test_d_ge)
}

fn coords(y: &[Nat]) -> Option<[i128; MAX_PAST_VARS]> {
    let mut result = [0; MAX_PAST_VARS];
    for (dst, val) in result.iter_mut().zip(y) {
        *dst = i128::from(val.to_u64()?);
    }
    Some(result)
}

/// False proves the sampled interval exhausts this piece. A possible
/// rational solution is never used as an integer witness.
pub(super) fn permits_unprobed(pieces: &[ForwardPiece], srcs: &[u32], y: &[Nat]) -> bool {
    let Some(coords) = coords(y) else { return true };
    pieces.iter().any(|piece| {
        with_bound(piece, y.len(), srcs, &coords, |test| {
            test(SINK_PROBE_MAX_D + 1)
        })
    })
}

fn upper_bound(test_d_ge: &dyn Fn(u64) -> bool) -> Option<u64> {
    if !test_d_ge(0) {
        return Some(0); // This piece has no solution even for d >= 0.
    }
    let mut hi = 1u64;
    while test_d_ge(hi) {
        if hi >= EXACT_COUNT_STEP_BUDGET as u64 {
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
    Some(lo)
}

/// An equality on every forward piece pins one erased source to an
/// untouched coordinate, so d = y[t] - y[s] even for huge Nat.
pub(super) fn fixed_pair(
    pieces: &[ForwardPiece],
    width: usize,
    srcs: &[u32],
) -> Option<(usize, usize)> {
    for &src in srcs {
        let s = src as usize;
        if let Some(t) = (0..width)
            .find(|&t| !srcs.contains(&(t as u32)) && pieces.iter().all(|p| p.vals[s] == p.vals[t]))
        {
            return Some((s, t));
        }
    }
    None
}

pub(super) fn analyze_interacting_sink(
    prefix: &[CompactOp],
    width: usize,
    srcs: &[u32],
    y: &[Nat],
) -> SinkRayAnalysis {
    let Some(pieces) = enumerate_forward_pieces(prefix, width, 64) else {
        return SinkRayAnalysis::Fallback { finite: false };
    };
    if let Some((s, t)) = fixed_pair(&pieces, width, srcs) {
        return SinkRayAnalysis::Fixed(y[t].sub_checked(&y[s]));
    }

    let mut recession = Vec::new();
    let mut cap = Some(0);
    let coords = coords(y);
    for piece in pieces {
        if piece_has_sink_recession(&piece, width, srcs) {
            recession.push(piece);
        } else if let Some(prev) = cap {
            cap = coords.as_ref().and_then(|values| {
                with_bound(&piece, width, srcs, values, |test| {
                    // For large outputs, check the work limit first to avoid
                    // a logarithmic sequence of redundant feasibility tests.
                    if values[..width]
                        .iter()
                        .any(|&v| v >= EXACT_COUNT_STEP_BUDGET as i128)
                        && test(EXACT_COUNT_STEP_BUDGET as u64)
                    {
                        None
                    } else {
                        upper_bound(test).map(|d| d.max(prev))
                    }
                })
            });
        }
    }
    if !recession.is_empty() {
        return SinkRayAnalysis::HasRecession {
            recession,
            bounded_truncated: cap.is_none_or(|d| d > SINK_PROBE_MAX_D),
        };
    }
    // With no recession direction, every fiber is bounded, even when the
    // exact count (or a coordinate of the target) exceeds the work budget.
    cap.map_or(
        SinkRayAnalysis::Fallback { finite: true },
        SinkRayAnalysis::Bounded,
    )
}
