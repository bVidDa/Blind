//! Native `L1H1-D0` `PhaseAtlas` builder (support-mask DFA + `ArithFilter::LinearCongruence`).
//!
//! For any depth-1 zero-delta (`!has_deltas`) `RegionIr` (`W <= 12`):
//! - Every `FlatBlock` op (`nsrc == 1`) is an exact Boolean support-mask transition.
//! - Every `CallNode(timer, guard, counter, body)` with `guard = None || guard not in srcs(body)`
//!   preserves `guard > 0` across all `k = x[timer]` iterations.
//!   * If `body` is support-idempotent from entry mask `m` (`f(f(m)) == f(m)`), exit support
//!     depends ONLY on `m` (independent of `k >= 1`).
//!   * If `body` has preperiod `r <= 1` and period `2 <= p <= 16` from `m`, and `x[timer]` at
//!     entry is a primitive linear form `L(x)` of the initial state (with a unit `±1` coeff),
//!     branching on `L(x) mod p == rem` partitions the cone into `p` exact
//!     `ArithFilter::LinearCongruence` sub-regions, each with exact rational density `1/p`!
//!
//! Strictly zero-float, `wasm32`-clean.

use blind_bigint::Nat;
use blind_ir::past::{PastCone, MAX_PAST_VARS};
use blind_ir::{CompactOp, RegionIr, RegionItem};
use smallvec::{smallvec, SmallVec};

use crate::hierarchy::compositional_prove::extract_flat_call_ops;
use crate::l0::ehrhart::Rat;
use crate::l0::phase_atlas::{PhaseAtlas, PhaseCertKind, PhaseKind, PhaseRegion};
use crate::l0::phase_atlas_arith::ArithFilter;
use crate::proof_cert::valid_proof_ops;

use super::{assemble_atlas, push_region_filtered};

const MAX_BODY_ORBIT: usize = 64;
const MAX_MOD_PERIOD: usize = 16;
const MAX_PASS_ORBIT: usize = 256;
const MAX_ENUM_FACE_WIDTH: usize = 5;

enum D0Item {
    Flat(Vec<CompactOp>),
    Call {
        timer: usize,
        guard: Option<usize>,
        counter: Option<usize>,
        body: Vec<CompactOp>,
        guard_preserved: bool,
    },
}

fn body_srcs_contains(ops: &[CompactOp], var: usize) -> bool {
    let vu = var as u32;
    ops.iter().any(|op| op.src_slice().contains(&vu))
}

fn body_writes_var(ops: &[CompactOp], var: usize) -> bool {
    let vu = var as u32;
    ops.iter()
        .any(|op| op.src_slice().contains(&vu) || op.target_slice().contains(&vu))
}

fn extract_d0_items(region: &RegionIr) -> Option<Vec<D0Item>> {
    if !region.has_calls
        || region.depth != 1
        || region.has_deltas
        || region.width == 0
        || region.width > MAX_PAST_VARS
    {
        return None;
    }
    let w = region.width;
    let mut out = Vec::with_capacity(region.items.len());
    for item in &region.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                if !valid_proof_ops(ops, w) || ops.iter().any(CompactOp::is_delta) {
                    return None;
                }
                out.push(D0Item::Flat(ops.clone()));
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
            } => {
                if child.has_deltas {
                    return None;
                }
                let body =
                    extract_flat_call_ops(w, *timer, *guard, *counter, child, local_to_parent)?;
                if !valid_proof_ops(&body, w) || body.iter().any(CompactOp::is_delta) {
                    return None;
                }
                let g_opt = guard.map(|g| g as usize);
                // Strictly enforce `guard = None || guard not in srcs(body)` for support abstraction!
                let guard_preserved = g_opt.is_none_or(|g| !body_srcs_contains(&body, g));
                out.push(D0Item::Call {
                    timer: *timer as usize,
                    guard: g_opt,
                    counter: counter.map(|c| c as usize),
                    body,
                    guard_preserved,
                });
            }
        }
    }
    Some(out)
}

#[inline]
fn step_d0_op_mask(op: &CompactOp, mask: u16) -> u16 {
    let s = op.sources[0] as usize;
    if ((mask >> s) & 1) == 0 {
        return mask;
    }
    if op
        .guard_slice()
        .iter()
        .any(|&g| ((mask >> (g as usize)) & 1) == 0)
    {
        return mask;
    }
    let mut next = mask & !(1u16 << s);
    for &t in op.target_slice() {
        next |= 1u16 << (t as usize);
    }
    next
}

fn step_d0_ops_mask(ops: &[CompactOp], mut mask: u16) -> u16 {
    for op in ops {
        mask = step_d0_op_mask(op, mask);
    }
    mask
}

/// Compute support-mask orbit `orbit[0] = m, orbit[1] = f(m), ...` returning `(orbit, preperiod, period)`
/// where `orbit[preperiod + period] == orbit[preperiod]`.
fn compute_body_mask_orbit(body: &[CompactOp], init_mask: u16) -> Option<(Vec<u16>, usize, usize)> {
    let mut orbit = Vec::with_capacity(16);
    orbit.push(init_mask);
    let mut cur = init_mask;
    for _ in 0..MAX_BODY_ORBIT {
        cur = step_d0_ops_mask(body, cur);
        if let Some(pos) = orbit.iter().position(|&m| m == cur) {
            let period = orbit.len() - pos;
            orbit.push(cur);
            return Some((orbit, pos, period));
        }
        orbit.push(cur);
    }
    None
}

fn apply_call_exit_mask(body_end_mask: u16, timer: usize, counter: Option<usize>) -> u16 {
    let mut out = body_end_mask & !(1u16 << timer);
    if let Some(c) = counter {
        out |= 1u16 << c;
    }
    out
}

/// Step one full region pass on a support mask when every active `CallNode` is guard-preserving
/// and support-idempotent at its entry mask (`f(f(m)) == f(m)`).
fn step_pass_idemp(items: &[D0Item], start_mask: u16) -> Option<u16> {
    let mut mask = start_mask;
    for item in items {
        match item {
            D0Item::Flat(ops) => {
                mask = step_d0_ops_mask(ops, mask);
            }
            D0Item::Call {
                timer,
                guard,
                counter,
                body,
                guard_preserved,
            } => {
                if ((mask >> *timer) & 1) == 0 || guard.is_some_and(|g| ((mask >> g) & 1) == 0) {
                    continue;
                }
                if !*guard_preserved {
                    return None;
                }
                let m1 = step_d0_ops_mask(body, mask);
                let m2 = step_d0_ops_mask(body, m1);
                if m2 != m1 {
                    return None;
                }
                mask = apply_call_exit_mask(m1, *timer, *counter);
            }
        }
    }
    Some(mask)
}

/// Classify a starting pass-boundary mask `m_after_p1` (already at pass `start_pass`) by
/// iterating `step_pass_idemp` until `sv == 0` (`Halts`) or a revisited mask (`NeverHalt`).
fn classify_from_pass_mask(
    items: &[D0Item],
    mut cur: u16,
    sv: usize,
    start_pass: u64,
    cert_kind: PhaseCertKind,
) -> (PhaseKind, PhaseCertKind) {
    if ((cur >> sv) & 1) == 0 {
        return (
            PhaseKind::Halts {
                exact_bound: Some(start_pass),
            },
            cert_kind,
        );
    }
    let mut seen: Vec<u16> = Vec::with_capacity(16);
    seen.push(cur);
    for step in 1..=MAX_PASS_ORBIT {
        let Some(next) = step_pass_idemp(items, cur) else {
            return (PhaseKind::Open, PhaseCertKind::Open);
        };
        if ((next >> sv) & 1) == 0 {
            return (
                PhaseKind::Halts {
                    exact_bound: Some(start_pass + step as u64),
                },
                cert_kind,
            );
        }
        if seen.contains(&next) {
            return (PhaseKind::NeverHalt, cert_kind);
        }
        seen.push(next);
        cur = next;
    }
    (PhaseKind::Open, PhaseCertKind::Open)
}

fn add_lin_opt(
    a: Option<&SmallVec<[i64; 8]>>,
    b: Option<&SmallVec<[i64; 8]>>,
) -> Option<SmallVec<[i64; 8]>> {
    let (va, vb) = (a?, b?);
    let mut out = SmallVec::with_capacity(va.len());
    for (&x, &y) in va.iter().zip(vb.iter()) {
        out.push(x.checked_add(y)?);
    }
    Some(out)
}

fn step_lin_flat_ops(
    ops: &[CompactOp],
    mask: &mut u16,
    lin: &mut [Option<SmallVec<[i64; 8]>>],
    w: usize,
) {
    for op in ops {
        let s = op.sources[0] as usize;
        let active = ((mask.wrapping_shr(s as u32)) & 1) != 0
            && op
                .guard_slice()
                .iter()
                .all(|&g| ((*mask >> (g as usize)) & 1) != 0);
        if !active {
            continue;
        }
        let src_expr = lin[s].clone();
        let mut next_mask = *mask & !(1u16 << s);
        if !op.target_slice().contains(&op.sources[0]) {
            lin[s] = Some(smallvec![0i64; w]);
        }
        for &t in op.target_slice() {
            let tu = t as usize;
            next_mask |= 1u16 << tu;
            lin[tu] = add_lin_opt(lin[tu].as_ref(), src_expr.as_ref());
        }
        *mask = next_mask;
    }
}

fn finish_pass0_from(items: &[D0Item], start_idx: usize, mut mask: u16) -> Option<u16> {
    for item in &items[start_idx..] {
        match item {
            D0Item::Flat(ops) => {
                mask = step_d0_ops_mask(ops, mask);
            }
            D0Item::Call {
                timer,
                guard,
                counter,
                body,
                guard_preserved,
            } => {
                if ((mask >> *timer) & 1) == 0 || guard.is_some_and(|g| ((mask >> g) & 1) == 0) {
                    continue;
                }
                if !*guard_preserved {
                    return None;
                }
                let m1 = step_d0_ops_mask(body, mask);
                let m2 = step_d0_ops_mask(body, m1);
                if m2 != m1 {
                    return None;
                }
                mask = apply_call_exit_mask(m1, *timer, *counter);
            }
        }
    }
    Some(mask)
}

#[allow(clippy::too_many_arguments)]
fn classify_mask_with_mod_split(
    items: &[D0Item],
    w: usize,
    sv: usize,
    init_mask: u16,
    cone: &PastCone,
    cone_density: &Rat,
    allow_mod_split: bool,
    out: &mut Vec<PhaseRegion>,
) -> bool {
    let mut mask = init_mask;
    let mut lin: Vec<Option<SmallVec<[i64; 8]>>> = (0..w)
        .map(|v| {
            let mut c = smallvec![0i64; w];
            if ((init_mask >> v) & 1) != 0 {
                c[v] = 1;
            }
            Some(c)
        })
        .collect();

    for (idx, item) in items.iter().enumerate() {
        match item {
            D0Item::Flat(ops) => {
                step_lin_flat_ops(ops, &mut mask, &mut lin, w);
            }
            D0Item::Call {
                timer,
                guard,
                counter,
                body,
                guard_preserved,
            } => {
                if ((mask >> *timer) & 1) == 0 || guard.is_some_and(|g| ((mask >> g) & 1) == 0) {
                    continue;
                }
                if !*guard_preserved {
                    return false;
                }
                let Some((orbit, preperiod, period)) = compute_body_mask_orbit(body, mask) else {
                    return false;
                };
                if preperiod <= 1 && period == 1 {
                    let old_t = lin[*timer].clone();
                    mask = apply_call_exit_mask(orbit[1], *timer, *counter);
                    lin[*timer] = Some(smallvec![0i64; w]);
                    if let Some(c) = *counter {
                        lin[c] = add_lin_opt(lin[c].as_ref(), old_t.as_ref());
                    }
                    for (v, slot) in lin.iter_mut().enumerate() {
                        if body_writes_var(body, v) {
                            *slot = None;
                        }
                    }
                } else if allow_mod_split
                    && preperiod <= 1
                    && (2..=MAX_MOD_PERIOD).contains(&period)
                {
                    let Some(ref t_coeffs) = lin[*timer] else {
                        return false;
                    };
                    // Require at least one unit `±1` coefficient so `L(x) mod p` is provably
                    // equidistributed over `0..p` with exact asymptotic density `1/p` on `N_+^W`.
                    if !t_coeffs.iter().any(|&c| c == 1 || c == -1) {
                        return false;
                    }
                    let inv_p =
                        Rat::from_parts(blind_bigint::SignedInt::ONE, Nat::from_u64(period as u64));
                    let sub_density = cone_density.mul(&inv_p);
                    let mut any_resolved = false;
                    let mut pending = Vec::with_capacity(period);
                    for rem in 0..period {
                        let iters_mod = if rem == 0 { period } else { rem };
                        let m_after_call = apply_call_exit_mask(orbit[iters_mod], *timer, *counter);
                        let filter = ArithFilter::LinearCongruence {
                            coeffs: t_coeffs.clone(),
                            modulus: period as u64,
                            remainder: rem as u64,
                            negated: false,
                        };
                        let (phase, ck) =
                            if let Some(m1) = finish_pass0_from(items, idx + 1, m_after_call) {
                                classify_from_pass_mask(
                                    items,
                                    m1,
                                    sv,
                                    1,
                                    PhaseCertKind::ArithModSubCone,
                                )
                            } else {
                                (PhaseKind::Open, PhaseCertKind::Open)
                            };
                        if phase != PhaseKind::Open {
                            any_resolved = true;
                        }
                        pending.push((phase, ck, filter));
                    }
                    if !any_resolved {
                        return false;
                    }
                    for (phase, ck, filter) in pending {
                        push_region_filtered(
                            out,
                            cone.clone(),
                            phase,
                            &sub_density,
                            ck,
                            Some(filter),
                        );
                    }
                    return true;
                } else {
                    return false;
                }
            }
        }
    }

    let (phase, ck) = classify_from_pass_mask(items, mask, sv, 1, PhaseCertKind::LinearMatrix);
    if phase == PhaseKind::Open {
        return false;
    }
    push_region_filtered(out, cone.clone(), phase, cone_density, ck, None);
    true
}

/// Build a native support-mask DFA + `timer mod p` `PhaseAtlas` for a depth-1 zero-delta (`L1H1-D0`)
/// [`RegionIr`].
pub(super) fn try_build_l1h1_d0_atlas(region: &RegionIr, stop_var: usize) -> Option<PhaseAtlas> {
    let items = extract_d0_items(region)?;
    let w = region.width;
    let full_mask: u16 = (1u16 << w) - 1;
    let one_rat = Rat::one();
    let zero_rat = Rat::zero();
    let mut regions: Vec<PhaseRegion> = Vec::new();

    // 1. Classify full positive orthant `x_0 > 0 ∧ ... ∧ x_{W-1} > 0` (exact density `1/1`).
    let full_cone = PastCone {
        k: w,
        zero_mask: 0,
        pos_mask: full_mask,
        ineqs: SmallVec::new(),
    };
    let ok_full = classify_mask_with_mod_split(
        &items,
        w,
        stop_var,
        full_mask,
        &full_cone,
        &one_rat,
        true,
        &mut regions,
    );
    if !ok_full {
        return None;
    }

    // 2. For small widths (`W <= 5`), also classify exact measure-0 boundary faces (`x_sv > 0`,
    //    some other coordinates `== 0`) with exact density `0/1`.
    if w <= MAX_ENUM_FACE_WIDTH {
        let total = 1usize << w;
        for m in 1..total {
            let mask = m as u16;
            if mask == full_mask || ((mask >> stop_var) & 1) == 0 {
                continue;
            }
            let face_cone = PastCone {
                k: w,
                zero_mask: (!mask) & full_mask,
                pos_mask: mask,
                ineqs: SmallVec::new(),
            };
            let _ = classify_mask_with_mod_split(
                &items,
                w,
                stop_var,
                mask,
                &face_cone,
                &zero_rat,
                false,
                &mut regions,
            );
        }
    }

    Some(assemble_atlas(w, stop_var, regions, None))
}
