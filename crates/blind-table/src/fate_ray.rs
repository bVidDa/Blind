//! Sound General-L0 monotone and affine ray divergence detectors for `fate.rs`.
//!
//! Works uniformly for Pure-D0, Guarded-D0, and General-L0 programs with deltas
//! (including dormant/locked deltas such as `PID 268435536`) using exact lockstep
//! branch-trace verification across passes `0..L`.

use blind_bigint::Nat;
use blind_core::literal::{step_ops_nat, try_step_ops_u64};
use blind_ir::CompactOp;

/// Sound General-L0 monotone/affine ray divergence detector on `u64` states.
///
/// - **Exact affine stride (`s_{2L} - s_L == s_L - s_0 = d != 0`)**: verifies in lockstep
///   that every op in passes `0..L` takes the exact same branch with monotone slack `w = v - u`,
///   proving `P^{nL}(s_0) = s_0 + n*d` for ALL `n >= 0`.
/// - **Superlinear non-delta ray (`s_{2L} - s_L >= s_L - s_0 = d != 0`)**: verifies no delta
///   fires during `0..L` and every intermediate state satisfies `v >= u` with identical support,
///   proving `P^{nL}(s_0) >= s_0 + n*d -> inf` forever.
pub(crate) fn detect_general_l0_divergence_u64(
    ops: &[CompactOp],
    start: &[u64],
    require_sv0_pos: bool,
) -> Option<&'static str> {
    let max_l = 16usize;
    let w = start.len();
    let mut traj: Vec<Vec<u64>> = Vec::with_capacity(max_l * 2 + 1);
    traj.push(start.to_vec());
    let mut cur = start.to_vec();
    for _ in 0..(max_l * 2) {
        if !try_step_ops_u64(ops, &mut cur) {
            break;
        }
        traj.push(cur.clone());
    }
    for l in 1..=max_l {
        if 2 * l >= traj.len() {
            break;
        }
        if require_sv0_pos && (0..=2 * l).any(|t| traj[t][0] == 0) {
            continue;
        }
        let (s0, s1, s2) = (&traj[0], &traj[l], &traj[2 * l]);
        let mut any_strict = false;
        let mut mono = true;
        let mut exact_affine = true;
        for i in 0..w {
            if s1[i] < s0[i] || s2[i] < s1[i] {
                mono = false;
                break;
            }
            let d1 = s1[i] - s0[i];
            let d2 = s2[i] - s1[i];
            if d2 < d1 {
                mono = false;
                break;
            }
            if d2 != d1 {
                exact_affine = false;
            }
            if d1 > 0 {
                any_strict = true;
            }
        }
        if !mono || !any_strict {
            continue;
        }
        if verify_ray_lockstep_u64(ops, s0, s1, l, exact_affine, require_sv0_pos) {
            return Some(if exact_affine {
                "General-L0 affine ray"
            } else {
                "Monotone non-delta ray"
            });
        }
    }
    None
}

fn verify_ray_lockstep_u64(
    ops: &[CompactOp],
    s0: &[u64],
    s1: &[u64],
    l: usize,
    exact_affine: bool,
    require_sv0_pos: bool,
) -> bool {
    let mut u = s0.to_vec();
    let mut v = s1.to_vec();
    for _ in 0..l {
        if require_sv0_pos && (u[0] == 0 || v[0] < u[0]) {
            return false;
        }
        if !exact_affine
            && u.iter()
                .zip(v.iter())
                .any(|(&a, &b)| b < a || (a == 0) != (b == 0))
        {
            return false;
        }
        for op in ops {
            if !verify_and_step_op_u64(op, &mut u, &mut v, exact_affine) {
                return false;
            }
        }
    }
    exact_affine
        || u.iter()
            .zip(v.iter())
            .all(|(&a, &b)| b >= a && (a == 0) == (b == 0))
}

#[inline]
fn verify_and_step_op_u64(
    op: &CompactOp,
    u: &mut [u64],
    v: &mut [u64],
    exact_affine: bool,
) -> bool {
    if op.nsrc == 0 {
        return true;
    }
    let u_fires = op.guard_slice().iter().all(|&g| u[g as usize] > 0)
        && op.src_slice().iter().all(|&s| u[s as usize] > 0);
    if !u_fires {
        // Must share an identical zero guard or zero source so `u[z] + n * 0 == 0` forever!
        return op
            .guard_slice()
            .iter()
            .chain(op.src_slice().iter())
            .any(|&r| u[r as usize] == 0 && v[r as usize] == 0);
    }
    // `u` fires: every guard and source must satisfy `v[r] >= u[r] > 0`.
    if !op
        .guard_slice()
        .iter()
        .chain(op.src_slice().iter())
        .all(|&r| v[r as usize] >= u[r as usize])
    {
        return false;
    }
    if !op.is_delta() || op.sources[0] == op.sources[1] {
        let s = op.sources[0] as usize;
        let (au, av) = (u[s], v[s]);
        u[s] = 0;
        v[s] = 0;
        for &t in op.target_slice() {
            let (Some(nu), Some(nv)) =
                (u[t as usize].checked_add(au), v[t as usize].checked_add(av))
            else {
                return false;
            };
            u[t as usize] = nu;
            v[t as usize] = nv;
        }
        return true;
    }
    if !exact_affine {
        return false;
    }
    let (s0, s1) = (op.sources[0] as usize, op.sources[1] as usize);
    if u[s0] <= u[s1] {
        if v[s0] > v[s1] || (v[s1] - v[s0]) < (u[s1] - u[s0]) {
            return false;
        }
        let (au, av) = (u[s0], v[s0]);
        u[s0] = 0;
        u[s1] -= au;
        v[s0] = 0;
        v[s1] -= av;
        for &t in op.target_slice() {
            let (Some(nu), Some(nv)) =
                (u[t as usize].checked_add(au), v[t as usize].checked_add(av))
            else {
                return false;
            };
            u[t as usize] = nu;
            v[t as usize] = nv;
        }
    } else {
        if v[s0] <= v[s1] || (v[s0] - v[s1]) < (u[s0] - u[s1]) {
            return false;
        }
        let (au, av) = (u[s1], v[s1]);
        u[s1] = 0;
        u[s0] -= au;
        v[s1] = 0;
        v[s0] -= av;
        for &t in op.target_slice() {
            let (Some(nu), Some(nv)) =
                (u[t as usize].checked_add(au), v[t as usize].checked_add(av))
            else {
                return false;
            };
            u[t as usize] = nu;
            v[t as usize] = nv;
        }
    }
    true
}

/// Sound General-L0 monotone/affine ray divergence detector on arbitrary-precision `Nat` states.
pub(crate) fn detect_general_l0_divergence_nat(
    ops: &[CompactOp],
    start: &[Nat],
    require_sv0_pos: bool,
) -> Option<&'static str> {
    let max_l = 8usize;
    let w = start.len();
    let mut traj: Vec<Vec<Nat>> = Vec::with_capacity(max_l * 2 + 1);
    traj.push(start.to_vec());
    let mut cur = start.to_vec();
    for _ in 0..(max_l * 2) {
        step_ops_nat(ops, &mut cur);
        traj.push(cur.clone());
    }
    for l in 1..=max_l {
        if require_sv0_pos && (0..=2 * l).any(|t| traj[t][0].is_zero()) {
            continue;
        }
        let (s0, s1, s2) = (&traj[0], &traj[l], &traj[2 * l]);
        let mut any_strict = false;
        let mut mono = true;
        let mut exact_affine = true;
        for i in 0..w {
            if s1[i] < s0[i] || s2[i] < s1[i] {
                mono = false;
                break;
            }
            let d1 = s1[i].sub_checked(&s0[i]).unwrap();
            let d2 = s2[i].sub_checked(&s1[i]).unwrap();
            if d2 < d1 {
                mono = false;
                break;
            }
            if d2 != d1 {
                exact_affine = false;
            }
            if !d1.is_zero() {
                any_strict = true;
            }
        }
        if !mono || !any_strict {
            continue;
        }
        if verify_ray_lockstep_nat(ops, s0, s1, l, exact_affine, require_sv0_pos) {
            return Some(if exact_affine {
                "General-L0 affine ray"
            } else {
                "Monotone non-delta ray"
            });
        }
    }
    None
}

fn verify_ray_lockstep_nat(
    ops: &[CompactOp],
    s0: &[Nat],
    s1: &[Nat],
    l: usize,
    exact_affine: bool,
    require_sv0_pos: bool,
) -> bool {
    let mut u = s0.to_vec();
    let mut v = s1.to_vec();
    for _ in 0..l {
        if require_sv0_pos && (u[0].is_zero() || v[0] < u[0]) {
            return false;
        }
        if !exact_affine
            && u.iter()
                .zip(v.iter())
                .any(|(a, b)| b < a || a.is_zero() != b.is_zero())
        {
            return false;
        }
        for op in ops {
            if !verify_and_step_op_nat(op, &mut u, &mut v, exact_affine) {
                return false;
            }
        }
    }
    exact_affine
        || u.iter()
            .zip(v.iter())
            .all(|(a, b)| b >= a && a.is_zero() == b.is_zero())
}

fn verify_and_step_op_nat(
    op: &CompactOp,
    u: &mut [Nat],
    v: &mut [Nat],
    exact_affine: bool,
) -> bool {
    if op.nsrc == 0 {
        return true;
    }
    let u_fires = op.guard_slice().iter().all(|&g| !u[g as usize].is_zero())
        && op.src_slice().iter().all(|&s| !u[s as usize].is_zero());
    if !u_fires {
        return op
            .guard_slice()
            .iter()
            .chain(op.src_slice().iter())
            .any(|&r| u[r as usize].is_zero() && v[r as usize].is_zero());
    }
    if !op
        .guard_slice()
        .iter()
        .chain(op.src_slice().iter())
        .all(|&r| v[r as usize] >= u[r as usize])
    {
        return false;
    }
    if !op.is_delta() || op.sources[0] == op.sources[1] {
        let s = op.sources[0] as usize;
        let au = core::mem::replace(&mut u[s], Nat::ZERO);
        let av = core::mem::replace(&mut v[s], Nat::ZERO);
        for &t in op.target_slice() {
            u[t as usize].add_assign_ref(&au);
            v[t as usize].add_assign_ref(&av);
        }
        return true;
    }
    if !exact_affine {
        return false;
    }
    let (s0, s1) = (op.sources[0] as usize, op.sources[1] as usize);
    if u[s0] <= u[s1] {
        if v[s0] > v[s1] {
            return false;
        }
        let rem_u = u[s1].sub_checked(&u[s0]).unwrap();
        let rem_v = v[s1].sub_checked(&v[s0]).unwrap();
        if rem_v < rem_u {
            return false;
        }
        let au = core::mem::replace(&mut u[s0], Nat::ZERO);
        let av = core::mem::replace(&mut v[s0], Nat::ZERO);
        u[s1] = rem_u;
        v[s1] = rem_v;
        for &t in op.target_slice() {
            u[t as usize].add_assign_ref(&au);
            v[t as usize].add_assign_ref(&av);
        }
    } else {
        if v[s0] <= v[s1] {
            return false;
        }
        let rem_u = u[s0].sub_checked(&u[s1]).unwrap();
        let rem_v = v[s0].sub_checked(&v[s1]).unwrap();
        if rem_v < rem_u {
            return false;
        }
        let au = core::mem::replace(&mut u[s1], Nat::ZERO);
        let av = core::mem::replace(&mut v[s1], Nat::ZERO);
        u[s0] = rem_u;
        v[s0] = rem_v;
        for &t in op.target_slice() {
            u[t as usize].add_assign_ref(&au);
            v[t as usize].add_assign_ref(&av);
        }
    }
    true
}
