//! Exact 3-regime `D0` / `L1H1-D0` `CallNode` backward inverter via saturated matrix powers.
//!
//! Zero floating-point arithmetic, zero `blind-core` dependency, `wasm32`-clean.

use blind_bigint::Nat;
use rustc_hash::FxHashMap;

use crate::ir::{CompactOp, RegionIr};
use crate::past::concrete::{step_ops_nat, InDegreeKind, PastCellInfo};
use crate::past::hier_past::{region_has_sink_op, region_writes_var, ItemInvResult, RayWitness};
use crate::past::hier_past_call::{add_scaled, lift_dir_to_parent, lift_local_to_parent};

pub use crate::past::region_constraints::{PreparedL1H1D0Past, RegionImageConstraints};

const MATRIX_CYCLE_LIMIT: usize = 256;
const LINEAR_SOLVE_BUDGET: usize = 4_096;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct SatMatrix {
    n: usize,
    data: Vec<u128>,
}

impl SatMatrix {
    fn from_d0_ops(ops: &[CompactOp], width: usize, cap: u128) -> Option<Self> {
        if width == 0 || width > 16 {
            return None;
        }
        for op in ops {
            if op.nsrc > 1 || op.nguard > 0 {
                return None;
            }
            if op.nsrc == 1 && op.target_slice().contains(&op.sources[0]) {
                return None;
            }
        }
        let mut data = vec![0u128; width * width];
        let mut basis = vec![Nat::ZERO; width];
        for col in 0..width {
            basis.fill(Nat::ZERO);
            basis[col] = Nat::ONE;
            let out = step_ops_nat(ops, &basis);
            for (row, val) in out.iter().enumerate() {
                data[row * width + col] = val.to_u128().map_or(cap, |v| v.min(cap));
            }
        }
        Some(Self { n: width, data })
    }

    #[inline]
    fn get(&self, r: usize, c: usize) -> u128 {
        self.data[r * self.n + c]
    }

    fn mul_sat(&self, rhs: &Self, cap: u128) -> Self {
        let n = self.n;
        let mut out = vec![0u128; n * n];
        for i in 0..n {
            for k in 0..n {
                let aik = self.data[i * n + k];
                if aik == 0 {
                    continue;
                }
                for j in 0..n {
                    let bkj = rhs.data[k * n + j];
                    if bkj == 0 {
                        continue;
                    }
                    let cell = &mut out[i * n + j];
                    *cell = cell
                        .saturating_add(aik.saturating_mul(bkj).min(cap))
                        .min(cap);
                }
            }
        }
        Self { n, data: out }
    }
}

enum LinearSolve {
    Empty,
    Infinite {
        base: Vec<Nat>,
        dir: Vec<Nat>,
    },
    Finite {
        exact_count: Option<u64>,
        truncated: bool,
        sols: Vec<Vec<Nat>>,
    },
    Unknown,
}

fn solve_sat_linear(
    mat: &SatMatrix,
    y_u128: &[u128],
    cap: u128,
    min_lb: Option<(usize, u128)>,
    max_sols: usize,
) -> LinearSolve {
    let n = mat.n;
    let mut rem_y = y_u128.to_vec();
    let mut fixed: Vec<Option<u128>> = vec![None; n];
    let mut base_offset = vec![0u128; n];

    if let Some((var, lb)) = min_lb {
        if lb > 0 {
            base_offset[var] = lb;
            for (i, ry) in rem_y.iter_mut().enumerate() {
                let c = mat.get(i, var);
                if c == 0 {
                    continue;
                }
                if c >= cap {
                    return LinearSolve::Empty;
                }
                let need = c.saturating_mul(lb);
                if need > *ry {
                    return LinearSolve::Empty;
                }
                *ry -= need;
            }
        }
    }

    let mut free_vars = Vec::new();
    for (j, slot) in fixed.iter_mut().enumerate().take(n) {
        let (mut all_zero, mut forced_zero) = (true, false);
        for (i, &ry) in rem_y.iter().enumerate() {
            let c = mat.get(i, j);
            if c > 0 {
                all_zero = false;
                if c >= cap || c > ry {
                    forced_zero = true;
                    break;
                }
            }
        }
        if forced_zero {
            *slot = Some(0);
        } else if all_zero {
            *slot = Some(0);
            free_vars.push(j);
        }
    }

    loop {
        let mut changed = false;
        for (i, &ry) in rem_y.iter().enumerate() {
            let (mut active_j, mut active_cnt) = (None, 0usize);
            for (j, slot) in fixed.iter().enumerate() {
                if slot.is_none() && mat.get(i, j) > 0 {
                    (active_j, active_cnt) = (Some(j), active_cnt + 1);
                }
            }
            if active_cnt == 0 {
                if ry != 0 {
                    return LinearSolve::Empty;
                }
            } else if ry == 0 {
                for (j, slot) in fixed.iter_mut().enumerate() {
                    if slot.is_none() && mat.get(i, j) > 0 {
                        *slot = Some(0);
                        changed = true;
                    }
                }
            } else if active_cnt == 1 {
                let j = active_j.unwrap();
                let c = mat.get(i, j);
                if ry % c != 0 {
                    return LinearSolve::Empty;
                }
                let val = ry / c;
                fixed[j] = Some(val);
                for (r, ry_slot) in rem_y.iter_mut().enumerate() {
                    let cr = mat.get(r, j);
                    if cr > 0 {
                        let need = cr.saturating_mul(val);
                        if need > *ry_slot {
                            return LinearSolve::Empty;
                        }
                        *ry_slot -= need;
                    }
                }
                changed = true;
                break;
            }
        }
        if !changed {
            break;
        }
    }

    let active: Vec<usize> = (0..n).filter(|&j| fixed[j].is_none()).collect();
    if active.is_empty() {
        if rem_y.iter().any(|&r| r != 0) {
            return LinearSolve::Empty;
        }
        let sol: Vec<Nat> = (0..n)
            .map(|j| Nat::from_u128(fixed[j].unwrap_or(0) + base_offset[j]))
            .collect();
        if let Some(&fv) = free_vars.first() {
            let mut dir = vec![Nat::ZERO; n];
            dir[fv] = Nat::ONE;
            return LinearSolve::Infinite { base: sol, dir };
        }
        return LinearSolve::Finite {
            exact_count: Some(1),
            truncated: max_sols == 0,
            sols: if max_sols > 0 { vec![sol] } else { Vec::new() },
        };
    }

    // Closed-form O(1) for a single active row `x_a + x_b = rhs`.
    let nonzero_rows: Vec<usize> = (0..n)
        .filter(|&i| rem_y[i] > 0 || active.iter().any(|&j| mat.get(i, j) > 0))
        .collect();
    if nonzero_rows.len() == 1 && active.len() == 2 {
        let (r, ja, jb) = (nonzero_rows[0], active[0], active[1]);
        if mat.get(r, ja) == 1 && mat.get(r, jb) == 1 {
            let rhs = rem_y[r];
            let mk = |va: u128| -> Vec<Nat> {
                (0..n)
                    .map(|j| {
                        let bv = if j == ja {
                            va
                        } else if j == jb {
                            rhs - va
                        } else {
                            fixed[j].unwrap_or(0)
                        };
                        Nat::from_u128(bv + base_offset[j])
                    })
                    .collect()
            };
            if let Some(&fv) = free_vars.first() {
                let mut dir = vec![Nat::ZERO; n];
                dir[fv] = Nat::ONE;
                return LinearSolve::Infinite { base: mk(0), dir };
            }
            let emit = (max_sols as u128).min(rhs.saturating_add(1)) as usize;
            return LinearSolve::Finite {
                exact_count: u64::try_from(rhs).ok().and_then(|v| v.checked_add(1)),
                truncated: (emit as u128) <= rhs,
                sols: (0..emit).map(|t| mk(t as u128)).collect(),
            };
        }
    }

    let mut sols = Vec::new();
    let (mut exact_count, mut truncated, mut budget) = (Some(0u64), false, LINEAR_SOLVE_BUDGET);
    let stop_first = !free_vars.is_empty();

    #[allow(clippy::too_many_arguments)]
    fn bt(
        mat: &SatMatrix,
        active: &[usize],
        pos: usize,
        rem_y: &mut [u128],
        fixed: &mut [Option<u128>],
        base_offset: &[u128],
        max_sols: usize,
        stop_first: bool,
        sols: &mut Vec<Vec<Nat>>,
        exact_count: &mut Option<u64>,
        truncated: &mut bool,
        budget: &mut usize,
    ) -> bool {
        if *budget == 0 {
            return false;
        }
        *budget -= 1;
        if pos == active.len() {
            if rem_y.iter().all(|&r| r == 0) {
                *exact_count = exact_count.and_then(|c| c.checked_add(1));
                if sols.len() < max_sols || (stop_first && sols.is_empty()) {
                    sols.push(
                        (0..mat.n)
                            .map(|j| Nat::from_u128(fixed[j].unwrap_or(0) + base_offset[j]))
                            .collect(),
                    );
                } else {
                    *truncated = true;
                }
            }
            return true;
        }
        let j = active[pos];
        let mut ub = u128::MAX;
        for (i, &ry) in rem_y.iter().enumerate() {
            if let Some(q) = ry.checked_div(mat.get(i, j)) {
                ub = ub.min(q);
            }
        }
        if ub == u128::MAX {
            return false;
        }
        for v in 0..=ub {
            fixed[j] = Some(v);
            for (i, ry) in rem_y.iter_mut().enumerate() {
                *ry -= mat.get(i, j) * v;
            }
            let ok = bt(
                mat,
                active,
                pos + 1,
                rem_y,
                fixed,
                base_offset,
                max_sols,
                stop_first,
                sols,
                exact_count,
                truncated,
                budget,
            );
            for (i, ry) in rem_y.iter_mut().enumerate() {
                *ry += mat.get(i, j) * v;
            }
            fixed[j] = None;
            if !ok {
                return false;
            }
            if stop_first && !sols.is_empty() {
                return true;
            }
        }
        true
    }

    if !bt(
        mat,
        &active,
        0,
        &mut rem_y,
        &mut fixed,
        &base_offset,
        max_sols,
        stop_first,
        &mut sols,
        &mut exact_count,
        &mut truncated,
        &mut budget,
    ) {
        return LinearSolve::Unknown;
    }
    if sols.is_empty() && exact_count == Some(0) {
        return LinearSolve::Empty;
    }
    if let Some(&fv) = free_vars.first() {
        let mut dir = vec![Nat::ZERO; n];
        dir[fv] = Nat::ONE;
        return LinearSolve::Infinite {
            base: sols.swap_remove(0),
            dir,
        };
    }
    LinearSolve::Finite {
        exact_count,
        truncated,
        sols,
    }
}

fn mk_ray_res(
    mut preds: Vec<Vec<Nat>>,
    p_base: Vec<Nat>,
    p_dir: Vec<Nat>,
    max_preds: usize,
    has_sink_op: bool,
) -> ItemInvResult {
    let mut m = 0u64;
    while preds.len() < max_preds {
        preds.push(add_scaled(&p_base, &p_dir, m));
        m += 1;
    }
    ItemInvResult {
        info: PastCellInfo {
            kind: InDegreeKind::InfiniteRay,
            exact_count: None,
            truncated: true,
            predecessors: preds,
            has_sink_op,
        },
        ray: Some(RayWitness {
            base: p_base,
            dir: p_dir,
            start_m: 0,
        }),
    }
}

fn mk_fin_res(
    exact_count: Option<u64>,
    truncated: bool,
    predecessors: Vec<Vec<Nat>>,
    has_sink_op: bool,
) -> ItemInvResult {
    ItemInvResult {
        info: PastCellInfo {
            kind: InDegreeKind::Finite,
            exact_count,
            truncated,
            predecessors,
            has_sink_op,
        },
        ray: None,
    }
}

/// Exact 3-regime `D0` / `L1H1-D0` `CallNode` backward pre-image solver.
#[allow(clippy::too_many_arguments)]
pub(crate) fn try_inv_call_node_d0(
    timer: u32,
    guard: Option<u32>,
    counter: Option<u32>,
    child: &RegionIr,
    local_to_parent: &[u32],
    parent_width: usize,
    y: &[Nat],
    max_preds: usize,
) -> Option<ItemInvResult> {
    let ops = child.flat_ops()?;
    if child.has_deltas || child.has_guards {
        return None;
    }
    let (t, g_opt, c_opt) = (
        timer as usize,
        guard.map(|v| v as usize),
        counter.map(|v| v as usize),
    );
    let has_sink_op = c_opt.is_none() || region_has_sink_op(child);

    let y_local: Vec<Nat> = local_to_parent
        .iter()
        .map(|&pv| y[pv as usize].clone())
        .collect();
    let y_u128: Vec<u128> = y_local
        .iter()
        .map(|v| v.to_u64().map(u128::from))
        .collect::<Option<Vec<_>>>()?;
    let cap = y_u128.iter().copied().max().unwrap_or(0).checked_add(1)?;
    let m1 = SatMatrix::from_d0_ops(ops, child.width, cap)?;

    let mut preds = Vec::with_capacity(max_preds.min(16));
    let mut truncated = false;
    if max_preds > 0 {
        preds.push(y.to_vec());
    } else {
        truncated = true;
    }

    // Guarded early-exit trap: when `B` unconditionally wipes `g`, `k ∈ {0, 1}` ONLY!
    let guard_local = g_opt.and_then(|g| local_to_parent.iter().position(|&pv| pv == g as u32));
    if let Some(gl) = guard_local {
        if region_writes_var(child, gl as u32) {
            if (0..child.width).any(|j| m1.get(gl, j) != 0) {
                return None;
            }
            if !y[g_opt.unwrap()].is_zero() {
                return Some(mk_fin_res(Some(1), truncated, preds, has_sink_op));
            }
            let need = max_preds.saturating_sub(preds.len()).max(2);
            return match solve_sat_linear(&m1, &y_u128, cap, Some((gl, 1)), need) {
                LinearSolve::Empty => Some(mk_fin_res(Some(1), truncated, preds, has_sink_op)),
                LinearSolve::Infinite { base, dir } => Some(mk_ray_res(
                    preds,
                    lift_local_to_parent(y, &base, local_to_parent, t, c_opt, 1),
                    lift_dir_to_parent(&dir, local_to_parent, parent_width),
                    max_preds,
                    has_sink_op,
                )),
                LinearSolve::Finite {
                    exact_count: c1,
                    truncated: tr1,
                    sols,
                } => {
                    for s in sols {
                        if preds.len() < max_preds {
                            preds.push(lift_local_to_parent(y, &s, local_to_parent, t, c_opt, 1));
                        } else {
                            truncated = true;
                        }
                    }
                    Some(mk_fin_res(
                        c1.and_then(|c| c.checked_add(1)),
                        truncated || tr1,
                        preds,
                        has_sink_op,
                    ))
                }
                LinearSolve::Unknown => None,
            };
        }
    }

    let k_max_opt: Option<&Nat> = c_opt.map(|c| &y[c]);
    let mut powers: Vec<SatMatrix> = Vec::with_capacity(32);
    let mut seen_pow: FxHashMap<SatMatrix, usize> = FxHashMap::default();
    let mut cur = m1.clone();
    let mut cycle: Option<(usize, usize)> = None;

    for k in 1..=MATRIX_CYCLE_LIMIT {
        if let Some(&prev_k) = seen_pow.get(&cur) {
            cycle = Some((prev_k, k - prev_k));
            break;
        }
        seen_pow.insert(cur.clone(), k);
        powers.push(cur.clone());
        cur = m1.mul_sat(&cur, cap);
    }
    let (pre_s, period_p) = cycle?;
    let total_distinct = pre_s - 1 + period_p;
    let mut solved = Vec::with_capacity(total_distinct);
    for mat in powers.iter().take(total_distinct) {
        let s = solve_sat_linear(mat, &y_u128, cap, None, max_preds.max(2));
        if matches!(s, LinearSolve::Unknown) {
            return None;
        }
        solved.push(s);
    }

    let within_k = |k: u64| k_max_opt.is_none_or(|km| Nat::from_u64(k) <= *km);
    let mut exact_count: Option<u64> = Some(1);

    for k in 1..pre_s {
        if !within_k(k as u64) {
            return Some(mk_fin_res(exact_count, truncated, preds, has_sink_op));
        }
        match &solved[k - 1] {
            LinearSolve::Empty => {}
            LinearSolve::Infinite { base, dir } => {
                return Some(mk_ray_res(
                    preds,
                    lift_local_to_parent(y, base, local_to_parent, t, c_opt, k as u64),
                    lift_dir_to_parent(dir, local_to_parent, parent_width),
                    max_preds,
                    has_sink_op,
                ));
            }
            LinearSolve::Finite {
                exact_count: ck,
                truncated: trk,
                sols,
            } => {
                exact_count = exact_count.zip(*ck).and_then(|(a, b)| a.checked_add(b));
                truncated |= *trk;
                for s in sols {
                    if preds.len() < max_preds {
                        preds.push(lift_local_to_parent(
                            y,
                            s,
                            local_to_parent,
                            t,
                            c_opt,
                            k as u64,
                        ));
                    } else {
                        truncated = true;
                    }
                }
            }
            LinearSolve::Unknown => return None,
        }
    }

    if !within_k(pre_s as u64) {
        return Some(mk_fin_res(exact_count, truncated, preds, has_sink_op));
    }

    let Some(km) = k_max_opt else {
        for r in 0..period_p {
            let k0 = (pre_s + r) as u64;
            match &solved[pre_s - 1 + r] {
                LinearSolve::Empty => {}
                LinearSolve::Infinite { base, dir } => {
                    return Some(mk_ray_res(
                        preds,
                        lift_local_to_parent(y, base, local_to_parent, t, None, k0),
                        lift_dir_to_parent(dir, local_to_parent, parent_width),
                        max_preds,
                        has_sink_op,
                    ));
                }
                LinearSolve::Finite { sols, .. } => {
                    let p_base =
                        lift_local_to_parent(y, sols.first()?, local_to_parent, t, None, k0);
                    let mut p_dir = vec![Nat::ZERO; parent_width];
                    p_dir[t] = Nat::from_u64(period_p as u64);
                    return Some(mk_ray_res(preds, p_base, p_dir, max_preds, has_sink_op));
                }
                LinearSolve::Unknown => return None,
            }
        }
        return Some(mk_fin_res(exact_count, truncated, preds, has_sink_op));
    };

    let rem_nat = km.sub_checked(&Nat::from_u64(pre_s as u64))?.add_u64(1);
    let (q_nat, r_nat) = rem_nat.div_rem(&Nat::from_u64(period_p as u64));
    let r_rem = r_nat.to_u64().unwrap_or(0) as usize;

    for r in 0..period_p {
        let cnt_nat = if r < r_rem {
            q_nat.add_u64(1)
        } else {
            q_nat.clone()
        };
        if cnt_nat.is_zero() {
            continue;
        }
        match &solved[pre_s - 1 + r] {
            LinearSolve::Empty => {}
            LinearSolve::Infinite { base, dir } => {
                let k0 = (pre_s + r) as u64;
                return Some(mk_ray_res(
                    preds,
                    lift_local_to_parent(y, base, local_to_parent, t, c_opt, k0),
                    lift_dir_to_parent(dir, local_to_parent, parent_width),
                    max_preds,
                    has_sink_op,
                ));
            }
            LinearSolve::Finite {
                exact_count: ck,
                truncated: trk,
                ..
            } => {
                let term = cnt_nat
                    .to_u64()
                    .and_then(|cn| (*ck).and_then(|c| cn.checked_mul(c)));
                exact_count = exact_count.zip(term).and_then(|(a, b)| a.checked_add(b));
                truncated |= *trk;
            }
            LinearSolve::Unknown => return None,
        }
    }

    if preds.len() < max_preds {
        let cap_k = (pre_s + max_preds * period_p) as u64;
        let max_k_scan = km.to_u64().map_or(cap_k, |v| v.min(cap_k));
        'outer: for k in (pre_s as u64)..=max_k_scan {
            let r = ((k - pre_s as u64) % (period_p as u64)) as usize;
            if let LinearSolve::Finite { sols, .. } = &solved[pre_s - 1 + r] {
                for s in sols {
                    if preds.len() < max_preds {
                        preds.push(lift_local_to_parent(y, s, local_to_parent, t, c_opt, k));
                    } else {
                        truncated = true;
                        break 'outer;
                    }
                }
            }
        }
    }
    truncated |= exact_count.is_none_or(|c| c > preds.len() as u64);
    Some(mk_fin_res(exact_count, truncated, preds, has_sink_op))
}
