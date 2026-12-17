//! Exact concrete backward pre-image of `RegionItem::CallNode` for nesting depths `1..=4`,
//! plus certified flat/hierarchical infinite-ray extraction helpers.
//!
//! Separated from `hier_past.rs` for modularity; supports arbitrary nested `RegionIr` bodies
//! up to [`MAX_PAST_NESTING_DEPTH`] using a shared node budget and bounded forward cycle check.
//!
//! Zero floating-point arithmetic, zero `blind-core` dependency, `wasm32`-clean.

use blind_bigint::Nat;
use rustc_hash::FxHashSet;

use crate::ir::{CompactOp, RegionIr};
use crate::past::concrete::{step_ops_nat_in_place, InDegreeKind, PastCellInfo};
use crate::past::hier_past::{
    inv_region_concrete_budgeted, region_has_sink_op, region_writes_var, step_region_bounded,
    unknown_info, ItemInvResult, RayWitness, CALL_MAX_CYCLE_CHECK, CALL_MAX_DEPTH, CALL_MAX_NODES,
    MAX_PAST_NESTING_DEPTH, STEP_REGION_MAX_INNER_STEPS,
};

pub(crate) fn add_scaled(base: &[Nat], dir: &[Nat], m: u64) -> Vec<Nat> {
    let mut out = base.to_vec();
    if m == 0 {
        return out;
    }
    let m_nat = Nat::from_u64(m);
    for (slot, dv) in out.iter_mut().zip(dir.iter()) {
        if !dv.is_zero() {
            slot.add_assign_owned(&dv.mul_ref(&m_nat));
        }
    }
    out
}

fn sub_vec_nonneg(a: &[Nat], b: &[Nat]) -> Option<Vec<Nat>> {
    let mut diff = Vec::with_capacity(a.len());
    let mut any_nz = false;
    for (ai, bi) in a.iter().zip(b.iter()) {
        let d = ai.sub_checked(bi)?;
        if !d.is_zero() {
            any_nz = true;
        }
        diff.push(d);
    }
    any_nz.then_some(diff)
}

/// Exact O(|ops|) linear certificate that for EVERY `m >= 0`,
/// `step_ops_nat(ops, base + m * dir) == out_base + m * out_dir`.
pub(crate) fn certify_flat_ray_linear(
    ops: &[CompactOp],
    base: &[Nat],
    dir: &[Nat],
) -> Option<(Vec<Nat>, Vec<Nat>)> {
    if dir.iter().all(Nat::is_zero) {
        return None;
    }
    let mut s = base.to_vec();
    let mut d = dir.to_vec();

    for op in ops {
        if op.nsrc == 0 {
            continue;
        }
        let mut guard_always_zero = false;
        for &g in op.guard_slice() {
            let gi = g as usize;
            if s[gi].is_zero() {
                if d[gi].is_zero() {
                    guard_always_zero = true;
                    break;
                }
                return None;
            }
        }
        if guard_always_zero {
            continue;
        }

        if !op.is_delta() {
            let s0 = op.sources[0] as usize;
            if s[s0].is_zero() {
                if d[s0].is_zero() {
                    continue;
                }
                return None;
            }
            let amt_s = core::mem::replace(&mut s[s0], Nat::ZERO);
            let amt_d = core::mem::replace(&mut d[s0], Nat::ZERO);
            for &t in op.target_slice() {
                let ti = t as usize;
                s[ti].add_assign_ref(&amt_s);
                d[ti].add_assign_ref(&amt_d);
            }
        } else {
            let s0 = op.sources[0] as usize;
            let s1 = op.sources[1] as usize;
            let s0_zero = s[s0].is_zero();
            let s1_zero = s[s1].is_zero();
            if (s0_zero && d[s0].is_zero()) || (s1_zero && d[s1].is_zero()) {
                continue;
            }
            if (s0_zero && !d[s0].is_zero()) || (s1_zero && !d[s1].is_zero()) {
                return None;
            }
            let (amt_s, amt_d) = if s[s0] <= s[s1] && d[s0] <= d[s1] {
                let as0 = core::mem::replace(&mut s[s0], Nat::ZERO);
                let ad0 = core::mem::replace(&mut d[s0], Nat::ZERO);
                s[s1] = s[s1].sub_checked(&as0).expect("s0 <= s1");
                d[s1] = d[s1].sub_checked(&ad0).expect("d0 <= d1");
                (as0, ad0)
            } else if s[s1] <= s[s0] && d[s1] <= d[s0] {
                let as1 = core::mem::replace(&mut s[s1], Nat::ZERO);
                let ad1 = core::mem::replace(&mut d[s1], Nat::ZERO);
                s[s0] = s[s0].sub_checked(&as1).expect("s1 <= s0");
                d[s0] = d[s0].sub_checked(&ad1).expect("d1 <= d0");
                (as1, ad1)
            } else {
                return None;
            };
            for &t in op.target_slice() {
                let ti = t as usize;
                s[ti].add_assign_ref(&amt_s);
                d[ti].add_assign_ref(&amt_d);
            }
        }
    }

    Some((s, d))
}

/// Exact O(|ops|) certificate that for EVERY `m >= 0`, `step_ops_nat(ops, base + m * dir) == expected_y`.
fn certify_flat_ray(ops: &[CompactOp], base: &[Nat], dir: &[Nat], expected_y: &[Nat]) -> bool {
    certify_flat_ray_linear(ops, base, dir)
        .is_some_and(|(s, d)| s == expected_y && d.iter().all(Nat::is_zero))
}

/// Try to extract a certified ray `base + m * dir` (`m >= 0`) from a flat `InfiniteRay` result.
pub(crate) fn try_extract_flat_ray(
    ops: &[CompactOp],
    width: usize,
    y: &[Nat],
    samples: &[Vec<Nat>],
    guard_local: Option<usize>,
) -> Option<(Vec<Nat>, Vec<Nat>)> {
    let mut bases: Vec<Vec<Nat>> = samples
        .iter()
        .filter(|v| guard_local.is_none_or(|gl| !v[gl].is_zero()))
        .take(8)
        .cloned()
        .collect();

    if let Some(gl) = guard_local {
        if bases.is_empty() {
            for s in samples.iter().take(4) {
                let mut bumped = s.clone();
                bumped[gl] = bumped[gl].add_u64(1);
                let mut check = bumped.clone();
                step_ops_nat_in_place(ops, &mut check);
                if check == y {
                    bases.push(bumped);
                }
            }
            let mut y_bumped = y.to_vec();
            y_bumped[gl] = y_bumped[gl].add_u64(1);
            let mut check = y_bumped.clone();
            step_ops_nat_in_place(ops, &mut check);
            if check == y {
                bases.push(y_bumped);
            }
        }
    }

    for i in 0..bases.len() {
        for j in (i + 1)..bases.len() {
            if let Some(dir) = sub_vec_nonneg(&bases[j], &bases[i]) {
                if certify_flat_ray(ops, &bases[j], &dir, y) {
                    return Some((bases[j].clone(), dir));
                }
                if certify_flat_ray(ops, &bases[i], &dir, y) {
                    return Some((bases[i].clone(), dir));
                }
            } else if let Some(dir) = sub_vec_nonneg(&bases[i], &bases[j]) {
                if certify_flat_ray(ops, &bases[i], &dir, y) {
                    return Some((bases[i].clone(), dir));
                }
            }
        }
    }

    let mut cand_dirs: Vec<Vec<Nat>> = Vec::new();
    for op in ops {
        if op.nsrc > 0 && op.ntarget == 0 {
            let mut dir = vec![Nat::ZERO; width];
            for &s in op.src_slice() {
                dir[s as usize] = Nat::ONE;
            }
            cand_dirs.push(dir);
        }
    }
    for v in 0..width {
        let mut dir = vec![Nat::ZERO; width];
        dir[v] = Nat::ONE;
        cand_dirs.push(dir);
    }

    for base in &bases {
        for dir in &cand_dirs {
            if certify_flat_ray(ops, base, dir, y) {
                return Some((base.clone(), dir.clone()));
            }
            let shifted = add_scaled(base, dir, 1);
            if certify_flat_ray(ops, &shifted, dir, y) {
                return Some((shifted, dir.clone()));
            }
        }
    }
    None
}

enum RayCompat {
    Empty,
    Infinite {
        witnesses: Vec<Vec<Nat>>,
        ray: Option<(Vec<Nat>, Vec<Nat>)>,
    },
    Unknown,
}

fn normalize_ray(ray: Option<&RayWitness>) -> Option<(Vec<Nat>, Vec<Nat>)> {
    ray.map(|r| (add_scaled(&r.base, &r.dir, r.start_m), r.dir.clone()))
}

fn check_guard_compatible_ray(
    child: &RegionIr,
    u: &[Nat],
    info: &PastCellInfo,
    child_ray: Option<&RayWitness>,
    guard_local: Option<usize>,
    need_witnesses: usize,
) -> RayCompat {
    let Some(gl) = guard_local else {
        let ray = if let Some(body_ops) = child.flat_ops() {
            try_extract_flat_ray(body_ops, child.width, u, &info.predecessors, None)
        } else {
            normalize_ray(child_ray)
        };
        return RayCompat::Infinite {
            witnesses: info.predecessors.clone(),
            ray,
        };
    };

    if !region_writes_var(child, gl as u32) {
        if u[gl].is_zero() {
            return RayCompat::Empty;
        }
        let ray = if let Some(body_ops) = child.flat_ops() {
            try_extract_flat_ray(body_ops, child.width, u, &info.predecessors, Some(gl))
        } else {
            normalize_ray(child_ray)
        };
        return RayCompat::Infinite {
            witnesses: info.predecessors.clone(),
            ray,
        };
    }

    if let Some(body_ops) = child.flat_ops() {
        if let Some((base, dir)) =
            try_extract_flat_ray(body_ops, child.width, u, &info.predecessors, Some(gl))
        {
            let emit = need_witnesses.max(2);
            let mut witnesses = Vec::with_capacity(emit);
            for m in 0..emit as u64 {
                witnesses.push(add_scaled(&base, &dir, m));
            }
            return RayCompat::Infinite {
                witnesses,
                ray: Some((base, dir)),
            };
        }
        return RayCompat::Unknown;
    }

    if let Some(r) = child_ray {
        let start_m = if !r.base[gl].is_zero() {
            r.start_m
        } else if !r.dir[gl].is_zero() {
            r.start_m.max(1)
        } else {
            return RayCompat::Unknown;
        };
        let b0 = add_scaled(&r.base, &r.dir, start_m);
        let emit = need_witnesses.max(2);
        let mut witnesses = Vec::with_capacity(emit);
        for m in 0..emit as u64 {
            witnesses.push(add_scaled(&b0, &r.dir, m));
        }
        return RayCompat::Infinite {
            witnesses,
            ray: Some((b0, r.dir.clone())),
        };
    }
    RayCompat::Unknown
}

pub(crate) fn lift_local_to_parent(
    y: &[Nat],
    local: &[Nat],
    local_to_parent: &[u32],
    timer: usize,
    counter: Option<usize>,
    k: u64,
) -> Vec<Nat> {
    let mut x = y.to_vec();
    for (i, &pv) in local_to_parent.iter().enumerate() {
        x[pv as usize] = local[i].clone();
    }
    x[timer] = y[timer].add_u64(k);
    if let Some(c) = counter {
        x[c] = y[c]
            .sub_checked(&Nat::from_u64(k))
            .expect("k <= y[counter] guarantees non-negative counter predecessor");
    }
    x
}

pub(crate) fn lift_dir_to_parent(
    dir_local: &[Nat],
    local_to_parent: &[u32],
    parent_width: usize,
) -> Vec<Nat> {
    let mut dir_p = vec![Nat::ZERO; parent_width];
    for (i, &pv) in local_to_parent.iter().enumerate() {
        dir_p[pv as usize] = dir_local[i].clone();
    }
    dir_p
}

pub(crate) fn push_unique(
    preds: &mut Vec<Vec<Nat>>,
    seen: &mut FxHashSet<Vec<Nat>>,
    cand: Vec<Nat>,
) {
    if seen.insert(cand.clone()) {
        preds.push(cand);
    }
}

#[allow(clippy::too_many_arguments)]
fn make_cycle_ray(
    y: &[Nat],
    y_local: &[Nat],
    local_to_parent: &[u32],
    t: usize,
    c_opt: Option<usize>,
    parent_width: usize,
    period: u64,
    max_preds: usize,
    has_sink_op: bool,
    mut preds: Vec<Vec<Nat>>,
    mut seen: FxHashSet<Vec<Nat>>,
) -> ItemInvResult {
    let mut m = 1u64;
    while preds.len() < max_preds {
        let cand = lift_local_to_parent(y, y_local, local_to_parent, t, c_opt, m * period);
        push_unique(&mut preds, &mut seen, cand);
        m += 1;
    }
    let mut dir = vec![Nat::ZERO; parent_width];
    dir[t] = Nat::from_u64(period);
    ItemInvResult {
        info: PastCellInfo {
            kind: InDegreeKind::InfiniteRay,
            exact_count: None,
            truncated: true,
            predecessors: preds,
            has_sink_op,
        },
        ray: Some(RayWitness {
            base: y.to_vec(),
            dir,
            start_m: 1,
        }),
    }
}

fn finite_item(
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

fn unknown_item(has_sink_op: bool, predecessors: Vec<Vec<Nat>>) -> ItemInvResult {
    ItemInvResult {
        info: unknown_info(has_sink_op, predecessors),
        ray: None,
    }
}

/// Exact backward pre-image of a `RegionItem::CallNode` (nesting depth `1..=4`) at parent state `y`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn inv_call_node(
    timer: u32,
    guard: Option<u32>,
    counter: Option<u32>,
    child: &RegionIr,
    local_to_parent: &[u32],
    parent_width: usize,
    y: &[Nat],
    max_preds: usize,
    depth: usize,
    budget: &mut usize,
) -> ItemInvResult {
    let t = timer as usize;
    let g_opt = guard.map(|v| v as usize);
    let c_opt = counter.map(|v| v as usize);
    let has_sink_op = c_opt.is_none() || region_has_sink_op(child);

    if depth >= MAX_PAST_NESTING_DEPTH || depth + 1 + child.depth > MAX_PAST_NESTING_DEPTH {
        return unknown_item(has_sink_op, Vec::new());
    }

    let timer_zero = y[t].is_zero();
    let guard_zero = g_opt.is_some_and(|g| y[g].is_zero());

    if !timer_zero && !guard_zero {
        return ItemInvResult {
            info: PastCellInfo {
                kind: InDegreeKind::GardenOfEden,
                exact_count: Some(0),
                truncated: false,
                predecessors: Vec::new(),
                has_sink_op,
            },
            ray: None,
        };
    }

    let mut preds = Vec::with_capacity(max_preds.min(16));
    let mut seen: FxHashSet<Vec<Nat>> = FxHashSet::default();
    let mut truncated = false;
    if max_preds > 0 {
        push_unique(&mut preds, &mut seen, y.to_vec());
    } else {
        truncated = true;
    }
    let mut exact_count: Option<u64> = Some(1);

    let k_max_opt: Option<&Nat> = c_opt.map(|c| &y[c]);
    if k_max_opt.is_some_and(Nat::is_zero) {
        return finite_item(Some(1), truncated, preds, has_sink_op);
    }

    let guard_local: Option<usize> =
        g_opt.and_then(|g| local_to_parent.iter().position(|&pv| pv == g as u32));
    if g_opt.is_some()
        && guard_zero
        && guard_local.is_none_or(|gl| !region_writes_var(child, gl as u32))
    {
        return finite_item(Some(1), truncated, preds, has_sink_op);
    }

    if local_to_parent.iter().enumerate().any(|(li, &pv)| {
        (pv == timer || counter == Some(pv))
            && (child.ports.reads().contains(&(li as u32))
                || child.ports.writes().contains(&(li as u32)))
    }) {
        return unknown_item(has_sink_op, preds);
    }

    if let Some(d0_res) = crate::past::l1h1_d0_past::try_inv_call_node_d0(
        timer,
        guard,
        counter,
        child,
        local_to_parent,
        parent_width,
        y,
        max_preds,
    ) {
        return d0_res;
    }

    let y_local: Vec<Nat> = local_to_parent
        .iter()
        .map(|&pv| y[pv as usize].clone())
        .collect();

    if k_max_opt.is_none() && timer_zero && !guard_zero {
        let mut cur = y_local.clone();
        let mut inner_steps = STEP_REGION_MAX_INNER_STEPS;
        for p in 1..=CALL_MAX_CYCLE_CHECK as u64 {
            if !step_region_bounded(child, &mut cur, &mut inner_steps) {
                break;
            }
            if cur == y_local {
                return make_cycle_ray(
                    y,
                    &y_local,
                    local_to_parent,
                    t,
                    c_opt,
                    parent_width,
                    p,
                    max_preds,
                    has_sink_op,
                    preds,
                    seen,
                );
            }
            if guard_local.is_some_and(|gl| cur[gl].is_zero()) {
                break;
            }
        }
    }

    let k_limit: u64 = match k_max_opt {
        Some(km) => km
            .to_u64()
            .map_or(CALL_MAX_DEPTH, |v| v.min(CALL_MAX_DEPTH)),
        None => CALL_MAX_DEPTH,
    };
    let k_max_exceeds_limit = k_max_opt.is_none()
        || k_max_opt.is_some_and(|km| km.to_u64().is_none_or(|v| v > CALL_MAX_DEPTH));

    let mut frontier: Vec<Vec<Nat>> = vec![y_local.clone()];
    let mut total_nodes: usize = 1;
    let mut hit_budget = false;

    for k in 1..=k_limit {
        let mut next_frontier: Vec<Vec<Nat>> = Vec::new();
        for u in &frontier {
            if *budget == 0 {
                hit_budget = true;
                break;
            }
            *budget -= 1;

            let remaining = CALL_MAX_NODES
                .saturating_sub(total_nodes + next_frontier.len())
                .min(*budget);
            let req = remaining.saturating_add(16).max(max_preds).max(16);
            let child_res = inv_region_concrete_budgeted(child, u, req, depth + 1, budget);
            let info = child_res.info;
            match info.kind {
                InDegreeKind::GardenOfEden => {}
                InDegreeKind::InfiniteRay => {
                    let need = max_preds.saturating_sub(preds.len()).max(2);
                    match check_guard_compatible_ray(
                        child,
                        u,
                        &info,
                        child_res.ray.as_ref(),
                        guard_local,
                        need,
                    ) {
                        RayCompat::Empty => {}
                        RayCompat::Infinite { witnesses, ray } => {
                            for v in witnesses {
                                if preds.len() >= max_preds {
                                    break;
                                }
                                let cand =
                                    lift_local_to_parent(y, &v, local_to_parent, t, c_opt, k);
                                push_unique(&mut preds, &mut seen, cand);
                            }
                            let parent_ray = ray.map(|(b_loc, d_loc)| RayWitness {
                                base: lift_local_to_parent(y, &b_loc, local_to_parent, t, c_opt, k),
                                dir: lift_dir_to_parent(&d_loc, local_to_parent, parent_width),
                                start_m: 0,
                            });
                            return ItemInvResult {
                                info: PastCellInfo {
                                    kind: InDegreeKind::InfiniteRay,
                                    exact_count: None,
                                    truncated: true,
                                    predecessors: preds,
                                    has_sink_op,
                                },
                                ray: parent_ray,
                            };
                        }
                        RayCompat::Unknown => hit_budget = true,
                    }
                }
                InDegreeKind::Finite => {
                    if info.truncated {
                        hit_budget = true;
                    }
                    for v in info.predecessors {
                        if guard_local.is_some_and(|gl| v[gl].is_zero()) {
                            continue;
                        }
                        if k_max_opt.is_none() && v == y_local {
                            return make_cycle_ray(
                                y,
                                &y_local,
                                local_to_parent,
                                t,
                                c_opt,
                                parent_width,
                                k,
                                max_preds,
                                has_sink_op,
                                preds,
                                seen,
                            );
                        }
                        if let Some(ec) = exact_count {
                            exact_count = ec.checked_add(1);
                        }
                        if preds.len() < max_preds {
                            let cand = lift_local_to_parent(y, &v, local_to_parent, t, c_opt, k);
                            push_unique(&mut preds, &mut seen, cand);
                        } else {
                            truncated = true;
                        }
                        if total_nodes + next_frontier.len() >= CALL_MAX_NODES || *budget == 0 {
                            hit_budget = true;
                            break;
                        }
                        next_frontier.push(v);
                    }
                }
                InDegreeKind::Unknown => hit_budget = true,
            }
            if hit_budget && frontier.len() > 16 {
                break;
            }
        }

        if next_frontier.is_empty() {
            return if !hit_budget {
                finite_item(exact_count, truncated, preds, has_sink_op)
            } else {
                unknown_item(has_sink_op, preds)
            };
        }
        if hit_budget {
            return unknown_item(has_sink_op, preds);
        }
        total_nodes += next_frontier.len();
        frontier = next_frontier;
    }

    if !k_max_exceeds_limit {
        finite_item(exact_count, truncated, preds, has_sink_op)
    } else {
        unknown_item(has_sink_op, preds)
    }
}
