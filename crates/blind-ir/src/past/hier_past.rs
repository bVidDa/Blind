//! Hierarchical backward pre-image engine (`inv_region_concrete`) for `RegionIr`.
//!
//! Extends flat `inv_prog_concrete` to depth-1 `CALL` regions (single or multiple
//! `RegionItem::CallNode`s with flat bodies, optionally surrounded by `FlatBlock`s)
//! under exact TIPL `CALL` semantics, soundly returning `InDegreeKind::Unknown`
//! whenever nesting `depth >= 2` or enumeration budgets are exceeded.
//!
//! Zero floating-point arithmetic, zero `blind-core` dependency, `wasm32`-clean.

use blind_bigint::Nat;
use rustc_hash::FxHashSet;

use crate::ir::{CompactOp, RegionIr, RegionItem};
use crate::past::concrete::{
    inv_prog_concrete, is_conservative_ops, step_ops_nat_in_place, InDegreeKind, PastCellInfo,
};

const CALL_MAX_DEPTH: u64 = 64;
const CALL_MAX_NODES: usize = 512;
const CALL_MAX_CYCLE_CHECK: usize = 64;
const ITEM_COMPOSE_MAX_INTERMEDIATE: usize = 256;

/// Returns `true` iff `ir` contains any pure sink op or any `CallNode` without a counter target.
fn region_has_sink_op(ir: &RegionIr) -> bool {
    ir.items.iter().any(|item| match item {
        RegionItem::FlatBlock(ops) => !is_conservative_ops(ops),
        RegionItem::CallNode { counter, child, .. } => {
            counter.is_none() || region_has_sink_op(child)
        }
    })
}

fn unknown_info(has_sink_op: bool, predecessors: Vec<Vec<Nat>>) -> PastCellInfo {
    PastCellInfo {
        kind: InDegreeKind::Unknown,
        exact_count: None,
        truncated: true,
        predecessors,
        has_sink_op,
    }
}

/// Optional ray certificate describing an infinite family `base + m * dir` (`m >= start_m`)
/// of valid predecessors of a single `RegionItem`.
#[derive(Debug, Clone)]
struct RayWitness {
    base: Vec<Nat>,
    dir: Vec<Nat>,
    start_m: u64,
}

#[derive(Debug, Clone)]
struct ItemInvResult {
    info: PastCellInfo,
    ray: Option<RayWitness>,
}

/// Returns `true` iff variable `var` is read or written by any item in `items`.
fn items_mention_var(items: &[RegionItem], var: u32) -> bool {
    for item in items {
        match item {
            RegionItem::FlatBlock(ops) => {
                for op in ops {
                    if op.src_slice().contains(&var)
                        || op.guard_slice().contains(&var)
                        || op.target_slice().contains(&var)
                    {
                        return true;
                    }
                }
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                local_to_parent,
                ..
            } => {
                if *timer == var
                    || *guard == Some(var)
                    || *counter == Some(var)
                    || local_to_parent.contains(&var)
                {
                    return true;
                }
            }
        }
    }
    false
}

/// Returns `true` iff variable `local_var` is written (source or target) by any op in `ops`.
fn ops_write_var(ops: &[CompactOp], local_var: u32) -> bool {
    ops.iter()
        .any(|op| op.src_slice().contains(&local_var) || op.target_slice().contains(&local_var))
}

/// Exact O(|ops|) certificate that for EVERY `m >= 0`, `step_ops_nat(ops, base + m * dir) == expected_y`.
///
/// Tracks affine state `(s, d)` representing `s + m * d` with `s >= 0, d >= 0`.
/// Whenever every op takes the exact same branch for all `m >= 0` and finishes with
/// `s == expected_y` and `d == 0`, the infinite ray is 100% mathematically certified.
fn certify_flat_ray(ops: &[CompactOp], base: &[Nat], dir: &[Nat], expected_y: &[Nat]) -> bool {
    if dir.iter().all(Nat::is_zero) {
        return false;
    }
    let mut s = base.to_vec();
    let mut d = dir.to_vec();

    for op in ops {
        if op.nsrc == 0 {
            continue;
        }
        // Check guards: must either be identically zero for all m >= 0 or strictly positive at m = 0.
        let mut guard_always_zero = false;
        for &g in op.guard_slice() {
            let gi = g as usize;
            if s[gi].is_zero() {
                if d[gi].is_zero() {
                    guard_always_zero = true;
                    break;
                }
                // Guard switches from 0 at m=0 to >0 at m>=1 -> shift base before certifying.
                return false;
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
                return false;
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
                return false;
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
                // Min branch crosses over at a finite m; shift base past crossover or fail.
                return false;
            };
            for &t in op.target_slice() {
                let ti = t as usize;
                s[ti].add_assign_ref(&amt_s);
                d[ti].add_assign_ref(&amt_d);
            }
        }
    }

    s == expected_y && d.iter().all(Nat::is_zero)
}

fn add_scaled(base: &[Nat], dir: &[Nat], m: u64) -> Vec<Nat> {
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

/// Try to extract a certified ray `base + m * dir` (`m >= 0`) from a flat `InfiniteRay` result.
fn try_extract_flat_ray(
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

    // If guarded and all sampled preds had v[gl] == 0, probe bumping gl by 1 on a few samples
    // (handles e.g. `body = [(gl||), (other||)]` where `inv_prog_concrete` only varies `other`).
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

    // 1. Try pairwise non-negative differences among valid samples.
    for i in 0..bases.len() {
        for j in (i + 1)..bases.len() {
            if let Some(dir) = sub_vec_nonneg(&bases[j], &bases[i]) {
                // Certify starting from `bases[j]` (so any 0->pos transition already happened).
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

    // 2. Try pure sink-op source directions and single-variable unit directions from valid bases.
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
    /// Zero predecessors in `B^{-1}(u)` satisfy `v[gl] > 0`.
    Empty,
    /// Certified infinitely many predecessors satisfy `v[gl] > 0`.
    Infinite {
        witnesses: Vec<Vec<Nat>>,
        ray: Option<(Vec<Nat>, Vec<Nat>)>,
    },
    /// Could not certify guard-compatible ray or emptiness.
    Unknown,
}

fn check_guard_compatible_ray(
    body_ops: &[CompactOp],
    child_width: usize,
    u: &[Nat],
    info: &PastCellInfo,
    guard_local: Option<usize>,
    need_witnesses: usize,
) -> RayCompat {
    let Some(gl) = guard_local else {
        let ray = try_extract_flat_ray(body_ops, child_width, u, &info.predecessors, None);
        return RayCompat::Infinite {
            witnesses: info.predecessors.clone(),
            ray,
        };
    };

    // Fast exact case: guard variable is never written by body_ops.
    if !ops_write_var(body_ops, gl as u32) {
        if u[gl].is_zero() {
            return RayCompat::Empty;
        }
        let ray = try_extract_flat_ray(body_ops, child_width, u, &info.predecessors, Some(gl));
        return RayCompat::Infinite {
            witnesses: info.predecessors.clone(),
            ray,
        };
    }

    // Guard is modified by body_ops: require a certified infinite ray with `v[gl] > 0`.
    if let Some((base, dir)) =
        try_extract_flat_ray(body_ops, child_width, u, &info.predecessors, Some(gl))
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

    RayCompat::Unknown
}

fn lift_local_to_parent(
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

fn lift_dir_to_parent(dir_local: &[Nat], local_to_parent: &[u32], parent_width: usize) -> Vec<Nat> {
    let mut dir_p = vec![Nat::ZERO; parent_width];
    for (i, &pv) in local_to_parent.iter().enumerate() {
        dir_p[pv as usize] = dir_local[i].clone();
    }
    dir_p
}

fn push_unique(preds: &mut Vec<Vec<Nat>>, seen: &mut FxHashSet<Vec<Nat>>, cand: Vec<Nat>) {
    if seen.insert(cand.clone()) {
        preds.push(cand);
    }
}

/// Exact backward pre-image of a single depth-1 `RegionItem::CallNode` at parent state `y`.
#[allow(clippy::too_many_arguments)]
fn inv_call_node(
    timer: u32,
    guard: Option<u32>,
    counter: Option<u32>,
    body_ops: &[CompactOp],
    child_width: usize,
    local_to_parent: &[u32],
    parent_width: usize,
    y: &[Nat],
    max_preds: usize,
) -> ItemInvResult {
    let t = timer as usize;
    let g_opt = guard.map(|v| v as usize);
    let c_opt = counter.map(|v| v as usize);
    let has_sink_op = c_opt.is_none() || !is_conservative_ops(body_ops);

    let timer_zero = y[t].is_zero();
    let guard_zero = g_opt.is_some_and(|g| y[g].is_zero());

    // Step A: Exit-condition Garden of Eden check.
    // Loop cannot exit (and cannot skip via k=0) with both timer > 0 and guard > 0.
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

    // Step B: k = 0 branch (always valid since timer_zero || guard_zero).
    let mut preds = Vec::with_capacity(max_preds.min(16));
    let mut seen: FxHashSet<Vec<Nat>> = FxHashSet::default();
    let mut truncated = false;
    if max_preds > 0 {
        push_unique(&mut preds, &mut seen, y.to_vec());
    } else {
        truncated = true;
    }
    let mut exact_count: Option<u64> = Some(1);

    // Step C: Early checks when k >= 1 is impossible.
    let k_max_opt: Option<&Nat> = c_opt.map(|c| &y[c]);
    if k_max_opt.is_some_and(Nat::is_zero) {
        return ItemInvResult {
            info: PastCellInfo {
                kind: InDegreeKind::Finite,
                exact_count: Some(1),
                truncated,
                predecessors: preds,
                has_sink_op,
            },
            ray: None,
        };
    }

    let guard_local: Option<usize> =
        g_opt.and_then(|g| local_to_parent.iter().position(|&pv| pv == g as u32));
    if g_opt.is_some() && guard_local.is_none() && guard_zero {
        // Guard is untouched by body and currently 0 -> k >= 1 can never enter.
        return ItemInvResult {
            info: PastCellInfo {
                kind: InDegreeKind::Finite,
                exact_count: Some(1),
                truncated,
                predecessors: preds,
                has_sink_op,
            },
            ray: None,
        };
    }

    // Step D: Build local target state y_local.
    let y_local: Vec<Nat> = local_to_parent
        .iter()
        .map(|&pv| y[pv as usize].clone())
        .collect();

    // Step E: Fast forward cycle/fixed-point detection when k is unbounded (`counter == None`).
    // If y[timer] == 0 and y[guard] > 0 (when guarded) and `body^p(y_local) == y_local`
    // keeping guard > 0 on every step, then x = y + (m * p) * e_timer maps to y for all m >= 1.
    if k_max_opt.is_none() && timer_zero && !guard_zero {
        let mut cur = y_local.clone();
        for p in 1..=CALL_MAX_CYCLE_CHECK as u64 {
            step_ops_nat_in_place(body_ops, &mut cur);
            if cur == y_local {
                let mut m = 1u64;
                while preds.len() < max_preds {
                    let cand = lift_local_to_parent(y, &y_local, local_to_parent, t, c_opt, m * p);
                    push_unique(&mut preds, &mut seen, cand);
                    m += 1;
                }
                let mut dir = vec![Nat::ZERO; parent_width];
                dir[t] = Nat::from_u64(p);
                return ItemInvResult {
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
                };
            }
            if guard_local.is_some_and(|gl| cur[gl].is_zero()) {
                break;
            }
        }
    }

    // Step F: Exact backward BFS over k = 1..=k_limit.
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
            let remaining = CALL_MAX_NODES.saturating_sub(total_nodes + next_frontier.len());
            let req = remaining.saturating_add(16).max(max_preds).max(16);
            let info = inv_prog_concrete(body_ops, child_width, u, req);
            match info.kind {
                InDegreeKind::GardenOfEden => {}
                InDegreeKind::InfiniteRay => {
                    let need = max_preds.saturating_sub(preds.len()).max(2);
                    match check_guard_compatible_ray(
                        body_ops,
                        child_width,
                        u,
                        &info,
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
                        RayCompat::Unknown => {
                            hit_budget = true;
                        }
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
                        // Unbounded k revisiting y_local proves a valid cycle of period k -> InfiniteRay!
                        if k_max_opt.is_none() && v == y_local {
                            let mut m = 1u64;
                            while preds.len() < max_preds {
                                let cand = lift_local_to_parent(
                                    y,
                                    &y_local,
                                    local_to_parent,
                                    t,
                                    c_opt,
                                    m * k,
                                );
                                push_unique(&mut preds, &mut seen, cand);
                                m += 1;
                            }
                            let mut dir = vec![Nat::ZERO; parent_width];
                            dir[t] = Nat::from_u64(k);
                            return ItemInvResult {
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
                            };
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
                        if total_nodes + next_frontier.len() >= CALL_MAX_NODES {
                            hit_budget = true;
                            break;
                        }
                        next_frontier.push(v);
                    }
                }
                InDegreeKind::Unknown => {
                    hit_budget = true;
                }
            }
            if hit_budget && frontier.len() > 16 {
                break;
            }
        }

        if next_frontier.is_empty() {
            if !hit_budget {
                // Backward search saturated completely!
                return ItemInvResult {
                    info: PastCellInfo {
                        kind: InDegreeKind::Finite,
                        exact_count,
                        truncated,
                        predecessors: preds,
                        has_sink_op,
                    },
                    ray: None,
                };
            }
            return ItemInvResult {
                info: unknown_info(has_sink_op, preds),
                ray: None,
            };
        }

        if hit_budget {
            return ItemInvResult {
                info: unknown_info(has_sink_op, preds),
                ray: None,
            };
        }

        total_nodes += next_frontier.len();
        frontier = next_frontier;
    }

    // Reached k == k_limit without hitting node budget.
    if !k_max_exceeds_limit {
        ItemInvResult {
            info: PastCellInfo {
                kind: InDegreeKind::Finite,
                exact_count,
                truncated,
                predecessors: preds,
                has_sink_op,
            },
            ray: None,
        }
    } else {
        ItemInvResult {
            info: unknown_info(has_sink_op, preds),
            ray: None,
        }
    }
}

fn inv_single_item(
    item: &RegionItem,
    parent_width: usize,
    y: &[Nat],
    max_preds: usize,
) -> ItemInvResult {
    match item {
        RegionItem::FlatBlock(ops) => {
            let info = inv_prog_concrete(ops, parent_width, y, max_preds);
            let ray = if info.kind == InDegreeKind::InfiniteRay {
                try_extract_flat_ray(ops, parent_width, y, &info.predecessors, None).map(
                    |(base, dir)| RayWitness {
                        base,
                        dir,
                        start_m: 0,
                    },
                )
            } else {
                None
            };
            ItemInvResult { info, ray }
        }
        RegionItem::CallNode {
            timer,
            guard,
            counter,
            child,
            local_to_parent,
        } => {
            let Some(body_ops) = child.flat_ops() else {
                return ItemInvResult {
                    info: unknown_info(region_has_sink_op(child) || counter.is_none(), Vec::new()),
                    ray: None,
                };
            };
            inv_call_node(
                *timer,
                *guard,
                *counter,
                body_ops,
                child.width,
                local_to_parent,
                parent_width,
                y,
                max_preds,
            )
        }
    }
}

/// Invert `items[0..=idx]` backwards at target state `y`.
fn inv_items_rec(
    items: &[RegionItem],
    idx: usize,
    width: usize,
    y: &[Nat],
    max_preds: usize,
    has_sink_op: bool,
) -> PastCellInfo {
    if idx == 0 {
        let mut res = inv_single_item(&items[0], width, y, max_preds).info;
        res.has_sink_op = has_sink_op;
        return res;
    }

    let suffix_res = inv_single_item(&items[idx], width, y, ITEM_COMPOSE_MAX_INTERMEDIATE);
    let prefix = &items[..idx];

    match suffix_res.info.kind {
        InDegreeKind::GardenOfEden => PastCellInfo {
            kind: InDegreeKind::GardenOfEden,
            exact_count: Some(0),
            truncated: false,
            predecessors: Vec::new(),
            has_sink_op,
        },
        InDegreeKind::Finite if !suffix_res.info.truncated => {
            let mut preds = Vec::with_capacity(max_preds.min(16));
            let mut seen: FxHashSet<Vec<Nat>> = FxHashSet::default();
            let mut exact_count: Option<u64> = Some(0);
            let mut truncated = false;
            let mut saw_unknown = false;

            for z in &suffix_res.info.predecessors {
                let need = max_preds.saturating_sub(preds.len()).max(1);
                let sub = inv_items_rec(prefix, idx - 1, width, z, need, has_sink_op);
                match sub.kind {
                    InDegreeKind::GardenOfEden => {}
                    InDegreeKind::InfiniteRay => {
                        for p in sub.predecessors {
                            if preds.len() < max_preds {
                                push_unique(&mut preds, &mut seen, p);
                            }
                        }
                        return PastCellInfo {
                            kind: InDegreeKind::InfiniteRay,
                            exact_count: None,
                            truncated: true,
                            predecessors: preds,
                            has_sink_op,
                        };
                    }
                    InDegreeKind::Unknown => {
                        saw_unknown = true;
                        for p in sub.predecessors {
                            if preds.len() < max_preds {
                                push_unique(&mut preds, &mut seen, p);
                            }
                        }
                    }
                    InDegreeKind::Finite => {
                        exact_count = match (exact_count, sub.exact_count) {
                            (Some(a), Some(b)) => a.checked_add(b),
                            _ => None,
                        };
                        truncated |= sub.truncated;
                        for p in sub.predecessors {
                            if preds.len() < max_preds {
                                push_unique(&mut preds, &mut seen, p);
                            } else {
                                truncated = true;
                            }
                        }
                    }
                }
            }

            if saw_unknown {
                return unknown_info(has_sink_op, preds);
            }
            if exact_count == Some(0) && preds.is_empty() && !truncated {
                PastCellInfo {
                    kind: InDegreeKind::GardenOfEden,
                    exact_count: Some(0),
                    truncated: false,
                    predecessors: Vec::new(),
                    has_sink_op,
                }
            } else {
                PastCellInfo {
                    kind: InDegreeKind::Finite,
                    exact_count,
                    truncated,
                    predecessors: preds,
                    has_sink_op,
                }
            }
        }
        InDegreeKind::InfiniteRay => {
            let mut preds = Vec::with_capacity(max_preds.min(16));
            let mut seen: FxHashSet<Vec<Nat>> = FxHashSet::default();

            // 1. If the suffix ray varies only variables untouched by `prefix`, any single
            //    predecessor of `ray.base` under `prefix` immediately lifts to an InfiniteRay!
            if let Some(ray) = &suffix_res.ray {
                let ray_independent = ray
                    .dir
                    .iter()
                    .enumerate()
                    .all(|(v, dv)| dv.is_zero() || !items_mention_var(prefix, v as u32));
                if ray_independent {
                    let probe_z = add_scaled(&ray.base, &ray.dir, ray.start_m);
                    let sub = inv_items_rec(prefix, idx - 1, width, &probe_z, 1, has_sink_op);
                    if let Some(x0) = sub.predecessors.first() {
                        for m in 0..max_preds as u64 {
                            push_unique(&mut preds, &mut seen, add_scaled(x0, &ray.dir, m));
                        }
                        return PastCellInfo {
                            kind: InDegreeKind::InfiniteRay,
                            exact_count: None,
                            truncated: true,
                            predecessors: preds,
                            has_sink_op,
                        };
                    }
                }
            }

            // 2. Otherwise check sampled suffix witnesses for an InfiniteRay in `prefix`.
            for z in suffix_res.info.predecessors.iter().take(16) {
                let need = max_preds.saturating_sub(preds.len()).max(1);
                let sub = inv_items_rec(prefix, idx - 1, width, z, need, has_sink_op);
                for p in sub.predecessors {
                    if preds.len() < max_preds {
                        push_unique(&mut preds, &mut seen, p);
                    }
                }
                if sub.kind == InDegreeKind::InfiniteRay {
                    return PastCellInfo {
                        kind: InDegreeKind::InfiniteRay,
                        exact_count: None,
                        truncated: true,
                        predecessors: preds,
                        has_sink_op,
                    };
                }
            }

            unknown_info(has_sink_op, preds)
        }
        // Truncated Finite or Unknown suffix: only upgrade to InfiniteRay if a sampled branch proves it.
        InDegreeKind::Finite | InDegreeKind::Unknown => {
            let mut preds = Vec::with_capacity(max_preds.min(16));
            let mut seen: FxHashSet<Vec<Nat>> = FxHashSet::default();
            for z in suffix_res.info.predecessors.iter().take(16) {
                let need = max_preds.saturating_sub(preds.len()).max(1);
                let sub = inv_items_rec(prefix, idx - 1, width, z, need, has_sink_op);
                for p in sub.predecessors {
                    if preds.len() < max_preds {
                        push_unique(&mut preds, &mut seen, p);
                    }
                }
                if sub.kind == InDegreeKind::InfiniteRay {
                    return PastCellInfo {
                        kind: InDegreeKind::InfiniteRay,
                        exact_count: None,
                        truncated: true,
                        predecessors: preds,
                        has_sink_op,
                    };
                }
            }
            unknown_info(has_sink_op, preds)
        }
    }
}

/// Exact 1-pass concrete backward pre-image `R^{-1}(y)` for any `RegionIr`.
///
/// - Flat regions (`ir.flat_ops()`) delegate directly to [`inv_prog_concrete`].
/// - Depth-1 `CALL` regions (`ir.depth == 1`) invert exact TIPL `CALL` semantics across
///   both `k = 0` (no-fire) and `k >= 1` (iterated body with header timer/guard/counter).
/// - Nested regions (`ir.depth >= 2`) or budget-exceeded searches soundly return
///   [`InDegreeKind::Unknown`] (never falsely reporting `GardenOfEden`, `InDeg1`, or `Finite`).
#[must_use]
pub fn inv_region_concrete(ir: &RegionIr, y: &[Nat], max_preds: usize) -> PastCellInfo {
    assert_eq!(y.len(), ir.width, "state length must equal region width");

    if let Some(ops) = ir.flat_ops() {
        return inv_prog_concrete(ops, ir.width, y, max_preds);
    }

    let has_sink_op = region_has_sink_op(ir);
    if ir.items.is_empty() {
        return PastCellInfo {
            kind: InDegreeKind::Finite,
            exact_count: Some(1),
            truncated: max_preds == 0,
            predecessors: if max_preds > 0 {
                vec![y.to_vec()]
            } else {
                Vec::new()
            },
            has_sink_op: false,
        };
    }

    if ir.depth >= 2 {
        return unknown_info(has_sink_op, Vec::new());
    }

    inv_items_rec(
        &ir.items,
        ir.items.len() - 1,
        ir.width,
        y,
        max_preds,
        has_sink_op,
    )
}
