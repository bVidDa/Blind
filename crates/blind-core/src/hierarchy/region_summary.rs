//! Bottom-up per-`RegionIr` summary cache (`RegionSummary`) for hierarchical execution.
//!
//! Zero floats, `wasm32`-clean, cached ephemerally in `Pool::hier_cache` via `HierAux`.

use std::sync::Arc;

use blind_bigint::{BitBudget, Nat};
use blind_ir::{region_from_flat_ops, CompactOp, IrHash, RegionIr, RegionItem};
use rustc_hash::FxHashMap;

use crate::d0::{NatMatrix, SupportHash, SupportMatrix};
use crate::hierarchy::clock_query::build_child_orbit;
use crate::hierarchy::countdown_timer::is_countdown_timer_closed_l0;
use crate::hierarchy::hier_prove::region_ops_count;
use crate::hierarchy::l1h1_d0::outer_exec::{
    build_l1h1_d0_support_orbit, compile_l1h1_d0_k_pass_matrix,
};
use crate::hierarchy::l1h1_d0::L1H1D0Plan;
use crate::hierarchy::l2_alg_loops::has_l2_alg_plan;
use crate::hierarchy::lift::{
    build_tree_pass, eval_pure_d0_tree_matrix, has_no_duplicates, verify_timers,
};
use crate::hierarchy::macro_lower::try_macro_lower_child_flat_direct;
use crate::hierarchy::partial_auto::{certify_idempotent_call, IdempotentCert};
use crate::hierarchy::step_region_with_pool;
use crate::hierarchy::summary::eval_guarded_d0_const_matrix;
use crate::pool::evict::ChildOrbit;
use crate::pool::hier_aux::DISPATCH_NO_SUMMARY;
use crate::pool::Pool;
use crate::types::EvalError;

const MAX_SUMMARY_DEPTH: usize = 16;
const MAX_D0_MATRIX_WIDTH: usize = 32;
const MAX_SUPPORT_ORBIT_STEPS: usize = 256;
const MAX_ORBIT_BITS: u64 = 512;

/// Sound upper bound on coordinate value growth across passes of a `RegionIr`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GrowthSummary {
    Bounded,
    Polynomial,
    Exponential,
    Tower,
}

/// Static zero/nonzero support properties of a `RegionIr`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SupportSummary {
    /// Variables (`v < 64`) whose zero/nonzero support follows pure D0 dynamics without delta/guard taint.
    pub d0_exact_mask: u64,
    /// Variables (`v < 64`) never targeted by any op or counter (absorbing at zero once zeroed).
    pub absorbing_mask: u64,
    /// Cached `SupportHash` when the region has an exact flat D0 `SupportMatrix` (`width <= 64`).
    pub flat_support_hash: Option<SupportHash>,
    /// Minimum passes guaranteed never to zero any consumed variable (`None` if pass 1 can exit).
    pub guard_safe_min_k: Option<u64>,
    /// `true` iff the region's support transition stabilizes in at most one pass (`S^2 == S`).
    pub support_idempotent: bool,
}

/// Bottom-up execution plan selected for a callee `RegionIr`.
#[derive(Clone, Debug)]
pub enum ChildEvalPlan {
    FlatPureD0,
    FlatGuardedD0,
    FlatBoundedDelta,
    FlatMacroLowered,
    PureD0TreeConstTimer,
    Idempotent { k: usize, full: bool },
    L2Alg,
    L1H1D0(Arc<L1H1D0Plan>),
    CountdownClosed,
    General,
}

/// Bottom-up structural, growth, support, and dispatch summary for one `RegionIr`.
#[derive(Clone, Debug)]
pub struct RegionSummary {
    pub ir_hash: IrHash,
    pub width: usize,
    pub depth: usize,
    pub is_pure_d0_tree: bool,
    pub has_local_deltas: bool,
    pub has_local_guards: bool,
    pub growth: GrowthSummary,
    pub support: SupportSummary,
    pub child_eval_plan: ChildEvalPlan,
    pub approx_bytes_cached: usize,
}

impl RegionSummary {
    /// Returns `true` iff `gl` is statically guaranteed not to hit zero within `passes`.
    #[inline]
    #[must_use]
    pub fn is_guard_local_safe(&self, region: &RegionIr, gl: usize, passes: &Nat) -> bool {
        !region.ports.consumes().contains(&(gl as u32))
            || self
                .support
                .guard_safe_min_k
                .is_some_and(|k| passes <= &Nat::from_u64(k))
    }

    /// Returns `true` iff `v` (`v < 64`) is absorbing at zero in this region.
    #[inline]
    #[must_use]
    pub const fn is_absorbing(&self, v: usize) -> bool {
        v < 64 && ((self.support.absorbing_mask >> v) & 1) != 0
    }
}

#[inline]
const fn full_mask_u64(width: usize) -> u64 {
    if width == 0 {
        0
    } else if width >= 64 {
        u64::MAX
    } else {
        (1u64 << width) - 1
    }
}

#[inline]
fn mask_from_nats(vals: &[Nat]) -> u64 {
    vals.iter()
        .enumerate()
        .take(64)
        .fold(0u64, |m, (i, v)| m | (u64::from(!v.is_zero()) << i))
}

fn local_flags(region: &RegionIr) -> (bool, bool) {
    let (mut has_local_deltas, mut has_local_guards) = (false, false);
    for item in &region.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                for op in ops {
                    has_local_deltas |= op.is_delta();
                    has_local_guards |= op.nguard > 0;
                }
            }
            RegionItem::CallNode { guard, .. } => {
                has_local_guards |= guard.is_some();
            }
        }
    }
    (has_local_deltas, has_local_guards)
}

fn compute_absorbing_mask(region: &RegionIr, child_sums: &[Option<Arc<RegionSummary>>]) -> u64 {
    let all = full_mask_u64(region.width);
    let mut targeted = 0u64;
    for (idx, item) in region.items.iter().enumerate() {
        match item {
            RegionItem::FlatBlock(ops) => {
                for op in ops {
                    for &t in op.target_slice() {
                        if t < 64 {
                            targeted |= 1u64 << t;
                        }
                    }
                }
            }
            RegionItem::CallNode {
                counter,
                local_to_parent: l2p,
                ..
            } => {
                if let Some(c) = *counter {
                    if c < 64 {
                        targeted |= 1u64 << c;
                    }
                }
                let child_abs = child_sums[idx]
                    .as_ref()
                    .map_or(0u64, |s| s.support.absorbing_mask);
                for (li, &pv) in l2p.iter().enumerate() {
                    if pv < 64 && (li >= 64 || ((child_abs >> li) & 1) == 0) {
                        targeted |= 1u64 << pv;
                    }
                }
            }
        }
    }
    all & !targeted
}

fn compute_d0_exact_mask(region: &RegionIr, child_sums: &[Option<Arc<RegionSummary>>]) -> u64 {
    let all = full_mask_u64(region.width);
    if !region.has_deltas && !region.has_guards {
        return all;
    }
    let mut tainted = 0u64;
    let mark = |v: u32, m: &mut u64| {
        if v < 64 {
            *m |= 1u64 << v;
        }
    };
    for (idx, item) in region.items.iter().enumerate() {
        match item {
            RegionItem::FlatBlock(ops) => {
                for op in ops {
                    if op.is_delta() || op.nguard > 0 {
                        for &v in op.src_slice().iter().chain(op.target_slice()) {
                            mark(v, &mut tainted);
                        }
                    }
                }
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent: l2p,
            } => {
                let csum = child_sums[idx].as_ref();
                let child_d0 = csum.map_or(0u64, |s| s.support.d0_exact_mask);
                let call_guarded = guard.is_some() || child.has_guards || child.has_deltas;
                if call_guarded {
                    mark(*timer, &mut tainted);
                    if let Some(c) = *counter {
                        mark(c, &mut tainted);
                    }
                }
                for (li, &pv) in l2p.iter().enumerate() {
                    if guard.is_some() || li >= 64 || ((child_d0 >> li) & 1) == 0 {
                        mark(pv, &mut tainted);
                    }
                }
            }
        }
    }
    loop {
        let prev = tainted;
        for item in &region.items {
            match item {
                RegionItem::FlatBlock(ops) => {
                    for op in ops {
                        let dep = op
                            .src_slice()
                            .iter()
                            .chain(op.guard_slice())
                            .any(|&v| v < 64 && ((tainted >> v) & 1) != 0);
                        if dep {
                            for &v in op.src_slice().iter().chain(op.target_slice()) {
                                mark(v, &mut tainted);
                            }
                        }
                    }
                }
                RegionItem::CallNode {
                    timer,
                    guard,
                    counter,
                    child,
                    local_to_parent: l2p,
                } => {
                    let dep = (*timer < 64 && ((tainted >> *timer) & 1) != 0)
                        || guard.is_some_and(|g| g < 64 && ((tainted >> g) & 1) != 0)
                        || child.ports.reads().any(|lv| {
                            let pv = l2p[lv as usize];
                            pv < 64 && ((tainted >> pv) & 1) != 0
                        });
                    if dep {
                        mark(*timer, &mut tainted);
                        if let Some(c) = *counter {
                            mark(c, &mut tainted);
                        }
                        for lv in child.ports.writes() {
                            mark(l2p[lv as usize], &mut tainted);
                        }
                    }
                }
            }
        }
        if tainted == prev {
            break;
        }
    }
    all & !tainted
}

/// Exact zero-float growth classification for a non-negative integer matrix `M` (`w <= 32`).
fn classify_matrix_growth(m: &NatMatrix) -> GrowthSummary {
    let w = m.rows;
    if w == 0 {
        return GrowthSummary::Bounded;
    }
    // Directed edges u -> v iff M[v, u] > 0 (mass flows from col u to row v).
    let mut adj = vec![0u64; w];
    let mut multi_edge = vec![0u64; w];
    for r in 0..w {
        for c in 0..w {
            let val = m.get(r, c);
            if !val.is_zero() {
                adj[c] |= 1u64 << r;
                if !val.is_one() {
                    multi_edge[c] |= 1u64 << r;
                }
            }
        }
    }
    // Floyd-Warshall reachability on bitmasks (w <= 32).
    let mut reach = adj.clone();
    for k in 0..w {
        let rk = reach[k];
        for r in &mut reach {
            if ((*r >> k) & 1) != 0 {
                *r |= rk;
            }
        }
    }
    // Identify SCCs and check if any cyclic SCC has spectral radius > 1.
    let mut scc_id = vec![usize::MAX; w];
    let mut scc_cyclic = Vec::new();
    for i in 0..w {
        if scc_id[i] != usize::MAX {
            continue;
        }
        let cid = scc_cyclic.len();
        let mut comp_mask = 1u64 << i;
        scc_id[i] = cid;
        for j in (i + 1)..w {
            if ((reach[i] >> j) & 1) != 0 && ((reach[j] >> i) & 1) != 0 {
                scc_id[j] = cid;
                comp_mask |= 1u64 << j;
            }
        }
        let is_cyclic = comp_mask.count_ones() > 1 || ((adj[i] >> i) & 1) != 0;
        if is_cyclic {
            for u in 0..w {
                if ((comp_mask >> u) & 1) != 0 {
                    let in_scc = adj[u] & comp_mask;
                    if in_scc.count_ones() > 1 || (multi_edge[u] & comp_mask) != 0 {
                        return GrowthSummary::Exponential;
                    }
                }
            }
        }
        scc_cyclic.push((comp_mask, is_cyclic));
    }
    // If all cyclic SCCs are weight-1 permutations, check for a path between two distinct cyclic SCCs.
    for (ci, &(mask_a, cyc_a)) in scc_cyclic.iter().enumerate() {
        if !cyc_a {
            continue;
        }
        let rep_a = mask_a.trailing_zeros() as usize;
        for (cj, &(mask_b, cyc_b)) in scc_cyclic.iter().enumerate() {
            if ci != cj && cyc_b && (reach[rep_a] & mask_b) != 0 {
                return GrowthSummary::Polynomial;
            }
        }
    }
    GrowthSummary::Bounded
}

fn classify_flat_ops_growth(ops: &[CompactOp], width: usize) -> GrowthSummary {
    if ops.iter().all(|o| o.ntarget <= 1) {
        return GrowthSummary::Bounded;
    }
    if width <= MAX_D0_MATRIX_WIDTH && ops.iter().all(|o| !o.is_delta() && o.nguard == 0) {
        return classify_matrix_growth(&NatMatrix::from_d0_ops(ops, width));
    }
    // Over-approximate guarded/delta flat ops by dropping guards and projecting delta sources.
    if width <= MAX_D0_MATRIX_WIDTH {
        let approx: Vec<CompactOp> = ops
            .iter()
            .filter(|o| o.nsrc > 0)
            .map(|o| CompactOp::from_slices(&[o.sources[0]], &[], o.target_slice()))
            .collect();
        return classify_matrix_growth(&NatMatrix::from_d0_ops(&approx, width));
    }
    GrowthSummary::Exponential
}

fn classify_region_growth(
    region: &RegionIr,
    lowered_flat: Option<&[CompactOp]>,
    child_sums: &[Option<Arc<RegionSummary>>],
) -> GrowthSummary {
    if let Some(ops) = lowered_flat.or_else(|| region.flat_ops()) {
        return classify_flat_ops_growth(ops, region.width);
    }
    let mut max_child = GrowthSummary::Bounded;
    let mut any_written_timer = false;
    for (idx, item) in region.items.iter().enumerate() {
        if let RegionItem::CallNode { timer, .. } = item {
            if region.ports.writes().contains(timer) {
                any_written_timer = true;
            }
            if let Some(cs) = child_sums[idx].as_ref() {
                max_child = match (max_child, cs.growth) {
                    (GrowthSummary::Tower, _) | (_, GrowthSummary::Tower) => GrowthSummary::Tower,
                    (GrowthSummary::Exponential, _) | (_, GrowthSummary::Exponential) => {
                        GrowthSummary::Exponential
                    }
                    (GrowthSummary::Polynomial, _) | (_, GrowthSummary::Polynomial) => {
                        GrowthSummary::Polynomial
                    }
                    _ => GrowthSummary::Bounded,
                };
            }
        }
    }
    match max_child {
        GrowthSummary::Tower => GrowthSummary::Tower,
        GrowthSummary::Exponential => {
            if any_written_timer {
                GrowthSummary::Tower
            } else {
                GrowthSummary::Exponential
            }
        }
        GrowthSummary::Polynomial => {
            if any_written_timer {
                GrowthSummary::Exponential
            } else {
                GrowthSummary::Polynomial
            }
        }
        GrowthSummary::Bounded => {
            let has_dup = region.items.iter().any(|it| match it {
                RegionItem::FlatBlock(ops) => ops.iter().any(|o| o.ntarget >= 2),
                RegionItem::CallNode { .. } => false,
            });
            if has_dup {
                GrowthSummary::Exponential
            } else if any_written_timer {
                GrowthSummary::Polynomial
            } else {
                GrowthSummary::Bounded
            }
        }
    }
}

/// Collect all variables that can gain value anywhere inside `region` (targets and counters).
fn collect_produced_vars(region: &RegionIr, out: &mut [bool]) {
    for item in &region.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                for op in ops {
                    for &t in op.target_slice() {
                        out[t as usize] = true;
                    }
                }
            }
            RegionItem::CallNode {
                counter,
                child,
                local_to_parent: l2p,
                ..
            } => {
                if let Some(c) = *counter {
                    out[c as usize] = true;
                }
                let mut sub = vec![false; child.width];
                collect_produced_vars(child, &mut sub);
                for (li, &p) in sub.iter().enumerate() {
                    if p {
                        out[l2p[li] as usize] = true;
                    }
                }
            }
        }
    }
}

#[inline]
fn mask_u64_slice(sl: &[u32]) -> u64 {
    sl.iter().fold(0u64, |m, &v| m | (1u64 << v))
}

/// Core recursive Simon-idempotent (`F^{k+1} = F^k`) certifier for `L1+` `RegionIr`.
///
/// Partitions top-level `CallNode`s into:
/// - Case A (Pass-1 dead): `!l2p.contains(t) && !produced[t] && g.is_none_or(|gv| !produced[gv])`.
/// - Case B (live idempotent child): child certified `Idempotent { k_c, full: true }` with header
///   disjointness, body isolation from `FlatBlock`s/headers/other Case-B calls (except shared
///   global `write_only` sinks), and `residual_ops` (all `FlatBlock` ops + Case-B header ops)
///   certified idempotent in `k_res` passes.
///
/// Exact bound: `k = has_case_a + k_res + max(k_c) <= 6`, unconditional `full = true`.
fn certify_tree_idempotent_core(
    region: &RegionIr,
    mut child_idem: impl FnMut(usize, &RegionIr) -> Option<(usize, bool)>,
) -> Option<(usize, bool)> {
    if !region.has_calls || region.width == 0 || region.width > 64 {
        return None;
    }
    let mut produced = vec![false; region.width];
    collect_produced_vars(region, &mut produced);
    let global_wo = region.ports.write_only_mask;

    let mut has_case_a = false;
    let mut max_kc = 0usize;
    let mut residual_ops = Vec::new();
    let mut flat_and_hdr_mask = 0u64;
    let mut case_b_bodies: Vec<u64> = Vec::new();

    for (idx, item) in region.items.iter().enumerate() {
        match item {
            RegionItem::FlatBlock(ops) => {
                for op in ops {
                    flat_and_hdr_mask |= mask_u64_slice(op.src_slice())
                        | mask_u64_slice(op.guard_slice())
                        | mask_u64_slice(op.target_slice());
                }
                residual_ops.extend_from_slice(ops);
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent: l2p,
            } => {
                if l2p.len() != child.width || !has_no_duplicates(l2p) {
                    return None;
                }
                let is_case_a = !l2p.contains(timer)
                    && !produced[*timer as usize]
                    && guard.is_none_or(|g| !produced[g as usize]);
                if is_case_a {
                    has_case_a = true;
                    continue;
                }
                let (k_c, child_full) = child_idem(idx, child)?;
                if !child_full || k_c > 6 {
                    return None;
                }
                let t = *timer;
                if guard.is_some_and(|g| g == t)
                    || counter.is_some_and(|c| c == t || *guard == Some(c))
                {
                    return None;
                }
                let hdr_mask =
                    (1u64 << t) | guard.map_or(0, |g| 1u64 << g) | counter.map_or(0, |c| 1u64 << c);
                let l2p_mask = mask_u64_slice(l2p);
                if (l2p_mask & hdr_mask) != 0 {
                    return None;
                }
                flat_and_hdr_mask |= hdr_mask;
                case_b_bodies.push(l2p_mask & !global_wo);
                max_kc = max_kc.max(k_c);
                let g_sl: [u32; 1] = [guard.unwrap_or(0)];
                let c_sl: [u32; 1] = [counter.unwrap_or(0)];
                residual_ops.push(CompactOp::from_slices(
                    &[t],
                    if guard.is_some() { &g_sl[..1] } else { &[] },
                    if counter.is_some() { &c_sl[..1] } else { &[] },
                ));
            }
        }
    }

    let mut seen_bodies = 0u64;
    for body_non_wo in case_b_bodies {
        if (body_non_wo & flat_and_hdr_mask) != 0 || (body_non_wo & seen_bodies) != 0 {
            return None;
        }
        seen_bodies |= body_non_wo;
    }

    let k_res = if residual_ops.is_empty() {
        0
    } else {
        let flat_ir = region_from_flat_ops(residual_ops, region.width);
        certify_idempotent_call(&flat_ir, None)?.k
    };
    let k = usize::from(has_case_a) + k_res + max_kc;
    (k <= 6).then_some((k, true))
}

fn certify_tree_idempotent(
    region: &RegionIr,
    child_sums: &[Option<Arc<RegionSummary>>],
) -> Option<(usize, bool)> {
    certify_tree_idempotent_core(region, |idx, _| {
        match child_sums[idx].as_ref()?.child_eval_plan {
            ChildEvalPlan::Idempotent { k, full } => Some((k, full)),
            _ => None,
        }
    })
}

/// Pure static zero-`Pool` recursive Simon-idempotent certifier for `L1+` regions
/// (`depth <= 8`, `ops <= 64`), returning unconditional `full = true`.
#[must_use]
pub(crate) fn certify_tree_idempotent_static(region: &RegionIr) -> Option<IdempotentCert> {
    if !region.has_calls || region.depth > 8 || region_ops_count(region) > 64 {
        return None;
    }
    fn rec(r: &RegionIr) -> Option<(usize, bool)> {
        if r.flat_ops().is_some() {
            let c = certify_idempotent_call(r, None)?;
            return Some((c.k, c.full));
        }
        certify_tree_idempotent_core(r, |_, child| rec(child))
    }
    let (k, full) = rec(region)?;
    Some(IdempotentCert { k, full })
}

fn support_matrix_is_idempotent(sm: &SupportMatrix) -> bool {
    if sm.width > 64 {
        return false;
    }
    for c in 0..sm.width {
        let once = sm.cols_reach[c].words[0];
        let twice = sm.step_u64(once);
        if twice != once {
            return false;
        }
    }
    true
}

fn matrix_preserves_all_positives(m: &NatMatrix) -> bool {
    (0..m.rows).all(|i| !m.get(i, i).is_zero())
}

fn choose_child_eval_plan(
    region: &RegionIr,
    is_pure_d0_tree: bool,
    growth: GrowthSummary,
    lowered_flat: Option<&[CompactOp]>,
    l1h1_plan: Option<Arc<L1H1D0Plan>>,
    child_sums: &[Option<Arc<RegionSummary>>],
) -> ChildEvalPlan {
    if region.flat_ops().is_some() {
        if !region.has_deltas && !region.has_guards {
            return ChildEvalPlan::FlatPureD0;
        }
        if !region.has_deltas && region.has_guards {
            return ChildEvalPlan::FlatGuardedD0;
        }
        if let Some(cert) = certify_idempotent_call(region, None) {
            return ChildEvalPlan::Idempotent {
                k: cert.k,
                full: cert.full,
            };
        }
        if region.has_deltas && growth == GrowthSummary::Bounded {
            return ChildEvalPlan::FlatBoundedDelta;
        }
        return ChildEvalPlan::General;
    }
    if has_l2_alg_plan(region) {
        return ChildEvalPlan::L2Alg;
    }
    if let Some((k, full)) = certify_tree_idempotent(region, child_sums) {
        return ChildEvalPlan::Idempotent { k, full };
    }
    if lowered_flat.is_some() {
        return ChildEvalPlan::FlatMacroLowered;
    }
    if let Some(plan) = l1h1_plan {
        return ChildEvalPlan::L1H1D0(plan);
    }
    if is_pure_d0_tree && !region.has_guards {
        return ChildEvalPlan::PureD0TreeConstTimer;
    }
    if is_countdown_timer_closed_l0(region) {
        return ChildEvalPlan::CountdownClosed;
    }
    ChildEvalPlan::General
}

/// Build or fetch the bottom-up `RegionSummary` for `region` (recursively summarizing all children).
pub fn get_or_build_region_summary(pool: &mut Pool, region: &RegionIr) -> Arc<RegionSummary> {
    if let Some(cached) = pool.cached_region_summary(region.ir_hash) {
        return cached;
    }
    if region.depth > MAX_SUMMARY_DEPTH {
        pool.set_hier_dispatch_flag(region.ir_hash, DISPATCH_NO_SUMMARY);
        let (has_local_deltas, has_local_guards) = local_flags(region);
        let fallback = Arc::new(RegionSummary {
            ir_hash: region.ir_hash,
            width: region.width,
            depth: region.depth,
            is_pure_d0_tree: !region.has_deltas,
            has_local_deltas,
            has_local_guards,
            growth: GrowthSummary::Tower,
            support: SupportSummary {
                d0_exact_mask: 0,
                absorbing_mask: 0,
                flat_support_hash: None,
                guard_safe_min_k: None,
                support_idempotent: false,
            },
            child_eval_plan: ChildEvalPlan::General,
            approx_bytes_cached: core::mem::size_of::<RegionSummary>(),
        });
        pool.store_region_summary(region.ir_hash, Arc::clone(&fallback));
        return fallback;
    }

    // Bottom-up: summarize every child `CallNode` first.
    let mut child_sums: Vec<Option<Arc<RegionSummary>>> = Vec::with_capacity(region.items.len());
    for item in &region.items {
        match item {
            RegionItem::CallNode { child, .. } => {
                child_sums.push(Some(get_or_build_region_summary(pool, child)));
            }
            RegionItem::FlatBlock(_) => child_sums.push(None),
        }
    }

    let (has_local_deltas, has_local_guards) = local_flags(region);
    let is_pure_d0_tree =
        !has_local_deltas && child_sums.iter().flatten().all(|cs| cs.is_pure_d0_tree);

    let lowered_flat = if region.has_calls && region.width <= MAX_D0_MATRIX_WIDTH {
        try_macro_lower_child_flat_direct(region)
    } else {
        None
    };

    let l1h1_plan = pool.get_or_compile_l1h1_d0(region);
    let growth = classify_region_growth(region, lowered_flat.as_deref(), &child_sums);
    let child_eval_plan = choose_child_eval_plan(
        region,
        is_pure_d0_tree,
        growth,
        lowered_flat.as_deref(),
        l1h1_plan,
        &child_sums,
    );
    let absorbing_mask = compute_absorbing_mask(region, &child_sums);
    let d0_exact_mask = compute_d0_exact_mask(region, &child_sums);

    let pure_flat_ops: Option<&[CompactOp]> = if let Some(ops) = region.flat_ops() {
        (!region.has_deltas && !region.has_guards).then_some(ops)
    } else {
        lowered_flat
            .as_deref()
            .filter(|ops| ops.iter().all(|o| !o.is_delta() && o.nguard == 0))
    };

    let mut flat_support_hash = None;
    let mut support_idempotent =
        matches!(child_eval_plan, ChildEvalPlan::Idempotent { k, .. } if k <= 1);
    let mut guard_safe_min_k = if region.ports.consumes().next().is_none() {
        Some(u64::MAX)
    } else {
        None
    };

    if let Some(ops) = pure_flat_ops {
        if region.width > 0 && region.width <= MAX_D0_MATRIX_WIDTH {
            let mat = NatMatrix::from_d0_ops(ops, region.width);
            let sm = SupportMatrix::from_nat_matrix(&mat);
            support_idempotent |= support_matrix_is_idempotent(&sm);
            if guard_safe_min_k.is_none() && matrix_preserves_all_positives(&mat) {
                guard_safe_min_k = Some(u64::MAX);
            }
            let (_, sh, _) = pool.intern_matrix_and_support_opt(mat, false);
            flat_support_hash = Some(sh);
        }
    }

    let summary = Arc::new(RegionSummary {
        ir_hash: region.ir_hash,
        width: region.width,
        depth: region.depth,
        is_pure_d0_tree,
        has_local_deltas,
        has_local_guards,
        growth,
        support: SupportSummary {
            d0_exact_mask,
            absorbing_mask,
            flat_support_hash,
            guard_safe_min_k,
            support_idempotent,
        },
        child_eval_plan,
        approx_bytes_cached: core::mem::size_of::<RegionSummary>(),
    });
    pool.store_region_summary(region.ir_hash, Arc::clone(&summary));
    summary
}

/// Compile an exact `width x width` `NatMatrix` for `k` passes of `region` under optional
/// known constant coordinate values `sub_vals`.
pub fn compile_k_pass_matrix(
    pool: &mut Pool,
    region: &RegionIr,
    sub_vals: &[Option<Nat>],
    k: &Nat,
    budget: &BitBudget,
) -> Result<Option<NatMatrix>, EvalError> {
    if k.is_zero() {
        return Ok(Some(NatMatrix::identity(region.width)));
    }
    if region.width == 0 || region.width > MAX_D0_MATRIX_WIDTH || sub_vals.len() != region.width {
        return Ok(None);
    }
    let summary = get_or_build_region_summary(pool, region);
    if !summary.is_pure_d0_tree {
        return Ok(None);
    }
    budget.check_matrix_dims(region.width, region.width)?;

    if let Some(ops) = region.flat_ops() {
        if !region.has_guards {
            let m = NatMatrix::from_d0_ops(ops, region.width).pow(k, budget)?;
            return Ok(Some(m));
        }
        return Ok(
            eval_guarded_d0_const_matrix(ops, region.width, sub_vals, k, budget).map(|(m, _)| m),
        );
    }

    if let Some(ops) =
        try_macro_lower_child_flat_direct(region).filter(|ops| !ops.iter().any(CompactOp::is_delta))
    {
        if !ops.iter().any(|o| o.nguard > 0) {
            let m = NatMatrix::from_d0_ops(&ops, region.width).pow(k, budget)?;
            return Ok(Some(m));
        }
        return Ok(
            eval_guarded_d0_const_matrix(&ops, region.width, sub_vals, k, budget).map(|(m, _)| m),
        );
    }

    if let ChildEvalPlan::L1H1D0(ref plan) = summary.child_eval_plan {
        if let Some(m) = compile_l1h1_d0_k_pass_matrix(plan, region, sub_vals, k, budget)? {
            return Ok(Some(m));
        }
    }

    let eff_k = match summary.child_eval_plan {
        ChildEvalPlan::Idempotent { k: idem_k, .. } if k > &Nat::from_u64(idem_k as u64) => {
            Nat::from_u64(idem_k as u64)
        }
        _ => k.clone(),
    };
    Ok(eval_pure_d0_tree_matrix(region, sub_vals, &eff_k, budget, 0)?.map(|(m, _)| m))
}

/// Build (and cache when pure-D0) a periodic/pre-periodic `ChildOrbit` for `stop_var` on `region`,
/// covering flat, macro-lowered, `Idempotent` L1+ trees, and constant-timer `PureD0Tree` regions.
pub fn build_support_orbit(
    pool: &mut Pool,
    region: &RegionIr,
    sub_in: &[Nat],
    stop_var: usize,
) -> Option<ChildOrbit> {
    if region.width == 0
        || region.width > 24
        || stop_var >= region.width
        || sub_in.len() != region.width
    {
        return None;
    }
    let summary = get_or_build_region_summary(pool, region);
    let mask = mask_from_nats(sub_in);

    // 1. Flat or macro-lowered child (existing fast path, cached on pure D0 trees).
    if region.flat_ops().is_some()
        || matches!(summary.child_eval_plan, ChildEvalPlan::FlatMacroLowered)
    {
        return if summary.is_pure_d0_tree {
            pool.get_or_build_child_orbit(region.ir_hash, mask, stop_var, 4, || {
                build_child_orbit(region, sub_in, stop_var)
            })
        } else {
            build_child_orbit(region, sub_in, stop_var)
        };
    }

    // 2. Simon-idempotent L1+ tree: f^{k+1} = f^k => exact period-1 orbit after `k` steps!
    if let ChildEvalPlan::Idempotent { k, .. } = summary.child_eval_plan {
        if k <= 6 && sub_in.iter().all(|v| v.bit_len() <= MAX_ORBIT_BITS) {
            let mut st = sub_in.to_vec();
            let mut zeros = Vec::with_capacity(k + 1);
            zeros.push(st[stop_var].is_zero());
            for _ in 0..k {
                if step_region_with_pool(pool, region, &mut st).is_err()
                    || st.iter().any(|v| v.bit_len() > MAX_ORBIT_BITS)
                {
                    return None;
                }
                zeros.push(st[stop_var].is_zero());
            }
            return Some(ChildOrbit { prefix: k, zeros });
        }
    }

    // 2b. Canonical `L1H1-D0` child: exact finite-phase `(min(x, C), x mod M)` orbit.
    if let ChildEvalPlan::L1H1D0(ref plan) = summary.child_eval_plan {
        if let Some(orb) = build_l1h1_d0_support_orbit(plan, sub_in, stop_var) {
            return Some(orb);
        }
    }

    // 3. Constant-timer PureD0Tree (`L1+`): verify time-invariant linear pass matrix `M` and trace `S(M)`.
    if summary.is_pure_d0_tree && !region.has_guards {
        let small_budget = BitBudget {
            max_value_bits: Some(MAX_ORBIT_BITS),
            ..BitBudget::default()
        };
        let vals: Vec<Option<Nat>> = sub_in.iter().cloned().map(Some).collect();
        let (m, _, timers) = build_tree_pass(region, &vals, &small_budget).ok()??;
        if verify_timers(&timers, &m, &vals, &small_budget).ok()? {
            let sm = SupportMatrix::from_nat_matrix(&m);
            let mut cur = mask;
            let mut seen = FxHashMap::default();
            let mut zeros = Vec::new();
            for at in 0..MAX_SUPPORT_ORBIT_STEPS {
                if let Some(prior) = seen.insert(cur, at) {
                    return Some(ChildOrbit {
                        prefix: prior,
                        zeros,
                    });
                }
                zeros.push(((cur >> stop_var) & 1) == 0);
                cur = sm.step_u64(cur);
            }
        }
    }

    None
}
