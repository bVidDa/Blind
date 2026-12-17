//! Strictly variable-disjoint WCC decomposition + read-only guard specialization
//! for exact concrete `P^{-1}(y)` across flat and hierarchical `RegionIr`.
//!
//! Soundness: NEVER uses `decompose_region` (which splits shared write-only sinks and
//! breaks Cartesian pre-image products). Read-only guards (`reads & !writes`) are first
//! specialized by concrete polarity of `y[g]`, then remaining ops/calls are partitioned
//! into strictly disjoint WCCs over ALL touched variables `R ∪ W`, sorted deterministically
//! by smallest original variable index.
//!
//! Zero floating-point arithmetic, zero `blind-core` dependency, `wasm32`-clean.

use std::sync::Arc;

use blind_bigint::Nat;

use crate::ir::{CompactOp, RegionIr, RegionItem};
use crate::mazurkiewicz::build_region_from_items;
use crate::past::concrete::{
    inv_prog_concrete_direct, is_conservative_ops, InDegreeKind, PastCellInfo,
};
use crate::past::hier_past::{
    inv_region_concrete_direct_budgeted, region_has_sink_op, unknown_info, ItemInvResult,
    RayWitness, MAX_PAST_NESTING_DEPTH,
};
use crate::past::region_constraints::RegionImageConstraints;

pub use crate::past::region_age::compute_past_age_region;

/// One strictly variable-disjoint weakly connected component of a `RegionIr`.
#[derive(Debug, Clone)]
pub struct WccComponent {
    pub region: Arc<RegionIr>,
    /// Ascending original parent variable indices mapped to `0..region.width`.
    pub orig_vars: Vec<u32>,
}

pub(crate) enum AtomicUnit {
    Op(CompactOp),
    Call {
        timer: u32,
        guard: Option<u32>,
        counter: Option<u32>,
        child: Arc<RegionIr>,
        local_to_parent: Vec<u32>,
    },
}

fn uf_find(parent: &mut [usize], mut x: usize) -> usize {
    while parent[x] != x {
        parent[x] = parent[parent[x]];
        x = parent[x];
    }
    x
}

fn unit_touched_vars(unit: &AtomicUnit, out: &mut Vec<u32>) {
    out.clear();
    match unit {
        AtomicUnit::Op(op) => {
            out.extend_from_slice(op.src_slice());
            out.extend_from_slice(op.guard_slice());
            out.extend_from_slice(op.target_slice());
        }
        AtomicUnit::Call {
            timer,
            guard,
            counter,
            child,
            local_to_parent,
        } => {
            out.push(*timer);
            if let Some(g) = guard {
                out.push(*g);
            }
            if let Some(c) = counter {
                out.push(*c);
            }
            for lv in child.ports.reads().chain(child.ports.writes()) {
                out.push(local_to_parent[lv as usize]);
            }
        }
    }
    out.sort_unstable();
    out.dedup();
}

pub(crate) fn partition_units_to_wccs(width: usize, units: Vec<AtomicUnit>) -> Vec<WccComponent> {
    let m = units.len();
    if m == 0 {
        return Vec::new();
    }
    let mut parent: Vec<usize> = (0..m).collect();
    let mut var_owner: Vec<Option<usize>> = vec![None; width];
    let mut touched_per_unit: Vec<Vec<u32>> = Vec::with_capacity(m);
    let mut buf = Vec::new();

    for (idx, u) in units.iter().enumerate() {
        unit_touched_vars(u, &mut buf);
        for &v in &buf {
            let vi = v as usize;
            if vi >= var_owner.len() {
                var_owner.resize(vi + 1, None);
            }
            if let Some(prev) = var_owner[vi] {
                let (ra, rb) = (uf_find(&mut parent, prev), uf_find(&mut parent, idx));
                if ra != rb {
                    parent[rb] = ra;
                }
            } else {
                var_owner[vi] = Some(idx);
            }
        }
        touched_per_unit.push(buf.clone());
    }

    let mut root_to_gid: Vec<Option<usize>> = vec![None; m];
    let mut group_units: Vec<Vec<usize>> = Vec::new();
    let mut group_vars: Vec<Vec<u32>> = Vec::new();
    for (idx, touched) in touched_per_unit.iter().enumerate().take(m) {
        let r = uf_find(&mut parent, idx);
        let gid = *root_to_gid[r].get_or_insert_with(|| {
            group_units.push(Vec::new());
            group_vars.push(Vec::new());
            group_units.len() - 1
        });
        group_units[gid].push(idx);
        group_vars[gid].extend_from_slice(touched);
    }

    let mut comps = Vec::with_capacity(group_units.len());
    let mut var_map = vec![0u32; var_owner.len()];

    for (uids, mut orig_vars) in group_units.into_iter().zip(group_vars) {
        orig_vars.sort_unstable();
        orig_vars.dedup();
        if orig_vars.is_empty() {
            continue;
        }
        for (local_i, &orig_v) in orig_vars.iter().enumerate() {
            var_map[orig_v as usize] = local_i as u32;
        }
        let mut items: Vec<RegionItem> = Vec::new();
        for uid in uids {
            match &units[uid] {
                AtomicUnit::Op(op) => {
                    let remapped = op.remap(&var_map);
                    if let Some(RegionItem::FlatBlock(prev)) = items.last_mut() {
                        prev.push(remapped);
                    } else {
                        items.push(RegionItem::FlatBlock(vec![remapped]));
                    }
                }
                AtomicUnit::Call {
                    timer,
                    guard,
                    counter,
                    child,
                    local_to_parent,
                } => {
                    items.push(RegionItem::CallNode {
                        timer: var_map[*timer as usize],
                        guard: guard.map(|g| var_map[g as usize]),
                        counter: counter.map(|c| var_map[c as usize]),
                        child: Arc::clone(child),
                        local_to_parent: local_to_parent
                            .iter()
                            .map(|&pv| var_map[pv as usize])
                            .collect(),
                    });
                }
            }
        }
        comps.push(WccComponent {
            region: build_region_from_items(orig_vars.len(), items),
            orig_vars,
        });
    }

    comps.sort_by_key(|c| c.orig_vars[0]);
    comps
}

/// Partition a `RegionIr` into strictly variable-disjoint WCCs over `R ∪ W` without
/// specializing read-only guards (safe for full hypercube box-GoE and per-WCC memo).
#[must_use]
pub fn partition_region_static_wccs(ir: &RegionIr) -> Vec<WccComponent> {
    let mut units = Vec::new();
    for item in &ir.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                for &op in ops {
                    if op.nsrc > 0 {
                        units.push(AtomicUnit::Op(op));
                    }
                }
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
            } => units.push(AtomicUnit::Call {
                timer: *timer,
                guard: *guard,
                counter: *counter,
                child: Arc::clone(child),
                local_to_parent: local_to_parent.clone(),
            }),
        }
    }
    partition_units_to_wccs(ir.width, units)
}

fn specialize_op(op: &CompactOp, ro_pol: &[Option<bool>]) -> Option<CompactOp> {
    if op.nsrc == 0 {
        return None;
    }
    let (mut kept, mut nk) = ([0u32; 2], 0usize);
    for &g in op.guard_slice() {
        match ro_pol.get(g as usize).copied().flatten() {
            Some(false) => return None,
            Some(true) => {}
            None => {
                kept[nk] = g;
                nk += 1;
            }
        }
    }
    Some(CompactOp {
        guards: kept,
        nguard: nk as u8,
        ..*op
    })
}

fn specialize_region_items(ir: &RegionIr, ro_pol: &[Option<bool>]) -> Arc<RegionIr> {
    let mut out: Vec<RegionItem> = Vec::with_capacity(ir.items.len());
    for item in &ir.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                let spec_ops: Vec<CompactOp> = ops
                    .iter()
                    .filter_map(|op| specialize_op(op, ro_pol))
                    .collect();
                if !spec_ops.is_empty() {
                    if let Some(RegionItem::FlatBlock(prev)) = out.last_mut() {
                        prev.extend(spec_ops);
                    } else {
                        out.push(RegionItem::FlatBlock(spec_ops));
                    }
                }
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
            } => {
                let new_guard = match guard {
                    Some(g) => match ro_pol.get(*g as usize).copied().flatten() {
                        Some(false) => continue,
                        Some(true) => None,
                        None => Some(*g),
                    },
                    None => None,
                };
                let child_pol: Vec<Option<bool>> = local_to_parent
                    .iter()
                    .map(|&pv| ro_pol.get(pv as usize).copied().flatten())
                    .collect();
                let new_child = if child_pol.iter().any(Option::is_some) {
                    specialize_region_items(child, &child_pol)
                } else {
                    Arc::clone(child)
                };
                if new_child.items.is_empty() {
                    let g_sl: &[u32] = new_guard.as_slice();
                    let c_sl: &[u32] = counter.as_slice();
                    let collapsed = CompactOp::from_slices(&[*timer], g_sl, c_sl);
                    if let Some(RegionItem::FlatBlock(prev)) = out.last_mut() {
                        prev.push(collapsed);
                    } else {
                        out.push(RegionItem::FlatBlock(vec![collapsed]));
                    }
                } else {
                    out.push(RegionItem::CallNode {
                        timer: *timer,
                        guard: new_guard,
                        counter: *counter,
                        child: new_child,
                        local_to_parent: local_to_parent.clone(),
                    });
                }
            }
        }
    }
    build_region_from_items(ir.width, out)
}

pub(crate) fn specialize_read_only_guards_region(
    ir: &RegionIr,
    y: &[Nat],
) -> Option<Arc<RegionIr>> {
    let mut ro_pol: Vec<Option<bool>> = vec![None; ir.width];
    let mut any_ro = false;
    for v in ir.ports.reads() {
        let vi = v as usize;
        if vi < ir.width && !ir.ports.writes().contains(&v) {
            ro_pol[vi] = Some(!y[vi].is_zero());
            any_ro = true;
        }
    }
    any_ro.then(|| specialize_region_items(ir, &ro_pol))
}

pub(crate) fn specialize_flat_read_only_guards(
    ops: &[CompactOp],
    width: usize,
    y: &[Nat],
) -> Option<Vec<CompactOp>> {
    let (mut is_read, mut is_written) = (vec![false; width], vec![false; width]);
    for op in ops {
        for &v in op.src_slice() {
            (is_read[v as usize], is_written[v as usize]) = (true, true);
        }
        for &v in op.guard_slice() {
            is_read[v as usize] = true;
        }
        for &v in op.target_slice() {
            is_written[v as usize] = true;
        }
    }
    let mut ro_pol: Vec<Option<bool>> = vec![None; width];
    let mut any_ro = false;
    for v in 0..width {
        if is_read[v] && !is_written[v] {
            ro_pol[v] = Some(!y[v].is_zero());
            any_ro = true;
        }
    }
    any_ro.then(|| {
        ops.iter()
            .filter_map(|op| specialize_op(op, &ro_pol))
            .collect()
    })
}

#[inline]
pub(crate) fn project_state(y: &[Nat], orig_vars: &[u32]) -> Vec<Nat> {
    orig_vars.iter().map(|&v| y[v as usize].clone()).collect()
}

pub(crate) fn lift_state(y: &[Nat], orig_vars: &[u32], local: &[Nat]) -> Vec<Nat> {
    let mut full = y.to_vec();
    for (&ov, val) in orig_vars.iter().zip(local.iter()) {
        full[ov as usize] = val.clone();
    }
    full
}

fn lift_dir(width: usize, orig_vars: &[u32], dir_local: &[Nat]) -> Vec<Nat> {
    let mut dir = vec![Nat::ZERO; width];
    for (&ov, val) in orig_vars.iter().zip(dir_local.iter()) {
        dir[ov as usize] = val.clone();
    }
    dir
}

fn goe_item(has_sink_op: bool) -> ItemInvResult {
    ItemInvResult {
        info: PastCellInfo {
            kind: InDegreeKind::GardenOfEden,
            exact_count: Some(0),
            truncated: false,
            predecessors: Vec::new(),
            has_sink_op,
        },
        ray: None,
    }
}

fn combine_wcc_inv_results(
    width: usize,
    y: &[Nat],
    has_sink_op: bool,
    comps: &[WccComponent],
    max_preds: usize,
    mut eval_comp: impl FnMut(&WccComponent, &[Nat], usize) -> ItemInvResult,
) -> ItemInvResult {
    if comps.is_empty() {
        return ItemInvResult {
            info: PastCellInfo {
                kind: InDegreeKind::Finite,
                exact_count: Some(1),
                truncated: max_preds == 0,
                predecessors: if max_preds > 0 {
                    vec![y.to_vec()]
                } else {
                    Vec::new()
                },
                has_sink_op: false,
            },
            ray: None,
        };
    }

    if comps.len() == 1 {
        let c = &comps[0];
        let sub = eval_comp(c, &project_state(y, &c.orig_vars), max_preds);
        let preds = sub
            .info
            .predecessors
            .iter()
            .map(|p| lift_state(y, &c.orig_vars, p))
            .collect();
        let ray = sub.ray.map(|r| RayWitness {
            base: lift_state(y, &c.orig_vars, &r.base),
            dir: lift_dir(width, &c.orig_vars, &r.dir),
            start_m: r.start_m,
        });
        return ItemInvResult {
            info: PastCellInfo {
                has_sink_op,
                predecessors: preds,
                ..sub.info
            },
            ray,
        };
    }

    let k = comps.len();
    let y_proj: Vec<Vec<Nat>> = comps
        .iter()
        .map(|c| project_state(y, &c.orig_vars))
        .collect();

    for (c, yc) in comps.iter().zip(y_proj.iter()) {
        if RegionImageConstraints::analyze(&c.region).is_guaranteed_goe_state(yc) {
            return goe_item(has_sink_op);
        }
    }

    let mut order: Vec<usize> = (0..k).collect();
    order.sort_by_key(|&i| {
        (
            comps[i].region.depth,
            comps[i].orig_vars.len(),
            comps[i].orig_vars[0],
        )
    });

    let mut results: Vec<Option<ItemInvResult>> = (0..k).map(|_| None).collect();
    let comp_req = max_preds.clamp(2, 128);
    for &idx in &order {
        let res = eval_comp(&comps[idx], &y_proj[idx], comp_req);
        if res.info.kind == InDegreeKind::GardenOfEden {
            return goe_item(has_sink_op);
        }
        results[idx] = Some(res);
    }

    let results: Vec<ItemInvResult> = results.into_iter().map(Option::unwrap).collect();
    let any_inf = results
        .iter()
        .any(|r| r.info.kind == InDegreeKind::InfiniteRay);
    let any_unk = results.iter().any(|r| r.info.kind == InDegreeKind::Unknown);
    let all_have_witness = results.iter().all(|r| !r.info.predecessors.is_empty());

    let materialize = |cap: usize| -> (Vec<Vec<Nat>>, bool) {
        if cap == 0 || !all_have_witness {
            return (Vec::new(), cap == 0);
        }
        let (mut out, mut cur, mut truncated) =
            (Vec::with_capacity(cap.min(32)), y.to_vec(), false);
        fn rec(
            ci: usize,
            comps: &[WccComponent],
            results: &[ItemInvResult],
            cur: &mut [Nat],
            cap: usize,
            out: &mut Vec<Vec<Nat>>,
            truncated: &mut bool,
        ) {
            if ci == comps.len() {
                if out.len() < cap {
                    out.push(cur.to_vec());
                } else {
                    *truncated = true;
                }
                return;
            }
            for p in &results[ci].info.predecessors {
                for (&ov, val) in comps[ci].orig_vars.iter().zip(p.iter()) {
                    cur[ov as usize] = val.clone();
                }
                rec(ci + 1, comps, results, cur, cap, out, truncated);
                if *truncated {
                    return;
                }
            }
        }
        rec(0, comps, &results, &mut cur, cap, &mut out, &mut truncated);
        (out, truncated)
    };

    if any_inf && all_have_witness {
        let (preds, _) = materialize(max_preds);
        let ray = results.iter().enumerate().find_map(|(ci, r)| {
            let rw = r.ray.as_ref()?;
            let mut base = y.to_vec();
            for (cj, rj) in results.iter().enumerate() {
                let src = if cj == ci {
                    &rw.base
                } else {
                    rj.info.predecessors.first()?
                };
                for (&ov, val) in comps[cj].orig_vars.iter().zip(src.iter()) {
                    base[ov as usize] = val.clone();
                }
            }
            Some(RayWitness {
                base,
                dir: lift_dir(width, &comps[ci].orig_vars, &rw.dir),
                start_m: rw.start_m,
            })
        });
        return ItemInvResult {
            info: PastCellInfo {
                kind: InDegreeKind::InfiniteRay,
                exact_count: None,
                truncated: true,
                predecessors: preds,
                has_sink_op,
            },
            ray,
        };
    }

    if any_unk {
        let preds = if all_have_witness {
            materialize(max_preds).0
        } else {
            Vec::new()
        };
        return ItemInvResult {
            info: unknown_info(has_sink_op, preds),
            ray: None,
        };
    }

    let exact_count: Option<u64> = results
        .iter()
        .try_fold(1u64, |acc, r| acc.checked_mul(r.info.exact_count?));
    let (preds, mat_trunc) = materialize(max_preds);
    let truncated = results.iter().any(|r| r.info.truncated)
        || mat_trunc
        || exact_count.is_none_or(|c| c > preds.len() as u64);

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
}

pub(crate) fn inv_flat_wcc(
    ops: &[CompactOp],
    width: usize,
    y: &[Nat],
    max_preds: usize,
) -> PastCellInfo {
    assert_eq!(y.len(), width, "state length must equal program width");
    if ops.len() <= 1 {
        return inv_prog_concrete_direct(ops, width, y, max_preds);
    }
    let spec_ops = specialize_flat_read_only_guards(ops, width, y);
    let active_ops = spec_ops.as_deref().unwrap_or(ops);
    let units: Vec<AtomicUnit> = active_ops
        .iter()
        .copied()
        .filter(|o| o.nsrc > 0)
        .map(AtomicUnit::Op)
        .collect();
    let comps = partition_units_to_wccs(width, units);
    if spec_ops.is_none() && comps.len() == 1 {
        return inv_prog_concrete_direct(ops, width, y, max_preds);
    }
    let has_sink = !is_conservative_ops(ops);
    combine_wcc_inv_results(width, y, has_sink, &comps, max_preds, |c, yc, req| {
        let flat = c.region.flat_ops().unwrap_or(&[]);
        ItemInvResult {
            info: inv_prog_concrete_direct(flat, c.region.width, yc, req),
            ray: None,
        }
    })
    .info
}

pub(crate) fn inv_region_wcc_budgeted(
    ir: &RegionIr,
    y: &[Nat],
    max_preds: usize,
    depth: usize,
    budget: &mut usize,
) -> ItemInvResult {
    assert_eq!(y.len(), ir.width, "state length must equal region width");
    if ir.items.is_empty() || depth >= MAX_PAST_NESTING_DEPTH {
        return inv_region_concrete_direct_budgeted(ir, y, max_preds, depth, budget);
    }
    let spec = specialize_read_only_guards_region(ir, y);
    let active_ir = spec.as_deref().unwrap_or(ir);
    let comps = partition_region_static_wccs(active_ir);
    if spec.is_none() && comps.len() == 1 {
        return inv_region_concrete_direct_budgeted(ir, y, max_preds, depth, budget);
    }
    let has_sink = region_has_sink_op(ir);
    combine_wcc_inv_results(ir.width, y, has_sink, &comps, max_preds, |c, yc, req| {
        inv_region_concrete_direct_budgeted(&c.region, yc, req, depth, budget)
    })
}
