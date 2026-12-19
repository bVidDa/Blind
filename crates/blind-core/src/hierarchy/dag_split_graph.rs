//! Graph construction, Tarjan SCC decomposition, multi-stage (`D <= 8`) feed-forward planning,
//! Autonomous Source-SCC detection, and monotonic call-guard analysis for `dag_split`.

use std::sync::Arc;

use blind_bigint::Nat;
use blind_ir::mazurkiewicz::{item_ports, op_ports, ports_commute, Ports128};
use blind_ir::{CompactOp, RegionIr, RegionItem};
use smallvec::SmallVec;

use crate::hierarchy::lift::has_no_duplicates;

pub(super) const MAX_DAG_WIDTH: usize = 128;
pub(super) const MAX_DAG_UNITS: usize = 96;
pub(super) const MAX_DAG_STAGES_DEPTH: u8 = 8;

pub(super) enum AtomicUnit<'a> {
    Op(CompactOp),
    Call {
        timer: u32,
        guard: Option<u32>,
        counter: Option<u32>,
        child: &'a Arc<RegionIr>,
        l2p: &'a [u32],
    },
}

pub(super) struct UnitInfo<'a> {
    pub(super) unit: AtomicUnit<'a>,
    pub(super) full: Ports128,
    pub(super) body: Ports128,
    pub(super) body_wo: u128,
    pub(super) peelable: bool,
    pub(super) dead: bool,
}

#[derive(Clone, Copy)]
pub(super) struct TimerFeed {
    pub(super) dst_stage: usize,
    pub(super) lvar: usize,
    pub(super) timer: u32,
    pub(super) reload_after: bool,
}

pub(super) enum PlannedStageKind {
    Call {
        unit_idx: usize,
    },
    SourceScc {
        units: Vec<usize>,
        /// `(timer_var, dst_unit_idx, reload_after)` for every bridge variable in `W_C ∩ R_outside`.
        bridge_feeds: SmallVec<[(u32, usize, bool); 4]>,
    },
}

pub(super) struct PlannedStage {
    pub(super) kind: PlannedStageKind,
    pub(super) depth: u8,
    pub(super) need_tm1: bool,
    pub(super) feeders: SmallVec<[(usize, u32, bool); 4]>,
}

pub(super) struct DagPlan<'a> {
    pub(super) infos: Vec<UnitInfo<'a>>,
    pub(super) all_c: u128,
    pub(super) all_w: u128,
    pub(super) global_wo: u128,
    pub(super) unit_stage: Vec<Option<usize>>,
    pub(super) stages: Vec<PlannedStage>,
}

#[inline]
pub(super) fn mask_vars(iter: impl Iterator<Item = u32>, map: Option<&[u32]>) -> u128 {
    iter.fold(0u128, |m, v| {
        m | (1u128 << map.map_or(v, |l| l[v as usize]))
    })
}

fn tarjan_topo_sccs(n: usize, adj: &[u128]) -> Vec<Vec<usize>> {
    struct St<'a> {
        adj: &'a [u128],
        idx: usize,
        ids: Vec<usize>,
        low: Vec<usize>,
        on: Vec<bool>,
        stk: Vec<usize>,
        sccs: Vec<Vec<usize>>,
    }
    fn dfs(v: usize, s: &mut St<'_>) {
        (s.ids[v], s.low[v], s.on[v]) = (s.idx, s.idx, true);
        s.idx += 1;
        s.stk.push(v);
        let mut outs = s.adj[v];
        while outs != 0 {
            let w = outs.trailing_zeros() as usize;
            outs &= outs - 1;
            if s.ids[w] == usize::MAX {
                dfs(w, s);
                s.low[v] = s.low[v].min(s.low[w]);
            } else if s.on[w] {
                s.low[v] = s.low[v].min(s.ids[w]);
            }
        }
        if s.low[v] == s.ids[v] {
            let mut comp = Vec::new();
            while let Some(w) = s.stk.pop() {
                s.on[w] = false;
                comp.push(w);
                if w == v {
                    break;
                }
            }
            comp.sort_unstable();
            s.sccs.push(comp);
        }
    }
    let mut s = St {
        adj,
        idx: 0,
        ids: vec![usize::MAX; n],
        low: vec![0; n],
        on: vec![false; n],
        stk: Vec::with_capacity(n),
        sccs: Vec::new(),
    };
    for v in 0..n {
        if s.ids[v] == usize::MAX {
            dfs(v, &mut s);
        }
    }
    s.sccs.reverse();
    s.sccs
}

fn unpack_units<'a>(
    region: &'a RegionIr,
    initial: Option<&[Nat]>,
) -> Option<(Vec<UnitInfo<'a>>, u128, u128, u128)> {
    let (mut raw, mut full) = (Vec::new(), Vec::new());
    let (mut all_r, mut all_c, mut all_w) = (0u128, 0u128, 0u128);
    for item in &region.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                for &op in ops {
                    let p = op_ports(&op);
                    (all_r, all_c, all_w) = (all_r | p[0], all_c | p[1], all_w | p[2]);
                    raw.push(AtomicUnit::Op(op));
                    full.push(p);
                }
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent: l2p,
            } => {
                let p = item_ports(item);
                (all_r, all_c, all_w) = (all_r | p[0], all_c | p[1], all_w | p[2]);
                raw.push(AtomicUnit::Call {
                    timer: *timer,
                    guard: *guard,
                    counter: *counter,
                    child,
                    l2p,
                });
                full.push(p);
            }
        }
        if raw.len() > MAX_DAG_UNITS {
            return None;
        }
    }
    if raw.len() < 2 {
        return None;
    }
    let infos = raw
        .into_iter()
        .zip(full)
        .map(|(unit, full)| match &unit {
            AtomicUnit::Op(_) => UnitInfo {
                unit,
                full,
                body: full,
                body_wo: 0,
                peelable: false,
                dead: false,
            },
            AtomicUnit::Call {
                timer,
                guard,
                counter,
                child,
                l2p,
            } => {
                let g_unwritten = guard.is_none_or(|g| ((all_w >> g) & 1) == 0);
                let dead = g_unwritten
                    && initial
                        .is_some_and(|init| guard.is_some_and(|g| init[g as usize].is_zero()));
                let g_always_pos = guard.is_none_or(|g| {
                    ((all_c >> g) & 1) == 0
                        && initial.is_none_or(|init| !init[g as usize].is_zero())
                });
                let ok = !l2p.contains(timer)
                    && counter.is_none_or(|c| !l2p.contains(&c) && c != *timer)
                    && has_no_duplicates(l2p);
                let body = [
                    mask_vars(child.ports.reads(), Some(l2p)),
                    mask_vars(child.ports.consumes(), Some(l2p)),
                    mask_vars(child.ports.writes(), Some(l2p)),
                ];
                let body_wo = mask_vars(child.ports.write_only(), Some(l2p));
                UnitInfo {
                    unit,
                    full,
                    body,
                    body_wo,
                    peelable: g_always_pos && ok,
                    dead,
                }
            }
        })
        .collect();
    Some((infos, all_r, all_c, all_w))
}

fn header_edge(
    src: &UnitInfo<'_>,
    dst: &UnitInfo<'_>,
    all_r: u128,
    consumers: &[u16; MAX_DAG_WIDTH],
) -> (bool, bool) {
    let (
        true,
        AtomicUnit::Call {
            timer: td,
            counter: cd,
            ..
        },
    ) = (dst.peelable, &dst.unit)
    else {
        return (false, false);
    };
    let (tbit, cbit) = (1u128 << *td, cd.map_or(0u128, |c| 1u128 << c));
    if !src.peelable {
        return (((src.full[0] | src.full[2]) & (tbit | cbit)) != 0, false);
    }
    let c_wo = cd.is_none_or(|c| ((all_r >> c) & 1) == 0);
    let (mut dir, mut coupled) = (false, false);
    if (src.body_wo & tbit) != 0 {
        if consumers[*td as usize] == 1 && c_wo {
            dir = true;
        } else {
            coupled = true;
        }
    } else if ((src.body[0] | src.body[2]) & tbit) != 0 {
        coupled = true;
    }
    if cbit != 0 && ((src.body[0] | (src.body[2] & !src.body_wo)) & cbit) != 0 {
        coupled = true;
    }
    if matches!(src.unit, AtomicUnit::Call { counter: Some(cs), .. } if cs == *td) {
        dir = true;
    }
    (dir, coupled)
}

fn build_dep_graph(infos: &[UnitInfo<'_>], all_r: u128) -> (Vec<u128>, [u16; MAX_DAG_WIDTH]) {
    let (n, mut adj, mut consumers) =
        (infos.len(), vec![0u128; infos.len()], [0u16; MAX_DAG_WIDTH]);
    for info in infos.iter().filter(|i| !i.dead) {
        let mut c = info.full[1];
        while c != 0 {
            consumers[c.trailing_zeros() as usize] += 1;
            c &= c - 1;
        }
    }
    for u in 0..n {
        if infos[u].dead {
            continue;
        }
        for v in (u + 1)..n {
            if infos[v].dead || ports_commute(infos[u].full, infos[v].full) {
                continue;
            }
            let pu = if infos[u].peelable {
                infos[u].body
            } else {
                infos[u].full
            };
            let pv = if infos[v].peelable {
                infos[v].body
            } else {
                infos[v].full
            };
            let (uv, c1) = header_edge(&infos[u], &infos[v], all_r, &consumers);
            let (vu, c2) = header_edge(&infos[v], &infos[u], all_r, &consumers);
            if !ports_commute(pu, pv) || c1 || c2 {
                (adj[u], adj[v]) = (adj[u] | (1u128 << v), adj[v] | (1u128 << u));
            } else {
                if uv {
                    adj[u] |= 1u128 << v;
                }
                if vu {
                    adj[v] |= 1u128 << u;
                }
            }
        }
    }
    (adj, consumers)
}

fn check_autonomous_source_scc(
    comp: &[usize],
    infos: &[UnitInfo<'_>],
    is_peeled_call: &[bool],
    all_r: u128,
    consumers: &[u16; MAX_DAG_WIDTH],
) -> Option<SmallVec<[(u32, usize, bool); 4]>> {
    if comp.len() < 2 {
        return None;
    }
    let mut in_c = 0u128;
    let mut has_call = false;
    let (mut r_c, mut c_c, mut w_c) = (0u128, 0u128, 0u128);
    for &u in comp {
        if infos[u].dead {
            return None;
        }
        in_c |= 1u128 << u;
        has_call |= matches!(infos[u].unit, AtomicUnit::Call { .. });
        r_c |= infos[u].full[0];
        c_c |= infos[u].full[1];
        w_c |= infos[u].full[2];
    }
    if !has_call {
        return None;
    }
    let mut has_other_unpeeled = false;
    let (mut r_out, mut c_out, mut w_out) = (0u128, 0u128, 0u128);
    for (u, info) in infos.iter().enumerate() {
        if info.dead || ((in_c >> u) & 1) != 0 {
            continue;
        }
        has_other_unpeeled |= !is_peeled_call[u];
        r_out |= info.full[0];
        c_out |= info.full[1];
        w_out |= info.full[2];
    }
    if !has_other_unpeeled || (r_c & w_out) != 0 || (c_c & c_out) != 0 {
        return None;
    }
    let mut bridge = w_c & r_out;
    let mut feeds: SmallVec<[(u32, usize, bool); 4]> = SmallVec::new();
    while bridge != 0 {
        let v = bridge.trailing_zeros();
        let vbit = 1u128 << v;
        bridge &= bridge - 1;
        if (r_c & vbit) != 0 || consumers[v as usize] != 1 {
            return None;
        }
        let mut dst_opt: Option<usize> = None;
        for (u, info) in infos.iter().enumerate() {
            if info.dead || ((in_c >> u) & 1) != 0 {
                continue;
            }
            if (info.full[0] & vbit) != 0 {
                if dst_opt.is_some() {
                    return None;
                }
                dst_opt = Some(u);
            }
        }
        let d = dst_opt?;
        if !is_peeled_call[d] {
            return None;
        }
        let AtomicUnit::Call { timer, counter, .. } = infos[d].unit else {
            return None;
        };
        if timer != v || counter.is_some_and(|c| ((all_r >> c) & 1) != 0) {
            return None;
        }
        let mut side: Option<bool> = None;
        for &u in comp {
            if (infos[u].full[2] & vbit) != 0 {
                let ra = d < u;
                if side.is_some_and(|prev| prev != ra) {
                    return None;
                }
                side = Some(ra);
            }
        }
        feeds.push((v, d, side?));
    }
    Some(feeds)
}

/// Shared static/concrete DAG plan analyzer used by both `try_eval_dag_split` (`Some(initial)`)
/// and `is_dag_split_region` (`None`).
pub(super) fn analyze_dag_plan<'a>(
    reg: &'a RegionIr,
    initial: Option<&[Nat]>,
) -> Option<DagPlan<'a>> {
    let (infos, all_r, all_c, all_w) = unpack_units(reg, initial)?;
    let n = infos.len();
    let (adj, consumers) = build_dep_graph(&infos, all_r);
    let sccs = tarjan_topo_sccs(n, &adj);
    if sccs.len() < 2 {
        return None;
    }

    let mut scc_of = vec![0usize; n];
    for (si, comp) in sccs.iter().enumerate() {
        for &u in comp {
            scc_of[u] = si;
        }
    }
    let mut scc_in_deg = vec![0usize; sccs.len()];
    for (u, &row) in adj.iter().enumerate() {
        if infos[u].dead {
            continue;
        }
        let su = scc_of[u];
        let mut outs = row;
        while outs != 0 {
            let v = outs.trailing_zeros() as usize;
            outs &= outs - 1;
            let sv = scc_of[v];
            if su != sv {
                scc_in_deg[sv] += 1;
            }
        }
    }

    let mut is_peeled_call = vec![false; n];
    for comp in &sccs {
        if comp.len() == 1 && infos[comp[0]].peelable && !infos[comp[0]].dead {
            is_peeled_call[comp[0]] = true;
        }
    }

    let mut unit_stage: Vec<Option<usize>> = vec![None; n];
    let mut stages: Vec<PlannedStage> = Vec::new();
    for (si, comp) in sccs.iter().enumerate() {
        if comp.len() == 1 && is_peeled_call[comp[0]] {
            let idx = stages.len();
            unit_stage[comp[0]] = Some(idx);
            stages.push(PlannedStage {
                kind: PlannedStageKind::Call { unit_idx: comp[0] },
                depth: 0,
                need_tm1: false,
                feeders: SmallVec::new(),
            });
        } else if comp.len() >= 2 && scc_in_deg[si] == 0 {
            if let Some(bridge_feeds) =
                check_autonomous_source_scc(comp, &infos, &is_peeled_call, all_r, &consumers)
            {
                let idx = stages.len();
                for &u in comp {
                    unit_stage[u] = Some(idx);
                }
                stages.push(PlannedStage {
                    kind: PlannedStageKind::SourceScc {
                        units: comp.clone(),
                        bridge_feeds,
                    },
                    depth: 0,
                    need_tm1: false,
                    feeders: SmallVec::new(),
                });
            }
        }
    }

    let any_dead = infos.iter().any(|i| i.dead);
    if stages.is_empty() && !any_dead {
        return None;
    }

    // Compute effective reads excluding dropped always-positive guards of peeled calls so
    // monotonic guard variables written by >= 2 components are treated as additive write-only.
    let mut eff_r = 0u128;
    for (u, info) in infos.iter().enumerate() {
        if info.dead {
            continue;
        }
        if unit_stage[u].is_some_and(|s| matches!(stages[s].kind, PlannedStageKind::Call { .. })) {
            let AtomicUnit::Call { timer, .. } = info.unit else {
                unreachable!()
            };
            eff_r |= info.body[0] | (1u128 << timer);
        } else {
            eff_r |= info.full[0];
        }
    }
    let global_wo = all_w & !eff_r;

    // Wire feed edges between peeled stages in topological order.
    let mut edges: Vec<(usize, usize, u32, bool)> = Vec::new();
    for (p_idx, st) in stages.iter().enumerate() {
        match &st.kind {
            PlannedStageKind::SourceScc { bridge_feeds, .. } => {
                for &(timer, dst_u, ra) in bridge_feeds {
                    let dst_s = unit_stage[dst_u]?;
                    if dst_s <= p_idx {
                        return None;
                    }
                    edges.push((p_idx, dst_s, timer, ra));
                }
            }
            PlannedStageKind::Call { unit_idx: up } => {
                for (c_idx, dst) in stages.iter().enumerate().skip(p_idx + 1) {
                    let PlannedStageKind::Call { unit_idx: uc } = dst.kind else {
                        continue;
                    };
                    let AtomicUnit::Call { timer: tc, .. } = infos[uc].unit else {
                        continue;
                    };
                    if ((infos[*up].body_wo >> tc) & 1) != 0 {
                        edges.push((p_idx, c_idx, tc, uc < *up));
                    }
                }
            }
        }
    }
    for &(src_s, dst_s, timer, ra) in &edges {
        stages[dst_s].feeders.push((src_s, timer, ra));
    }

    // Compute topological depths (`D <= 8`) and enforce `max_ra_delay <= 1` with no mixed delays.
    let mut ra_delay = vec![0u8; stages.len()];
    for s in 0..stages.len() {
        if stages[s].feeders.is_empty() {
            continue;
        }
        let mut max_d = 0u8;
        let mut common_ra: Option<u8> = None;
        for &(p, _, ra) in &stages[s].feeders {
            max_d = max_d.max(stages[p].depth + 1);
            let d_e = ra_delay[p] + u8::from(ra);
            if d_e > 1 {
                return None;
            }
            if common_ra.is_some_and(|prev| prev != d_e) {
                return None;
            }
            common_ra = Some(d_e);
        }
        if max_d >= MAX_DAG_STAGES_DEPTH {
            return None;
        }
        stages[s].depth = max_d;
        ra_delay[s] = common_ra.unwrap_or(0);
    }

    // Backward pass to mark stages needing `T - 1` evaluation (`need_tm1`).
    for s in (0..stages.len()).rev() {
        let need_dst = stages[s].need_tm1;
        let feeders = stages[s].feeders.clone();
        for (p, _, ra) in feeders {
            if ra || need_dst {
                if ra_delay[p] > 0 {
                    return None;
                }
                stages[p].need_tm1 = true;
            }
        }
    }

    Some(DagPlan {
        infos,
        all_c,
        all_w,
        global_wo,
        unit_stage,
        stages,
    })
}
