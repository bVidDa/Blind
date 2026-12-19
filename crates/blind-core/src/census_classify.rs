use crate::d0::leaf_matrix::compile_leaf_matrix;
use crate::d0::matrix::NatMatrix;
use crate::hierarchy::countdown_timer::is_countdown_timer_closed_l0;
use crate::hierarchy::dag_split::is_dag_split_region;
use crate::hierarchy::l2_alg_loops::has_l2_alg_plan;
use crate::hierarchy::lift::HierarchyClass;
use crate::hierarchy::macro_lower::is_macro_lowerable;
use crate::hierarchy::partial_auto::{
    is_finite_prefix_controller_region, is_idempotent_call_region, is_partial_auto_extractable,
};
use crate::hierarchy::path_expr::is_path_expr_peelable;
use crate::hierarchy::siblings::is_coupled_siblings_region;
use crate::l0::cone_unroll::{canonicalize_l0_ops, is_cone_closed_l0_prechecked};
use crate::l0::grading::{compile_grading_plan, KerFaceKind};
use crate::l0::parametric_util::is_parametric_closed_l0;
use crate::l0::periodic_block::{analyze_core_outer_quotient, is_outer_d0_quotient_covered};
use blind_ir::{
    analyze_hoist_plan, classify_l0_topology, find_synchronized_pair, has_finite_prefix_to_covered,
    prune_coexistence_prefix, prune_dead_at_cut, prune_post_pass1, verify_hoist_soundness,
    CompactOp, L0Topology, RegionIr, RegionItem, ResourceLoopKind,
};
use rustc_hash::FxHashMap;
use smallvec::SmallVec;
use std::cell::RefCell;

use super::EngineClass;

const CORE_CACHE_CAP: usize = 32768;
const FULL_GENERAL_CACHE_CAP: usize = 32768;

type FullGeneralL0Key = (Vec<CompactOp>, usize, bool);

#[derive(Clone, Copy)]
enum CoreL0Memo {
    PostPrefix,
    Graded(KerFaceKind, u64),
    Ungraded,
}

thread_local! {
    static CORE_L0_CACHE: RefCell<FxHashMap<Vec<CompactOp>, CoreL0Memo>> =
        RefCell::new(FxHashMap::default());
    static FULL_GENERAL_L0_CACHE: RefCell<FxHashMap<FullGeneralL0Key, (EngineClass, Option<usize>)>> =
        RefCell::new(FxHashMap::default());
}

pub(super) fn is_bounded_macro_l0(ir: &RegionIr) -> bool {
    if !ir.has_calls || ir.width == 0 || ir.width > 128 {
        return false;
    }
    let (mut events, mut calls, mut emitted) = (0usize, 0usize, 0usize);
    for item in &ir.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                events += ops.len();
                emitted += ops.len();
            }
            RegionItem::CallNode { child, .. } => {
                let Some(ops) = child.flat_ops().filter(|_| !child.has_calls) else {
                    return false;
                };
                if ops.len() != 1 {
                    return false;
                }
                calls += 1;
                events += 3;
                emitted += 7;
            }
        }
        if events > 256 || calls > 12 || emitted > 512 {
            return false;
        }
    }
    calls > 0
}

fn is_hoisted_hierarchy_region(ir: &RegionIr) -> bool {
    if !ir.has_calls || ir.width == 0 || ir.width > 128 {
        return false;
    }
    let plan = analyze_hoist_plan(ir);
    plan.transformed && verify_hoist_soundness(ir, &plan)
}

pub(super) const HIER_SUB_SLOTS: usize = 13;
pub(super) const HIER_SUB_VARIANTS: [(HierarchyClass, &str); HIER_SUB_SLOTS] = [
    (HierarchyClass::PureD0Tree, "PureD0Tree"),
    (HierarchyClass::AutonomousCalls, "AutonomousCalls"),
    (HierarchyClass::ConstantTimerLinear, "ConstantTimerLinear"),
    (HierarchyClass::GeneralHierarchical, "BoundedMacroL0"),
    (
        HierarchyClass::GeneralHierarchical,
        "PartialAutonomousCalls",
    ),
    (HierarchyClass::GeneralHierarchical, "IdempotentCallSummary"),
    (
        HierarchyClass::GeneralHierarchical,
        "FinitePrefixController",
    ),
    (
        HierarchyClass::GeneralHierarchical,
        "CountdownTimerClosedL0",
    ),
    (HierarchyClass::GeneralHierarchical, "L2AlgLoop"),
    (HierarchyClass::GeneralHierarchical, "CoupledSiblings"),
    (HierarchyClass::GeneralHierarchical, "DagSplitHierarchy"),
    (HierarchyClass::GeneralHierarchical, "HoistedHierarchy"),
    (HierarchyClass::GeneralHierarchical, "GeneralHierarchical"),
];

pub(super) fn hierarchy_sub_slot(ir: &RegionIr, cls: HierarchyClass) -> usize {
    match cls {
        HierarchyClass::PureD0Tree => 0,
        HierarchyClass::AutonomousCalls => 1,
        HierarchyClass::ConstantTimerLinear => 2,
        HierarchyClass::GeneralHierarchical
            if is_bounded_macro_l0(ir) || is_macro_lowerable(ir) || is_path_expr_peelable(ir) =>
        {
            3
        }
        HierarchyClass::GeneralHierarchical if is_partial_auto_extractable(ir) => 4,
        HierarchyClass::GeneralHierarchical if is_idempotent_call_region(ir) => 5,
        HierarchyClass::GeneralHierarchical if is_finite_prefix_controller_region(ir) => 6,
        HierarchyClass::GeneralHierarchical
            if ir.depth == 1 && is_countdown_timer_closed_l0(ir) =>
        {
            7
        }
        HierarchyClass::GeneralHierarchical if has_l2_alg_plan(ir) => 8,
        HierarchyClass::GeneralHierarchical if is_coupled_siblings_region(ir) => 9,
        HierarchyClass::GeneralHierarchical if is_dag_split_region(ir) => 10,
        HierarchyClass::GeneralHierarchical if is_hoisted_hierarchy_region(ir) => 11,
        HierarchyClass::GeneralHierarchical if is_countdown_timer_closed_l0(ir) => 7,
        HierarchyClass::GeneralHierarchical => 12,
    }
}

pub(super) fn hierarchy_label_rank(label: &str) -> usize {
    HIER_SUB_VARIANTS
        .iter()
        .position(|&(_, l)| l == label)
        .unwrap_or(HIER_SUB_SLOTS - 1)
}

pub(super) const L0_FRONTIER_LABELS: [&str; 7] = [
    "GradedKerFacePureD0",
    "GradedKerFaceCoveredL0",
    "OuterD0Disjoint",
    "OuterD0DownstreamCore",
    "GeneralL0GradedResidual",
    "GeneralL0GuardedCoupled",
    "GeneralL0UnguardedCoupled",
];

pub(super) const L1H1_D0_REGIME_SLOTS: usize = 5;
pub(super) const L1H1_D0_REGIME_LABELS: [&str; L1H1_D0_REGIME_SLOTS] = [
    "GuardTerminating",
    "R1_Periodic",
    "R2_Polynomial",
    "R3_Exponential",
    "General",
];

pub(super) fn l1h1_d0_regime_slot(ir: &RegionIr) -> Option<usize> {
    let regime = crate::hierarchy::l1h1_d0::classify_l1h1_d0_regime(ir)?;
    L1H1_D0_REGIME_LABELS.iter().position(|&l| l == regime)
}

/// Classify a `RegionIr` into its execution engine family without cooking matrices.
#[must_use]
pub fn classify_region_engine(ir: &RegionIr) -> EngineClass {
    classify_region_engine_with_l0_slot(ir).0
}

pub(super) fn classify_region_engine_with_l0_slot(ir: &RegionIr) -> (EngineClass, Option<usize>) {
    if ir.depth > 0 || ir.has_calls {
        return (EngineClass::Hierarchical(ir.depth.max(1)), None);
    }
    let Some(ops) = ir.flat_ops() else {
        return (EngineClass::TrivialNoOp, None);
    };
    if ops.is_empty() || ir.width == 0 {
        return (EngineClass::TrivialNoOp, None);
    }
    if !ir.has_deltas {
        let cls = if ir.has_guards {
            EngineClass::GuardFlowD0
        } else {
            EngineClass::PureD0Unguarded
        };
        return (cls, None);
    }
    match classify_l0_topology(ops, ir.width) {
        L0Topology::PureD0 => {
            let pruned = prune_dead_at_cut(ops, ir.width);
            let cls = if pruned.iter().any(|op| op.nguard > 0) {
                EngineClass::GuardFlowD0
            } else {
                EngineClass::PureD0Unguarded
            };
            (cls, None)
        }
        L0Topology::Nonrenewable => (EngineClass::NonrenewableL0, None),
        L0Topology::FiniteSupply { .. } => (EngineClass::FiniteSupplyL0, None),
        L0Topology::ResourceLoop { kind, .. } => {
            let cls = match kind {
                ResourceLoopKind::DeltaClosed => EngineClass::ResourceLoopDeltaClosed,
                ResourceLoopKind::AutonomousD0 => EngineClass::ResourceLoopAutonomousD0,
                ResourceLoopKind::Mixed => EngineClass::ResourceLoopMixed,
            };
            (cls, None)
        }
        L0Topology::GeneralL0 => {
            let pruned = prune_dead_at_cut(ops, ir.width);
            let had_dead = pruned.len() < ops.len();
            let res = classify_general_l0_from_pruned_with_slot(&pruned, ir.width, had_dead);
            if res.0 == EngineClass::GeneralL0 {
                let nf = blind_ir::prime_normalize_l0(ops, ir.width);
                if nf.is_strictly_reduced() {
                    if nf.ops.is_empty() || nf.active_width == 0 {
                        return (EngineClass::TrivialNoOp, None);
                    }
                    if !nf.ops.iter().any(CompactOp::is_delta) {
                        let cls = if nf.ops.iter().any(|op| op.nguard > 0) {
                            EngineClass::GuardFlowD0
                        } else {
                            EngineClass::PureD0Unguarded
                        };
                        return (cls, None);
                    }
                    return match classify_l0_topology(&nf.ops, nf.active_width) {
                        L0Topology::PureD0 => {
                            let cls = if nf.ops.iter().any(|op| op.nguard > 0) {
                                EngineClass::GuardFlowD0
                            } else {
                                EngineClass::PureD0Unguarded
                            };
                            (cls, None)
                        }
                        L0Topology::Nonrenewable => (EngineClass::NonrenewableL0, None),
                        L0Topology::FiniteSupply { .. } => (EngineClass::FiniteSupplyL0, None),
                        L0Topology::ResourceLoop { kind, .. } => {
                            let cls = match kind {
                                ResourceLoopKind::DeltaClosed => {
                                    EngineClass::ResourceLoopDeltaClosed
                                }
                                ResourceLoopKind::AutonomousD0 => {
                                    EngineClass::ResourceLoopAutonomousD0
                                }
                                ResourceLoopKind::Mixed => EngineClass::ResourceLoopMixed,
                            };
                            (cls, None)
                        }
                        L0Topology::GeneralL0 => classify_general_l0_from_pruned_with_slot(
                            &nf.ops,
                            nf.active_width,
                            true,
                        ),
                    };
                }
            }
            res
        }
    }
}

fn classify_general_l0_from_pruned_with_slot(
    pruned: &[CompactOp],
    width: usize,
    had_dead: bool,
) -> (EngineClass, Option<usize>) {
    let (cops, cwidth) = canonicalize_l0_ops(pruned, width, true);
    let key = (cops, cwidth, had_dead);
    if let Some(hit) = FULL_GENERAL_L0_CACHE.with(|c| c.borrow().get(&key).copied()) {
        return hit;
    }
    let res = classify_general_l0_compact(&key.0, key.1, key.2);
    FULL_GENERAL_L0_CACHE.with(|c| {
        let mut m = c.borrow_mut();
        if m.len() >= FULL_GENERAL_CACHE_CAP {
            m.clear();
        }
        m.insert(key, res);
    });
    res
}

impl EngineClass {
    /// Exact classification of an already-pruned `GeneralL0` flat instruction slice,
    /// reusing the canonicalized full-result TLS cache.
    #[allow(dead_code)]
    #[must_use]
    pub(crate) fn classify_general_l0_from_pruned(
        pruned: &[CompactOp],
        width: usize,
        had_dead: bool,
    ) -> Self {
        classify_general_l0_from_pruned_with_slot(pruned, width, had_dead).0
    }

    #[must_use]
    pub(crate) fn classify_general_l0_from_pruned_with_slot(
        pruned: &[CompactOp],
        width: usize,
        had_dead: bool,
    ) -> (Self, Option<usize>) {
        classify_general_l0_from_pruned_with_slot(pruned, width, had_dead)
    }
}

fn cached_core_l0_memo(core_ops: &[CompactOp], core_w: usize) -> CoreL0Memo {
    if let Some(hit) = CORE_L0_CACHE.with(|c| c.borrow().get(core_ops).copied()) {
        return hit;
    }
    let res = if is_post_pass1_or_finite_prefix_covered(core_ops, core_w) {
        CoreL0Memo::PostPrefix
    } else if let Some(gp) = compile_grading_plan(core_ops, core_w) {
        let mut mask = 0u64;
        if core_ops.len() <= 64 {
            for (i, op) in core_ops.iter().enumerate() {
                if gp.final_ker_ops.contains(op) {
                    mask |= 1u64 << i;
                }
            }
        }
        CoreL0Memo::Graded(gp.final_kind, mask)
    } else {
        CoreL0Memo::Ungraded
    };
    CORE_L0_CACHE.with(|c| {
        let mut m = c.borrow_mut();
        if m.len() >= CORE_CACHE_CAP {
            m.clear();
        }
        m.insert(core_ops.to_vec(), res);
    });
    res
}

fn classify_general_l0_compact(
    pruned: &[CompactOp],
    width: usize,
    had_dead: bool,
) -> (EngineClass, Option<usize>) {
    if is_synchronized_pair_covered(pruned, width, had_dead) {
        return (EngineClass::SynchronizedPairL0, None);
    }
    let (core_ops, core_w) = canonicalize_l0_ops(pruned, width, false);
    let grad = match cached_core_l0_memo(&core_ops, core_w) {
        CoreL0Memo::PostPrefix => return (EngineClass::PostPass1PrefixL0, None),
        CoreL0Memo::Graded(KerFaceKind::PureD0, _) => {
            return (EngineClass::GradedKerFaceL0, Some(0));
        }
        CoreL0Memo::Graded(KerFaceKind::CoveredL0, _) => {
            return (EngineClass::GradedKerFaceL0, Some(1));
        }
        CoreL0Memo::Graded(KerFaceKind::ReducedDelta, mask) => Some(mask),
        CoreL0Memo::Ungraded => None,
    };
    if is_outer_d0_quotient_covered(pruned, width) {
        let disj = analyze_core_outer_quotient(pruned, width)
            .disjoint_components
            .len();
        return (
            EngineClass::OuterD0QuotientL0,
            Some(if disj >= 2 { 2 } else { 3 }),
        );
    }
    let ker_buf: Option<Vec<CompactOp>> =
        grad.filter(|&m| pruned.len() <= 64 && m != 0).map(|mask| {
            pruned
                .iter()
                .enumerate()
                .filter_map(|(i, &op)| ((mask >> i) & 1 != 0).then_some(op))
                .collect()
        });
    if is_cone_closed_l0_prechecked(pruned, width, ker_buf.as_deref()) {
        return (EngineClass::ConeClosedL0, None);
    }
    if is_parametric_closed_l0(pruned, width) {
        return (EngineClass::ParametricClosedL0, None);
    }
    let slot = if grad.is_some() {
        4
    } else if pruned.iter().any(|o| o.nguard > 0) {
        5
    } else {
        6
    };
    (EngineClass::GeneralL0, Some(slot))
}

fn is_post_pass1_or_finite_prefix_covered(pruned: &[CompactOp], width: usize) -> bool {
    if let Some(tail) = prune_post_pass1(pruned, width) {
        if !matches!(classify_l0_topology(&tail, width), L0Topology::GeneralL0)
            || is_synchronized_pair_covered(&tail, width, true)
        {
            return true;
        }
    }
    if let Some((_, tail)) = prune_coexistence_prefix(pruned, width) {
        if !matches!(classify_l0_topology(&tail, width), L0Topology::GeneralL0)
            || is_synchronized_pair_covered(&tail, width, true)
            || has_finite_prefix_to_covered(&tail, width)
        {
            return true;
        }
    }
    has_finite_prefix_to_covered(pruned, width)
}

fn is_synchronized_pair_covered(ops: &[CompactOp], width: usize, mut recheck: bool) -> bool {
    let mut cur_buf: Vec<CompactOp>;
    let mut cur: &[CompactOp] = ops;
    loop {
        if recheck {
            match classify_l0_topology(cur, width) {
                L0Topology::PureD0
                | L0Topology::Nonrenewable
                | L0Topology::FiniteSupply { .. }
                | L0Topology::ResourceLoop { .. } => return true,
                L0Topology::GeneralL0 => {}
            }
        }
        let Some((u, v)) = find_synchronized_pair(cur, width) else {
            return false;
        };
        let mut next = Vec::with_capacity(cur.len());
        for &op in cur {
            let mut g: SmallVec<[u32; 2]> = SmallVec::new();
            for &x in op.guard_slice() {
                let y = if x == v { u } else { x };
                if !g.contains(&y) {
                    g.push(y);
                }
            }
            g.sort_unstable();
            let mut t: SmallVec<[u32; 2]> = SmallVec::new();
            for &x in op.target_slice() {
                let y = if x == v { u } else { x };
                if !t.contains(&y) {
                    t.push(y);
                }
            }
            t.sort_unstable();
            if op.is_delta()
                && ((op.sources[0] == u && op.sources[1] == v)
                    || (op.sources[0] == v && op.sources[1] == u))
            {
                next.push(CompactOp::from_slices(&[u], &g, &t));
            } else {
                next.push(CompactOp::from_slices(op.src_slice(), &g, &t));
            }
        }
        cur_buf = prune_dead_at_cut(&next, width);
        cur = &cur_buf;
        recheck = true;
    }
}

const GUARD_FLOW_QUOTIENT_MAX_REL_VARS: usize = 8;
pub(super) const QUOTIENT_TOP_K: usize = 10;

pub(super) fn hash_to_hex(bytes: &[u8; 16]) -> String {
    let mut s = String::with_capacity(32);
    for b in bytes {
        use core::fmt::Write;
        let _ = write!(s, "{b:02x}");
    }
    s
}

/// Compute exact matrix quotient fingerprint for `PureD0Unguarded`.
pub(super) fn pure_d0_quotient_hash(ir: &RegionIr) -> [u8; 16] {
    let ops = ir.flat_ops().unwrap_or(&[]);
    if !ir.has_deltas {
        return NatMatrix::from_d0_ops(ops, ir.width).hash.0;
    }
    let pruned = prune_dead_at_cut(ops, ir.width);
    NatMatrix::from_d0_ops(&pruned, ir.width).hash.0
}

/// Compute canonical ROBDD `LeafMatrixHash` fingerprint for `GuardFlowD0` when
/// guard-relevant variables `<= 8`, falling back to `IrHash` otherwise.
pub(super) fn guard_flow_quotient_hash(ir: &RegionIr) -> [u8; 16] {
    let raw_ops = ir.flat_ops().unwrap_or(&[]);
    let pruned_buf;
    let ops = if ir.has_deltas {
        pruned_buf = prune_dead_at_cut(raw_ops, ir.width);
        &pruned_buf[..]
    } else {
        raw_ops
    };
    compile_leaf_matrix(ops, ir.width, GUARD_FLOW_QUOTIENT_MAX_REL_VARS)
        .map_or(ir.ir_hash.0, |lm| lm.hash.0)
}
