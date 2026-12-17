use blind_bigint::Nat;
use blind_codec::{decode, encode, Limits};
use blind_ir::{
    classify_l0_topology, prune_dead_at_cut, CompactOp, L0Topology, RegionIr, RegionItem,
};
use serde::Serialize;

use crate::census::{classify_region_engine, EngineClass};
use crate::d0::{
    classify_guarded_d0_ops_growth, compile_edge_dd, compile_leaf_matrix, LeafMatrixHash,
    MatrixHash, NatMatrix, SemigroupGrowth, SupportMatrix,
};
use crate::hierarchy::countdown_timer::is_countdown_timer_closed_l0;
use crate::hierarchy::lift::{classify_hierarchy_kind, HierarchyClass};
use crate::hierarchy::macro_lower::{is_macro_lowerable, try_macro_lower_child_flat_direct};
use crate::hierarchy::partial_auto::{
    is_finite_prefix_controller_region, is_partial_auto_extractable,
};
use crate::hierarchy::summary::quotient::quotient_key;
use crate::l0::bounds::{classify_bounds, lower_diagonal_mask, BoundKind};
use crate::l0::grading::{compile_grading_plan, KerFaceKind};
use crate::l0::relay_fusion::{classify_ops_monotonicity, MonotonicityClass};
use crate::pool::Pool;
use crate::types::EvalError;

const DEFAULT_QUOTIENT_BUDGET: usize = 8;

/// Minimal sublanguage strictly containing a program's live semantics.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub enum MinimalSublanguage {
    Empty,
    PureD0,
    GuardFlowD0,
    FlatL0,
    HierarchicalL1,
    HierarchicalLk(usize),
}

/// Static structural role of a single variable within the program.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum VarRole {
    Unused,
    ReadOnlyGuard,
    WriteOnlySink,
    ScratchAtCut,
    Conserved,
    MonotoneDraining,
    MonotoneGrowing,
    PeriodicSupport,
    DynamicCore,
}

/// Per-variable structural metadata summary.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VarRoleSummary {
    pub var: usize,
    pub role: VarRole,
    pub reads: bool,
    pub writes: bool,
    pub consumes: bool,
    pub in_guard: bool,
    pub in_delta: bool,
    pub in_call_header: bool,
}

/// Purely static algebraic growth classification for a strongly connected component.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub enum GrowthLaw {
    Zero,
    Constant,
    Periodic(usize),
    Affine,
    Polynomial(usize),
    Exponential,
    BoundedFinite,
    Unknown,
}

/// Directed condensation-DAG node describing one SCC of variables.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ComponentSummary {
    pub scc_id: usize,
    pub vars: Vec<usize>,
    pub upstream_sccs: Vec<usize>,
    pub downstream_sccs: Vec<usize>,
    pub engine_class: String,
    pub sub_class: Option<String>,
    pub growth_law: GrowthLaw,
    pub lyapunov_grading: Option<Vec<u64>>,
    pub essential_guards: Vec<usize>,
}

/// Simulation-free structural certificate returned by `Pool::inspect` / `Pool::inspect_ir`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ProgramCertificate {
    pub canonical_pid: String,
    pub is_canonical: bool,
    pub minimal_sublanguage: MinimalSublanguage,
    pub ir_hash: String,
    pub quotient_hash: String,
    pub min_known_pid: Option<String>,
    pub width: usize,
    pub depth: usize,
    pub op_count: usize,
    pub var_roles: Vec<VarRoleSummary>,
    pub components: Vec<ComponentSummary>,
    pub immortal_never_vars: Vec<usize>,
    pub finite_mortal_vars: Vec<usize>,
    pub conditional_stop_vars: Vec<usize>,
    pub solver_recipe: Vec<String>,
    pub monotonicity: String,
}

fn hex16(bytes: &[u8; 16]) -> String {
    let mut s = String::with_capacity(32);
    for b in bytes {
        use core::fmt::Write;
        let _ = write!(s, "{b:02x}");
    }
    s
}

fn count_ops(region: &RegionIr) -> usize {
    region
        .items
        .iter()
        .map(|it| match it {
            RegionItem::FlatBlock(ops) => ops.len(),
            RegionItem::CallNode { child, .. } => 1 + count_ops(child),
        })
        .sum()
}

fn minimal_sublanguage(ir: &RegionIr, pruned_flat: Option<&[CompactOp]>) -> MinimalSublanguage {
    if ir.width == 0 || ir.items.is_empty() {
        return MinimalSublanguage::Empty;
    }
    let (hd, hg) = match pruned_flat {
        Some([]) => return MinimalSublanguage::Empty,
        Some(ops) => (
            ops.iter().any(CompactOp::is_delta),
            ops.iter().any(|o| o.nguard > 0),
        ),
        None if !ir.has_calls => (ir.has_deltas, ir.has_guards),
        None => {
            return if ir.depth <= 1 {
                MinimalSublanguage::HierarchicalL1
            } else {
                MinimalSublanguage::HierarchicalLk(ir.depth)
            };
        }
    };
    match (hd, hg) {
        (false, false) => MinimalSublanguage::PureD0,
        (false, true) => MinimalSublanguage::GuardFlowD0,
        (true, _) => MinimalSublanguage::FlatL0,
    }
}

fn collect_usage(
    region: &RegionIr,
    map: &[u32],
    in_g: &mut [bool],
    in_d: &mut [bool],
    in_hdr: &mut [bool],
) {
    for item in &region.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                for op in ops {
                    op.guard_slice()
                        .iter()
                        .for_each(|&g| in_g[map[g as usize] as usize] = true);
                    if op.is_delta() {
                        op.src_slice()
                            .iter()
                            .for_each(|&s| in_d[map[s as usize] as usize] = true);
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
                in_hdr[map[*timer as usize] as usize] = true;
                if let Some(g) = *guard {
                    in_g[map[g as usize] as usize] = true;
                    in_hdr[map[g as usize] as usize] = true;
                }
                if let Some(c) = *counter {
                    in_hdr[map[c as usize] as usize] = true;
                }
                let cmap: Vec<u32> = l2p.iter().map(|&pv| map[pv as usize]).collect();
                collect_usage(child, &cmap, in_g, in_d, in_hdr);
            }
        }
    }
}

fn push_edge(adj: &mut [Vec<usize>], u: usize, v: usize) {
    if !adj[u].contains(&v) {
        adj[u].push(v);
    }
}

fn build_dep_graph(region: &RegionIr, map: &[u32], adj: &mut [Vec<usize>]) {
    for item in &region.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                for op in ops {
                    for &t in op.target_slice() {
                        let tv = map[t as usize] as usize;
                        for &s in op.src_slice().iter().chain(op.guard_slice()) {
                            push_edge(adj, map[s as usize] as usize, tv);
                        }
                    }
                    if op.is_delta() {
                        let (a, b) = (
                            map[op.sources[0] as usize] as usize,
                            map[op.sources[1] as usize] as usize,
                        );
                        push_edge(adj, a, b);
                        push_edge(adj, b, a);
                    }
                    for &g in op.guard_slice() {
                        let gv = map[g as usize] as usize;
                        for &s in op.src_slice() {
                            push_edge(adj, gv, map[s as usize] as usize);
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
                let tv = map[*timer as usize] as usize;
                let gv = guard.map(|g| map[g as usize] as usize);
                if let Some(c) = *counter {
                    let cv = map[c as usize] as usize;
                    push_edge(adj, tv, cv);
                    if let Some(g) = gv {
                        push_edge(adj, g, cv);
                    }
                }
                if let Some(g) = gv {
                    push_edge(adj, g, tv);
                }
                for w in child.ports.writes() {
                    let pv = map[l2p[w as usize] as usize] as usize;
                    push_edge(adj, tv, pv);
                    if let Some(g) = gv {
                        push_edge(adj, g, pv);
                    }
                }
                let cmap: Vec<u32> = l2p.iter().map(|&pv| map[pv as usize]).collect();
                build_dep_graph(child, &cmap, adj);
            }
        }
    }
}

fn tarjan_sccs(n: usize, adj: &[Vec<usize>]) -> (Vec<Vec<usize>>, Vec<usize>) {
    struct St<'a> {
        adj: &'a [Vec<usize>],
        idx: usize,
        ix: Vec<usize>,
        low: Vec<usize>,
        on: Vec<bool>,
        stk: Vec<usize>,
        sccs: Vec<Vec<usize>>,
    }
    fn dfs(v: usize, s: &mut St<'_>) {
        (s.ix[v], s.low[v], s.on[v]) = (s.idx, s.idx, true);
        s.idx += 1;
        s.stk.push(v);
        for &w in &s.adj[v] {
            if s.ix[w] == usize::MAX {
                dfs(w, s);
                s.low[v] = s.low[v].min(s.low[w]);
            } else if s.on[w] {
                s.low[v] = s.low[v].min(s.ix[w]);
            }
        }
        if s.low[v] == s.ix[v] {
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
        ix: vec![usize::MAX; n],
        low: vec![0; n],
        on: vec![false; n],
        stk: Vec::new(),
        sccs: Vec::new(),
    };
    for v in 0..n {
        if s.ix[v] == usize::MAX {
            dfs(v, &mut s);
        }
    }
    s.sccs.reverse();
    let mut v2s = vec![0usize; n];
    for (sid, comp) in s.sccs.iter().enumerate() {
        comp.iter().for_each(|&v| v2s[v] = sid);
    }
    (s.sccs, v2s)
}

fn lcm_usize(a: usize, b: usize) -> usize {
    let (mut x, mut y) = (a, b);
    while y != 0 {
        (x, y) = (y, x % y);
    }
    a.checked_div(x).map_or(0, |q| q.saturating_mul(b))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum UpstreamGrowth {
    None,
    Poly(usize),
    Exponential,
    Unknown,
}

fn poly_growth_law(deg: usize) -> GrowthLaw {
    match deg {
        0 => GrowthLaw::Constant,
        1 => GrowthLaw::Affine,
        d => GrowthLaw::Polynomial(d),
    }
}

fn summarize_upstream_growth(up_sccs: &[usize], scc_growth: &[GrowthLaw]) -> UpstreamGrowth {
    let mut acc = UpstreamGrowth::None;
    for &u in up_sccs {
        let g = match scc_growth[u] {
            GrowthLaw::Zero | GrowthLaw::BoundedFinite => UpstreamGrowth::None,
            GrowthLaw::Constant | GrowthLaw::Periodic(_) => UpstreamGrowth::Poly(0),
            GrowthLaw::Affine => UpstreamGrowth::Poly(1),
            GrowthLaw::Polynomial(d) => UpstreamGrowth::Poly(d),
            GrowthLaw::Exponential => return UpstreamGrowth::Exponential,
            GrowthLaw::Unknown => UpstreamGrowth::Unknown,
        };
        acc = match (acc, g) {
            (UpstreamGrowth::Exponential, _) | (_, UpstreamGrowth::Exponential) => {
                UpstreamGrowth::Exponential
            }
            (UpstreamGrowth::Unknown, _) | (_, UpstreamGrowth::Unknown) => UpstreamGrowth::Unknown,
            (UpstreamGrowth::Poly(a), UpstreamGrowth::Poly(b)) => UpstreamGrowth::Poly(a.max(b)),
            (UpstreamGrowth::Poly(a), UpstreamGrowth::None)
            | (UpstreamGrowth::None, UpstreamGrowth::Poly(a)) => UpstreamGrowth::Poly(a),
            (UpstreamGrowth::None, UpstreamGrowth::None) => UpstreamGrowth::None,
        };
    }
    acc
}

/// Exact static growth law of a PureD0 matrix restricted to SCC `vars`.
fn classify_d0_scc_growth(mat: &NatMatrix, vars: &[usize], up: UpstreamGrowth) -> GrowthLaw {
    let k = vars.len();
    if k == 0 {
        return GrowthLaw::Zero;
    }
    let sub = |r: usize, c: usize| mat.get(vars[r], vars[c]);
    if (0..k).all(|r| (0..k).all(|c| sub(r, c).is_zero())) {
        return match up {
            UpstreamGrowth::None => GrowthLaw::Zero,
            UpstreamGrowth::Poly(d_up) => poly_growth_law(d_up),
            UpstreamGrowth::Exponential => GrowthLaw::Exponential,
            UpstreamGrowth::Unknown => GrowthLaw::Unknown,
        };
    }
    if (0..k)
        .all(|r| (0..k).all(|c| (r == c && sub(r, c).is_one()) || (r != c && sub(r, c).is_zero())))
    {
        return match up {
            UpstreamGrowth::None => GrowthLaw::Constant,
            UpstreamGrowth::Poly(d_up) => poly_growth_law(d_up + 1),
            UpstreamGrowth::Exponential => GrowthLaw::Exponential,
            UpstreamGrowth::Unknown => GrowthLaw::Unknown,
        };
    }
    let (mut pnext, mut rcnt, mut is_perm) = (vec![usize::MAX; k], vec![0usize; k], true);
    for (c, pn) in pnext.iter_mut().enumerate() {
        let mut hit = None;
        for (r, rc) in rcnt.iter_mut().enumerate() {
            let v = sub(r, c);
            if !v.is_zero() {
                if !v.is_one() || hit.is_some() {
                    is_perm = false;
                    break;
                }
                (hit, *rc) = (Some(r), *rc + 1);
            }
        }
        if let Some(r) = hit {
            *pn = r;
        } else {
            is_perm = false;
        }
    }
    if is_perm && rcnt.iter().all(|&c| c == 1) {
        let (mut vis, mut order) = (vec![false; k], 1usize);
        for i in 0..k {
            if !vis[i] {
                let (mut cur, mut len) = (i, 0usize);
                while !vis[cur] {
                    (vis[cur], cur, len) = (true, pnext[cur], len + 1);
                }
                order = lcm_usize(order, len);
            }
        }
        return match up {
            UpstreamGrowth::None => {
                if order == 1 {
                    GrowthLaw::Constant
                } else {
                    GrowthLaw::Periodic(order)
                }
            }
            UpstreamGrowth::Poly(d_up) => poly_growth_law(d_up + 1),
            UpstreamGrowth::Exponential => GrowthLaw::Exponential,
            UpstreamGrowth::Unknown => GrowthLaw::Unknown,
        };
    }
    let has_ge2 = (0..k).any(|c| {
        let mut sum = Nat::ZERO;
        for r in 0..k {
            sum.add_assign_ref(sub(r, c));
            if sub(r, c) > &Nat::ONE {
                return true;
            }
        }
        sum > Nat::ONE
    });
    if has_ge2 {
        return GrowthLaw::Exponential;
    }
    if k <= 16 && (0..k).all(|i| sub(i, i).is_one()) {
        let nmat: Vec<u8> = (0..k * k)
            .map(|idx| u8::from(idx / k != idx % k && !sub(idx / k, idx % k).is_zero()))
            .collect();
        let mut cur = nmat.clone();
        for deg in 1..=k {
            if cur.iter().all(|&x| x == 0) {
                return match up {
                    UpstreamGrowth::None => poly_growth_law(deg - 1),
                    UpstreamGrowth::Poly(d_up) => poly_growth_law(deg + d_up),
                    UpstreamGrowth::Exponential => GrowthLaw::Exponential,
                    UpstreamGrowth::Unknown => GrowthLaw::Unknown,
                };
            }
            let mut next = vec![0u8; k * k];
            for i in 0..k {
                for j in 0..k {
                    if (0..k).any(|m| cur[i * k + m] != 0 && nmat[m * k + j] != 0) {
                        next[i * k + j] = 1;
                    }
                }
            }
            cur = next;
        }
        return GrowthLaw::Exponential;
    }
    if up == UpstreamGrowth::Exponential {
        GrowthLaw::Exponential
    } else {
        GrowthLaw::Unknown
    }
}

/// Exact structural mortality partition: zero heuristics!
fn compute_mortality(
    ir: &RegionIr,
    pruned_flat: Option<&[CompactOp]>,
    d0_mat: Option<&NatMatrix>,
) -> (Vec<usize>, Vec<usize>, Vec<usize>) {
    let w = ir.width;
    let (mut immortal, mut mortal) = (vec![false; w], vec![false; w]);
    for (v, imm) in immortal.iter_mut().enumerate() {
        if !ir.ports.consumes().contains(&(v as u32)) {
            *imm = true;
        }
    }
    if let Some(ops) = pruned_flat {
        let ld = lower_diagonal_mask(ops, w);
        for v in 0..w {
            if !ops.iter().any(|o| o.src_slice().contains(&(v as u32))) || ld[v] {
                immortal[v] = true;
            }
        }
        for (v, mort) in mortal.iter_mut().enumerate() {
            if immortal[v] {
                continue;
            }
            if let Some(ci) = ops
                .iter()
                .rposition(|o| !o.is_delta() && o.nguard == 0 && o.sources[0] as usize == v)
            {
                if !ops[ci + 1..]
                    .iter()
                    .any(|o| o.target_slice().contains(&(v as u32)))
                {
                    *mort = true;
                }
            }
        }
    }
    if let Some(mat) = d0_mat {
        for (v, imm) in immortal.iter_mut().enumerate() {
            if !mat.get(v, v).is_zero() {
                *imm = true;
            }
        }
        let smat = SupportMatrix::from_nat_matrix(mat);
        let mut adj = vec![Vec::new(); w];
        for (c, col) in smat.cols_reach.iter().enumerate().take(w) {
            (0..w).filter(|&r| col.test(r)).for_each(|r| adj[c].push(r));
        }
        let (sccs, v2s) = tarjan_sccs(w, &adj);
        let mut has_cyc = vec![false; sccs.len()];
        for (sid, comp) in sccs.iter().enumerate() {
            if comp.len() > 1 || (comp.len() == 1 && adj[comp[0]].contains(&comp[0])) {
                has_cyc[sid] = true;
            }
            if has_cyc[sid] {
                for &u in comp {
                    adj[u].iter().for_each(|&v| has_cyc[v2s[v]] = true);
                }
            }
        }
        for (v, mort) in mortal.iter_mut().enumerate() {
            if !immortal[v] && !has_cyc[v2s[v]] {
                *mort = true;
            }
        }
    }
    let (mut imm_v, mut mort_v, mut cond_v) = (Vec::new(), Vec::new(), Vec::new());
    for v in 0..w {
        match (immortal[v], mortal[v]) {
            (true, _) => imm_v.push(v),
            (false, true) => mort_v.push(v),
            (false, false) => cond_v.push(v),
        }
    }
    (imm_v, mort_v, cond_v)
}

fn build_solver_recipe(
    ir: &RegionIr,
    engine: EngineClass,
    sub_class: Option<&str>,
    has_grading: bool,
    macro_flat: bool,
) -> Vec<String> {
    let ss = |xs: &[&str]| xs.iter().map(|s| (*s).to_string()).collect::<Vec<_>>();
    let mut r = match engine {
        EngineClass::TrivialNoOp => ss(&["TrivialNoOp"]),
        EngineClass::PureD0Unguarded => ss(&["PureD0", "SupportGraphConeCRT", "MatrixPowerCache"]),
        EngineClass::GuardFlowD0 => ss(&["GuardFlowD0", "LeafMatrixROBDD", "ComponentOrbitCRT"]),
        EngineClass::NonrenewableL0 => ss(&["FlatL0(Nonrenewable)", "DormantGuardFlow"]),
        EngineClass::FiniteSupplyL0 => ss(&[
            "FlatL0(FiniteSupply)",
            "ProducedReservoirSaturated",
            "L0PlanCache",
        ]),
        EngineClass::ResourceLoopDeltaClosed
        | EngineClass::ResourceLoopAutonomousD0
        | EngineClass::ResourceLoopMixed => vec![
            format!("FlatL0({engine:?})"),
            "CycleMeanRateDoubling".into(),
            "L0PlanCache".into(),
        ],
        EngineClass::SynchronizedPairL0 => ss(&["FlatL0(SynchronizedPair)", "PairPhaseShadow"]),
        EngineClass::PostPass1PrefixL0 => ss(&["FlatL0(PostPass1)", "L0PlanCache"]),
        EngineClass::OuterD0QuotientL0 => ss(&["FlatL0(CoreOuterD0Quotient)", "L0PlanCache"]),
        EngineClass::GradedKerFaceL0 => ss(&["FlatL0(RationalGradingKerFace)", "L0PlanCache"]),
        EngineClass::ConeClosedL0 => {
            ss(&["FlatL0(ConeUnroll)", "PiecewiseAffineCone", "L0PlanCache"])
        }
        EngineClass::ParametricClosedL0 => ss(&[
            "FlatL0(ParametricAxiom)",
            "EuclideanDivisibility",
            "GeometricSaturation",
        ]),
        EngineClass::GeneralL0 => {
            let mut v = ss(&["FlatL0(DynamicInduction)"]);
            if has_grading {
                v.push("RationalGrading".into());
            }
            v.push("PeriodicBlockPhase".into());
            v
        }
        EngineClass::Hierarchical(d) => {
            let mut v = vec![format!("Hierarchical(depth={d})")];
            if macro_flat {
                v.push("MacroLower(k-idempotent)".into());
            }
            if let Some(sc) = sub_class {
                v.push(sc.into());
            }
            v.push("HierQuotientCache".into());
            v
        }
    };
    if ir.has_calls && !macro_flat && is_macro_lowerable(ir) {
        r.push("MacroLower(k-idempotent)".into());
    }
    if let Some(regime) = crate::hierarchy::l1h1_d0::classify_l1h1_d0_regime(ir) {
        r.push(format!("L1H1D0({regime})"));
    }
    r
}

fn classify_sub_class(ir: &RegionIr, pruned_flat: Option<&[CompactOp]>) -> Option<String> {
    if ir.has_calls {
        if is_macro_lowerable(ir) {
            return Some("BoundedMacroL0".into());
        }
        return Some(match classify_hierarchy_kind(ir) {
            HierarchyClass::PureD0Tree => "PureD0Tree".into(),
            HierarchyClass::AutonomousCalls => "AutonomousCalls".into(),
            HierarchyClass::ConstantTimerLinear => "ConstantTimerLinear".into(),
            HierarchyClass::GeneralHierarchical => {
                if is_partial_auto_extractable(ir) {
                    "PartialAutonomousCalls".into()
                } else if is_finite_prefix_controller_region(ir) {
                    "FinitePrefixController".into()
                } else if is_countdown_timer_closed_l0(ir) {
                    "CountdownTimerClosedL0".into()
                } else {
                    "GeneralHierarchical".into()
                }
            }
        });
    }
    let ops = pruned_flat?;
    Some(match classify_l0_topology(ops, ir.width) {
        L0Topology::PureD0 => "PureD0".into(),
        L0Topology::Nonrenewable => "Nonrenewable".into(),
        L0Topology::FiniteSupply { .. } => "FiniteSupply".into(),
        L0Topology::ResourceLoop { .. } => "ResourceLoop".into(),
        L0Topology::GeneralL0 => compile_grading_plan(ops, ir.width).map_or_else(
            || "GeneralL0".into(),
            |gp| match gp.final_kind {
                KerFaceKind::PureD0 => "GradedKerFacePureD0".into(),
                KerFaceKind::CoveredL0 => "GradedKerFaceCoveredL0".into(),
                KerFaceKind::ReducedDelta => "GradedKerFaceReducedDelta".into(),
            },
        ),
    })
}

impl Pool {
    /// Simulation-free structural radiograph of a PID (`< 0.5 ms` typical).
    pub fn inspect(
        &mut self,
        pid: &Nat,
        limits: &Limits,
        quotient_budget: Option<usize>,
    ) -> Result<ProgramCertificate, EvalError> {
        let nodes =
            decode(pid, limits, None).map_err(|e| EvalError::InvalidInput(e.to_string()))?;
        let canonical = encode(&nodes, limits)
            .map(|(p, _)| p)
            .unwrap_or_else(|_| pid.clone());
        let is_canon = &canonical == pid;
        let ir = self.analyze(pid, limits, None)?;
        let mut cert = self.inspect_ir(&ir, Some(&canonical), quotient_budget)?;
        cert.is_canonical = is_canon;
        Ok(cert)
    }

    /// Simulation-free structural radiograph of an already-lowered `RegionIr`.
    pub fn inspect_ir(
        &mut self,
        ir: &RegionIr,
        canonical_pid: Option<&Nat>,
        quotient_budget: Option<usize>,
    ) -> Result<ProgramCertificate, EvalError> {
        let (w, qb, op_count) = (
            ir.width,
            quotient_budget.unwrap_or(DEFAULT_QUOTIENT_BUDGET),
            count_ops(ir),
        );
        let mut macro_flat = false;
        let pruned_flat: Option<Vec<CompactOp>> = if let Some(ops) = ir.flat_ops() {
            Some(prune_dead_at_cut(ops, w))
        } else if let Some(ops) = try_macro_lower_child_flat_direct(ir) {
            macro_flat = true;
            Some(prune_dead_at_cut(&ops, w))
        } else {
            None
        };
        let sublang = minimal_sublanguage(ir, pruned_flat.as_deref());
        let engine = classify_region_engine(ir);
        let sub_class = classify_sub_class(ir, pruned_flat.as_deref());
        let d0_mat = pruned_flat
            .as_deref()
            .filter(|ops| !ops.iter().any(|o| o.is_delta() || o.nguard > 0))
            .map(|ops| NatMatrix::from_d0_ops(ops, w));
        let (qhash_bytes, mat_h, leaf_h): ([u8; 16], Option<MatrixHash>, Option<LeafMatrixHash>) =
            if let Some(ref m) = d0_mat {
                (m.hash.0, Some(m.hash), None)
            } else if let Some(ops) = pruned_flat
                .as_deref()
                .filter(|o| !o.iter().any(CompactOp::is_delta))
            {
                if let Some(lm) = compile_leaf_matrix(ops, w, qb) {
                    (lm.hash.0, None, Some(lm.hash))
                } else if let Some(ed) = compile_edge_dd(ops, w, None) {
                    (ed.hash.0, None, None)
                } else {
                    (ir.ir_hash.0, None, None)
                }
            } else if ir.has_calls {
                (quotient_key(ir).0, None, None)
            } else {
                (ir.ir_hash.0, None, None)
            };
        let min_known_pid = self
            .lookup_ir_min_pid(&ir.ir_hash)
            .or_else(|| mat_h.as_ref().and_then(|h| self.lookup_matrix_pid(h)))
            .or_else(|| leaf_h.as_ref().and_then(|h| self.lookup_leaf_matrix_pid(h)))
            .map(Nat::to_decimal_string);

        let (mut in_g, mut in_d, mut in_hdr) = (vec![false; w], vec![false; w], vec![false; w]);
        let id_map: Vec<u32> = (0..w as u32).collect();
        collect_usage(ir, &id_map, &mut in_g, &mut in_d, &mut in_hdr);
        let bound_cert = pruned_flat
            .as_deref()
            .and_then(|ops| classify_bounds(ops, w));
        let grading_plan = pruned_flat
            .as_deref()
            .filter(|ops| ops.iter().any(CompactOp::is_delta))
            .and_then(|ops| compile_grading_plan(ops, w));
        let lyap: Option<Vec<u64>> = bound_cert.as_ref().map(|c| c.weights.clone()).or_else(|| {
            grading_plan
                .as_ref()
                .and_then(|gp| gp.layers.first()?.weights.iter().map(Nat::to_u64).collect())
        });

        let mut adj = vec![Vec::new(); w];
        if let Some(ref m) = d0_mat {
            for c in 0..w {
                for r in 0..w {
                    if !m.get(r, c).is_zero() {
                        push_edge(&mut adj, c, r);
                    }
                }
            }
        } else {
            build_dep_graph(ir, &id_map, &mut adj);
        }
        let (sccs, v2s) = tarjan_sccs(w, &adj);
        let (mut up_s, mut dn_s) = (vec![Vec::new(); sccs.len()], vec![Vec::new(); sccs.len()]);
        for (u, nbrs) in adj.iter().enumerate() {
            for &v in nbrs {
                let (su, sv) = (v2s[u], v2s[v]);
                if su != sv {
                    push_edge(&mut dn_s, su, sv);
                    push_edge(&mut up_s, sv, su);
                }
            }
        }
        up_s.iter_mut()
            .chain(&mut dn_s)
            .for_each(|v| v.sort_unstable());

        let (immortal_never_vars, finite_mortal_vars, conditional_stop_vars) =
            compute_mortality(ir, pruned_flat.as_deref(), d0_mat.as_ref());

        let gf_semigroup_growth = if engine == EngineClass::GuardFlowD0 {
            pruned_flat
                .as_deref()
                .map(|ops| classify_guarded_d0_ops_growth(ops, w))
        } else {
            None
        };
        let mut components = Vec::with_capacity(sccs.len());
        let mut scc_growth = Vec::with_capacity(sccs.len());
        for (sid, vars) in sccs.iter().enumerate() {
            let up_growth = summarize_upstream_growth(&up_s[sid], &scc_growth);
            let growth = if let Some(ref m) = d0_mat {
                classify_d0_scc_growth(m, vars, up_growth)
            } else if let Some(sg) = gf_semigroup_growth {
                match sg {
                    SemigroupGrowth::Zero => GrowthLaw::Zero,
                    SemigroupGrowth::Bounded => GrowthLaw::Constant,
                    SemigroupGrowth::Polynomial(1) => GrowthLaw::Affine,
                    SemigroupGrowth::Polynomial(d) => GrowthLaw::Polynomial(d as usize),
                    SemigroupGrowth::Exponential => GrowthLaw::Exponential,
                }
            } else if vars.iter().all(|v| finite_mortal_vars.contains(v))
                || bound_cert.as_ref().is_some_and(|c| {
                    c.kind == BoundKind::TotalFlow
                        && vars
                            .iter()
                            .all(|&v| c.weights.get(v).copied().unwrap_or(0) > 0)
                })
                || matches!(
                    engine,
                    EngineClass::NonrenewableL0 | EngineClass::FiniteSupplyL0
                )
            {
                GrowthLaw::BoundedFinite
            } else {
                GrowthLaw::Unknown
            };
            scc_growth.push(growth.clone());
            let mut ess_guards: Vec<usize> = if let Some(ref ops) = pruned_flat {
                ops.iter()
                    .filter(|op| {
                        op.src_slice()
                            .iter()
                            .chain(op.target_slice())
                            .any(|&x| vars.contains(&(x as usize)))
                    })
                    .flat_map(|op| op.guard_slice().iter().map(|&g| g as usize))
                    .collect()
            } else {
                vars.iter().copied().filter(|&v| in_g[v]).collect()
            };
            ess_guards.sort_unstable();
            ess_guards.dedup();
            let comp_lyap = lyap
                .as_ref()
                .map(|wt| vars.iter().map(|&v| wt[v]).collect::<Vec<u64>>())
                .filter(|wt| wt.iter().any(|&x| x > 0));
            components.push(ComponentSummary {
                scc_id: sid,
                vars: vars.clone(),
                upstream_sccs: up_s[sid].clone(),
                downstream_sccs: dn_s[sid].clone(),
                engine_class: format!("{engine:?}"),
                sub_class: sub_class.clone(),
                growth_law: growth,
                lyapunov_grading: comp_lyap,
                essential_guards: ess_guards,
            });
        }

        let var_roles = (0..w)
            .map(|v| {
                let vu = v as u32;
                let (r, wr, co) = (
                    ir.ports.reads().contains(&vu),
                    ir.ports.writes().contains(&vu),
                    ir.ports.consumes().contains(&vu),
                );
                let live_flat = pruned_flat.as_deref().is_none_or(|ops| {
                    ops.iter().any(|o| {
                        o.src_slice().contains(&vu)
                            || o.guard_slice().contains(&vu)
                            || o.target_slice().contains(&vu)
                    })
                });
                let role = match (r, wr, co, live_flat) {
                    (false, false, false, _) => VarRole::Unused,
                    (_, _, _, false) => VarRole::ScratchAtCut,
                    (_, false, false, _) => VarRole::ReadOnlyGuard,
                    (false, true, false, _) => VarRole::WriteOnlySink,
                    _ if finite_mortal_vars.contains(&v) => VarRole::MonotoneDraining,
                    (_, true, false, _) => VarRole::MonotoneGrowing,
                    _ if matches!(scc_growth[v2s[v]], GrowthLaw::Periodic(_)) => {
                        VarRole::PeriodicSupport
                    }
                    _ if matches!(scc_growth[v2s[v]], GrowthLaw::Constant)
                        || d0_mat.as_ref().is_some_and(|m| {
                            m.get(v, v).is_one() && (0..w).all(|c| c == v || m.get(v, c).is_zero())
                        }) =>
                    {
                        VarRole::Conserved
                    }
                    _ => VarRole::DynamicCore,
                };
                VarRoleSummary {
                    var: v,
                    role,
                    reads: r,
                    writes: wr,
                    consumes: co,
                    in_guard: in_g[v],
                    in_delta: in_d[v],
                    in_call_header: in_hdr[v],
                }
            })
            .collect();

        let monotonicity = pruned_flat
            .as_deref()
            .map_or(MonotonicityClass::ZeroTestCapable, |ops| {
                classify_ops_monotonicity(ops, w)
            })
            .as_str()
            .to_owned();

        Ok(ProgramCertificate {
            canonical_pid: canonical_pid
                .map(Nat::to_decimal_string)
                .or_else(|| min_known_pid.clone())
                .unwrap_or_default(),
            is_canonical: canonical_pid.is_some() || min_known_pid.is_some(),
            minimal_sublanguage: sublang,
            ir_hash: hex16(&ir.ir_hash.0),
            quotient_hash: hex16(&qhash_bytes),
            min_known_pid,
            width: w,
            depth: ir.depth,
            op_count,
            var_roles,
            components,
            immortal_never_vars,
            finite_mortal_vars,
            conditional_stop_vars,
            solver_recipe: build_solver_recipe(
                ir,
                engine,
                sub_class.as_deref(),
                grading_plan.is_some(),
                macro_flat,
            ),
            monotonicity,
        })
    }
}
