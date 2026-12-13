//! Unified Genealogy Tracer (`genealogy.rs`, Wave 73).
//!
//! Combines exact backward age acceleration (`compute_past_age_region`, handling `10^18+`
//! spine leaps), concrete backward ancestor graph exploration (`past_ancestor_tree` /
//! `inv_prog_concrete` / `inv_region_concrete`), global `PhaseAtlas` classification and
//! exact rational halting/non-halting densities, formal non-termination certification, and
//! literal forward orbit tracing (fixed points, cycles, and halts) into one unified graph.
//!
//! Pure integer arithmetic, zero floats, `wasm32`-clean.

use blind_bigint::Nat;
use blind_codec::decode;
use blind_core::l0::{
    atlas_total_never_density, build_phase_atlas, try_certify_never_from_atlas, PhaseKind,
};
use blind_core::literal::step_ops_nat;
use blind_core::proof_cert::prove_never_region_certificate;
use blind_core::Pool;
use blind_ir::past::{
    compute_past_age_region, inv_prog_concrete, inv_region_concrete, AgeKind, MAX_PAST_VARS,
};
use blind_ir::{lower_tree, RegionIr};
use serde::{Deserialize, Serialize};
use std::collections::HashSet;

use crate::classify::FastHashMap;
use crate::fate::{FateKind, RowFateCtx};
use crate::window::TableLimitsKind;

/// Hard upper bound on [`GenealogyQuery::past_depth`].
pub const MAX_GENEALOGY_PAST_DEPTH: usize = 6;
/// Hard upper bound on [`GenealogyQuery::max_past_nodes`].
pub const MAX_GENEALOGY_PAST_NODES: usize = 48;
/// Hard upper bound on [`GenealogyQuery::future_steps`].
pub const MAX_GENEALOGY_FUTURE_STEPS: usize = 16;
const AGE_COMPUTE_BUDGET: usize = 64;

const fn default_past_depth() -> usize {
    4
}
const fn default_max_past_nodes() -> usize {
    24
}
const fn default_future_steps() -> usize {
    8
}

/// Request specification for [`trace_genealogy`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct GenealogyQuery {
    pub pid: String,
    pub state: Vec<String>,
    #[serde(default)]
    pub stop_var: usize,
    pub limits: TableLimitsKind,
    #[serde(default = "default_past_depth")]
    pub past_depth: usize,
    #[serde(default = "default_max_past_nodes")]
    pub max_past_nodes: usize,
    #[serde(default = "default_future_steps")]
    pub future_steps: usize,
}

/// One state vertex in the unified past-and-future genealogy graph.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct GenealogyNode {
    pub id: usize,
    pub state: Vec<String>,
    /// `"root"` | `"past"` | `"future"` | `"primordial"`
    pub role: String,
    /// Exact signed decimal offset (`"-..."` for past ancestors, `"0"` for root, `"+..."`/`"1"` for future).
    pub offset: String,
}

/// Directed causal edge `from -> to` in the genealogy graph.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct GenealogyEdge {
    pub from: usize,
    pub to: usize,
    pub label: String,
}

/// Complete past-age, phase-atlas, fate, and genealogy-graph report for `(pid, state)`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct GenealogyReport {
    pub pid: String,
    pub width: usize,
    pub stop_var: usize,
    pub state: Vec<String>,
    pub age_kind: String,
    pub exact_age: Option<String>,
    pub primordial: Option<Vec<String>>,
    pub accelerated_steps: String,
    pub phase: Option<String>,
    pub proven_never: bool,
    pub fate: String,
    pub halt_density: Option<(String, String)>,
    pub never_density: Option<(String, String)>,
    pub nodes: Vec<GenealogyNode>,
    pub edges: Vec<GenealogyEdge>,
}

fn fmt_state(st: &[Nat]) -> Vec<String> {
    st.iter().map(Nat::to_decimal_string).collect()
}

fn age_kind_label(kind: AgeKind) -> &'static str {
    match kind {
        AgeKind::GardenOfEden => "GardenOfEden",
        AgeKind::ExactFinite => "ExactFinite",
        AgeKind::InfiniteCycle => "InfiniteCycle",
        AgeKind::InfiniteRay => "InfiniteRay",
        AgeKind::Unknown => "Unknown",
    }
}

fn phase_kind_label(phase: PhaseKind) -> &'static str {
    match phase {
        PhaseKind::Halts { .. } => "Halts",
        PhaseKind::Periodic { .. } => "Periodic",
        PhaseKind::Diverges { .. } => "Diverges",
        PhaseKind::NeverHalt => "NeverHalt",
        PhaseKind::Open => "Open",
    }
}

fn format_fate_kind(kind: &FateKind) -> String {
    match kind {
        FateKind::Fixed => "Fixed".to_string(),
        FateKind::Periodic(p) => format!("Periodic({p})"),
        FateKind::Halts(k) => format!("Halts({k})"),
        FateKind::ProvedNever(_) => "NeverHalt".to_string(),
        FateKind::Diverges => "Diverges".to_string(),
        FateKind::Open => "Open".to_string(),
    }
}

fn push_edge_unique(
    edges: &mut Vec<GenealogyEdge>,
    seen_edges: &mut HashSet<(usize, usize)>,
    from: usize,
    to: usize,
    label: String,
) {
    if seen_edges.insert((from, to)) {
        edges.push(GenealogyEdge { from, to, label });
    }
}

struct ForwardTrace {
    halted_at: Option<usize>,
    fixed_at: Option<usize>,
    cycle_period: Option<usize>,
}

struct ForwardGraph<'a> {
    nodes: &'a mut Vec<GenealogyNode>,
    edges: &'a mut Vec<GenealogyEdge>,
    seen_edges: &'a mut HashSet<(usize, usize)>,
}

fn trace_forward_orbit(
    ir: &RegionIr,
    state_nat: &[Nat],
    stop_var: usize,
    future_steps: usize,
    pool: &mut Pool,
    graph: &mut ForwardGraph<'_>,
) -> Result<ForwardTrace, String> {
    if ir.width > 0 && state_nat[stop_var].is_zero() {
        return Ok(ForwardTrace {
            halted_at: Some(0),
            fixed_at: None,
            cycle_period: None,
        });
    }
    if future_steps == 0 {
        return Ok(ForwardTrace {
            halted_at: None,
            fixed_at: None,
            cycle_period: None,
        });
    }

    let mut seen: FastHashMap<Vec<Nat>, (usize, usize)> = FastHashMap::default();
    seen.insert(state_nat.to_vec(), (0, 0));
    let mut cur = state_nat.to_vec();
    let mut prev_id = 0usize;

    for step in 1..=future_steps {
        let next = if let Some(ops) = ir.flat_ops() {
            let mut y = cur.clone();
            step_ops_nat(ops, &mut y);
            y
        } else {
            pool.evaluate(ir, &cur, &Nat::ONE, None)
                .map_err(|e| e.to_string())?
                .values
        };

        if next == cur {
            push_edge_unique(
                graph.edges,
                graph.seen_edges,
                prev_id,
                prev_id,
                "fixed".to_string(),
            );
            return Ok(ForwardTrace {
                halted_at: None,
                fixed_at: Some(step - 1),
                cycle_period: None,
            });
        }
        if let Some(&(hit_id, hit_step)) = seen.get(&next) {
            let period = step - hit_step;
            push_edge_unique(
                graph.edges,
                graph.seen_edges,
                prev_id,
                hit_id,
                format!("cycle({period})"),
            );
            return Ok(ForwardTrace {
                halted_at: None,
                fixed_at: None,
                cycle_period: Some(period),
            });
        }

        let new_id = graph.nodes.len();
        graph.nodes.push(GenealogyNode {
            id: new_id,
            state: fmt_state(&next),
            role: "future".to_string(),
            offset: step.to_string(),
        });
        push_edge_unique(
            graph.edges,
            graph.seen_edges,
            prev_id,
            new_id,
            "P".to_string(),
        );
        seen.insert(next.clone(), (new_id, step));

        if ir.width > 0 && next[stop_var].is_zero() {
            return Ok(ForwardTrace {
                halted_at: Some(step),
                fixed_at: None,
                cycle_period: None,
            });
        }

        cur = next;
        prev_id = new_id;
    }

    Ok(ForwardTrace {
        halted_at: None,
        fixed_at: None,
        cycle_period: None,
    })
}

/// Trace the unified past-age, ancestor graph, phase-atlas classification, and forward orbit
/// for a concrete `(pid, state)` under `limits`.
pub fn trace_genealogy(q: &GenealogyQuery) -> Result<GenealogyReport, String> {
    let pid_nat = Nat::from_decimal_str(&q.pid)?;
    let limits = q.limits.to_limits();
    let ast_nodes = decode(&pid_nat, &limits, None).map_err(|e| e.to_string())?;
    let ir = lower_tree(&ast_nodes).map_err(|e| e.to_string())?;
    let width = ir.width;

    let mut state_nat = Vec::with_capacity(q.state.len());
    for s in &q.state {
        state_nat.push(Nat::from_decimal_str(s)?);
    }
    if state_nat.len() != width {
        return Err(format!(
            "state length {} does not match decoded program width {}",
            state_nat.len(),
            width
        ));
    }
    if width > 0 && q.stop_var >= width {
        return Err(format!(
            "stop_var {} out of bounds for program width {}",
            q.stop_var, width
        ));
    }

    let past_depth = q.past_depth.min(MAX_GENEALOGY_PAST_DEPTH);
    let max_past_nodes = q.max_past_nodes.min(MAX_GENEALOGY_PAST_NODES);
    let future_steps = q.future_steps.min(MAX_GENEALOGY_FUTURE_STEPS);

    // 1. Exact backward age computation (supports 10^18+ spine leaps on flat ops & CALL regions).
    let age_res = compute_past_age_region(&ir, &state_nat, AGE_COMPUTE_BUDGET);

    // 2. Global PhaseAtlas + point classification (for flat L0/D0 ops with width <= MAX_PAST_VARS).
    let mut phase_kind_opt: Option<PhaseKind> = None;
    let mut halt_density: Option<(String, String)> = None;
    let mut never_density: Option<(String, String)> = None;
    let mut proven_never = false;

    if let Some(ops) = ir.flat_ops() {
        if width > 0 && width <= MAX_PAST_VARS {
            if let Some(atlas) = build_phase_atlas(ops, width, q.stop_var) {
                let lookup = atlas.classify_state(&state_nat);
                phase_kind_opt = Some(lookup.phase);
                halt_density = Some((
                    atlas.halt_density.0.to_decimal_string(),
                    atlas.halt_density.1.to_decimal_string(),
                ));
                let (n_num, n_den) = atlas_total_never_density(&atlas);
                never_density = Some((n_num.to_decimal_string(), n_den.to_decimal_string()));
                if lookup.phase.is_never_halt()
                    || (!state_nat[q.stop_var].is_zero()
                        && try_certify_never_from_atlas(ops, &atlas, &state_nat).is_some())
                {
                    proven_never = true;
                }
            }
        }
    }

    // 3. Build genealogy graph starting from root node 0.
    let mut nodes: Vec<GenealogyNode> = vec![GenealogyNode {
        id: 0,
        state: fmt_state(&state_nat),
        role: "root".to_string(),
        offset: "0".to_string(),
    }];
    let mut edges: Vec<GenealogyEdge> = Vec::new();
    let mut seen_edges: HashSet<(usize, usize)> = HashSet::new();

    // 3a. Bounded backward ancestor BFS.
    let mut past_node_map: FastHashMap<Vec<Nat>, usize> = FastHashMap::default();
    past_node_map.insert(state_nat.clone(), 0);

    if past_depth > 0 && max_past_nodes > 0 {
        let mut past_added = 0usize;
        let mut frontier: Vec<(usize, Vec<Nat>)> = vec![(0, state_nat.clone())];

        for depth in 1..=past_depth {
            let mut next_frontier: Vec<(usize, Vec<Nat>)> = Vec::new();
            for (child_id, child_state) in &frontier {
                let remaining = max_past_nodes.saturating_sub(past_added);
                let req = remaining.saturating_add(4).clamp(4, 16);
                let info = if let Some(ops) = ir.flat_ops() {
                    inv_prog_concrete(ops, width, child_state, req)
                } else {
                    inv_region_concrete(&ir, child_state, req)
                };

                for pred in info.predecessors {
                    if let Some(&existing_id) = past_node_map.get(&pred) {
                        push_edge_unique(
                            &mut edges,
                            &mut seen_edges,
                            existing_id,
                            *child_id,
                            "P".to_string(),
                        );
                    } else if past_added < max_past_nodes {
                        let pred_id = nodes.len();
                        nodes.push(GenealogyNode {
                            id: pred_id,
                            state: fmt_state(&pred),
                            role: "past".to_string(),
                            offset: format!("-{depth}"),
                        });
                        past_node_map.insert(pred.clone(), pred_id);
                        push_edge_unique(
                            &mut edges,
                            &mut seen_edges,
                            pred_id,
                            *child_id,
                            "P".to_string(),
                        );
                        past_added += 1;
                        next_frontier.push((pred_id, pred));
                    }
                }
                if past_added >= max_past_nodes {
                    break;
                }
            }
            if next_frontier.is_empty() || past_added >= max_past_nodes {
                break;
            }
            frontier = next_frontier;
        }
    }

    // 3b. Attach or tag the primordial Garden-of-Eden ancestor when `ExactFinite`.
    if age_res.kind == AgeKind::ExactFinite {
        if let Some(ref prim) = age_res.primordial {
            if let Some(&prim_id) = past_node_map.get(prim) {
                if prim_id != 0 {
                    nodes[prim_id].role = "primordial".to_string();
                }
            } else {
                let prim_id = nodes.len();
                let age_offset = age_res
                    .age
                    .as_ref()
                    .map(|a| {
                        if a.is_zero() {
                            "0".to_string()
                        } else {
                            format!("-{}", a.to_decimal_string())
                        }
                    })
                    .unwrap_or_else(|| "-1".to_string());
                nodes.push(GenealogyNode {
                    id: prim_id,
                    state: fmt_state(prim),
                    role: "primordial".to_string(),
                    offset: age_offset,
                });
                let jump_label = age_res.age.as_ref().map_or_else(
                    || "P^*".to_string(),
                    |a| format!("P^{}", a.to_decimal_string()),
                );
                push_edge_unique(&mut edges, &mut seen_edges, prim_id, 0, jump_label);
            }
        }
    }

    // 4. Literal forward orbit (`future_steps`) detecting halts, fixed points, and cycles.
    let mut pool = Pool::default();
    let mut graph = ForwardGraph {
        nodes: &mut nodes,
        edges: &mut edges,
        seen_edges: &mut seen_edges,
    };
    let fwd = trace_forward_orbit(
        &ir,
        &state_nat,
        q.stop_var,
        future_steps,
        &mut pool,
        &mut graph,
    )?;

    // 5. Reconcile `proven_never` and `fate`.
    if (width > 0 && state_nat[q.stop_var].is_zero()) || fwd.halted_at.is_some() {
        proven_never = false;
    } else if fwd.fixed_at.is_some()
        || fwd.cycle_period.is_some()
        || (!proven_never
            && width > 0
            && prove_never_region_certificate(&ir, &state_nat, q.stop_var, Some(&pid_nat))
                .is_some())
    {
        proven_never = true;
    }

    let fate = if let Some(k) = fwd.halted_at {
        format!("Halts({k})")
    } else if fwd.fixed_at.is_some() {
        "Fixed".to_string()
    } else if let Some(p) = fwd.cycle_period {
        format!("Periodic({p})")
    } else if let Some(pk) = phase_kind_opt {
        match pk {
            PhaseKind::Diverges { .. } => "Diverges".to_string(),
            PhaseKind::Periodic { period } => format!("Periodic({period})"),
            PhaseKind::Halts { .. } => "Halts".to_string(),
            PhaseKind::NeverHalt => "NeverHalt".to_string(),
            PhaseKind::Open => {
                if proven_never {
                    "NeverHalt".to_string()
                } else if q.stop_var == 0 {
                    let mut ctx = RowFateCtx::from_region(&ir);
                    format_fate_kind(&ctx.classify_nat(&state_nat, Some(64), &mut pool).kind)
                } else {
                    "Open".to_string()
                }
            }
        }
    } else if proven_never {
        "NeverHalt".to_string()
    } else if q.stop_var == 0 {
        let mut ctx = RowFateCtx::from_region(&ir);
        format_fate_kind(&ctx.classify_nat(&state_nat, Some(64), &mut pool).kind)
    } else {
        "Open".to_string()
    };

    Ok(GenealogyReport {
        pid: pid_nat.to_decimal_string(),
        width,
        stop_var: q.stop_var,
        state: fmt_state(&state_nat),
        age_kind: age_kind_label(age_res.kind).to_string(),
        exact_age: age_res.age.as_ref().map(Nat::to_decimal_string),
        primordial: age_res.primordial.as_deref().map(fmt_state),
        accelerated_steps: age_res.accelerated_steps.to_decimal_string(),
        phase: phase_kind_opt.map(|p| phase_kind_label(p).to_string()),
        proven_never,
        fate,
        halt_density,
        never_density,
        nodes,
        edges,
    })
}

/// JSON convenience wrapper around [`trace_genealogy`] (for WASM/FFI bridges).
pub fn trace_genealogy_json(query_json: &str) -> Result<String, String> {
    let query: GenealogyQuery = serde_json::from_str(query_json)
        .map_err(|e| format!("invalid genealogy query JSON: {e}"))?;
    let report = trace_genealogy(&query)?;
    serde_json::to_string(&report).map_err(|e| format!("failed to serialize genealogy report: {e}"))
}
