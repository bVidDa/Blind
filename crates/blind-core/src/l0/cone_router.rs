//! `ConeRouterLock` (Axiom 17): Exact multi-cone / arbitrary-period (`p in 1..=8`)
//! homogeneous cone-router invariant solver & independent micro-verifier backed by `blind-cone`.
//!
//! Generalizes `PositiveRegimeLock` (single cone, period 1–2) in two directions inspired by
//! `legacy_pid_system/scanner.py`:
//! 1. **Higher-period cone cycles (`period in 3..=8`)**: discovers a closed cycle of `p`
//!    homogeneous polyhedral cones `C_0 -> C_1 -> ... -> C_{p-1} -> C_0` via exact symbolic
//!    backward pullbacks verified with `blind-cone` (zero `FM` row cap, zero floats).
//! 2. **Branched multi-cone action routers (`K <= 8` cones)**: explores reachable homogeneous
//!    cones using `PathCone::linear_image` and exact `step_symbolic_ops` partitioning until
//!    every reachable branch of every cone maps back into `{C_0, ..., C_{K-1}}` with `x[sv] > 0`.

use blind_bigint::Nat;
use blind_ir::CompactOp;
use serde::Serialize;
use smallvec::SmallVec;

use crate::l0::cone_algebra::{
    split_core_and_sinks, step_symbolic_ops, Cone, Feas, LinExpr, PassOut, Sign, MAX_CORE_VARS,
};
use crate::l0::parametric_util::{
    build_var_indices, component_for_var, cone_from_spec, cone_to_ineqs_vec, core_vec,
    resolve_ro_guards_for_state, state_enters_cone, step_cone_single_leaf, WorkBudgetReset,
};
use crate::literal::{exec_op_nat, step_ops_nat};

const ROUTER_WORK_BUDGET: u32 = 24_000;
const MAX_ROUTER_CONES: usize = 8;
const MAX_ROUTER_INEQS: usize = 16;
const MAX_DETECT_TRANSIENT: usize = 16;
const MAX_VERIFY_TRANSIENT: u64 = 64;
const MAX_PULLBACK_ROUNDS: usize = 6;
const MAX_BRANCHES_PER_CONE: usize = 4;
const DETECT_BIT_HEADROOM: u64 = 512;

/// One reachable linear branch leaving a router cone phase.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct RouterTransition {
    /// Additional homogeneous inequalities (beyond the source cone) defining this sub-branch.
    /// Empty when the source cone already forces a single deterministic linear branch.
    pub guard_ineqs: Vec<(Vec<i64>, bool)>,
    /// Index into `ConeRouterCert::cones` (`0..K`) of the target cone entered after 1 pass.
    pub target_cone: usize,
}

/// One homogeneous polyhedral cone phase inside a closed cone-router automaton.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct RouterConeNode {
    pub zero_mask: u8,
    pub pos_mask: u8,
    pub ineqs: Vec<(Vec<i64>, bool)>,
    pub transitions: Vec<RouterTransition>,
}

/// Independently verifiable `ConeRouterLock` certificate proving that after `transient_steps`
/// literal passes (`x[stop_var] > 0` throughout), the state enters `cones[0]` and remains
/// forever inside the finite closed union `cones[0] ∪ ... ∪ cones[K-1]`, where every cone
/// enforces `x[stop_var] > 0`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ConeRouterCert {
    pub stop_var: usize,
    pub transient_steps: u64,
    pub core_vars: Vec<usize>,
    pub cones: Vec<RouterConeNode>,
}

struct TraceStep {
    core: SmallVec<[LinExpr; MAX_CORE_VARS]>,
    end_state: Vec<Nat>,
    zero_mask: u8,
    pos_mask: u8,
    req_ineqs: SmallVec<[(LinExpr, bool); 16]>,
}

fn push_req(
    out: &mut SmallVec<[(LinExpr, bool); 16]>,
    pos_mask: &mut u8,
    expr: LinExpr,
    strict: bool,
    k: usize,
) -> bool {
    let e = expr.normalize(k);
    if e.is_zero(k) {
        return !strict;
    }
    let mut all_ge = true;
    let mut single_pos = None;
    let mut multi = false;
    for (i, &ci) in e.c.iter().enumerate().take(k) {
        if ci < 0 {
            all_ge = false;
            single_pos = None;
            break;
        }
        if ci > 0 {
            if single_pos.is_some() {
                multi = true;
            } else {
                single_pos = Some(i);
            }
        }
    }
    if all_ge {
        if !strict {
            return true;
        }
        if !multi {
            if let Some(pi) = single_pos {
                *pos_mask |= 1 << pi;
                return true;
            }
        }
    }
    if let Some(pos) = out.iter().position(|&(u, _)| u == e) {
        out[pos].1 |= strict;
        return true;
    }
    if out.len() >= MAX_ROUTER_INEQS {
        return false;
    }
    out.push((e, strict));
    true
}

fn trace_concrete_step(
    ops: &[CompactOp],
    core_vars: &[usize],
    core_idx: &[Option<usize>],
    start: &[Nat],
) -> Option<TraceStep> {
    let k = core_vars.len();
    let mut st = start.to_vec();
    let mut sym: SmallVec<[LinExpr; MAX_CORE_VARS]> = (0..k).map(LinExpr::unit).collect();
    let mut zero_mask = 0u8;
    let mut pos_mask = 0u8;
    for (ci, &v) in core_vars.iter().enumerate() {
        if start[v].is_zero() {
            zero_mask |= 1 << ci;
        }
    }
    let mut req_ineqs: SmallVec<[(LinExpr, bool); 16]> = SmallVec::new();

    for &op in ops {
        let mut fired = true;
        for &g in op.guard_slice() {
            let ci = core_idx[g as usize]?;
            if st[g as usize].is_zero() {
                // Guard failed: sym[ci] == 0
                let e = sym[ci].mask_zeros(zero_mask, k);
                if !e.is_zero(k) {
                    let ne = e.neg(k)?;
                    if !push_req(&mut req_ineqs, &mut pos_mask, e, false, k)
                        || !push_req(&mut req_ineqs, &mut pos_mask, ne, false, k)
                    {
                        return None;
                    }
                }
                fired = false;
                break;
            } else {
                let e = sym[ci].mask_zeros(zero_mask, k);
                if !push_req(&mut req_ineqs, &mut pos_mask, e, true, k) {
                    return None;
                }
            }
        }
        if !fired {
            continue;
        }
        if !op.is_delta() {
            let s0 = core_idx[op.sources[0] as usize]?;
            let amt = sym[s0];
            sym[s0] = LinExpr::ZERO;
            for &t in op.target_slice() {
                if let Some(ct) = core_idx[t as usize] {
                    sym[ct] = sym[ct].add(&amt, k)?;
                }
            }
        } else {
            let s0 = core_idx[op.sources[0] as usize]?;
            let s1 = core_idx[op.sources[1] as usize]?;
            let diff = sym[s1].sub(&sym[s0], k)?.mask_zeros(zero_mask, k);
            if st[op.sources[0] as usize] <= st[op.sources[1] as usize] {
                if !push_req(&mut req_ineqs, &mut pos_mask, diff, false, k) {
                    return None;
                }
                let amt = sym[s0];
                sym[s0] = LinExpr::ZERO;
                sym[s1] = diff;
                for &t in op.target_slice() {
                    if let Some(ct) = core_idx[t as usize] {
                        sym[ct] = sym[ct].add(&amt, k)?;
                    }
                }
            } else {
                let nd = diff.neg(k)?;
                if !push_req(&mut req_ineqs, &mut pos_mask, nd, true, k) {
                    return None;
                }
                let amt = sym[s1];
                sym[s1] = LinExpr::ZERO;
                sym[s0] = nd;
                for &t in op.target_slice() {
                    if let Some(ct) = core_idx[t as usize] {
                        sym[ct] = sym[ct].add(&amt, k)?;
                    }
                }
            }
        }
        exec_op_nat(&op, &mut st);
    }

    Some(TraceStep {
        core: sym,
        end_state: st,
        zero_mask,
        pos_mask: pos_mask & !zero_mask,
        req_ineqs,
    })
}

fn cone_guarantees_sv_pos(
    cone: &Cone,
    core_vars: &[usize],
    stop_var: usize,
    t0_state: &[Nat],
    comp_ops: &[CompactOp],
) -> bool {
    if let Some(ci) = core_vars.iter().position(|&v| v == stop_var) {
        if (cone.pos_mask >> ci) & 1 != 0 {
            return true;
        }
        matches!(cone.classify_sign(&LinExpr::unit(ci)), Sign::Pos)
    } else {
        // stop_var is a sink (never consumed as source in comp_ops) and already positive at t0.
        !t0_state[stop_var].is_zero()
            && comp_ops
                .iter()
                .all(|op| !op.src_slice().contains(&(stop_var as u32)))
    }
}

/// Verified `p`-cone cycle witness (`C_0 -> C_1 -> ... -> C_{p-1} -> C_0`) where every cone
/// executes as a single deterministic linear branch (`PassOut`).
pub(super) struct ConeCycleWitness {
    pub transient_steps: usize,
    pub cones: Vec<Cone>,
    pub leaves: Vec<PassOut>,
}

/// Strategy A core: Discover a closed cycle of `p` cones (`C_0 -> C_1 -> ... -> C_{p-1} -> C_0`)
/// using exact backward pullbacks verified via `blind-cone`.
/// When `stop_var` is `Some(sv)`, enforces `x[sv] > 0` on all transient steps and every cone.
#[allow(clippy::too_many_arguments)]
pub(super) fn discover_cone_cycle_witness(
    comp_ops: &[CompactOp],
    width: usize,
    core_vars: &[usize],
    sink_vars: &[usize],
    core_idx: &[Option<usize>],
    initial: &[Nat],
    stop_var: Option<usize>,
    periods: &[usize],
) -> Option<ConeCycleWitness> {
    let k = core_vars.len();
    let sv_ci = stop_var.and_then(|sv| core_vars.iter().position(|&v| v == sv));

    // Collect up to MAX_DETECT_TRANSIENT + MAX_ROUTER_CONES concrete trace steps.
    let max_total = MAX_DETECT_TRANSIENT + MAX_ROUTER_CONES;
    let init_bits = initial.iter().map(Nat::bit_len).max().unwrap_or(0);
    let bit_cap = init_bits.saturating_add(DETECT_BIT_HEADROOM);
    let mut states: Vec<Vec<Nat>> = vec![initial.to_vec()];
    let mut traces: Vec<TraceStep> = Vec::with_capacity(max_total);
    for _ in 0..max_total {
        let cur = states.last().unwrap();
        if stop_var.is_some_and(|sv| cur[sv].is_zero()) || cur.iter().any(|x| x.bit_len() > bit_cap)
        {
            break;
        }
        let Some(tr) = trace_concrete_step(comp_ops, core_vars, core_idx, cur) else {
            break;
        };
        if stop_var.is_some_and(|sv| tr.end_state[sv].is_zero()) {
            break;
        }
        states.push(tr.end_state.clone());
        traces.push(tr);
    }

    for &p in periods {
        if traces.len() < p {
            continue;
        }
        let max_t0 = (traces.len() - p).min(MAX_DETECT_TRANSIENT);
        for t0 in 0..=max_t0 {
            // Initialize p cones from trace steps t0..t0+p.
            let mut cones: Vec<Cone> = Vec::with_capacity(p);
            let mut ok = true;
            for q in 0..p {
                let tr = &traces[t0 + q];
                let mut pm = tr.pos_mask;
                if let Some(ci) = sv_ci {
                    if (tr.zero_mask >> ci) & 1 != 0 {
                        ok = false;
                        break;
                    }
                    pm |= 1 << ci;
                }
                let mut c = Cone::from_masks(k, tr.zero_mask, pm);
                for &(e, st) in &tr.req_ineqs {
                    if c.ineqs.len() < MAX_ROUTER_INEQS && !c.ineqs.iter().any(|&(u, _)| u == e) {
                        c.ineqs.push((e, st));
                    }
                }
                let cx = core_vec(core_vars, &states[t0 + q]);
                if !c.matches_nat(&cx) || c.is_feasible() != Feas::Sat {
                    ok = false;
                    break;
                }
                cones.push(c);
            }
            if !ok {
                continue;
            }

            // Backward pullback closure: C_q <- C_q ∩ M_q^{-1}(C_{(q+1)%p}) up to MAX_PULLBACK_ROUNDS.
            let mut closed = false;
            for _round in 0..MAX_PULLBACK_ROUNDS {
                let mut all_enter = true;
                for q in 0..p {
                    let nq = (q + 1) % p;
                    let sym = &traces[t0 + q].core;
                    if state_enters_cone(&cones[q], sym, &cones[nq]) {
                        continue;
                    }
                    all_enter = false;
                    // Pull back missing constraints of cones[nq] through sym into cones[q].
                    let mut next_c = cones[q].clone();
                    let target_zm = cones[nq].zero_mask;
                    let target_pm = cones[nq].pos_mask;
                    let target_ineqs = cones[nq].ineqs.clone();
                    let mut pulled_ok = true;

                    for i in 0..k {
                        if (target_zm >> i) & 1 != 0
                            && !matches!(next_c.classify_sign(&sym[i]), Sign::Zero)
                        {
                            let Some(c2) = next_c.with_eq_zero(sym[i]) else {
                                pulled_ok = false;
                                break;
                            };
                            next_c = c2;
                        }
                        if (target_pm >> i) & 1 != 0
                            && !matches!(next_c.classify_sign(&sym[i]), Sign::Pos)
                        {
                            let e = sym[i].mask_zeros(next_c.zero_mask, k).normalize(k);
                            if e.is_zero(k) || next_c.ineqs.len() >= MAX_ROUTER_INEQS {
                                pulled_ok = false;
                                break;
                            }
                            if !next_c.ineqs.iter().any(|&(u, s)| u == e && s) {
                                next_c.ineqs.push((e, true));
                            }
                        }
                    }
                    if pulled_ok {
                        for (ineq, strict) in target_ineqs {
                            let Some(subst) = ineq.compose(sym, k) else {
                                pulled_ok = false;
                                break;
                            };
                            let s = next_c.classify_sign(&subst);
                            let already = if strict {
                                matches!(s, Sign::Pos)
                            } else {
                                matches!(s, Sign::Zero | Sign::Pos | Sign::NonNeg)
                            };
                            if !already {
                                let e = subst.mask_zeros(next_c.zero_mask, k).normalize(k);
                                if e.is_zero(k) {
                                    if strict {
                                        pulled_ok = false;
                                        break;
                                    }
                                    continue;
                                }
                                if next_c.ineqs.len() >= MAX_ROUTER_INEQS {
                                    pulled_ok = false;
                                    break;
                                }
                                if let Some(pos) = next_c.ineqs.iter().position(|&(u, _)| u == e) {
                                    next_c.ineqs[pos].1 |= strict;
                                } else {
                                    next_c.ineqs.push((e, strict));
                                }
                            }
                        }
                    }
                    let cx = core_vec(core_vars, &states[t0 + q]);
                    if !pulled_ok || !next_c.matches_nat(&cx) || next_c.is_feasible() != Feas::Sat {
                        ok = false;
                        break;
                    }
                    cones[q] = next_c;
                }
                if !ok {
                    break;
                }
                if all_enter {
                    closed = true;
                    break;
                }
            }

            if !closed {
                continue;
            }

            // Verify each cone executes cleanly as a single linear branch and enters the next cone!
            let mut leaves: Vec<PassOut> = Vec::with_capacity(p);
            let mut all_valid = true;
            for q in 0..p {
                let nq = (q + 1) % p;
                if let Some(sv) = stop_var {
                    if !cone_guarantees_sv_pos(&cones[q], core_vars, sv, &states[t0], comp_ops) {
                        all_valid = false;
                        break;
                    }
                }
                let Some(leaf) =
                    step_cone_single_leaf(comp_ops, width, core_vars, sink_vars, &cones[q])
                else {
                    all_valid = false;
                    break;
                };
                if !state_enters_cone(&leaf.cone, &leaf.core, &cones[nq]) {
                    all_valid = false;
                    break;
                }
                leaves.push(leaf);
            }
            if all_valid {
                return Some(ConeCycleWitness {
                    transient_steps: t0,
                    cones,
                    leaves,
                });
            }
        }
    }
    None
}

/// Strategy A: Discover a closed cycle of `p` cones (`C_0 -> C_1 -> ... -> C_{p-1} -> C_0`)
/// for `p in 3..=MAX_ROUTER_CONES` (and optionally `1..=2` when invoked directly) using exact
/// backward pullbacks verified via `blind-cone`.
fn try_discover_cone_cycle(
    comp_ops: &[CompactOp],
    width: usize,
    core_vars: &[usize],
    sink_vars: &[usize],
    core_idx: &[Option<usize>],
    initial: &[Nat],
    stop_var: usize,
) -> Option<ConeRouterCert> {
    let periods = [3usize, 4, 5, 6, 7, 8, 1, 2];
    let w = discover_cone_cycle_witness(
        comp_ops,
        width,
        core_vars,
        sink_vars,
        core_idx,
        initial,
        Some(stop_var),
        &periods,
    )?;
    let p = w.cones.len();
    let nodes: Vec<RouterConeNode> = w
        .cones
        .iter()
        .enumerate()
        .map(|(q, c)| RouterConeNode {
            zero_mask: c.zero_mask,
            pos_mask: c.pos_mask,
            ineqs: cone_to_ineqs_vec(c),
            transitions: vec![RouterTransition {
                guard_ineqs: Vec::new(),
                target_cone: (q + 1) % p,
            }],
        })
        .collect();
    let cert = ConeRouterCert {
        stop_var,
        transient_steps: w.transient_steps as u64,
        core_vars: core_vars.to_vec(),
        cones: nodes,
    };
    verify_cone_router_cert(comp_ops, width, initial, &cert).then_some(cert)
}

/// Check exact inclusion `M(leaf.cone) ⊆ target` directly via `MixedCone::linear_image_satisfies_hrep_closed`
/// (sound on ALL closed/open/zero faces, zero `canonical_extreme_rays`, zero redundant double-check),
/// falling back to `state_enters_cone` only if `MixedCone` is in Simplex fallback mode.
fn leaf_enters_cone_fast(leaf: &PassOut, target: &Cone) -> bool {
    if let Some(res) = leaf.cone.linear_image_enters_cone(&leaf.core, target) {
        return res;
    }
    state_enters_cone(&leaf.cone, &leaf.core, target)
}

/// Strategy B: Multi-cone branched Action-Router discovery (inspired by `legacy_pid_system/scanner.py`).
/// Starts from a safe support cone `C_0` at `t0` (positive orthant on active core vars),
/// unfolds 1 pass into all reachable leaves `(leaf.cone, leaf.core)`, and checks whether
/// every reachable branch maps back into a closed finite family of support cones `{C_0, ..., C_{K-1}}`.
#[allow(clippy::too_many_arguments)]
fn try_discover_branched_router(
    comp_ops: &[CompactOp],
    width: usize,
    core_vars: &[usize],
    sink_vars: &[usize],
    core_idx: &[Option<usize>],
    sink_idx: &[Option<usize>],
    initial: &[Nat],
    stop_var: usize,
) -> Option<ConeRouterCert> {
    let k = core_vars.len();
    let mut st = initial.to_vec();
    for t0 in 0..=4usize {
        if st[stop_var].is_zero() {
            return None;
        }
        let mut zm0 = 0u8;
        let mut pm0 = 0u8;
        for (ci, &v) in core_vars.iter().enumerate() {
            if st[v].is_zero() {
                zm0 |= 1 << ci;
            } else {
                pm0 |= 1 << ci;
            }
        }
        let c0 = Cone::from_masks(k, zm0, pm0);
        if cone_guarantees_sv_pos(&c0, core_vars, stop_var, &st, comp_ops) {
            // BFS over reachable support-mask cones (K <= MAX_ROUTER_CONES).
            let mut cones: Vec<Cone> = vec![c0];
            let mut trans_table: Vec<Vec<RouterTransition>> = Vec::new();
            let mut ok = true;
            let mut cursor = 0usize;
            while cursor < cones.len() {
                let cur_cone = cones[cursor].clone();
                let mut leaves: Vec<PassOut> = Vec::new();
                let id_core: SmallVec<[LinExpr; MAX_CORE_VARS]> =
                    (0..k).map(LinExpr::unit).collect();
                let id_sinks: Vec<LinExpr> = vec![LinExpr::ZERO; sink_vars.len()];
                if step_symbolic_ops(
                    comp_ops,
                    0,
                    0,
                    core_idx,
                    sink_idx,
                    cur_cone.clone(),
                    id_core,
                    id_sinks,
                    &mut leaves,
                    MAX_BRANCHES_PER_CONE + 1,
                )
                .is_none()
                    || leaves.is_empty()
                    || leaves.len() > MAX_BRANCHES_PER_CONE
                {
                    ok = false;
                    break;
                }
                let mut q_trans: Vec<RouterTransition> = Vec::with_capacity(leaves.len());
                for leaf in &leaves {
                    // Determine exact post-pass support masks (zero_mask / pos_mask) of `leaf.core` on `leaf.cone`.
                    let mut nzm = 0u8;
                    let mut npm = 0u8;
                    for (ci, expr) in leaf.core.iter().enumerate().take(k) {
                        match leaf.cone.classify_sign(expr) {
                            Sign::Zero => nzm |= 1 << ci,
                            Sign::Pos => npm |= 1 << ci,
                            _ => {}
                        }
                    }
                    // Check if leaf already enters an existing cone!
                    let target_idx = if let Some(existing) =
                        cones.iter().position(|tc| leaf_enters_cone_fast(leaf, tc))
                    {
                        existing
                    } else {
                        let cand = Cone::from_masks(k, nzm, npm);
                        if cones.len() >= MAX_ROUTER_CONES
                            || !cone_guarantees_sv_pos(&cand, core_vars, stop_var, &st, comp_ops)
                            || !leaf_enters_cone_fast(leaf, &cand)
                        {
                            ok = false;
                            break;
                        }
                        let idx = cones.len();
                        cones.push(cand);
                        idx
                    };
                    // Extract the extra guard inequalities (and any newly refined zero/pos masks)
                    // added by this branch beyond `cur_cone`.
                    let mut guard_ineqs: Vec<(Vec<i64>, bool)> = Vec::new();
                    let new_zero = leaf.cone.zero_mask & !cur_cone.zero_mask;
                    let new_pos = leaf.cone.pos_mask & !cur_cone.pos_mask;
                    for ci in 0..k {
                        if (new_zero >> ci) & 1 != 0 {
                            let mut v = vec![0i64; k];
                            v[ci] = -1;
                            guard_ineqs.push((v, false));
                        } else if (new_pos >> ci) & 1 != 0 {
                            let mut v = vec![0i64; k];
                            v[ci] = 1;
                            guard_ineqs.push((v, true));
                        }
                    }
                    guard_ineqs.extend(
                        leaf.cone
                            .ineqs
                            .iter()
                            .skip(cur_cone.ineqs.len())
                            .map(|&(e, s)| (e.c[..k].to_vec(), s)),
                    );
                    q_trans.push(RouterTransition {
                        guard_ineqs,
                        target_cone: target_idx,
                    });
                }
                if !ok {
                    break;
                }
                trans_table.push(q_trans);
                cursor += 1;
            }
            if ok && cones.len() == trans_table.len() {
                let nodes: Vec<RouterConeNode> = cones
                    .iter()
                    .zip(trans_table)
                    .map(|(c, transitions)| RouterConeNode {
                        zero_mask: c.zero_mask,
                        pos_mask: c.pos_mask,
                        ineqs: cone_to_ineqs_vec(c),
                        transitions,
                    })
                    .collect();
                let cert = ConeRouterCert {
                    stop_var,
                    transient_steps: t0 as u64,
                    core_vars: core_vars.to_vec(),
                    cones: nodes,
                };
                if verify_cone_router_cert(comp_ops, width, initial, &cert) {
                    return Some(cert);
                }
            }
        }
        step_ops_nat(comp_ops, &mut st);
    }
    None
}

/// Discover a verified `ConeRouterCert` proving `stop_var > 0` for all `t >= 0`.
#[must_use]
pub fn try_prove_never_cone_router(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    stop_var: usize,
) -> Option<ConeRouterCert> {
    if width == 0 || initial.len() != width || stop_var >= width || initial[stop_var].is_zero() {
        return None;
    }
    let eff = resolve_ro_guards_for_state(ops, width, initial);
    let comp_ops = component_for_var(&eff, width, stop_var)?;
    if comp_ops.is_empty() {
        return None;
    }
    let (core_vars, sink_vars, _) = split_core_and_sinks(&comp_ops, width);
    let k = core_vars.len();
    if k == 0 || k > MAX_CORE_VARS {
        return None;
    }
    let (core_idx, sink_idx) = build_var_indices(width, &core_vars, &sink_vars);
    let _budget = WorkBudgetReset::new(ROUTER_WORK_BUDGET);

    if let Some(cert) = try_discover_cone_cycle(
        &comp_ops, width, &core_vars, &sink_vars, &core_idx, initial, stop_var,
    ) {
        return Some(cert);
    }
    try_discover_branched_router(
        &comp_ops, width, &core_vars, &sink_vars, &core_idx, &sink_idx, initial, stop_var,
    )
}

/// Independent exact micro-verifier for `ConeRouterCert`.
#[must_use]
pub fn verify_cone_router_cert(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    cert: &ConeRouterCert,
) -> bool {
    let sv = cert.stop_var;
    if width == 0
        || initial.len() != width
        || sv >= width
        || initial[sv].is_zero()
        || cert.transient_steps > MAX_VERIFY_TRANSIENT
        || cert.cones.is_empty()
        || cert.cones.len() > MAX_ROUTER_CONES
    {
        return false;
    }
    let k = cert.core_vars.len();
    if k == 0 || k > MAX_CORE_VARS {
        return false;
    }
    // Core vars must be in bounds and pairwise distinct.
    for (i, &v) in cert.core_vars.iter().enumerate() {
        if v >= width || cert.core_vars[..i].contains(&v) {
            return false;
        }
    }

    let eff = resolve_ro_guards_for_state(ops, width, initial);
    let Some(comp_ops) = component_for_var(&eff, width, sv) else {
        return false;
    };
    let (expected_core, sink_vars, _) = split_core_and_sinks(&comp_ops, width);
    if cert.core_vars != expected_core.as_slice() {
        return false;
    }
    let (core_idx, sink_idx) = build_var_indices(width, &cert.core_vars, &sink_vars);

    // 1) Simulate literal transient prefix verifying x[sv] > 0 at every step 0..=t0.
    let mut st = initial.to_vec();
    for _ in 0..cert.transient_steps {
        step_ops_nat(ops, &mut st);
        if st[sv].is_zero() {
            return false;
        }
    }

    let _budget = WorkBudgetReset::new(ROUTER_WORK_BUDGET);

    // 2) Reconstruct every cone and check feasibility + safety (`x[sv] > 0`).
    let mut cones: Vec<Cone> = Vec::with_capacity(cert.cones.len());
    for node in &cert.cones {
        if node.ineqs.len() > MAX_ROUTER_INEQS || node.transitions.is_empty() {
            return false;
        }
        let Some(c) = cone_from_spec(k, node.zero_mask, node.pos_mask, &node.ineqs) else {
            return false;
        };
        if c.is_feasible() != Feas::Sat {
            return false;
        }
        if !cone_guarantees_sv_pos(&c, &cert.core_vars, sv, &st, &comp_ops) {
            return false;
        }
        cones.push(c);
    }

    // 3) Check x(t0) ∈ cones[0].
    let cx0 = core_vec(&cert.core_vars, &st);
    if !cones[0].matches_nat(&cx0) {
        return false;
    }

    // 4) For every cone C_q, unfold 1 exact symbolic pass and verify EVERY reachable leaf
    //    enters a declared target cone `cones[tr.target_cone]`.
    for (q, node) in cert.cones.iter().enumerate() {
        for tr in &node.transitions {
            if tr.target_cone >= cones.len() {
                return false;
            }
        }
        let mut leaves: Vec<PassOut> = Vec::new();
        let id_core: SmallVec<[LinExpr; MAX_CORE_VARS]> = (0..k).map(LinExpr::unit).collect();
        let id_sinks: Vec<LinExpr> = vec![LinExpr::ZERO; sink_vars.len()];
        if step_symbolic_ops(
            &comp_ops,
            0,
            0,
            &core_idx,
            &sink_idx,
            cones[q].clone(),
            id_core,
            id_sinks,
            &mut leaves,
            MAX_BRANCHES_PER_CONE + 1,
        )
        .is_none()
            || leaves.is_empty()
            || leaves.len() > MAX_BRANCHES_PER_CONE
        {
            return false;
        }
        for leaf in &leaves {
            let covered = node
                .transitions
                .iter()
                .any(|tr| state_enters_cone(&leaf.cone, &leaf.core, &cones[tr.target_cone]));
            if !covered {
                return false;
            }
        }
    }
    true
}
