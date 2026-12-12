//! Wave 54B: Complete `L1 -> MultiLocIts` lowering, proving, and independent micro-verification.
//!
//! Translates 100 % of `L1` (`depth == 1`) guard arities (`0, 1, 2` guards inside `CALL` bodies
//! AND parent pre/post ops) into an exact multi-location CFG [`blind_its::MultiLocIts`]:
//!
//! `Outer (0) --[pre_ops]--> InCall_0 --[body + timer--, counter++]--> InCall_0`
//! `InCall_k --[timer == 0 ∨ guard == 0]--> Post_k --[post_ops_k]--> InCall_{k+1} / Outer (0)`
//!
//! With `MultiLocSafetyQuery { bad_loc: 0 (Outer), bad_guard: (x[stop_var] == 0) }`, intermediate
//! `x[stop_var] == 0` drops before or inside a `CALL` that are restored by post-ops NEVER trigger
//! false negatives! Every emitted [`HierMultiLocCert`] is independently re-lowered and verified
//! by [`verify_hier_multiloc_cert`]. Strictly zero-float (`i64`/`i128` + `blind-bigint`).

use blind_bigint::Nat;
use blind_ir::{CompactOp, RegionIr, RegionItem};
use blind_its::{
    verify_multiloc_cert, verify_multiloc_its, ItsConjunction, ItsLinExpr, ItsLinIneq,
    MultiLocCert, MultiLocIts, MultiLocMode, MultiLocRule, MultiLocSafetyQuery, MultiLocSpec,
    MultiLocVerdict,
};
use serde::Serialize;

use crate::hierarchy::compositional_prove::extract_flat_call_ops;
use crate::hierarchy::hier_prove::{advance_checked, step_region_bounded};
use crate::proof_cert::{valid_proof_ops, ProofError};

pub(crate) const MAX_HIER_MULTILOC_PREFIX: usize = 4;
const MAX_MULTILOC_L1_WIDTH: usize = 12;
const MAX_MULTILOC_BRANCHES: usize = 64;
const QUICK_HALT_PROBE_STEPS: usize = 16;
const QUICK_HALT_FUEL: u64 = 32_768;
const QUICK_HALT_BIT_HEADROOM: u64 = 512;
const VERIFY_WORK_FUEL: u64 = 262_144;
const VERIFY_BIT_HEADROOM: u64 = 16_384;

/// Result of lowering a `depth == 1` (`L1`) [`RegionIr`] into a [`MultiLocSpec`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct LoweredHierMultiLoc {
    pub spec: MultiLocSpec,
    /// `call_locs[k] = (in_call_loc, post_loc)` for the `k`-th top-level `CallNode`.
    pub call_locs: Vec<(usize, usize)>,
    pub stop_var: usize,
}

/// Independently micro-verifiable hierarchical `MultiLocIts` non-termination certificate.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct HierMultiLocCert {
    pub stop_var: usize,
    pub prefix_steps: usize,
    pub multiloc_cert: MultiLocCert,
}

#[derive(Clone)]
struct SymBranch {
    state: Vec<ItsLinExpr>,
    guard: ItsConjunction,
}

struct CallSegment {
    timer: usize,
    guard: Option<usize>,
    counter: Option<usize>,
    body_ops: Vec<CompactOp>,
    post_ops: Vec<CompactOp>,
}

// ---- Exact zero-float linear helpers ----

fn lin_const(n: usize, c: i64) -> ItsLinExpr {
    ItsLinExpr::new(vec![0; n], c)
}

fn lin_add(a: &ItsLinExpr, b: &ItsLinExpr) -> Option<ItsLinExpr> {
    if a.coeffs.len() != b.coeffs.len() {
        return None;
    }
    let coeffs: Option<Vec<i64>> = a
        .coeffs
        .iter()
        .zip(&b.coeffs)
        .map(|(&x, &y)| x.checked_add(y))
        .collect();
    Some(ItsLinExpr::new(
        coeffs?,
        a.constant.checked_add(b.constant)?,
    ))
}

fn lin_is_zero(e: &ItsLinExpr) -> bool {
    e.constant == 0 && e.coeffs.iter().all(|&c| c == 0)
}

fn lin_nonneg(e: &ItsLinExpr) -> bool {
    e.constant >= 0 && e.coeffs.iter().all(|&c| c >= 0)
}

fn lin_pos(e: &ItsLinExpr) -> bool {
    e.constant >= 1 && e.coeffs.iter().all(|&c| c >= 0)
}

fn ineq_ge(e: &ItsLinExpr, bound: i64) -> Option<ItsLinIneq> {
    let neg: Option<Vec<i64>> = e.coeffs.iter().map(|&c| c.checked_neg()).collect();
    Some(ItsLinIneq::new(neg?, e.constant.checked_sub(bound)?))
}

fn ineq_le(e: &ItsLinExpr, bound: i64) -> Option<ItsLinIneq> {
    Some(ItsLinIneq::new(
        e.coeffs.clone(),
        bound.checked_sub(e.constant)?,
    ))
}

fn nonneg_conj(width: usize) -> ItsConjunction {
    let ineqs = (0..width)
        .map(|v| {
            let mut c = vec![0i64; width];
            c[v] = -1;
            ItsLinIneq::new(c, 0)
        })
        .collect();
    ItsConjunction {
        ineqs,
        mods: Vec::new(),
    }
}

fn id_state(width: usize) -> Vec<ItsLinExpr> {
    (0..width).map(|v| ItsLinExpr::var(width, v)).collect()
}

fn push_unique_ineq(conj: &mut ItsConjunction, iq: ItsLinIneq) {
    if !conj.ineqs.contains(&iq) {
        conj.ineqs.push(iq);
    }
}

/// Exact piecewise-linear symbolic execution of a flat `CompactOp` sequence (handles 0, 1, and 2
/// guards + both 1-source transfers and 2-source deltas, capped at `MAX_MULTILOC_BRANCHES`).
fn sym_exec_flat(ops: &[CompactOp], init: Vec<SymBranch>, width: usize) -> Option<Vec<SymBranch>> {
    let mut branches = init;
    for op in ops {
        let mut next = Vec::new();
        let mut guards = Vec::new();
        for &g in op.guard_slice() {
            let gu = g as usize;
            if !guards.contains(&gu) {
                guards.push(gu);
            }
        }
        for br in branches {
            let (mut active, mut skipped) = (vec![br], Vec::new());
            for &g in &guards {
                let mut still = Vec::new();
                for cur in active {
                    let eg = cur.state[g].clone();
                    if lin_is_zero(&eg) {
                        skipped.push(cur);
                    } else if lin_pos(&eg) {
                        still.push(cur);
                    } else {
                        let (mut bt, mut bf) = (cur.clone(), cur);
                        push_unique_ineq(&mut bt.guard, ineq_ge(&eg, 1)?);
                        push_unique_ineq(&mut bf.guard, ineq_le(&eg, 0)?);
                        still.push(bt);
                        skipped.push(bf);
                    }
                }
                active = still;
                if active.len() + skipped.len() + next.len() > MAX_MULTILOC_BRANCHES {
                    return None;
                }
            }
            next.extend(skipped);

            for mut cur in active {
                if op.nsrc == 1 || op.sources[0] == op.sources[1] {
                    let s = op.sources[0] as usize;
                    let amt = core::mem::replace(&mut cur.state[s], lin_const(width, 0));
                    for &t in op.target_slice() {
                        cur.state[t as usize] = lin_add(&cur.state[t as usize], &amt)?;
                    }
                    next.push(cur);
                } else {
                    let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
                    let (ea, eb) = (cur.state[a].clone(), cur.state[b].clone());
                    if lin_is_zero(&ea) || lin_is_zero(&eb) {
                        next.push(cur);
                        continue;
                    }
                    let (diff_ba, diff_ab) = (eb.sub(&ea)?, ea.sub(&eb)?);
                    let apply_delta = |mut b_in: SymBranch,
                                       sm: usize,
                                       bg: usize,
                                       rem: ItsLinExpr,
                                       amt: &ItsLinExpr|
                     -> Option<SymBranch> {
                        b_in.state[sm] = lin_const(width, 0);
                        b_in.state[bg] = rem;
                        for &t in op.target_slice() {
                            b_in.state[t as usize] = lin_add(&b_in.state[t as usize], amt)?;
                        }
                        Some(b_in)
                    };
                    if lin_nonneg(&diff_ab) {
                        next.push(apply_delta(cur, b, a, diff_ab, &eb)?);
                    } else if lin_nonneg(&diff_ba) {
                        next.push(apply_delta(cur, a, b, diff_ba, &ea)?);
                    } else {
                        let (mut b1, mut b2) = (cur.clone(), cur);
                        // Branch 1: x_a <= x_b  <=>  x_a - x_b <= 0
                        push_unique_ineq(&mut b1.guard, ineq_le(&diff_ab, 0)?);
                        // Branch 2: x_a > x_b   <=>  x_b - x_a <= -1
                        push_unique_ineq(&mut b2.guard, ineq_le(&diff_ba, -1)?);
                        next.push(apply_delta(b1, a, b, diff_ba, &ea)?);
                        next.push(apply_delta(b2, b, a, diff_ab, &eb)?);
                    }
                }
                if next.len() > MAX_MULTILOC_BRANCHES {
                    return None;
                }
            }
        }
        branches = next;
    }
    Some(branches)
}

fn decompose_l1_segments(region: &RegionIr) -> Option<(Vec<CompactOp>, Vec<CallSegment>)> {
    if !region.has_calls
        || region.depth != 1
        || region.width == 0
        || region.width > MAX_MULTILOC_L1_WIDTH
    {
        return None;
    }
    let width = region.width;
    let mut pre_ops = Vec::new();
    let mut calls: Vec<CallSegment> = Vec::new();

    for item in &region.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                if !valid_proof_ops(ops, width) {
                    return None;
                }
                if let Some(last) = calls.last_mut() {
                    last.post_ops.extend(ops.iter().copied());
                } else {
                    pre_ops.extend(ops.iter().copied());
                }
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent,
            } => {
                let body_ops =
                    extract_flat_call_ops(width, *timer, *guard, *counter, child, local_to_parent)?;
                if !valid_proof_ops(&body_ops, width) {
                    return None;
                }
                calls.push(CallSegment {
                    timer: *timer as usize,
                    guard: guard.map(|g| g as usize),
                    counter: counter.map(|c| c as usize),
                    body_ops,
                    post_ops: Vec::new(),
                });
            }
        }
    }
    if calls.is_empty() {
        return None;
    }
    Some((pre_ops, calls))
}

/// Lower a `depth == 1` (`L1`) [`RegionIr`] into an exact multi-location [`MultiLocSpec`].
///
/// Control locations:
/// - `0`: `Outer` (pass boundary; `bad_loc = 0`, `bad_guard = (x[stop_var] == 0)`)
/// - `1 + 2 * k`: `InCall_k` (body self-loop while `timer >= 1` and optional `call_guard >= 1`)
/// - `2 + 2 * k`: `Post_k` (entered when `timer == 0` or `call_guard == 0`, executes `post_ops_k`)
///
/// Supports 100 % of `L1` guard arities (`0, 1, 2` guards in both parent and `CALL` body ops)
/// and permits arbitrary mid-pass `x[stop_var] == 0` drops restored before returning to `Outer`.
#[must_use]
pub fn lower_l1_to_multiloc_its(
    region: &RegionIr,
    init: &[Nat],
    stop_var: usize,
) -> Option<LoweredHierMultiLoc> {
    let width = region.width;
    if width == 0 || init.len() != width || stop_var >= width || init[stop_var].is_zero() {
        return None;
    }
    let init_i64: Vec<i64> = init
        .iter()
        .map(|v| v.to_u64().and_then(|u| i64::try_from(u).ok()))
        .collect::<Option<_>>()?;

    let (pre_ops, calls) = decompose_l1_segments(region)?;
    let num_calls = calls.len();
    let num_locs = 1 + 2 * num_calls;
    let call_locs: Vec<(usize, usize)> = (0..num_calls).map(|k| (1 + 2 * k, 2 + 2 * k)).collect();

    // Exact initial point constraints: x_v == init_i64[v].
    let mut init_ineqs = Vec::with_capacity(2 * width);
    for (v, &val) in init_i64.iter().enumerate() {
        let mut pos = vec![0i64; width];
        pos[v] = 1;
        let mut neg = vec![0i64; width];
        neg[v] = -1;
        init_ineqs.push(ItsLinIneq::new(pos, val));
        init_ineqs.push(ItsLinIneq::new(neg, val.checked_neg()?));
    }

    let mut rules: Vec<MultiLocRule> = Vec::new();
    let base_nonneg = nonneg_conj(width);

    // 1. Outer (0) --[pre_ops]--> InCall_0 (1).
    let entry_branches = sym_exec_flat(
        &pre_ops,
        vec![SymBranch {
            state: id_state(width),
            guard: base_nonneg.clone(),
        }],
        width,
    )?;
    for (bi, br) in entry_branches.into_iter().enumerate() {
        rules.push(MultiLocRule {
            name: format!("enter_{bi}"),
            from_loc: 0,
            to_loc: call_locs[0].0,
            guard: br.guard,
            mod_guards: Vec::new(),
            update: br.state,
        });
    }

    // 2. For each CallNode k: self-loop on InCall_k, exit edge(s) InCall_k -> Post_k,
    //    and post-ops Post_k -> (InCall_{k+1} or Outer).
    for (k, seg) in calls.iter().enumerate() {
        let (in_loc, post_loc) = call_locs[k];
        let next_loc = if k + 1 < num_calls {
            call_locs[k + 1].0
        } else {
            0
        };

        // Self-loop guard: x >= 0 ∧ x[timer] >= 1 ∧ (call_guard >= 1)?
        let mut loop_guard = base_nonneg.clone();
        push_unique_ineq(
            &mut loop_guard,
            ineq_ge(&ItsLinExpr::var(width, seg.timer), 1)?,
        );
        if let Some(gv) = seg.guard {
            push_unique_ineq(&mut loop_guard, ineq_ge(&ItsLinExpr::var(width, gv), 1)?);
        }
        let body_branches = sym_exec_flat(
            &seg.body_ops,
            vec![SymBranch {
                state: id_state(width),
                guard: loop_guard,
            }],
            width,
        )?;
        for (bi, mut br) in body_branches.into_iter().enumerate() {
            br.state[seg.timer].constant = br.state[seg.timer].constant.checked_sub(1)?;
            if let Some(cv) = seg.counter {
                br.state[cv].constant = br.state[cv].constant.checked_add(1)?;
            }
            rules.push(MultiLocRule {
                name: format!("call_{k}_step_{bi}"),
                from_loc: in_loc,
                to_loc: in_loc,
                guard: br.guard,
                mod_guards: Vec::new(),
                update: br.state,
            });
        }

        // Exit edge 1: timer == 0 (with x >= 0, x[timer] <= 0 <=> x[timer] == 0).
        let mut exit_timer_guard = base_nonneg.clone();
        push_unique_ineq(
            &mut exit_timer_guard,
            ineq_le(&ItsLinExpr::var(width, seg.timer), 0)?,
        );
        rules.push(MultiLocRule {
            name: format!("call_{k}_exit_timer"),
            from_loc: in_loc,
            to_loc: post_loc,
            guard: exit_timer_guard,
            mod_guards: Vec::new(),
            update: id_state(width),
        });

        // Exit edge 2 (optional): call_guard == 0.
        if let Some(gv) = seg.guard {
            let mut exit_guard = base_nonneg.clone();
            push_unique_ineq(&mut exit_guard, ineq_le(&ItsLinExpr::var(width, gv), 0)?);
            rules.push(MultiLocRule {
                name: format!("call_{k}_exit_guard"),
                from_loc: in_loc,
                to_loc: post_loc,
                guard: exit_guard,
                mod_guards: Vec::new(),
                update: id_state(width),
            });
        }

        // Post-ops: Post_k -> next_loc.
        let post_branches = sym_exec_flat(
            &seg.post_ops,
            vec![SymBranch {
                state: id_state(width),
                guard: base_nonneg.clone(),
            }],
            width,
        )?;
        for (bi, br) in post_branches.into_iter().enumerate() {
            rules.push(MultiLocRule {
                name: format!("post_{k}_{bi}"),
                from_loc: post_loc,
                to_loc: next_loc,
                guard: br.guard,
                mod_guards: Vec::new(),
                update: br.state,
            });
        }
    }

    // Bad state query at Outer (0): x[stop_var] == 0.
    let mut sv_pos = vec![0i64; width];
    sv_pos[stop_var] = 1;
    let mut sv_neg = vec![0i64; width];
    sv_neg[stop_var] = -1;
    let query = MultiLocSafetyQuery {
        bad_loc: 0,
        bad_guard: ItsConjunction {
            ineqs: vec![ItsLinIneq::new(sv_pos, 0), ItsLinIneq::new(sv_neg, 0)],
            mods: Vec::new(),
        },
        bad_mod_guards: Vec::new(),
    };

    let spec = MultiLocSpec {
        its: MultiLocIts {
            num_locs,
            num_vars: width,
            init_loc: 0,
            init_constraints: ItsConjunction {
                ineqs: init_ineqs,
                mods: Vec::new(),
            },
            rules,
        },
        mode: MultiLocMode::Safety(query),
    };
    spec.validate().ok()?;

    Some(LoweredHierMultiLoc {
        spec,
        call_locs,
        stop_var,
    })
}

fn is_safety_cert(cert: &MultiLocCert) -> bool {
    matches!(
        cert,
        MultiLocCert::PerLocOctagon { .. }
            | MultiLocCert::PerLocFarkasPolyhedron { .. }
            | MultiLocCert::PerLocModular { .. }
    )
}

/// Independent micro-verifier for [`HierMultiLocCert`].
///
/// Re-runs any prefix steps literally (checking `x[stop_var] > 0` at every pass), deterministically
/// re-lowers `region` from the anchor state via [`lower_l1_to_multiloc_its`], and checks the
/// safety certificate via [`blind_its::verify_multiloc_cert`].
pub fn verify_hier_multiloc_cert(
    region: &RegionIr,
    initial: &[Nat],
    stop_var: usize,
    cert: &HierMultiLocCert,
) -> Result<(), ProofError> {
    if !region.has_calls
        || region.depth != 1
        || region.width == 0
        || initial.len() != region.width
        || stop_var >= region.width
        || initial[stop_var].is_zero()
        || cert.stop_var != stop_var
        || cert.prefix_steps > MAX_HIER_MULTILOC_PREFIX
        || !is_safety_cert(&cert.multiloc_cert)
    {
        return Err(ProofError::InvalidHierarchicalMultiLocCertificate);
    }

    let anchor = if cert.prefix_steps == 0 {
        initial.to_vec()
    } else {
        let bit_cap = initial
            .iter()
            .map(Nat::bit_len)
            .max()
            .unwrap_or(0)
            .saturating_add(VERIFY_BIT_HEADROOM);
        let mut fuel = VERIFY_WORK_FUEL;
        advance_checked(
            region,
            initial,
            cert.prefix_steps,
            stop_var,
            &mut fuel,
            bit_cap,
        )
        .map_err(|()| ProofError::InvalidHierarchicalMultiLocCertificate)?
    };

    let lowered = lower_l1_to_multiloc_its(region, &anchor, stop_var)
        .ok_or(ProofError::InvalidHierarchicalMultiLocCertificate)?;
    if !verify_multiloc_cert(&lowered.spec, &cert.multiloc_cert) {
        return Err(ProofError::InvalidHierarchicalMultiLocCertificate);
    }
    Ok(())
}

/// Discover and independently verify a [`HierMultiLocCert`] for an `L1` [`RegionIr`].
///
/// Always runs a fast bounded literal halting probe first so halting `L1` programs return `None`
/// immediately with zero false positives.
#[must_use]
pub fn try_prove_hier_multiloc(
    region: &RegionIr,
    initial: &[Nat],
    stop_var: usize,
) -> Option<HierMultiLocCert> {
    if !region.has_calls
        || region.depth != 1
        || region.width == 0
        || region.width > MAX_MULTILOC_L1_WIDTH
        || initial.len() != region.width
        || stop_var >= region.width
        || initial[stop_var].is_zero()
    {
        return None;
    }

    // 1. Quick literal halting probe (0 false positives on halting L1s) + collect prefix anchors.
    let bit_cap = initial
        .iter()
        .map(Nat::bit_len)
        .max()
        .unwrap_or(0)
        .saturating_add(QUICK_HALT_BIT_HEADROOM);
    let mut fuel = QUICK_HALT_FUEL;
    let mut probe_st = initial.to_vec();
    let mut anchors: Vec<Vec<Nat>> = vec![probe_st.clone()];
    for step in 1..=QUICK_HALT_PROBE_STEPS {
        if step_region_bounded(region, &mut probe_st, &mut fuel, bit_cap).is_err() {
            break;
        }
        if probe_st[stop_var].is_zero() {
            return None;
        }
        if step <= MAX_HIER_MULTILOC_PREFIX {
            anchors.push(probe_st.clone());
        }
    }

    // 2. Try lowering + MultiLocIts safety verification from prefix_steps = 0..=MAX_PREFIX.
    for (prefix_steps, anchor) in anchors.iter().enumerate() {
        let Some(lowered) = lower_l1_to_multiloc_its(region, anchor, stop_var) else {
            continue;
        };
        let report = verify_multiloc_its(&lowered.spec, false, false);
        match report.verdict {
            MultiLocVerdict::Safe(multiloc_cert) => {
                let cert = HierMultiLocCert {
                    stop_var,
                    prefix_steps,
                    multiloc_cert,
                };
                if verify_hier_multiloc_cert(region, initial, stop_var, &cert).is_ok() {
                    return Some(cert);
                }
            }
            MultiLocVerdict::Counterexample { .. } => {
                // Exact lowering found a real halting trace to Outer with x[stop_var] == 0.
                return None;
            }
            MultiLocVerdict::Terminating(_) | MultiLocVerdict::Unknown => {}
        }
    }

    None
}
