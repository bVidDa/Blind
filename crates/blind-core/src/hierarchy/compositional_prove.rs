//! Compositional hierarchical (`depth >= 1`) non-termination proof discovery,
//! independent micro-verification, and `depth = 1` frontier census (Wave 50).
//!
//! Summarizes each `RegionItem::CallNode` into one of 4 exact, independently verified
//! `CallSummaryKind`s (`DeadCall`, `SingleStepCall`, `AffineDrainCall`, `DivModCall`),
//! lowers the parent `RegionIr` pass into a [`blind_its::NondetIts`], synthesizes an
//! inductive invariant via [`blind_its::verify_its_report`], and independently verifies
//! every call summary, call-site precondition, and ITS invariant before emitting
//! `ProofAxiom::HierarchicalItsSummary`. Strictly zero-float (`i64`/`i128` + `blind-bigint`).

use blind_bigint::Nat;
use blind_codec::{decode, Limits};
use blind_ir::{lower_tree, CompactOp, RegionIr, RegionItem};
use blind_its::{
    verify_its_cert, verify_its_report, ItsCert, ItsConjunction, ItsLinExpr, ItsLinIneq,
    ItsModGuard, ItsRule, ItsSafetyQuery, ItsSpec, ItsVerdict, NondetIts,
};
use serde::Serialize;

use crate::hierarchy::hier_prove::{
    advance_checked, prove_never_region_certificate, step_region_bounded,
};
use crate::proof_cert::{ProofAxiom, ProofError};

pub(crate) const MAX_HIER_ITS_PREFIX: usize = 8;
const MAX_ITS_BRANCHES: usize = 64;
const MAX_DIVMOD_DIVISOR: u64 = 16;
const QUICK_HALT_PROBE_STEPS: usize = 8;
const QUICK_HALT_FUEL: u64 = 16_384;
const QUICK_HALT_BIT_HEADROOM: u64 = 512;

/// Why a `CallNode` is provably unreachable (`DeadCall`) on every pass.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub enum DeadCallReason {
    TimerZero,
    GuardZero { guard_var: usize },
}

/// Exact single-step collapse mode for `SingleStepCall`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub enum SingleStepMode {
    IdempotentBody,
    GuardClearedInOne { guard_var: usize },
}

/// Exact constant-delta affine drain summary for `AffineDrainCall`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct AffineDrainSummary {
    pub fixed_vars: Vec<(usize, i64)>,
    pub deltas: Vec<(usize, i64)>,
    pub drain_step: u64,
}

/// Exact Euclidean division/modulo loop summary (`d * q' + r' = d * q + r + timer`, `0 <= r' < d`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct DivModSummary {
    pub divisor: u64,
    pub quotient_var: usize,
    pub remainder_var: usize,
    pub complement_var: usize,
    pub fixed_vars: Vec<(usize, i64)>,
    pub extra_deltas: Vec<(usize, i64)>,
}

/// One of the 4 exact compositional `CallNode` summaries.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub enum CallSummaryKind {
    DeadCall { reason: DeadCallReason },
    SingleStepCall { mode: SingleStepMode },
    AffineDrainCall(AffineDrainSummary),
    DivModCall(DivModSummary),
}

/// Summary binding a top-level `RegionItem::CallNode` (at `item_index`) to its verified summary.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CallSummaryEntry {
    pub item_index: usize,
    pub summary: CallSummaryKind,
}

/// Complete, independently micro-verifiable compositional hierarchical ITS certificate.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct HierItsSummaryCert {
    pub stop_var: usize,
    pub prefix_steps: usize,
    pub call_summaries: Vec<CallSummaryEntry>,
    pub its_cert: ItsCert,
}

/// Summary of a deterministic `depth >= 1` (`CALL`) frontier census scan.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Depth1CensusSummary {
    pub start_pid: u64,
    pub scanned_pids: u64,
    pub total_hier: usize,
    pub halted: usize,
    pub proved_basic: usize,
    pub proved_compositional_its: usize,
    pub open_cryptids: Vec<u64>,
}

#[derive(Clone, Debug)]
struct CallSiteObligation {
    pre_guard: ItsConjunction,
    expr: ItsLinExpr,
    target_const: i64,
}

pub(crate) struct LoweredPass {
    pub its: NondetIts,
    pub query: ItsSafetyQuery,
    pub uses_convex_divmod: bool,
}

// ---- Exact linear expression helpers ----

fn lin_const(n: usize, c: i64) -> ItsLinExpr {
    ItsLinExpr::new(vec![0; n], c)
}

fn lin_add(a: &ItsLinExpr, b: &ItsLinExpr) -> Option<ItsLinExpr> {
    if a.coeffs.len() != b.coeffs.len() {
        return None;
    }
    let cs: Option<Vec<i64>> = a.coeffs.iter().zip(&b.coeffs).map(|(&x, &y)| x.checked_add(y)).collect();
    Some(ItsLinExpr::new(cs?, a.constant.checked_add(b.constant)?))
}

fn lin_scale(a: &ItsLinExpr, k: i64) -> Option<ItsLinExpr> {
    let cs: Option<Vec<i64>> = a.coeffs.iter().map(|&x| x.checked_mul(k)).collect();
    Some(ItsLinExpr::new(cs?, a.constant.checked_mul(k)?))
}

fn lin_is_zero(e: &ItsLinExpr) -> bool {
    e.constant == 0 && e.coeffs.iter().all(|&c| c == 0)
}

fn lin_as_const(e: &ItsLinExpr) -> Option<i64> {
    e.coeffs.iter().all(|&c| c == 0).then_some(e.constant)
}

fn ineq_ge(e: &ItsLinExpr, bound: i64) -> Option<ItsLinIneq> {
    let neg: Option<Vec<i64>> = e.coeffs.iter().map(|&c| c.checked_neg()).collect();
    Some(ItsLinIneq::new(neg?, e.constant.checked_sub(bound)?))
}

fn ineq_le(e: &ItsLinExpr, bound: i64) -> Option<ItsLinIneq> {
    Some(ItsLinIneq::new(e.coeffs.clone(), bound.checked_sub(e.constant)?))
}

fn lin_nonneg(e: &ItsLinExpr) -> bool {
    e.constant >= 0 && e.coeffs.iter().all(|&c| c >= 0)
}

fn lin_pos(e: &ItsLinExpr) -> bool {
    e.constant >= 1 && e.coeffs.iter().all(|&c| c >= 0)
}

fn sub_slot_exact(e: &ItsLinExpr, w: usize, d: i64, total_sub_rem: &ItsLinExpr) -> Option<ItsLinExpr> {
    let cq = e.coeffs[w];
    if cq % d != 0 {
        return None;
    }
    let base = ItsLinExpr::new(e.coeffs[..w].to_vec(), e.constant);
    if cq == 0 { Some(base) } else { lin_add(&base, &lin_scale(total_sub_rem, cq / d)?) }
}

fn sub_slot_affine(e: &ItsLinExpr, w: usize, q_expr: &ItsLinExpr) -> Option<ItsLinExpr> {
    let cq = e.coeffs[w];
    let base = ItsLinExpr::new(e.coeffs[..w].to_vec(), e.constant);
    if cq == 0 { Some(base) } else { lin_add(&base, &lin_scale(q_expr, cq)?) }
}

fn resize_expr(e: &ItsLinExpr, dim: usize) -> ItsLinExpr {
    let mut c = e.coeffs.clone();
    c.resize(dim, 0);
    ItsLinExpr::new(c, e.constant)
}

fn resize_conj(c: &ItsConjunction, dim: usize) -> ItsConjunction {
    ItsConjunction {
        ineqs: c.ineqs.iter().map(|iq| { let mut v = iq.coeffs.clone(); v.resize(dim, 0); ItsLinIneq::new(v, iq.rhs) }).collect(),
        mods: c.mods.iter().map(|mg| { let mut v = mg.coeffs.clone(); v.resize(dim, 0); ItsModGuard::new(v, mg.modulus, mg.residue) }).collect(),
    }
}

// ---- Universal call body static analyzers ----

/// Propagate syntactic `must_zero` across a `FlatBlock` starting from `z`.
fn propagate_must_zero_flat(ops: &[CompactOp], z: &mut [bool]) {
    for op in ops {
        let dead = op.src_slice().iter().any(|&s| z[s as usize])
            || op.guard_slice().iter().any(|&g| z[g as usize]);
        if dead { continue; }
        for &t in op.target_slice() { z[t as usize] = false; }
        if op.nguard == 0 && (op.nsrc == 1 || op.sources[0] == op.sources[1]) {
            let s = op.sources[0];
            if !op.target_slice().contains(&s) { z[s as usize] = true; }
        }
    }
}

/// Compute parent coordinates unconditionally `0` after 1 execution of `ops` from any `Nat^width`.
#[must_use]
pub(crate) fn compute_body_must_zero(ops: &[CompactOp], width: usize) -> Vec<bool> {
    let mut z = vec![false; width];
    propagate_must_zero_flat(ops, &mut z);
    z
}

/// Return `true` iff every op in `ops` is a guaranteed no-op whenever all `must_zero` vars are `0`.
#[must_use]
pub(crate) fn body_is_noop_under_zeros(ops: &[CompactOp], must_zero: &[bool]) -> bool {
    ops.iter().all(|op| {
        op.src_slice().iter().any(|&s| must_zero[s as usize])
            || op.guard_slice().iter().any(|&g| must_zero[g as usize])
    })
}

#[must_use]
pub(crate) fn ops_write_var(ops: &[CompactOp], var: usize) -> bool {
    let vu = var as u32;
    ops.iter().any(|op| op.src_slice().contains(&vu) || op.target_slice().contains(&vu))
}

/// Remap flat child ops to parent coordinates, checking `CallNode` structural disjointness.
pub(crate) fn extract_flat_call_ops(
    width: usize,
    timer: u32,
    guard: Option<u32>,
    counter: Option<u32>,
    child: &RegionIr,
    local_to_parent: &[u32],
) -> Option<Vec<CompactOp>> {
    if timer as usize >= width
        || guard.is_some_and(|g| g as usize >= width || g == timer)
        || counter.is_some_and(|c| c as usize >= width || c == timer || guard == Some(c))
        || local_to_parent.len() != child.width
    {
        return None;
    }
    let mut seen = vec![false; width];
    for &pv in local_to_parent {
        let pu = pv as usize;
        if pu >= width || pv == timer || counter == Some(pv) || seen[pu] { return None; }
        seen[pu] = true;
    }
    Some(child.flat_ops()?.iter().map(|op| op.remap(local_to_parent)).collect())
}

#[derive(Clone)]
struct BodyBranch {
    state: Vec<ItsLinExpr>,
    guard: ItsConjunction,
}

fn sym_exec_flat_ops(ops: &[CompactOp], init: Vec<BodyBranch>) -> Option<Vec<BodyBranch>> {
    let mut branches = init;
    for op in ops {
        let mut next = Vec::new();
        let mut guards = Vec::new();
        for &g in op.guard_slice() {
            if !guards.contains(&(g as usize)) { guards.push(g as usize); }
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
                        bt.guard.ineqs.push(ineq_ge(&eg, 1)?);
                        bf.guard.ineqs.push(ineq_le(&eg, 0)?);
                        still.push(bt);
                        skipped.push(bf);
                    }
                }
                active = still;
                if active.len() + skipped.len() + next.len() > MAX_ITS_BRANCHES { return None; }
            }
            next.extend(skipped);

            for mut cur in active {
                let dim = cur.state[0].coeffs.len();
                if op.nsrc == 1 || op.sources[0] == op.sources[1] {
                    let s = op.sources[0] as usize;
                    let amt = core::mem::replace(&mut cur.state[s], lin_const(dim, 0));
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
                    let apply_delta = |mut br: BodyBranch, sm: usize, bg: usize, rem: ItsLinExpr, amt: &ItsLinExpr| -> Option<BodyBranch> {
                        br.state[sm] = lin_const(dim, 0);
                        br.state[bg] = rem;
                        for &t in op.target_slice() {
                            br.state[t as usize] = lin_add(&br.state[t as usize], amt)?;
                        }
                        Some(br)
                    };
                    if lin_nonneg(&diff_ab) {
                        next.push(apply_delta(cur, b, a, diff_ab, &eb)?);
                    } else if lin_nonneg(&diff_ba) {
                        next.push(apply_delta(cur, a, b, diff_ba, &ea)?);
                    } else {
                        let (mut b1, mut b2) = (cur.clone(), cur);
                        b1.guard.ineqs.push(ineq_le(&diff_ab, 0)?);
                        b2.guard.ineqs.push(ineq_le(&diff_ba, -1)?);
                        next.push(apply_delta(b1, a, b, diff_ba, &ea)?);
                        next.push(apply_delta(b2, b, a, diff_ab, &eb)?);
                    }
                }
                if next.len() > MAX_ITS_BRANCHES { return None; }
            }
        }
        branches = next;
    }
    Some(branches)
}

pub(crate) fn verify_affine_drain_body(
    ops: &[CompactOp],
    width: usize,
    timer: usize,
    guard: Option<usize>,
    counter: Option<usize>,
    aff: &AffineDrainSummary,
) -> bool {
    if aff.drain_step != 1
        || !aff.fixed_vars.windows(2).all(|w| w[0].0 < w[1].0)
        || !aff.deltas.windows(2).all(|w| w[0].0 < w[1].0)
    {
        return false;
    }
    let (mut fixed_map, mut delta_map) = (vec![None; width], vec![0i64; width]);
    for &(v, c) in &aff.fixed_vars {
        if v >= width || c < 0 || v == timer || counter == Some(v) || guard == Some(v) { return false; }
        fixed_map[v] = Some(c);
    }
    for &(v, d) in &aff.deltas {
        if v >= width || d == 0 || v == timer || counter == Some(v) || fixed_map[v].is_some() { return false; }
        if (Some(v) == guard && d != -1) || (Some(v) != guard && d < 0) { return false; }
        delta_map[v] = d;
    }
    let mut init_state: Vec<ItsLinExpr> = (0..width)
        .map(|v| fixed_map[v].map_or_else(|| ItsLinExpr::var(width, v), |c| lin_const(width, c)))
        .collect();
    let guard_shifted = guard.filter(|&g| delta_map[g] == -1);
    if let Some(g) = guard_shifted {
        init_state[g] = ItsLinExpr::new(ItsLinExpr::var(width, g).coeffs, 1);
    }
    let Some(branches) = sym_exec_flat_ops(ops, vec![BodyBranch { state: init_state, guard: ItsConjunction::truth() }]) else {
        return false;
    };
    !branches.is_empty() && branches.iter().all(|br| {
        (0..width).all(|v| {
            let exp = if let Some(c) = fixed_map[v] {
                lin_const(width, c)
            } else if guard_shifted == Some(v) {
                ItsLinExpr::var(width, v)
            } else {
                ItsLinExpr::new(ItsLinExpr::var(width, v).coeffs, delta_map[v])
            };
            br.state[v] == exp
        })
    })
}

pub(crate) fn verify_divmod_body(
    ops: &[CompactOp],
    width: usize,
    timer: usize,
    guard: Option<usize>,
    counter: Option<usize>,
    dm: &DivModSummary,
) -> bool {
    let (d, q, r, s) = (dm.divisor, dm.quotient_var, dm.remainder_var, dm.complement_var);
    if !(2..=MAX_DIVMOD_DIVISOR).contains(&d)
        || q >= width || r >= width || s >= width || q == r || q == s || r == s
        || [q, r, s].contains(&timer)
        || counter.is_some_and(|c| [q, r, s].contains(&c))
        || guard.is_some_and(|g| ops_write_var(ops, g))
        || !dm.fixed_vars.windows(2).all(|w| w[0].0 < w[1].0)
        || !dm.extra_deltas.windows(2).all(|w| w[0].0 < w[1].0)
    {
        return false;
    }
    let (mut fixed_map, mut extra_map) = (vec![None; width], vec![0i64; width]);
    for &(v, c) in &dm.fixed_vars {
        if v >= width || c < 0 || [timer, q, r, s].contains(&v) || counter == Some(v) { return false; }
        fixed_map[v] = Some(c);
    }
    for &(v, delta) in &dm.extra_deltas {
        if v >= width || delta <= 0 || [timer, q, r, s].contains(&v) || counter == Some(v) || fixed_map[v].is_some() {
            return false;
        }
        extra_map[v] = delta;
    }
    for rv in 0..d {
        let (rv_i, sv_i) = (rv as i64, (d - 1 - rv) as i64);
        let mut init_state: Vec<ItsLinExpr> = (0..width)
            .map(|v| {
                if v == r { lin_const(width, rv_i) }
                else if v == s { lin_const(width, sv_i) }
                else if let Some(c) = fixed_map[v] { lin_const(width, c) }
                else { ItsLinExpr::var(width, v) }
            })
            .collect();
        if let Some(g) = guard {
            if fixed_map[g].is_none() && ![q, r, s].contains(&g) {
                init_state[g] = ItsLinExpr::new(ItsLinExpr::var(width, g).coeffs, 1);
            }
        }
        let Some(branches) = sym_exec_flat_ops(ops, vec![BodyBranch { state: init_state.clone(), guard: ItsConjunction::truth() }]) else {
            return false;
        };
        let (exp_r, exp_s, exp_qd) = if rv + 1 < d { (rv_i + 1, sv_i - 1, 0) } else { (0, (d - 1) as i64, 1) };
        if branches.is_empty() || !branches.iter().all(|br| {
            (0..width).all(|v| {
                let exp = if v == r { lin_const(width, exp_r) }
                    else if v == s { lin_const(width, exp_s) }
                    else if v == q { ItsLinExpr::new(ItsLinExpr::var(width, q).coeffs, exp_qd) }
                    else if let Some(c) = fixed_map[v] { lin_const(width, c) }
                    else if guard == Some(v) { init_state[v].clone() }
                    else { ItsLinExpr::new(ItsLinExpr::var(width, v).coeffs, extra_map[v]) };
                br.state[v] == exp
            })
        }) {
            return false;
        }
    }
    true
}

pub(crate) fn verify_call_summary_static(region: &RegionIr, item_index: usize, summary: &CallSummaryKind) -> bool {
    let Some(RegionItem::CallNode { timer, guard, counter, child, local_to_parent }) = region.items.get(item_index) else {
        return false;
    };
    let (tu, gu, cu) = (*timer as usize, guard.map(|g| g as usize), counter.map(|c| c as usize));
    match summary {
        CallSummaryKind::DeadCall { reason } => match reason {
            DeadCallReason::TimerZero => tu < region.width,
            DeadCallReason::GuardZero { guard_var } => gu == Some(*guard_var),
        },
        _ => {
            let Some(ops) = extract_flat_call_ops(region.width, *timer, *guard, *counter, child, local_to_parent) else {
                return false;
            };
            match summary {
                CallSummaryKind::SingleStepCall { mode } => {
                    let mz = compute_body_must_zero(&ops, region.width);
                    match mode {
                        SingleStepMode::IdempotentBody => gu.is_none_or(|g| !ops_write_var(&ops, g)) && body_is_noop_under_zeros(&ops, &mz),
                        SingleStepMode::GuardClearedInOne { guard_var } => gu == Some(*guard_var) && mz[*guard_var],
                    }
                }
                CallSummaryKind::AffineDrainCall(aff) => verify_affine_drain_body(&ops, region.width, tu, gu, cu, aff),
                CallSummaryKind::DivModCall(dm) => verify_divmod_body(&ops, region.width, tu, gu, cu, dm),
                CallSummaryKind::DeadCall { .. } => unreachable!(),
            }
        }
    }
}

// ---- Parent pass lowering into `blind_its::NondetIts` ----

#[derive(Clone)]
struct PassBranch {
    guard: ItsConjunction,
    state: Vec<ItsLinExpr>,
    divmod_slot: Option<(i64, ItsLinExpr, ItsLinExpr)>, // (d, total, total - rem)
}

fn nonneg_guard(w: usize) -> ItsConjunction {
    ItsConjunction {
        ineqs: (0..w).map(|v| { let mut c = vec![0i64; w]; c[v] = -1; ItsLinIneq::new(c, 0) }).collect(),
        mods: Vec::new(),
    }
}

fn point_init_conj(anchor: &[i64]) -> ItsConjunction {
    let w = anchor.len();
    let mut ineqs = Vec::with_capacity(2 * w);
    for (v, &val) in anchor.iter().enumerate() {
        let (mut p, mut n) = (vec![0i64; w], vec![0i64; w]);
        p[v] = 1;
        n[v] = -1;
        ineqs.push(ItsLinIneq::new(p, val));
        ineqs.push(ItsLinIneq::new(n, -val));
    }
    ItsConjunction { ineqs, mods: Vec::new() }
}

fn apply_flat_to_pass(ops: &[CompactOp], branches: Vec<PassBranch>) -> Option<Vec<PassBranch>> {
    let mut out = Vec::new();
    for br in branches {
        for rb in sym_exec_flat_ops(ops, vec![BodyBranch { state: br.state, guard: br.guard }])? {
            out.push(PassBranch { guard: rb.guard, state: rb.state, divmod_slot: br.divmod_slot.clone() });
            if out.len() > MAX_ITS_BRANCHES { return None; }
        }
    }
    Some(out)
}

fn split_pos_var(br: PassBranch, var: usize, skipped: &mut Vec<PassBranch>, active: &mut Vec<PassBranch>) -> Option<()> {
    let e = br.state[var].clone();
    if lin_is_zero(&e) {
        skipped.push(br);
    } else if lin_pos(&e) {
        active.push(br);
    } else {
        let (mut b_skip, mut b_go) = (br.clone(), br);
        b_skip.guard.ineqs.push(ineq_le(&e, 0)?);
        b_go.guard.ineqs.push(ineq_ge(&e, 1)?);
        skipped.push(b_skip);
        active.push(b_go);
    }
    Some(())
}

fn apply_affine_step(br: &mut PassBranch, w: usize, tu: usize, cu: Option<usize>, deltas: &[(usize, i64)], done: &ItsLinExpr, t_after: ItsLinExpr) -> Option<()> {
    for &(dv, delta) in deltas {
        br.state[dv] = lin_add(&br.state[dv], &lin_scale(done, delta)?)?;
    }
    br.state[tu] = t_after;
    if let Some(c) = cu { br.state[c] = lin_add(&br.state[c], done)?; }
    let _ = w;
    Some(())
}

pub(crate) fn lower_region_pass_to_its(
    region: &RegionIr,
    anchor: &[i64],
    stop_var: usize,
    call_summaries: &[CallSummaryEntry],
) -> Option<LoweredPass> {
    let w = region.width;
    let mut by_item = vec![None; region.items.len()];
    for entry in call_summaries {
        if entry.item_index >= region.items.len() || by_item[entry.item_index].is_some() { return None; }
        by_item[entry.item_index] = Some(&entry.summary);
    }
    let mut branches = vec![PassBranch {
        guard: nonneg_guard(w),
        state: (0..w).map(|v| ItsLinExpr::var(w, v)).collect(),
        divmod_slot: None,
    }];
    let mut obligations: Vec<CallSiteObligation> = Vec::new();
    let mut push_ob = |g: &ItsConjunction, expr: &ItsLinExpr, target: i64| {
        if lin_as_const(expr) != Some(target) {
            obligations.push(CallSiteObligation { pre_guard: g.clone(), expr: expr.clone(), target_const: target });
        }
    };

    for (idx, item) in region.items.iter().enumerate() {
        match item {
            RegionItem::FlatBlock(ops) => branches = apply_flat_to_pass(ops, branches)?,
            RegionItem::CallNode { timer, guard, counter, child, local_to_parent } => {
                let summary = by_item[idx]?;
                let (tu, gu, cu) = (*timer as usize, guard.map(|g| g as usize), counter.map(|c| c as usize));
                match summary {
                    CallSummaryKind::DeadCall { reason } => {
                        let zv = match reason { DeadCallReason::TimerZero => tu, DeadCallReason::GuardZero { guard_var } => *guard_var };
                        for br in &branches {
                            if br.divmod_slot.is_some() { return None; }
                            push_ob(&br.guard, &br.state[zv], 0);
                        }
                    }
                    CallSummaryKind::SingleStepCall { mode } => {
                        let cops = extract_flat_call_ops(w, *timer, *guard, *counter, child, local_to_parent)?;
                        let mut next = Vec::new();
                        for br in branches {
                            let dim = br.state[0].coeffs.len();
                            let mut enter = Vec::new();
                            split_pos_var(br, tu, &mut next, &mut enter)?;
                            if let Some(g) = gu {
                                let mut filt = Vec::new();
                                for cur in enter { split_pos_var(cur, g, &mut next, &mut filt)?; }
                                enter = filt;
                            }
                            for ent in enter {
                                let t_entry = ent.state[tu].clone();
                                for mut bd in apply_flat_to_pass(&cops, vec![ent])? {
                                    match mode {
                                        SingleStepMode::IdempotentBody => {
                                            bd.state[tu] = lin_const(dim, 0);
                                            if let Some(c) = cu { bd.state[c] = lin_add(&bd.state[c], &t_entry)?; }
                                        }
                                        SingleStepMode::GuardClearedInOne { .. } => {
                                            bd.state[tu] = t_entry.sub(&lin_const(dim, 1))?;
                                            if let Some(c) = cu { bd.state[c] = lin_add(&bd.state[c], &lin_const(dim, 1))?; }
                                        }
                                    }
                                    next.push(bd);
                                    if next.len() > MAX_ITS_BRANCHES { return None; }
                                }
                            }
                        }
                        branches = next;
                    }
                    CallSummaryKind::AffineDrainCall(aff) => {
                        let g_drains = gu.is_some_and(|g| aff.deltas.iter().any(|&(v, d)| v == g && d == -1));
                        let mut next = Vec::new();
                        for br in branches {
                            if br.divmod_slot.is_some() { return None; }
                            for &(fv, fc) in &aff.fixed_vars { push_ob(&br.guard, &br.state[fv], fc); }
                            let t_e = br.state[tu].clone();
                            if g_drains {
                                let g_e = br.state[gu?].clone();
                                let diff = g_e.sub(&t_e)?;
                                let (mut b1, mut b2) = (br.clone(), br);
                                b1.guard.ineqs.push(ineq_ge(&diff, 0)?);
                                apply_affine_step(&mut b1, w, tu, cu, &aff.deltas, &t_e, lin_const(w, 0))?;
                                b2.guard.ineqs.push(ineq_le(&diff, -1)?);
                                apply_affine_step(&mut b2, w, tu, cu, &aff.deltas, &g_e, t_e.sub(&g_e)?)?;
                                next.extend([b1, b2]);
                            } else if let Some(g) = gu {
                                let mut act = Vec::new();
                                split_pos_var(br, g, &mut next, &mut act)?;
                                for mut b in act {
                                    let te = b.state[tu].clone();
                                    apply_affine_step(&mut b, w, tu, cu, &aff.deltas, &te, lin_const(w, 0))?;
                                    next.push(b);
                                }
                            } else {
                                let mut b = br;
                                apply_affine_step(&mut b, w, tu, cu, &aff.deltas, &t_e, lin_const(w, 0))?;
                                next.push(b);
                            }
                            if next.len() > MAX_ITS_BRANCHES { return None; }
                        }
                        branches = next;
                    }
                    CallSummaryKind::DivModCall(dm) => {
                        let d = dm.divisor as i64;
                        let mut next = Vec::new();
                        for br in branches {
                            if br.divmod_slot.is_some() { return None; }
                            for &(fv, fc) in &dm.fixed_vars { push_ob(&br.guard, &br.state[fv], fc); }
                            let sum_rs = lin_add(&br.state[dm.remainder_var], &br.state[dm.complement_var])?;
                            push_ob(&br.guard, &sum_rs, d - 1);
                            let mut active = Vec::new();
                            if let Some(g) = gu { split_pos_var(br, g, &mut next, &mut active)?; } else { active.push(br); }
                            for abr in active {
                                let te = abr.state[tu].clone();
                                let total = lin_add(&lin_add(&lin_scale(&abr.state[dm.quotient_var], d)?, &abr.state[dm.remainder_var])?, &te)?;
                                for rem in 0..d {
                                    let mut b = PassBranch {
                                        guard: resize_conj(&abr.guard, w + 1),
                                        state: abr.state.iter().map(|e| resize_expr(e, w + 1)).collect(),
                                        divmod_slot: None,
                                    };
                                    let mut mc = total.coeffs.clone();
                                    mc.push(0);
                                    b.guard.mods.push(ItsModGuard::new(mc, d, (rem - total.constant).rem_euclid(d)));
                                    let t_ext = resize_expr(&te, w + 1);
                                    b.state[dm.quotient_var] = ItsLinExpr::var(w + 1, w);
                                    b.state[dm.remainder_var] = lin_const(w + 1, rem);
                                    b.state[dm.complement_var] = lin_const(w + 1, d - 1 - rem);
                                    b.state[tu] = lin_const(w + 1, 0);
                                    if let Some(c) = cu { b.state[c] = lin_add(&b.state[c], &t_ext)?; }
                                    for &(ev, ed) in &dm.extra_deltas {
                                        b.state[ev] = lin_add(&b.state[ev], &lin_scale(&t_ext, ed)?)?;
                                    }
                                    b.divmod_slot = Some((d, total.clone(), total.sub(&lin_const(w, rem))?));
                                    next.push(b);
                                    if next.len() > MAX_ITS_BRANCHES { return None; }
                                }
                            }
                        }
                        branches = next;
                    }
                }
            }
        }
    }

    let (mut rules, mut uses_convex_divmod) = (Vec::new(), false);
    for (bi, br) in branches.into_iter().enumerate() {
        let Some((d, total, total_sub_rem)) = br.divmod_slot else {
            rules.push(ItsRule { name: format!("pass_{bi}"), guard: br.guard, update: br.state });
            continue;
        };
        let guard_uses_q = br.guard.ineqs.iter().any(|iq| iq.coeffs[w] != 0)
            || br.guard.mods.iter().any(|mg| mg.coeffs[w] != 0);
        if guard_uses_q { return None; }
        let base_g = resize_conj(&br.guard, w);
        if br.state.iter().all(|e| e.coeffs[w] % d == 0) {
            let upd: Option<Vec<_>> = br.state.iter().map(|e| sub_slot_exact(e, w, d, &total_sub_rem)).collect();
            rules.push(ItsRule { name: format!("pass_{bi}"), guard: base_g, update: upd? });
        } else {
            uses_convex_divmod = true;
            let mut g0 = base_g.clone();
            g0.ineqs.push(ineq_le(&total, d - 1)?);
            let u0: Option<Vec<_>> = br.state.iter().map(|e| sub_slot_affine(e, w, &lin_const(w, 0))).collect();
            rules.push(ItsRule { name: format!("pass_{bi}_q0"), guard: g0, update: u0? });
            for (tag, q_ep) in [("qlo", lin_const(w, 1)), ("qhi", total.sub(&lin_const(w, d - 1))?)] {
                let mut g1 = base_g.clone();
                g1.ineqs.push(ineq_ge(&total, d)?);
                let u1: Option<Vec<_>> = br.state.iter().map(|e| sub_slot_affine(e, w, &q_ep)).collect();
                rules.push(ItsRule { name: format!("pass_{bi}_{tag}"), guard: g1, update: u1? });
            }
        }
    }

    let mut unsafe_disjuncts = Vec::with_capacity(1 + 2 * obligations.len());
    let mut sv_le0 = vec![0i64; w];
    sv_le0[stop_var] = 1;
    unsafe_disjuncts.push(ItsConjunction { ineqs: vec![ItsLinIneq::new(sv_le0, 0)], mods: Vec::new() });
    for ob in obligations {
        let (mut c_hi, mut c_lo) = (ob.pre_guard.clone(), ob.pre_guard);
        c_hi.ineqs.push(ineq_ge(&ob.expr, ob.target_const.checked_add(1)?)?);
        c_lo.ineqs.push(ineq_le(&ob.expr, ob.target_const.checked_sub(1)?)?);
        unsafe_disjuncts.extend([c_hi, c_lo]);
    }
    let its = NondetIts { vars: (0..w).map(|v| format!("x{v}")).collect(), init: point_init_conj(anchor), rules };
    Some(LoweredPass { its, query: ItsSafetyQuery::Safety { unsafe_disjuncts }, uses_convex_divmod })
}

// ---- Automatic CallNode summary discovery ----

fn infer_call_candidates(region: &RegionIr, idx: usize, anchor: &[i64], pre_zero: &[bool]) -> Vec<CallSummaryKind> {
    let RegionItem::CallNode { timer, guard, counter, child, local_to_parent } = &region.items[idx] else {
        return Vec::new();
    };
    let (tu, gu, cu) = (*timer as usize, guard.map(|g| g as usize), counter.map(|c| c as usize));
    let mut cands = Vec::new();
    if pre_zero[tu] { cands.push(CallSummaryKind::DeadCall { reason: DeadCallReason::TimerZero }); }
    if let Some(g) = gu.filter(|&g| pre_zero[g]) {
        cands.push(CallSummaryKind::DeadCall { reason: DeadCallReason::GuardZero { guard_var: g } });
    }
    if let Some(ops) = extract_flat_call_ops(region.width, *timer, *guard, *counter, child, local_to_parent) {
        let mz = compute_body_must_zero(&ops, region.width);
        if gu.is_none_or(|g| !ops_write_var(&ops, g)) && body_is_noop_under_zeros(&ops, &mz) {
            cands.push(CallSummaryKind::SingleStepCall { mode: SingleStepMode::IdempotentBody });
        }
        if let Some(g) = gu.filter(|&g| mz[g]) {
            cands.push(CallSummaryKind::SingleStepCall { mode: SingleStepMode::GuardClearedInOne { guard_var: g } });
        }
        if let Some(aff) = infer_affine_drain(&ops, region.width, tu, gu, cu, anchor) {
            cands.push(CallSummaryKind::AffineDrainCall(aff));
        }
        if let Some(dm) = infer_divmod(&ops, region.width, tu, gu, cu, anchor) {
            cands.push(CallSummaryKind::DivModCall(dm));
        }
    }
    if !pre_zero[tu] && anchor[tu] == 0 {
        cands.push(CallSummaryKind::DeadCall { reason: DeadCallReason::TimerZero });
    }
    if let Some(g) = gu.filter(|&g| !pre_zero[g] && anchor[g] == 0) {
        cands.push(CallSummaryKind::DeadCall { reason: DeadCallReason::GuardZero { guard_var: g } });
    }
    cands
}

fn infer_affine_drain(
    ops: &[CompactOp], width: usize, timer: usize, guard: Option<usize>, counter: Option<usize>, anchor: &[i64],
) -> Option<AffineDrainSummary> {
    let mut touched = vec![false; width];
    for op in ops {
        for &v in op.src_slice().iter().chain(op.guard_slice()).chain(op.target_slice()) {
            touched[v as usize] = true;
        }
    }
    let mut probe: Vec<Nat> = anchor.iter().map(|&v| Nat::from_u64(v.max(0) as u64)).collect();
    if let Some(g) = guard { if probe[g] < Nat::from_u64(2) { probe[g] = Nat::from_u64(2); } }
    let before = probe.clone();
    crate::literal::step_ops_nat(ops, &mut probe);
    let (mut fixed_vars, mut deltas) = (Vec::new(), Vec::new());
    for v in 0..width {
        if !touched[v] || v == timer || counter == Some(v) { continue; }
        if probe[v] == before[v] {
            if guard != Some(v) && ops_write_var(ops, v) { fixed_vars.push((v, anchor[v])); }
        } else {
            let d = (probe[v].to_u64()? as i64).checked_sub(before[v].to_u64()? as i64)?;
            if (Some(v) == guard && d != -1) || (Some(v) != guard && d < 0) { return None; }
            deltas.push((v, d));
        }
    }
    if deltas.is_empty() { return None; }
    let mut aff = AffineDrainSummary { fixed_vars, deltas, drain_step: 1 };
    if !verify_affine_drain_body(ops, width, timer, guard, counter, &aff) {
        aff.fixed_vars = (0..width)
            .filter(|&v| touched[v] && v != timer && counter != Some(v) && guard != Some(v) && probe[v] == before[v])
            .map(|v| (v, anchor[v]))
            .collect();
        if !verify_affine_drain_body(ops, width, timer, guard, counter, &aff) { return None; }
    }
    let mut i = 0;
    while i < aff.fixed_vars.len() {
        let rm = aff.fixed_vars.remove(i);
        if !verify_affine_drain_body(ops, width, timer, guard, counter, &aff) { aff.fixed_vars.insert(i, rm); i += 1; }
    }
    Some(aff)
}

fn infer_divmod(
    ops: &[CompactOp], width: usize, timer: usize, guard: Option<usize>, counter: Option<usize>, anchor: &[i64],
) -> Option<DivModSummary> {
    if guard.is_some_and(|g| ops_write_var(ops, g)) { return None; }
    let touched: Vec<usize> = (0..width)
        .filter(|&v| v != timer && counter != Some(v) && ops.iter().any(|op| {
            op.src_slice().contains(&(v as u32)) || op.guard_slice().contains(&(v as u32)) || op.target_slice().contains(&(v as u32))
        }))
        .collect();
    if !(3..=8).contains(&touched.len()) { return None; }
    let q_cands: Vec<usize> = touched.iter().copied().filter(|&v| {
        ops.iter().any(|op| op.target_slice().contains(&(v as u32))) && !ops.iter().any(|op| op.src_slice().contains(&(v as u32)))
    }).collect();
    for &q in &q_cands {
        for &r in &touched {
            if r == q { continue; }
            for &s in &touched {
                if s == q || s == r { continue; }
                let sum = anchor[r].saturating_add(anchor[s]);
                if sum < 1 || sum + 1 > MAX_DIVMOD_DIVISOR as i64 { continue; }
                let fixed_vars = touched.iter().copied().filter(|&v| v != q && v != r && v != s && guard != Some(v)).map(|v| (v, anchor[v])).collect();
                let mut dm = DivModSummary { divisor: (sum + 1) as u64, quotient_var: q, remainder_var: r, complement_var: s, fixed_vars, extra_deltas: Vec::new() };
                if verify_divmod_body(ops, width, timer, guard, counter, &dm) {
                    let mut i = 0;
                    while i < dm.fixed_vars.len() {
                        let rm = dm.fixed_vars.remove(i);
                        if !verify_divmod_body(ops, width, timer, guard, counter, &dm) { dm.fixed_vars.insert(i, rm); i += 1; }
                    }
                    return Some(dm);
                }
            }
        }
    }
    None
}

/// Discover and independently verify a `HierItsSummaryCert` for a hierarchical `RegionIr`.
#[must_use]
pub fn try_prove_compositional_hier(region: &RegionIr, initial: &[Nat], stop_var: usize) -> Option<HierItsSummaryCert> {
    if !region.has_calls || region.width == 0 || initial.len() != region.width || stop_var >= region.width || initial[stop_var].is_zero() {
        return None;
    }
    let init_bits = initial.iter().map(Nat::bit_len).max().unwrap_or(0);
    if init_bits > 60 { return None; }
    let (bit_cap, mut fuel) = (init_bits.saturating_add(QUICK_HALT_BIT_HEADROOM), QUICK_HALT_FUEL);
    let mut prefix_states = vec![initial.to_vec()];
    let mut st = initial.to_vec();
    for _ in 0..QUICK_HALT_PROBE_STEPS {
        if step_region_bounded(region, &mut st, &mut fuel, bit_cap).is_err() { break; }
        if st[stop_var].is_zero() { return None; }
        prefix_states.push(st.clone());
    }
    let n_calls = region.items.iter().filter(|it| matches!(it, RegionItem::CallNode { .. })).count();
    if n_calls == 0 || n_calls > 4 { return None; }

    let max_pfx = prefix_states.len().saturating_sub(1).min(2);
    for (prefix_steps, anchor_nat) in prefix_states.iter().enumerate().take(max_pfx + 1) {
        let Some(anchor_i64) = anchor_nat.iter().map(|v| v.to_u64().and_then(|u| i64::try_from(u).ok())).collect::<Option<Vec<_>>>() else {
            continue;
        };
        let (mut z, mut per_call, mut ok) = (vec![false; region.width], Vec::new(), true);
        for (idx, item) in region.items.iter().enumerate() {
            match item {
                RegionItem::FlatBlock(ops) => propagate_must_zero_flat(ops, &mut z),
                RegionItem::CallNode { .. } => {
                    let cands = infer_call_candidates(region, idx, &anchor_i64, &z);
                    if cands.is_empty() { ok = false; break; }
                    if !matches!(cands[0], CallSummaryKind::DeadCall { .. }) { z.fill(false); }
                    per_call.push((idx, cands));
                }
            }
        }
        if !ok { continue; }
        let mut combos: Vec<Vec<CallSummaryEntry>> = vec![Vec::new()];
        for (idx, cands) in per_call {
            let mut next = Vec::new();
            'outer: for base in &combos {
                for cand in &cands {
                    let mut c = base.clone();
                    c.push(CallSummaryEntry { item_index: idx, summary: cand.clone() });
                    next.push(c);
                    if next.len() >= 16 { break 'outer; }
                }
            }
            combos = next;
        }
        for call_summaries in combos {
            let Some(lowered) = lower_region_pass_to_its(region, &anchor_i64, stop_var, &call_summaries) else { continue; };
            let spec = ItsSpec { vars: lowered.its.vars.clone(), init: lowered.its.init.clone(), rules: lowered.its.rules.clone(), query: lowered.query.clone() };
            let Ok(report) = verify_its_report(&spec, false, false) else { continue; };
            let ItsVerdict::Safe { cert: its_cert } = report.verdict else { continue; };
            if lowered.uses_convex_divmod && !matches!(its_cert, ItsCert::Octagon { .. } | ItsCert::FarkasPolyhedron { .. }) {
                continue;
            }
            let cert = HierItsSummaryCert { stop_var, prefix_steps, call_summaries, its_cert };
            if verify_hier_its_cert(region, initial, stop_var, &cert).is_ok() {
                return Some(cert);
            }
        }
    }
    None
}

/// Independent, zero-float micro-verifier for `HierItsSummaryCert`.
pub fn verify_hier_its_cert(region: &RegionIr, initial: &[Nat], stop_var: usize, cert: &HierItsSummaryCert) -> Result<(), ProofError> {
    if !region.has_calls || region.width == 0 || initial.len() != region.width || stop_var >= region.width
        || cert.stop_var != stop_var || cert.prefix_steps > MAX_HIER_ITS_PREFIX
    {
        return Err(ProofError::InvalidHierarchicalItsCertificate);
    }
    if initial[stop_var].is_zero() { return Err(ProofError::InitialZero); }
    if !matches!(cert.its_cert, ItsCert::Octagon { .. } | ItsCert::FarkasPolyhedron { .. } | ItsCert::ModularInvariant { .. }) {
        return Err(ProofError::InvalidHierarchicalItsCertificate);
    }
    let expected: Vec<usize> = region.items.iter().enumerate()
        .filter_map(|(i, it)| matches!(it, RegionItem::CallNode { .. }).then_some(i))
        .collect();
    if expected.is_empty() || cert.call_summaries.len() != expected.len() {
        return Err(ProofError::InvalidHierarchicalItsCertificate);
    }
    for (entry, &exp_idx) in cert.call_summaries.iter().zip(&expected) {
        if entry.item_index != exp_idx || !verify_call_summary_static(region, exp_idx, &entry.summary) {
            return Err(ProofError::InvalidHierarchicalItsCertificate);
        }
    }
    let bit_cap = initial.iter().map(Nat::bit_len).max().unwrap_or(0).saturating_add(16_384);
    let mut fuel = 262_144u64;
    let anchor_nat = advance_checked(region, initial, cert.prefix_steps, stop_var, &mut fuel, bit_cap)
        .map_err(|()| ProofError::InvalidHierarchicalItsCertificate)?;
    let anchor_i64: Vec<i64> = anchor_nat.iter().map(|v| v.to_u64().and_then(|u| i64::try_from(u).ok()))
        .collect::<Option<_>>().ok_or(ProofError::InvalidHierarchicalItsCertificate)?;
    let lowered = lower_region_pass_to_its(region, &anchor_i64, stop_var, &cert.call_summaries)
        .ok_or(ProofError::InvalidHierarchicalItsCertificate)?;
    if lowered.uses_convex_divmod && !matches!(cert.its_cert, ItsCert::Octagon { .. } | ItsCert::FarkasPolyhedron { .. }) {
        return Err(ProofError::InvalidHierarchicalItsCertificate);
    }
    verify_its_cert(&lowered.its, &lowered.query, &cert.its_cert)
        .map_err(|_| ProofError::InvalidHierarchicalItsCertificate)
}

/// Fast deterministic scanner over `[start, start + count)` classifying every `depth >= 1`
/// (`CALL`) PID under `sv = 0` with `sample_init` into `halted`, `proved_basic`,
/// `proved_compositional_its`, and `open_cryptids`.
#[must_use]
pub fn census_depth1_frontier(start: u64, count: u64, sample_init: &[u64]) -> Depth1CensusSummary {
    const FALLBACK: [u64; 12] = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37];
    let seed = if sample_init.is_empty() { &FALLBACK[..] } else { sample_init };
    let lim = Limits::default();
    let mut out = Depth1CensusSummary {
        start_pid: start, scanned_pids: count, total_hier: 0,
        halted: 0, proved_basic: 0, proved_compositional_its: 0, open_cryptids: Vec::new(),
    };
    for offset in 0..count {
        let pid_u = start.saturating_add(offset);
        let pid = Nat::from_u64(pid_u);
        let Ok(tree) = decode(&pid, &lim, None) else { continue; };
        let Ok(ir) = lower_tree(&tree) else { continue; };
        if !ir.has_calls { continue; }
        out.total_hier += 1;
        let init: Vec<Nat> = (0..ir.width).map(|i| Nat::from_u64(seed[i % seed.len()])).collect();
        if let Some(cert) = prove_never_region_certificate(&ir, &init, 0, Some(&pid)) {
            if matches!(cert.axiom, ProofAxiom::HierarchicalItsSummary(_)) {
                out.proved_compositional_its += 1;
            } else {
                out.proved_basic += 1;
            }
            continue;
        }
        let (mut st, mut fuel, mut is_halted) = (init, 65_536u64, false);
        for _ in 0..32 {
            if step_region_bounded(&ir, &mut st, &mut fuel, 2048).is_err() { break; }
            if st[0].is_zero() { is_halted = true; break; }
        }
        if is_halted { out.halted += 1; } else { out.open_cryptids.push(pid_u); }
    }
    out
}
