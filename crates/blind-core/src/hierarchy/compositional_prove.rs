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
    let cs: Option<Vec<i64>> = a
        .coeffs
        .iter()
        .zip(&b.coeffs)
        .map(|(&x, &y)| x.checked_add(y))
        .collect();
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
    Some(ItsLinIneq::new(
        e.coeffs.clone(),
        bound.checked_sub(e.constant)?,
    ))
}

fn lin_nonneg(e: &ItsLinExpr) -> bool {
    e.constant >= 0 && e.coeffs.iter().all(|&c| c >= 0)
}

fn lin_pos(e: &ItsLinExpr) -> bool {
    e.constant >= 1 && e.coeffs.iter().all(|&c| c >= 0)
}

fn sub_slot_exact(
    e: &ItsLinExpr,
    w: usize,
    d: i64,
    total_sub_rem: &ItsLinExpr,
) -> Option<ItsLinExpr> {
    let cq = e.coeffs[w];
    if cq % d != 0 {
        return None;
    }
    let base = ItsLinExpr::new(e.coeffs[..w].to_vec(), e.constant);
    if cq == 0 {
        Some(base)
    } else {
        lin_add(&base, &lin_scale(total_sub_rem, cq / d)?)
    }
}

fn sub_slot_affine(e: &ItsLinExpr, w: usize, q_expr: &ItsLinExpr) -> Option<ItsLinExpr> {
    let cq = e.coeffs[w];
    let base = ItsLinExpr::new(e.coeffs[..w].to_vec(), e.constant);
    if cq == 0 {
        Some(base)
    } else {
        lin_add(&base, &lin_scale(q_expr, cq)?)
    }
}

fn resize_expr(e: &ItsLinExpr, dim: usize) -> ItsLinExpr {
    let mut c = e.coeffs.clone();
    c.resize(dim, 0);
    ItsLinExpr::new(c, e.constant)
}

fn resize_conj(c: &ItsConjunction, dim: usize) -> ItsConjunction {
    ItsConjunction {
        ineqs: c
            .ineqs
            .iter()
            .map(|iq| {
                let mut v = iq.coeffs.clone();
                v.resize(dim, 0);
                ItsLinIneq::new(v, iq.rhs)
            })
            .collect(),
        mods: c
            .mods
            .iter()
            .map(|mg| {
                let mut v = mg.coeffs.clone();
                v.resize(dim, 0);
                ItsModGuard::new(v, mg.modulus, mg.residue)
            })
            .collect(),
    }
}

// ---- Universal call body static analyzers ----

mod verify;
pub(crate) use verify::{
    body_is_noop_under_zeros, compute_body_must_zero, extract_flat_call_ops, ops_write_var,
    verify_affine_drain_body, verify_call_summary_static, verify_divmod_body,
};
use verify::{propagate_must_zero_flat, sym_exec_flat_ops, BodyBranch};

mod lower;
pub(crate) use lower::lower_region_pass_to_its;

fn infer_call_candidates(
    region: &RegionIr,
    idx: usize,
    anchor: &[i64],
    pre_zero: &[bool],
) -> Vec<CallSummaryKind> {
    let RegionItem::CallNode {
        timer,
        guard,
        counter,
        child,
        local_to_parent,
    } = &region.items[idx]
    else {
        return Vec::new();
    };
    let (tu, gu, cu) = (
        *timer as usize,
        guard.map(|g| g as usize),
        counter.map(|c| c as usize),
    );
    let mut cands = Vec::new();
    if pre_zero[tu] {
        cands.push(CallSummaryKind::DeadCall {
            reason: DeadCallReason::TimerZero,
        });
    }
    if let Some(g) = gu.filter(|&g| pre_zero[g]) {
        cands.push(CallSummaryKind::DeadCall {
            reason: DeadCallReason::GuardZero { guard_var: g },
        });
    }
    if let Some(ops) = extract_flat_call_ops(
        region.width,
        *timer,
        *guard,
        *counter,
        child,
        local_to_parent,
    ) {
        let mz = compute_body_must_zero(&ops, region.width);
        if gu.is_none_or(|g| !ops_write_var(&ops, g)) && body_is_noop_under_zeros(&ops, &mz) {
            cands.push(CallSummaryKind::SingleStepCall {
                mode: SingleStepMode::IdempotentBody,
            });
        }
        if let Some(g) = gu.filter(|&g| mz[g]) {
            cands.push(CallSummaryKind::SingleStepCall {
                mode: SingleStepMode::GuardClearedInOne { guard_var: g },
            });
        }
        if let Some(aff) = infer_affine_drain(&ops, region.width, tu, gu, cu, anchor) {
            cands.push(CallSummaryKind::AffineDrainCall(aff));
        }
        if let Some(dm) = infer_divmod(&ops, region.width, tu, gu, cu, anchor) {
            cands.push(CallSummaryKind::DivModCall(dm));
        }
    }
    if !pre_zero[tu] && anchor[tu] == 0 {
        cands.push(CallSummaryKind::DeadCall {
            reason: DeadCallReason::TimerZero,
        });
    }
    if let Some(g) = gu.filter(|&g| !pre_zero[g] && anchor[g] == 0) {
        cands.push(CallSummaryKind::DeadCall {
            reason: DeadCallReason::GuardZero { guard_var: g },
        });
    }
    cands
}

fn infer_affine_drain(
    ops: &[CompactOp],
    width: usize,
    timer: usize,
    guard: Option<usize>,
    counter: Option<usize>,
    anchor: &[i64],
) -> Option<AffineDrainSummary> {
    let mut touched = vec![false; width];
    for op in ops {
        for &v in op
            .src_slice()
            .iter()
            .chain(op.guard_slice())
            .chain(op.target_slice())
        {
            touched[v as usize] = true;
        }
    }
    let mut probe: Vec<Nat> = anchor
        .iter()
        .map(|&v| Nat::from_u64(v.max(0) as u64))
        .collect();
    if let Some(g) = guard {
        if probe[g] < Nat::from_u64(2) {
            probe[g] = Nat::from_u64(2);
        }
    }
    let before = probe.clone();
    crate::literal::step_ops_nat(ops, &mut probe);
    let (mut fixed_vars, mut deltas) = (Vec::new(), Vec::new());
    for v in 0..width {
        if !touched[v] || v == timer || counter == Some(v) {
            continue;
        }
        if probe[v] == before[v] {
            if guard != Some(v) && ops_write_var(ops, v) {
                fixed_vars.push((v, anchor[v]));
            }
        } else {
            let d = (probe[v].to_u64()? as i64).checked_sub(before[v].to_u64()? as i64)?;
            if (Some(v) == guard && d != -1) || (Some(v) != guard && d < 0) {
                return None;
            }
            deltas.push((v, d));
        }
    }
    if deltas.is_empty() {
        return None;
    }
    let mut aff = AffineDrainSummary {
        fixed_vars,
        deltas,
        drain_step: 1,
    };
    if !verify_affine_drain_body(ops, width, timer, guard, counter, &aff) {
        aff.fixed_vars = (0..width)
            .filter(|&v| {
                touched[v]
                    && v != timer
                    && counter != Some(v)
                    && guard != Some(v)
                    && probe[v] == before[v]
            })
            .map(|v| (v, anchor[v]))
            .collect();
        if !verify_affine_drain_body(ops, width, timer, guard, counter, &aff) {
            return None;
        }
    }
    let mut i = 0;
    while i < aff.fixed_vars.len() {
        let rm = aff.fixed_vars.remove(i);
        if !verify_affine_drain_body(ops, width, timer, guard, counter, &aff) {
            aff.fixed_vars.insert(i, rm);
            i += 1;
        }
    }
    Some(aff)
}

fn infer_divmod(
    ops: &[CompactOp],
    width: usize,
    timer: usize,
    guard: Option<usize>,
    counter: Option<usize>,
    anchor: &[i64],
) -> Option<DivModSummary> {
    if guard.is_some_and(|g| ops_write_var(ops, g)) {
        return None;
    }
    let touched: Vec<usize> = (0..width)
        .filter(|&v| {
            v != timer
                && counter != Some(v)
                && ops.iter().any(|op| {
                    op.src_slice().contains(&(v as u32))
                        || op.guard_slice().contains(&(v as u32))
                        || op.target_slice().contains(&(v as u32))
                })
        })
        .collect();
    if !(3..=8).contains(&touched.len()) {
        return None;
    }
    let q_cands: Vec<usize> = touched
        .iter()
        .copied()
        .filter(|&v| {
            ops.iter().any(|op| op.target_slice().contains(&(v as u32)))
                && !ops.iter().any(|op| op.src_slice().contains(&(v as u32)))
        })
        .collect();
    for &q in &q_cands {
        for &r in &touched {
            if r == q {
                continue;
            }
            for &s in &touched {
                if s == q || s == r {
                    continue;
                }
                let sum = anchor[r].saturating_add(anchor[s]);
                if sum < 1 || sum + 1 > MAX_DIVMOD_DIVISOR as i64 {
                    continue;
                }
                let fixed_vars = touched
                    .iter()
                    .copied()
                    .filter(|&v| v != q && v != r && v != s && guard != Some(v))
                    .map(|v| (v, anchor[v]))
                    .collect();
                let mut dm = DivModSummary {
                    divisor: (sum + 1) as u64,
                    quotient_var: q,
                    remainder_var: r,
                    complement_var: s,
                    fixed_vars,
                    extra_deltas: Vec::new(),
                };
                if verify_divmod_body(ops, width, timer, guard, counter, &dm) {
                    let mut i = 0;
                    while i < dm.fixed_vars.len() {
                        let rm = dm.fixed_vars.remove(i);
                        if !verify_divmod_body(ops, width, timer, guard, counter, &dm) {
                            dm.fixed_vars.insert(i, rm);
                            i += 1;
                        }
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
pub fn try_prove_compositional_hier(
    region: &RegionIr,
    initial: &[Nat],
    stop_var: usize,
) -> Option<HierItsSummaryCert> {
    if !region.has_calls
        || region.width == 0
        || initial.len() != region.width
        || stop_var >= region.width
        || initial[stop_var].is_zero()
    {
        return None;
    }
    let init_bits = initial.iter().map(Nat::bit_len).max().unwrap_or(0);
    if init_bits > 60 {
        return None;
    }
    let (bit_cap, mut fuel) = (
        init_bits.saturating_add(QUICK_HALT_BIT_HEADROOM),
        QUICK_HALT_FUEL,
    );
    let mut prefix_states = vec![initial.to_vec()];
    let mut st = initial.to_vec();
    for _ in 0..QUICK_HALT_PROBE_STEPS {
        if step_region_bounded(region, &mut st, &mut fuel, bit_cap).is_err() {
            break;
        }
        if st[stop_var].is_zero() {
            return None;
        }
        prefix_states.push(st.clone());
    }
    let n_calls = region
        .items
        .iter()
        .filter(|it| matches!(it, RegionItem::CallNode { .. }))
        .count();
    if n_calls == 0 || n_calls > 4 {
        return None;
    }

    let max_pfx = prefix_states.len().saturating_sub(1).min(2);
    for (prefix_steps, anchor_nat) in prefix_states.iter().enumerate().take(max_pfx + 1) {
        let Some(anchor_i64) = anchor_nat
            .iter()
            .map(|v| v.to_u64().and_then(|u| i64::try_from(u).ok()))
            .collect::<Option<Vec<_>>>()
        else {
            continue;
        };
        let (mut z, mut per_call, mut ok) = (vec![false; region.width], Vec::new(), true);
        for (idx, item) in region.items.iter().enumerate() {
            match item {
                RegionItem::FlatBlock(ops) => propagate_must_zero_flat(ops, &mut z),
                RegionItem::CallNode { .. } => {
                    let cands = infer_call_candidates(region, idx, &anchor_i64, &z);
                    if cands.is_empty() {
                        ok = false;
                        break;
                    }
                    if !matches!(cands[0], CallSummaryKind::DeadCall { .. }) {
                        z.fill(false);
                    }
                    per_call.push((idx, cands));
                }
            }
        }
        if !ok {
            continue;
        }
        let mut combos: Vec<Vec<CallSummaryEntry>> = vec![Vec::new()];
        for (idx, cands) in per_call {
            let mut next = Vec::new();
            'outer: for base in &combos {
                for cand in &cands {
                    let mut c = base.clone();
                    c.push(CallSummaryEntry {
                        item_index: idx,
                        summary: cand.clone(),
                    });
                    next.push(c);
                    if next.len() >= 16 {
                        break 'outer;
                    }
                }
            }
            combos = next;
        }
        for call_summaries in combos {
            let Some(lowered) =
                lower_region_pass_to_its(region, &anchor_i64, stop_var, &call_summaries)
            else {
                continue;
            };
            let spec = ItsSpec {
                vars: lowered.its.vars.clone(),
                init: lowered.its.init.clone(),
                rules: lowered.its.rules.clone(),
                query: lowered.query.clone(),
            };
            let Ok(report) = verify_its_report(&spec, false, false) else {
                continue;
            };
            let ItsVerdict::Safe { cert: its_cert } = report.verdict else {
                continue;
            };
            if lowered.uses_convex_divmod
                && !matches!(
                    its_cert,
                    ItsCert::Octagon { .. } | ItsCert::FarkasPolyhedron { .. }
                )
            {
                continue;
            }
            let cert = HierItsSummaryCert {
                stop_var,
                prefix_steps,
                call_summaries,
                its_cert,
            };
            if verify_hier_its_cert(region, initial, stop_var, &cert).is_ok() {
                return Some(cert);
            }
        }
    }
    None
}

/// Independent, zero-float micro-verifier for `HierItsSummaryCert`.
pub fn verify_hier_its_cert(
    region: &RegionIr,
    initial: &[Nat],
    stop_var: usize,
    cert: &HierItsSummaryCert,
) -> Result<(), ProofError> {
    if !region.has_calls
        || region.width == 0
        || initial.len() != region.width
        || stop_var >= region.width
        || cert.stop_var != stop_var
        || cert.prefix_steps > MAX_HIER_ITS_PREFIX
    {
        return Err(ProofError::InvalidHierarchicalItsCertificate);
    }
    if initial[stop_var].is_zero() {
        return Err(ProofError::InitialZero);
    }
    if !matches!(
        cert.its_cert,
        ItsCert::Octagon { .. }
            | ItsCert::FarkasPolyhedron { .. }
            | ItsCert::ModularInvariant { .. }
    ) {
        return Err(ProofError::InvalidHierarchicalItsCertificate);
    }
    let expected: Vec<usize> = region
        .items
        .iter()
        .enumerate()
        .filter_map(|(i, it)| matches!(it, RegionItem::CallNode { .. }).then_some(i))
        .collect();
    if expected.is_empty() || cert.call_summaries.len() != expected.len() {
        return Err(ProofError::InvalidHierarchicalItsCertificate);
    }
    for (entry, &exp_idx) in cert.call_summaries.iter().zip(&expected) {
        if entry.item_index != exp_idx
            || !verify_call_summary_static(region, exp_idx, &entry.summary)
        {
            return Err(ProofError::InvalidHierarchicalItsCertificate);
        }
    }
    let bit_cap = initial
        .iter()
        .map(Nat::bit_len)
        .max()
        .unwrap_or(0)
        .saturating_add(16_384);
    let mut fuel = 262_144u64;
    let anchor_nat = advance_checked(
        region,
        initial,
        cert.prefix_steps,
        stop_var,
        &mut fuel,
        bit_cap,
    )
    .map_err(|()| ProofError::InvalidHierarchicalItsCertificate)?;
    let anchor_i64: Vec<i64> = anchor_nat
        .iter()
        .map(|v| v.to_u64().and_then(|u| i64::try_from(u).ok()))
        .collect::<Option<_>>()
        .ok_or(ProofError::InvalidHierarchicalItsCertificate)?;
    let lowered = lower_region_pass_to_its(region, &anchor_i64, stop_var, &cert.call_summaries)
        .ok_or(ProofError::InvalidHierarchicalItsCertificate)?;
    if lowered.uses_convex_divmod
        && !matches!(
            cert.its_cert,
            ItsCert::Octagon { .. } | ItsCert::FarkasPolyhedron { .. }
        )
    {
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
    let seed = if sample_init.is_empty() {
        &FALLBACK[..]
    } else {
        sample_init
    };
    let lim = Limits::default();
    let mut out = Depth1CensusSummary {
        start_pid: start,
        scanned_pids: count,
        total_hier: 0,
        halted: 0,
        proved_basic: 0,
        proved_compositional_its: 0,
        open_cryptids: Vec::new(),
    };
    for offset in 0..count {
        let pid_u = start.saturating_add(offset);
        let pid = Nat::from_u64(pid_u);
        let Ok(tree) = decode(&pid, &lim, None) else {
            continue;
        };
        let Ok(ir) = lower_tree(&tree) else {
            continue;
        };
        if !ir.has_calls {
            continue;
        }
        out.total_hier += 1;
        let init: Vec<Nat> = (0..ir.width)
            .map(|i| Nat::from_u64(seed[i % seed.len()]))
            .collect();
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
            if step_region_bounded(&ir, &mut st, &mut fuel, 2048).is_err() {
                break;
            }
            if st[0].is_zero() {
                is_halted = true;
                break;
            }
        }
        if is_halted {
            out.halted += 1;
        } else {
            out.open_cryptids.push(pid_u);
        }
    }
    out
}
