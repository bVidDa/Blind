//! Axiom 15 (`ModularEpochReturn`): general zero-float modular epoch-doubling / return-map
//! non-termination certificates, independent 2-parameter symbolic micro-verifier, and exact
//! `O(log T)` epoch-jumping evaluator.
//!
//! After `prefix_steps` (`0..=64`) literal passes, the trajectory enters a closed finite mode
//! graph `0..R` (`1..=32`) parameterized by `q >= q_min >= 1`:
//! - Entry: `E(rho, q) = a[rho] * q + b[rho]` in `Nat^width`.
//! - Sweep: `sweep_len(q) = sweep_a * q + sweep_b >= 0` passes of constant `sweep_delta`.
//! - Bounce: `bounce_len` (`1..=4`) passes mapping `B(rho, q) = E(rho, q) + sweep_len(q)*delta`
//!   identically to `E(next_mode, next_q_alpha * q + next_q_beta)` with `next_q(q_min) >= q_min`.

use blind_bigint::{BitBudget, Nat, SignedInt};
use blind_ir::CompactOp;
use serde::Serialize;

use crate::l0::periodic_stride::{DeltaBranch, StrideOpChoice};
use crate::literal::{check_state_budget, step_ops_nat};
use crate::proof_cert::ProofError;
use crate::types::{EvalError, EvalResult, StopResult};

pub const MAX_EPOCH_WIDTH: usize = 16;
pub const MAX_EPOCH_OPS: usize = 24;
pub const MAX_EPOCH_PREFIX: usize = 64;
pub const MAX_EPOCH_MODES: usize = 32;
pub const MAX_EPOCH_BOUNCE: usize = 4;

const DETECT_SIM_STEPS: usize = 512;
const DETECT_BIT_HEADROOM: u64 = 512;
const VERIFY_BIT_HEADROOM: u64 = 16_384;
const MAX_EPOCH_JUMPS: usize = 100_000;

const INVALID_EPOCH_ERR: ProofError = ProofError::InvalidModularEpochCertificate;

/// One symbolic mode `rho` in a verified `ModularEpochReturn` automaton.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct EpochMode {
    pub a: Vec<String>,
    pub b: Vec<String>,
    pub sweep_a: u64,
    pub sweep_b: i64,
    pub sweep_delta: Vec<String>,
    pub sweep_choices: Vec<StrideOpChoice>,
    pub bounce_len: usize,
    pub bounce_choices: Vec<Vec<StrideOpChoice>>,
    pub next_mode: usize,
    pub next_q_alpha: u64,
    pub next_q_beta: i64,
}

/// Complete, serializable, independently micro-verifiable Axiom 15 certificate.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ModularEpochCert {
    pub stop_var: usize,
    pub prefix_steps: usize,
    pub init_mode: usize,
    pub init_q: String,
    pub q_min: u64,
    pub modes: Vec<EpochMode>,
}

#[derive(Clone, Debug)]
pub(crate) struct ParsedMode {
    pub a: Vec<SignedInt>,
    pub b: Vec<SignedInt>,
    pub sweep_delta: Vec<SignedInt>,
}

/// Exact affine form `u * q + v * j + c` (1-parameter bounce uses `v = 0`).
#[derive(Clone, Debug, PartialEq, Eq)]
struct Aff { u: SignedInt, v: SignedInt, c: SignedInt }

#[derive(Clone, Copy)]
enum Domain<'a> {
    AllQ(&'a SignedInt),
    Sweep { q_act: &'a SignedInt, sa: &'a SignedInt, sb: &'a SignedInt },
}

#[inline]
fn s_u64(v: u64) -> SignedInt { SignedInt::from_i128(i128::from(v)) }

#[inline]
fn signed_bit_len(v: &SignedInt) -> u64 {
    let n = if v.is_negative() { v.neg_ref().to_nat() } else { v.to_nat() };
    n.map_or(u64::MAX, |x| x.bit_len())
}

#[inline]
fn ops_in_bounds(ops: &[CompactOp], width: usize) -> bool {
    ops.iter().all(|op| {
        op.src_slice().iter().all(|&v| (v as usize) < width)
            && op.guard_slice().iter().all(|&g| (g as usize) < width)
            && op.target_slice().iter().all(|&t| (t as usize) < width)
    })
}

/// Parse a canonical decimal `Nat` (rejecting empty strings, signs, leading zeros, or huge values).
pub(crate) fn parse_canonical_nat(s: &str, bit_cap: u64) -> Option<Nat> {
    if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) { return None; }
    let n = Nat::from_decimal_str(s).ok()?;
    (n.to_decimal_string() == s && n.bit_len() <= bit_cap).then_some(n)
}

/// Parse a canonical decimal `SignedInt` (rejecting `"-0"`, `"+1"`, leading zeros, or huge values).
pub(crate) fn parse_canonical_signed(s: &str, bit_cap: u64) -> Option<SignedInt> {
    if let Some(rest) = s.strip_prefix('-') {
        let n = parse_canonical_nat(rest, bit_cap)?;
        (!n.is_zero()).then(|| SignedInt::from_nat(&n).neg_ref())
    } else {
        Some(SignedInt::from_nat(&parse_canonical_nat(s, bit_cap)?))
    }
}

pub(crate) fn parse_mode(mode: &EpochMode, width: usize, bit_cap: u64) -> Option<ParsedMode> {
    let pv = |xs: &[String]| -> Option<Vec<SignedInt>> {
        (xs.len() == width).then(|| xs.iter().map(|s| parse_canonical_signed(s, bit_cap)).collect())?
    };
    Some(ParsedMode { a: pv(&mode.a)?, b: pv(&mode.b)?, sweep_delta: pv(&mode.sweep_delta)? })
}

impl Aff {
    const ZERO: Self = Self { u: SignedInt::ZERO, v: SignedInt::ZERO, c: SignedInt::ZERO };
    fn new1(u: SignedInt, c: SignedInt) -> Self { Self { u, v: SignedInt::ZERO, c } }
    fn add_ref(&self, r: &Self) -> Self { Self { u: self.u.add_ref(&r.u), v: self.v.add_ref(&r.v), c: self.c.add_ref(&r.c) } }
    fn sub_ref(&self, r: &Self) -> Self { Self { u: self.u.sub_ref(&r.u), v: self.v.sub_ref(&r.v), c: self.c.sub_ref(&r.c) } }
    fn is_zero(&self) -> bool { self.u.is_zero() && self.v.is_zero() && self.c.is_zero() }
    /// Exact endpoint check: `u*q + v*j + c >= bound` across `dom`.
    fn ge_on(&self, bound: i64, dom: Domain<'_>) -> bool {
        let bnd = SignedInt::from_i64(bound);
        match dom {
            Domain::AllQ(qm) => !self.u.is_negative() && self.u.mul_ref(qm).add_ref(&self.c) >= bnd,
            Domain::Sweep { q_act, sa, sb } => {
                if self.u.is_negative() || self.u.mul_ref(q_act).add_ref(&self.c) < bnd { return false; }
                let u_end = self.u.add_ref(&self.v.mul_ref(sa));
                let c_end = self.c.add_ref(&self.v.mul_ref(&sb.sub_ref(&SignedInt::ONE)));
                !u_end.is_negative() && u_end.mul_ref(q_act).add_ref(&c_end) >= bnd
            }
        }
    }
}

fn apply_linear(op: &CompactOp, st: &mut [Aff]) {
    let amt = core::mem::replace(&mut st[op.sources[0] as usize], Aff::ZERO);
    for &t in op.target_slice() { st[t as usize] = st[t as usize].add_ref(&amt); }
}

fn apply_delta(op: &CompactOp, branch: DeltaBranch, st: &mut [Aff]) {
    let (u, v) = (op.sources[0] as usize, op.sources[1] as usize);
    let (sm, bg) = if branch == DeltaBranch::LeftLeRight { (u, v) } else { (v, u) };
    let amt = core::mem::replace(&mut st[sm], Aff::ZERO);
    st[bg] = st[bg].sub_ref(&amt);
    for &t in op.target_slice() { st[t as usize] = st[t as usize].add_ref(&amt); }
}

fn verify_sym_pass(ops: &[CompactOp], st: &mut [Aff], choices: &[StrideOpChoice], dom: Domain<'_>) -> bool {
    for (op, &choice) in ops.iter().zip(choices) {
        match choice {
            StrideOpChoice::GuardZero { guard_idx } => {
                if guard_idx >= op.nguard as usize || !st[op.guard_slice()[guard_idx] as usize].is_zero() { return false; }
            }
            StrideOpChoice::FireLinear => {
                if (op.is_delta() && op.sources[0] != op.sources[1]) || !op.guard_slice().iter().all(|&g| st[g as usize].ge_on(1, dom)) {
                    return false;
                }
                apply_linear(op, st);
            }
            StrideOpChoice::FireDelta(br) => {
                if !op.is_delta() || op.sources[0] == op.sources[1] || !op.guard_slice().iter().all(|&g| st[g as usize].ge_on(1, dom)) {
                    return false;
                }
                let (u, v) = (op.sources[0] as usize, op.sources[1] as usize);
                let (sm, bg) = if br == DeltaBranch::LeftLeRight { (u, v) } else { (v, u) };
                if !st[bg].sub_ref(&st[sm]).ge_on(0, dom) { return false; }
                apply_delta(op, br, st);
            }
        }
    }
    true
}

fn synth_sym_pass(ops: &[CompactOp], st: &mut [Aff], dom: Domain<'_>, sv_opt: Option<usize>) -> Option<Vec<StrideOpChoice>> {
    if sv_opt.is_some_and(|sv| !st[sv].ge_on(1, dom)) { return None; }
    let mut choices = Vec::with_capacity(ops.len());
    for op in ops {
        if let Some((gi, _)) = op.guard_slice().iter().enumerate().find(|&(_, &g)| st[g as usize].is_zero()) {
            choices.push(StrideOpChoice::GuardZero { guard_idx: gi });
            continue;
        }
        if !op.guard_slice().iter().all(|&g| st[g as usize].ge_on(1, dom)) { return None; }
        if !op.is_delta() || op.sources[0] == op.sources[1] {
            apply_linear(op, st);
            choices.push(StrideOpChoice::FireLinear);
        } else {
            let (u, v) = (op.sources[0] as usize, op.sources[1] as usize);
            let br = if st[v].sub_ref(&st[u]).ge_on(0, dom) { DeltaBranch::LeftLeRight }
                else if st[u].sub_ref(&st[v]).ge_on(0, dom) { DeltaBranch::RightLeLeft }
                else { return None };
            apply_delta(op, br, st);
            choices.push(StrideOpChoice::FireDelta(br));
        }
    }
    Some(choices)
}

/// Trace exact 1-parameter bounce pass-boundary states `(u_k, c_k)` (`k = 0..=bounce_len`)
/// for a verified mode (shared with `modular_epoch_export`).
#[allow(clippy::type_complexity)]
pub(crate) fn trace_bounce_boundaries(
    ops: &[CompactOp],
    width: usize,
    mode: &EpochMode,
    pm: &ParsedMode,
) -> Option<Vec<Vec<(SignedInt, SignedInt)>>> {
    if width == 0 || !ops_in_bounds(ops, width) || mode.bounce_choices.len() != mode.bounce_len {
        return None;
    }
    let (sa, sb) = (s_u64(mode.sweep_a), SignedInt::from_i64(mode.sweep_b));
    let mut st: Vec<Aff> = (0..width)
        .map(|w| Aff::new1(pm.a[w].add_ref(&sa.mul_ref(&pm.sweep_delta[w])), pm.b[w].add_ref(&sb.mul_ref(&pm.sweep_delta[w]))))
        .collect();
    let mut out = Vec::with_capacity(mode.bounce_len + 1);
    out.push(st.iter().map(|f| (f.u.clone(), f.c.clone())).collect());
    for pc in &mode.bounce_choices {
        if pc.len() != ops.len() {
            return None;
        }
        for (op, &ch) in ops.iter().zip(pc) {
            match ch {
                StrideOpChoice::GuardZero { .. } => {}
                StrideOpChoice::FireLinear => apply_linear(op, &mut st),
                StrideOpChoice::FireDelta(br) => apply_delta(op, br, &mut st),
            }
        }
        out.push(st.iter().map(|f| (f.u.clone(), f.c.clone())).collect());
    }
    Some(out)
}

fn verify_modular_epoch_cert_inner(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    sv_opt: Option<usize>,
    cert: &ModularEpochCert,
) -> Result<(Nat, Vec<ParsedMode>), ProofError> {
    if width == 0 || initial.len() != width || sv_opt.is_some_and(|sv| sv >= width) {
        return Err(ProofError::DimensionMismatch);
    }
    if sv_opt.is_some_and(|sv| initial[sv].is_zero()) {
        return Err(ProofError::InitialZero);
    }
    if sv_opt.is_some_and(|sv| cert.stop_var != sv)
        || cert.stop_var >= width
        || width > MAX_EPOCH_WIDTH
        || ops.is_empty()
        || ops.len() > MAX_EPOCH_OPS
        || !ops_in_bounds(ops, width)
        || cert.prefix_steps > MAX_EPOCH_PREFIX
        || cert.modes.is_empty()
        || cert.modes.len() > MAX_EPOCH_MODES
        || cert.init_mode >= cert.modes.len()
        || cert.q_min == 0
    {
        return Err(INVALID_EPOCH_ERR);
    }

    let bit_cap = initial.iter().map(Nat::bit_len).max().unwrap_or(0).saturating_add(VERIFY_BIT_HEADROOM);
    let init_q = parse_canonical_nat(&cert.init_q, bit_cap).ok_or(INVALID_EPOCH_ERR)?;
    if init_q < Nat::from_u64(cert.q_min) {
        return Err(INVALID_EPOCH_ERR);
    }
    let mut parsed = Vec::with_capacity(cert.modes.len());
    for mode in &cert.modes {
        if mode.bounce_len == 0
            || mode.bounce_len > MAX_EPOCH_BOUNCE
            || mode.sweep_choices.len() != ops.len()
            || mode.bounce_choices.len() != mode.bounce_len
            || mode.bounce_choices.iter().any(|p| p.len() != ops.len())
            || mode.next_mode >= cert.modes.len()
            || mode.next_q_alpha == 0
        {
            return Err(INVALID_EPOCH_ERR);
        }
        parsed.push(parse_mode(mode, width, bit_cap).ok_or(INVALID_EPOCH_ERR)?);
    }

    // 1. Literal prefix verification: x[sv] > 0 on 0..=prefix_steps and T^{prefix}(init) == E(init_mode, init_q).
    let mut st = initial.to_vec();
    for _ in 0..cert.prefix_steps {
        step_ops_nat(ops, &mut st);
        if sv_opt.is_some_and(|sv| st[sv].is_zero()) || st.iter().any(|v| v.bit_len() > bit_cap) {
            return Err(INVALID_EPOCH_ERR);
        }
    }
    let (init_q_s, init_pm) = (SignedInt::from_nat(&init_q), &parsed[cert.init_mode]);
    for (w, st_w) in st.iter().enumerate() {
        if init_pm.a[w].mul_ref(&init_q_s).add_ref(&init_pm.b[w]) != SignedInt::from_nat(st_w) {
            return Err(INVALID_EPOCH_ERR);
        }
    }

    let q_min_s = s_u64(cert.q_min);
    let q_min_p1 = q_min_s.add_ref(&SignedInt::ONE);
    let dom1 = Domain::AllQ(&q_min_s);

    // 2. Per-mode exact 2-parameter sweep & 1-parameter bounce verification.
    for (mode, pm) in cert.modes.iter().zip(&parsed) {
        let (sa, sb) = (s_u64(mode.sweep_a), SignedInt::from_i64(mode.sweep_b));
        let (alpha, beta) = (s_u64(mode.next_q_alpha), SignedInt::from_i64(mode.next_q_beta));

        for w in 0..width {
            if !Aff::new1(pm.a[w].clone(), pm.b[w].clone()).ge_on(0, dom1) {
                return Err(INVALID_EPOCH_ERR);
            }
        }
        let sweep_at_min = sa.mul_ref(&q_min_s).add_ref(&sb);
        if sweep_at_min.is_negative()
            || !sweep_at_min.add_ref(&s_u64(mode.bounce_len as u64)).is_positive()
            || alpha.mul_ref(&q_min_s).add_ref(&beta) < q_min_s
        {
            return Err(INVALID_EPOCH_ERR);
        }

        if mode.sweep_a > 0 || mode.sweep_b > 0 {
            let q_act = if sweep_at_min.is_positive() { &q_min_s } else { &q_min_p1 };
            let dom2 = Domain::Sweep { q_act, sa: &sa, sb: &sb };
            let mut st2: Vec<Aff> = (0..width)
                .map(|w| Aff { u: pm.a[w].clone(), v: pm.sweep_delta[w].clone(), c: pm.b[w].clone() })
                .collect();
            if st2.iter().any(|f| !f.ge_on(0, dom2))
                || sv_opt.is_some_and(|sv| !st2[sv].ge_on(1, dom2))
                || !verify_sym_pass(ops, &mut st2, &mode.sweep_choices, dom2)
            {
                return Err(INVALID_EPOCH_ERR);
            }
            for (w, out_w) in st2.iter().enumerate() {
                if out_w.u != pm.a[w]
                    || out_w.v != pm.sweep_delta[w]
                    || out_w.c != pm.b[w].add_ref(&pm.sweep_delta[w])
                {
                    return Err(INVALID_EPOCH_ERR);
                }
            }
        }

        let mut st1: Vec<Aff> = (0..width)
            .map(|w| Aff::new1(pm.a[w].add_ref(&sa.mul_ref(&pm.sweep_delta[w])), pm.b[w].add_ref(&sb.mul_ref(&pm.sweep_delta[w]))))
            .collect();
        if st1.iter().any(|f| !f.ge_on(0, dom1)) {
            return Err(INVALID_EPOCH_ERR);
        }
        for pc in &mode.bounce_choices {
            if sv_opt.is_some_and(|sv| !st1[sv].ge_on(1, dom1)) || !verify_sym_pass(ops, &mut st1, pc, dom1) {
                return Err(INVALID_EPOCH_ERR);
            }
        }
        let next_pm = &parsed[mode.next_mode];
        for (w, out_w) in st1.iter().enumerate() {
            if out_w.u != next_pm.a[w].mul_ref(&alpha)
                || out_w.c != next_pm.a[w].mul_ref(&beta).add_ref(&next_pm.b[w])
            {
                return Err(INVALID_EPOCH_ERR);
            }
        }
    }
    Ok((init_q, parsed))
}

/// Completely independent exact algebraic micro-verifier for `ModularEpochCert` (Axiom 15).
pub fn verify_modular_epoch_cert(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    stop_var: usize,
    cert: &ModularEpochCert,
) -> Result<(), ProofError> {
    verify_modular_epoch_cert_inner(ops, width, initial, Some(stop_var), cert).map(|_| ())
}

// --- General Symbolic Mode-Graph Discovery ---

#[allow(clippy::too_many_arguments)]
fn synthesize_sweep_pass(
    ops: &[CompactOp], width: usize, a: &[SignedInt], b: &[SignedInt], delta: &[SignedInt],
    sweep_a: u64, sweep_b: i64, q_min: u64, sv_opt: Option<usize>,
) -> Option<Vec<StrideOpChoice>> {
    let (q_min_s, sa, sb) = (s_u64(q_min), s_u64(sweep_a), SignedInt::from_i64(sweep_b));
    let sweep_at_min = sa.mul_ref(&q_min_s).add_ref(&sb);
    if sweep_at_min.is_negative() { return None; }
    let dom1 = Domain::AllQ(&q_min_s);
    for w in 0..width {
        let e_w = Aff::new1(a[w].clone(), b[w].clone());
        let b_w = Aff::new1(a[w].add_ref(&sa.mul_ref(&delta[w])), b[w].add_ref(&sb.mul_ref(&delta[w])));
        if !e_w.ge_on(0, dom1) || !b_w.ge_on(0, dom1) { return None; }
    }
    if sweep_a == 0 && sweep_b == 0 { return Some(vec![StrideOpChoice::FireLinear; ops.len()]); }
    let q_act = if sweep_at_min.is_positive() { q_min_s } else { q_min_s.add_ref(&SignedInt::ONE) };
    let dom2 = Domain::Sweep { q_act: &q_act, sa: &sa, sb: &sb };
    let mut st2: Vec<Aff> = (0..width).map(|w| Aff { u: a[w].clone(), v: delta[w].clone(), c: b[w].clone() }).collect();
    let choices = synth_sym_pass(ops, &mut st2, dom2, sv_opt)?;
    (0..width).all(|w| st2[w].u == a[w] && st2[w].v == delta[w] && st2[w].c == b[w].add_ref(&delta[w])).then_some(choices)
}

type ReturnFactor = (u64, Vec<(i64, Vec<SignedInt>)>);

fn factor_epoch_return(out: &[Aff], a: &[SignedInt], q_min: u64) -> Option<ReturnFactor> {
    let (mut alpha_opt, mut beta_max): (Option<u64>, Option<SignedInt>) = (None, None);
    for (w, f) in out.iter().enumerate() {
        if a[w].is_zero() {
            if !f.u.is_zero() { return None; }
        } else {
            let a_u64 = u64::try_from(a[w].to_nat()?.to_u128()?).ok()?;
            let alpha = u64::try_from(f.u.div_exact(a_u64)?.to_nat()?.to_u128()?).ok()?;
            if alpha == 0 || alpha_opt.is_some_and(|p| p != alpha) { return None; }
            alpha_opt = Some(alpha);
            let q = f.c.div_floor(&a[w]);
            beta_max = Some(beta_max.map_or(q.clone(), |p| p.min(q)));
        }
    }
    let (alpha, beta_max_i64) = (alpha_opt?, i64::try_from(beta_max?.to_bigint()).ok()?);
    let (q_min_s, alpha_s, mut cands) = (s_u64(q_min), s_u64(alpha), Vec::with_capacity(2));
    for shift in 0..=1i64 {
        let Some(beta) = beta_max_i64.checked_sub(shift) else { continue };
        let beta_s = SignedInt::from_i64(beta);
        if alpha_s.mul_ref(&q_min_s).add_ref(&beta_s) < q_min_s { continue; }
        let b_next: Vec<SignedInt> = out.iter().enumerate().map(|(w, f)| f.c.sub_ref(&a[w].mul_ref(&beta_s))).collect();
        if b_next.iter().enumerate().all(|(w, bw)| !a[w].mul_ref(&q_min_s).add_ref(bw).is_negative()) {
            cands.push((beta, b_next));
        }
    }
    (!cands.is_empty()).then_some((alpha, cands))
}

#[allow(clippy::too_many_arguments)]
fn close_mode_graph(
    ops: &[CompactOp], width: usize, a: &[SignedInt], b0: &[SignedInt],
    sweep_delta: &[SignedInt], q_min: u64, sv_opt: Option<usize>, bit_cap: u64,
) -> Option<Vec<EpochMode>> {
    let q_min_s = s_u64(q_min);
    let dom1 = Domain::AllQ(&q_min_s);
    let (mut keys, mut built, mut cursor) = (vec![b0.to_vec()], vec![None], 0usize);
    while cursor < keys.len() {
        let b_cur = keys[cursor].clone();
        if b_cur.iter().any(|v| signed_bit_len(v) > bit_cap) { return None; }
        let sweep_choices = synthesize_sweep_pass(ops, width, a, &b_cur, sweep_delta, 1, 0, q_min, sv_opt)?;
        let mut st1: Vec<Aff> = (0..width).map(|w| Aff::new1(a[w].add_ref(&sweep_delta[w]), b_cur[w].clone())).collect();
        let (mut bounce_choices, mut found) = (Vec::with_capacity(MAX_EPOCH_BOUNCE), None);
        for blen in 1..=MAX_EPOCH_BOUNCE {
            bounce_choices.push(synth_sym_pass(ops, &mut st1, dom1, sv_opt)?);
            if let Some((alpha, cands)) = factor_epoch_return(&st1, a, q_min) {
                if let Some((beta, b_next)) = cands.into_iter().find(|(_, bn)| {
                    synthesize_sweep_pass(ops, width, a, bn, sweep_delta, 1, 0, q_min, sv_opt).is_some()
                }) {
                    found = Some((blen, alpha, beta, b_next));
                    break;
                }
            }
        }
        let (bounce_len, next_q_alpha, next_q_beta, b_next) = found?;
        let next_mode = if let Some(pos) = keys.iter().position(|k| *k == b_next) { pos } else {
            if keys.len() >= MAX_EPOCH_MODES { return None; }
            keys.push(b_next);
            built.push(None);
            keys.len() - 1
        };
        built[cursor] = Some(EpochMode {
            a: a.iter().map(ToString::to_string).collect(),
            b: b_cur.iter().map(ToString::to_string).collect(),
            sweep_a: 1, sweep_b: 0,
            sweep_delta: sweep_delta.iter().map(ToString::to_string).collect(),
            sweep_choices, bounce_len, bounce_choices, next_mode, next_q_alpha, next_q_beta,
        });
        cursor += 1;
    }
    built.into_iter().collect()
}

fn discover_modular_epoch(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    sv_opt: Option<usize>,
) -> Option<(ModularEpochCert, Nat, Vec<ParsedMode>)> {
    if width == 0
        || width > MAX_EPOCH_WIDTH
        || initial.len() != width
        || ops.is_empty()
        || ops.len() > MAX_EPOCH_OPS
        || !ops_in_bounds(ops, width)
        || sv_opt.is_some_and(|sv| sv >= width || initial[sv].is_zero())
    {
        return None;
    }
    let bit_cap = initial.iter().map(Nat::bit_len).max().unwrap_or(0).saturating_add(DETECT_BIT_HEADROOM);
    let (mut traj, mut deltas, mut st) = (vec![initial.to_vec()], Vec::with_capacity(DETECT_SIM_STEPS), initial.to_vec());
    for _ in 0..DETECT_SIM_STEPS {
        let prev = st.clone();
        step_ops_nat(ops, &mut st);
        if sv_opt.is_some_and(|sv| st[sv].is_zero()) {
            return None;
        }
        if st.iter().any(|v| v.bit_len() > bit_cap) {
            break;
        }
        deltas.push(st.iter().zip(&prev).map(|(n, p)| SignedInt::from_nat(n).sub_ref(&SignedInt::from_nat(p))).collect::<Vec<_>>());
        traj.push(st.clone());
    }

    let mut sweep_deltas: Vec<Vec<SignedInt>> = Vec::new();
    let mut i = 0usize;
    while i < deltas.len() {
        let mut j = i + 1;
        while j < deltas.len() && deltas[j] == deltas[i] {
            j += 1;
        }
        if j - i >= 2 && deltas[i].iter().any(SignedInt::is_negative) && !sweep_deltas.contains(&deltas[i]) {
            sweep_deltas.push(deltas[i].clone());
            if sweep_deltas.len() >= 4 {
                break;
            }
        }
        i = j;
    }

    let stop_var = sv_opt.unwrap_or(0);
    for sweep_delta in &sweep_deltas {
        let a: Vec<SignedInt> = sweep_delta.iter().map(|d| if d.is_negative() { d.neg_ref() } else { SignedInt::ZERO }).collect();
        let max_t0 = MAX_EPOCH_PREFIX.min(deltas.len().saturating_sub(1));
        for t0 in 0..=max_t0 {
            if deltas[t0] != *sweep_delta || (t0 > 0 && deltas[t0 - 1] == *sweep_delta) {
                continue;
            }
            let q_obs = deltas[t0..].iter().take_while(|d| *d == sweep_delta).count() as u64;
            let q_floor = a.iter().enumerate().filter(|(_, aw)| aw.is_positive())
                .map(|(w, aw)| SignedInt::from_nat(&traj[t0][w]).div_floor(aw)).min();
            let mut q_cands = Vec::with_capacity(2);
            if q_obs >= 1 {
                q_cands.push(Nat::from_u64(q_obs));
            }
            if let Some(qf) = q_floor.and_then(|s| s.to_nat()) {
                if !qf.is_zero() && !q_cands.contains(&qf) {
                    q_cands.push(qf);
                }
            }
            for init_q in q_cands {
                let iq_s = SignedInt::from_nat(&init_q);
                let b0: Vec<SignedInt> = (0..width).map(|w| SignedInt::from_nat(&traj[t0][w]).sub_ref(&a[w].mul_ref(&iq_s))).collect();
                for q_min in [1u64, 2u64] {
                    if init_q < Nat::from_u64(q_min) {
                        continue;
                    }
                    let Some(modes) = close_mode_graph(ops, width, &a, &b0, sweep_delta, q_min, sv_opt, bit_cap) else {
                        continue;
                    };
                    let cert = ModularEpochCert {
                        stop_var,
                        prefix_steps: t0,
                        init_mode: 0,
                        init_q: init_q.to_decimal_string(),
                        q_min,
                        modes,
                    };
                    if let Ok((vq, parsed)) = verify_modular_epoch_cert_inner(ops, width, initial, sv_opt, &cert) {
                        return Some((cert, vq, parsed));
                    }
                }
            }
        }
    }
    None
}

/// Discover and independently micro-verify a `ModularEpochCert` proving `state[stop_var] > 0`
/// for all `t >= 0` (Axiom 15).
#[must_use]
pub fn try_prove_never_modular_epoch(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    stop_var: usize,
) -> Option<ModularEpochCert> {
    let (cert, _, _) = discover_modular_epoch(ops, width, initial, Some(stop_var))?;
    verify_modular_epoch_cert(ops, width, initial, stop_var, &cert).ok().map(|()| cert)
}

// --- Exact O(log T) Epoch-Jumping Evaluator ---

fn eval_nonneg_affine_budget(u: &SignedInt, c: &SignedInt, q: &Nat, budget: &BitBudget) -> Result<Nat, EvalError> {
    let u_nat = u.to_nat().ok_or_else(|| EvalError::InvalidInput("negative slope".into()))?;
    let uq = if u_nat.is_zero() { Nat::ZERO } else { q.checked_mul_budget(&u_nat, budget)? };
    let val = if c.is_negative() {
        uq.sub_checked(&c.neg_ref().to_nat().unwrap_or(Nat::ZERO))
            .ok_or_else(|| EvalError::InvalidInput("epoch underflow".into()))?
    } else {
        uq.add_ref(&c.to_nat().unwrap_or(Nat::ZERO))
    };
    budget.check_value_bits(val.bit_len())?;
    Ok(val)
}

fn eval_epoch_state_budget(pm: &ParsedMode, q: &Nat, j: &Nat, budget: &BitBudget) -> Result<Vec<Nat>, EvalError> {
    let mut out = Vec::with_capacity(pm.a.len());
    for w in 0..pm.a.len() {
        let base = eval_nonneg_affine_budget(&pm.a[w], &pm.b[w], q, budget)?;
        let val = if j.is_zero() || pm.sweep_delta[w].is_zero() {
            base
        } else if pm.sweep_delta[w].is_negative() {
            let sub = j.checked_mul_budget(&pm.sweep_delta[w].neg_ref().to_nat().unwrap_or(Nat::ZERO), budget)?;
            base.sub_checked(&sub).ok_or_else(|| EvalError::InvalidInput("sweep underflow".into()))?
        } else {
            base.add_ref(&j.checked_mul_budget(&pm.sweep_delta[w].to_nat().unwrap_or(Nat::ZERO), budget)?)
        };
        budget.check_value_bits(val.bit_len())?;
        out.push(val);
    }
    Ok(out)
}

/// Evaluate `T^{steps}(initial)` in exact `O(log T)` arithmetic via a verified
/// `ModularEpochReturn` automaton, checking `BitBudget` before every jump.
pub fn try_eval_modular_epoch(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    steps: &Nat,
    stop_variable: Option<usize>,
    budget: &BitBudget,
) -> Result<Option<EvalResult>, EvalError> {
    if ops.is_empty() || width == 0 || initial.len() != width || steps.is_zero() {
        return Ok(None);
    }
    check_state_budget(initial, budget)?;
    if let Some(sv) = stop_variable {
        if sv >= width {
            return Ok(None);
        }
        if initial[sv].is_zero() {
            return Ok(Some(EvalResult {
                values: initial.to_vec(),
                steps: Nat::ZERO,
                first_zero: StopResult::Found(Nat::ZERO),
                terminated: true,
            }));
        }
    }
    let Some((cert, mut q, parsed)) = discover_modular_epoch(ops, width, initial, stop_variable) else {
        return Ok(None);
    };
    let stop_res = if stop_variable.is_some() { StopResult::Never } else { StopResult::UpTo(steps.clone()) };
    let t0_nat = Nat::from_u64(cert.prefix_steps as u64);
    let mut st = initial.to_vec();
    if steps <= &t0_nat {
        for _ in 0..steps.to_usize().unwrap() {
            step_ops_nat(ops, &mut st);
            check_state_budget(&st, budget)?;
        }
        return Ok(Some(EvalResult { values: st, steps: steps.clone(), first_zero: stop_res, terminated: false }));
    }
    for _ in 0..cert.prefix_steps {
        step_ops_nat(ops, &mut st);
        check_state_budget(&st, budget)?;
    }

    let (mut rem, mut mode, mut jumps) = (steps.sub_checked(&t0_nat).unwrap(), cert.init_mode, 0usize);
    while !rem.is_zero() {
        if jumps >= MAX_EPOCH_JUMPS {
            return Ok(None);
        }
        jumps += 1;
        let (m, pm) = (&cert.modes[mode], &parsed[mode]);
        let sweep_len = eval_nonneg_affine_budget(&s_u64(m.sweep_a), &SignedInt::from_i64(m.sweep_b), &q, budget)?;
        let epoch_len = sweep_len.add_ref(&Nat::from_u64(m.bounce_len as u64));
        if rem < epoch_len {
            let values = if rem <= sweep_len {
                eval_epoch_state_budget(pm, &q, &rem, budget)?
            } else {
                let mut cur = eval_epoch_state_budget(pm, &q, &sweep_len, budget)?;
                for _ in 0..rem.sub_checked(&sweep_len).unwrap().to_usize().unwrap() {
                    step_ops_nat(ops, &mut cur);
                    check_state_budget(&cur, budget)?;
                }
                cur
            };
            return Ok(Some(EvalResult { values, steps: steps.clone(), first_zero: stop_res, terminated: false }));
        }
        let _ = eval_epoch_state_budget(pm, &q, &Nat::ZERO, budget)?;
        let _ = eval_epoch_state_budget(pm, &q, &sweep_len, budget)?;
        let next_q = eval_nonneg_affine_budget(&s_u64(m.next_q_alpha), &SignedInt::from_i64(m.next_q_beta), &q, budget)?;
        let _ = eval_epoch_state_budget(&parsed[m.next_mode], &next_q, &Nat::ZERO, budget)?;
        rem = rem.sub_checked(&epoch_len).unwrap();
        q = next_q;
        mode = m.next_mode;
    }
    let values = eval_epoch_state_budget(&parsed[mode], &q, &Nat::ZERO, budget)?;
    Ok(Some(EvalResult { values, steps: steps.clone(), first_zero: stop_res, terminated: false }))
}
