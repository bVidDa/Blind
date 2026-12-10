//! Sound $O(\text{ops})$ L0 Monotonicity Classifier (`MonotonicityClass`) and internal
//! `RelayFusion` IR analysis/reduction pass.
//!
//! - **Monotonicity (`MonotoneSubTuring` vs `ZeroTestCapable`)**:
//!   A flat `L0` program is `MonotoneSubTuring` iff every variable whose post-op value can
//!   decrease when another variable increases — specifically any 2-source delta source
//!   (`a != b` in `((a, b), _, _)`) or any 1-source guarded op's consumed source
//!   (`s` in `((s,), guards, _)` with `!guards.is_empty()`) — is NEVER read downstream
//!   (as a source or guard in any other live op of the pass, or across passes without first
//!   being unconditionally reset to `0` via `((v,), (), ())`).
//!   Soundness theorem: `MonotoneSubTuring` guarantees $\forall x \le y \implies f(x) \le f(y)$
//!   coordinatewise on $\mathbb{N}^W$ (and by induction $f^k(x) \le f^k(y)$ for all $k \ge 1$).
//! - **`RelayFusion` (`fuse_relays`)**:
//!   Pure internal IR analysis/reduction pass (never mutates external `PID` or `pid-tree-v1`)
//!   that detects pure intra-pass relay variables, cut-zero scratch registers, and conserved
//!   ping-pong constant pairs `(c_a, c_b)` with `c_a + c_b == const`, forwards relay targets
//!   directly when TIPL role-disjointness holds, and independently verifies 10-pass literal
//!   step-for-step equivalence on `real_vars` and `core_vars`.

use blind_bigint::Nat;
use blind_codec::alphabet::ORDINARY_SHAPES;
use blind_codec::{decode, Limits};
use blind_ir::{lower_tree, CompactOp};
use serde::Serialize;

use crate::l0::fast_census::{decode_roles_stack, StackOp, MAX_STACK_OPS};
use crate::literal::step_ops_nat;

const ALPHA_LEN: u64 = 18;
const VERIFY_PASSES: usize = 10;

/// Sound static monotonicity classification of a flat `L0` program.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize)]
pub enum MonotonicityClass {
    /// Coordinatewise monotone WSTS: $\forall x \le y \implies f(x) \le f(y)$ (sub-Turing).
    MonotoneSubTuring,
    /// Capable of non-monotone / zero-test transitions (may simulate Minsky zero-test).
    ZeroTestCapable,
}

impl MonotonicityClass {
    /// Canonical string label for `ProgramCertificate` and reports.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::MonotoneSubTuring => "MonotoneSubTuring",
            Self::ZeroTestCapable => "ZeroTestCapable",
        }
    }

    /// True iff classified as `MonotoneSubTuring`.
    #[must_use]
    pub const fn is_monotone(self) -> bool {
        matches!(self, Self::MonotoneSubTuring)
    }
}

/// Ultra-fast `< 15 ns` bitmask monotonicity classifier on stack-decoded `StackOp` slices
/// (`width <= 64`) used by `simd_census` and the 4-stage screening funnel.
///
/// Sound invariant: after each instruction, every bit NOT set in `tainted` holds a coordinatewise
/// monotone function of the pass input $x \in \mathbb{N}^W$, and every bit set in `known_zero`
/// holds the constant `0` for all inputs $x \in \mathbb{N}^W$.
#[inline]
#[must_use]
pub(super) fn classify_stack_ops_monotonicity(ops: &[StackOp]) -> MonotonicityClass {
    let mut tainted = 0u64;
    let mut known_zero = 0u64;
    for op in ops {
        let req = op.src_mask | op.guard_mask;
        if (req & known_zero) != 0 {
            continue;
        }
        if op.nsrc == 1 && op.nguard == 0 && op.ndst == 0 {
            // Unconditional zeroing sink `((s0,), (), ())`: resets `s0` to constant 0.
            tainted &= !op.src_mask;
            known_zero |= op.src_mask;
            continue;
        }
        if (req & tainted) != 0 {
            return MonotonicityClass::ZeroTestCapable;
        }
        known_zero &= !op.dst_mask;
        if op.nsrc == 1 || op.s0 == op.s1 {
            if op.nguard == 0 {
                if (op.dst_mask & op.src_mask) == 0 {
                    known_zero |= op.src_mask;
                }
            } else {
                tainted |= op.src_mask;
            }
        } else {
            tainted |= op.src_mask;
        }
    }
    if tainted == 0 {
        MonotonicityClass::MonotoneSubTuring
    } else {
        MonotonicityClass::ZeroTestCapable
    }
}

/// Sound $O(\text{ops})$ monotonicity classifier for arbitrary-width flat `CompactOp` programs.
#[must_use]
pub fn classify_ops_monotonicity(ops: &[CompactOp], width: usize) -> MonotonicityClass {
    if ops.is_empty() || width == 0 {
        return MonotonicityClass::MonotoneSubTuring;
    }
    if width <= 64 {
        let mut tainted = 0u64;
        let mut known_zero = 0u64;
        for op in ops {
            let mut src_mask = 0u64;
            for &s in op.src_slice() {
                src_mask |= 1u64 << (s as usize);
            }
            let mut guard_mask = 0u64;
            for &g in op.guard_slice() {
                guard_mask |= 1u64 << (g as usize);
            }
            let mut dst_mask = 0u64;
            for &t in op.target_slice() {
                dst_mask |= 1u64 << (t as usize);
            }
            let req = src_mask | guard_mask;
            if (req & known_zero) != 0 {
                continue;
            }
            if op.nsrc == 1 && op.nguard == 0 && op.ntarget == 0 {
                tainted &= !src_mask;
                known_zero |= src_mask;
                continue;
            }
            if (req & tainted) != 0 {
                return MonotonicityClass::ZeroTestCapable;
            }
            known_zero &= !dst_mask;
            if op.nsrc == 1 || op.sources[0] == op.sources[1] {
                if op.nguard == 0 {
                    if (dst_mask & src_mask) == 0 {
                        known_zero |= src_mask;
                    }
                } else {
                    tainted |= src_mask;
                }
            } else {
                tainted |= src_mask;
            }
        }
        return if tainted == 0 {
            MonotonicityClass::MonotoneSubTuring
        } else {
            MonotonicityClass::ZeroTestCapable
        };
    }

    // General fallback for wide programs (`width > 64`).
    let mut tainted = vec![false; width];
    let mut known_zero = vec![false; width];
    for op in ops {
        let dead = op
            .src_slice()
            .iter()
            .chain(op.guard_slice())
            .any(|&v| known_zero[v as usize]);
        if dead {
            continue;
        }
        if op.nsrc == 1 && op.nguard == 0 && op.ntarget == 0 {
            let s = op.sources[0] as usize;
            tainted[s] = false;
            known_zero[s] = true;
            continue;
        }
        let reads_tainted = op
            .src_slice()
            .iter()
            .chain(op.guard_slice())
            .any(|&v| tainted[v as usize]);
        if reads_tainted {
            return MonotonicityClass::ZeroTestCapable;
        }
        for &t in op.target_slice() {
            known_zero[t as usize] = false;
        }
        if op.nsrc == 1 || op.sources[0] == op.sources[1] {
            let s = op.sources[0];
            if op.nguard == 0 {
                if !op.target_slice().contains(&s) {
                    known_zero[s as usize] = true;
                }
            } else {
                tainted[s as usize] = true;
            }
        } else {
            tainted[op.sources[0] as usize] = true;
            tainted[op.sources[1] as usize] = true;
        }
    }
    if tainted.into_iter().any(|t| t) {
        MonotonicityClass::ZeroTestCapable
    } else {
        MonotonicityClass::MonotoneSubTuring
    }
}

/// Fast zero-heap monotonicity classification of a flat `Limits::l0()` `u64` PID,
/// falling back to full decode for `ops > 32` or `width > 64`.
#[must_use]
pub fn classify_pid_l0_monotonicity(pid: u64) -> MonotonicityClass {
    if pid == 0 {
        return MonotonicityClass::MonotoneSubTuring;
    }
    if let Some((ops, len, _width)) = decode_l0_u64_stack(pid) {
        return classify_stack_ops_monotonicity(&ops[..len]);
    }
    let lim = Limits::l0();
    let Ok(nodes) = decode(&Nat::from_u64(pid), &lim, None) else {
        return MonotonicityClass::ZeroTestCapable;
    };
    let Ok(ir) = lower_tree(&nodes) else {
        return MonotonicityClass::ZeroTestCapable;
    };
    match ir.flat_ops() {
        Some(ops) => classify_ops_monotonicity(ops, ir.width),
        None => MonotonicityClass::ZeroTestCapable,
    }
}

/// Stack-allocated flat `Limits::l0()` decoder for `ops <= 32, width <= 64`.
#[inline]
pub(super) fn decode_l0_u64_stack(pid: u64) -> Option<([StackOp; MAX_STACK_OPS], usize, usize)> {
    let mut ops = [StackOp::default(); MAX_STACK_OPS];
    let mut len = 0usize;
    let mut total = 0u32;
    let mut cursor = pid;
    while cursor != 0 {
        if len == MAX_STACK_OPS {
            return None;
        }
        cursor -= 1;
        let sid = (cursor % ALPHA_LEN) as usize;
        cursor /= ALPHA_LEN;
        let (op, next_total) = decode_roles_stack(&mut cursor, ORDINARY_SHAPES[sid], total, None)?;
        total = next_total;
        ops[len] = op;
        len += 1;
    }
    Some((ops, len, total as usize))
}

// ---------------------------------------------------------------------------
// Internal IR Pass: RelayFusion (`fuse_relays`)
// ---------------------------------------------------------------------------

/// A conserved ping-pong constant pair `(var_a, var_b)` satisfying
/// `state[var_a] + state[var_b] == conserved_sum` across every instruction in the pass.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct PingPongPair {
    pub var_a: usize,
    pub var_b: usize,
    pub conserved_sum: String,
    /// True iff `var_b == 0` at every pass boundary, implying `var_a == conserved_sum` is constant.
    pub cut_constant_a: bool,
}

/// Record of one detected pure intra-pass relay segment `producer_op -> relay_var -> consumer_op`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct RelayElimination {
    pub relay_var: usize,
    pub producer_op: usize,
    pub consumer_op: usize,
    pub forwarded_targets: Vec<u32>,
    /// True iff the relay op pair was directly fused in `fused_ops`.
    pub directly_fused: bool,
}

/// Output of the pure internal IR analysis/reduction pass [`fuse_relays`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RelayFusionResult {
    pub orig_width: usize,
    pub orig_op_count: usize,
    pub fused_ops: Vec<CompactOp>,
    /// Pure intra-pass relay variables (start at 0, written then unconditionally emptied, never read elsewhere).
    pub relay_vars: Vec<usize>,
    /// All variables proven equal to `0` at every pass boundary (superset of `relay_vars`).
    pub cut_zero_vars: Vec<usize>,
    /// Detailed per-segment relay elimination map.
    pub relay_eliminations: Vec<RelayElimination>,
    /// Detected conserved ping-pong constant pairs `(c_a, c_b)` with `c_a + c_b == const`.
    pub ping_pong_pairs: Vec<PingPongPair>,
    /// Reduced effective variable set (all variables except cut-zero relays/scratch).
    pub real_vars: Vec<usize>,
    /// Core dynamic variable set (`real_vars` minus cut-constant ping-pong anchors).
    pub core_vars: Vec<usize>,
    /// Number of literal `step_ops_nat` passes independently verified for parity.
    pub verified_passes: usize,
    /// True iff all `verified_passes` matched literal `step_ops_nat` bit-for-bit.
    pub verified_parity: bool,
}

#[derive(Clone, Debug)]
struct RelaySegment {
    producer_op: usize,
    consumer_op: usize,
    forwarded_targets: Vec<u32>,
}

/// Analyze whether variable `v` (with `initial[v] == 0`) is a pure intra-pass relay variable.
fn analyze_pure_relay(ops: &[CompactOp], v: usize) -> Option<Vec<RelaySegment>> {
    let vu = v as u32;
    let mut segments = Vec::new();
    let mut live_producer: Option<usize> = None;

    for (idx, op) in ops.iter().enumerate() {
        if op.guard_slice().contains(&vu) {
            return None;
        }
        let in_src = op.src_slice().contains(&vu);
        let in_tgt = op.target_slice().contains(&vu);
        if in_src && in_tgt {
            return None;
        }
        if in_tgt {
            if live_producer.is_some() {
                return None;
            }
            live_producer = Some(idx);
        } else if in_src {
            if op.nsrc != 1 || op.nguard != 0 {
                return None;
            }
            let prod = live_producer.take()?;
            segments.push(RelaySegment {
                producer_op: prod,
                consumer_op: idx,
                forwarded_targets: op.target_slice().to_vec(),
            });
        }
    }
    if live_producer.is_some() || segments.is_empty() {
        return None;
    }
    Some(segments)
}

/// Check whether `v` (with `initial[v] == 0`) is unconditionally zeroed after its last write in the pass.
fn is_unconditionally_cut_zero(ops: &[CompactOp], v: usize) -> bool {
    let vu = v as u32;
    let mut seen_write = false;
    let mut dirty = false;
    for op in ops {
        let in_tgt = op.target_slice().contains(&vu);
        let uncond_clear = op.nsrc == 1 && op.nguard == 0 && op.sources[0] == vu && !in_tgt;
        if in_tgt {
            seen_write = true;
            dirty = true;
        } else if uncond_clear {
            dirty = false;
        }
    }
    seen_write && !dirty
}

/// Check whether `c_a + c_b` is strictly invariant across every instruction in `ops`.
fn is_pair_conserved(ops: &[CompactOp], a: u32, b: u32) -> (bool, bool, bool) {
    let mut has_a_to_b = false;
    let mut has_uncond_b_to_a = false;
    for op in ops {
        let sa = op.src_slice().contains(&a);
        let sb = op.src_slice().contains(&b);
        let ta = op.target_slice().contains(&a);
        let tb = op.target_slice().contains(&b);
        match (sa, sb, ta, tb) {
            (false, false, false, false) => {}
            (true, false, false, true) => {
                // `a` loses `flow`, `b` gains `flow` (valid for 1-src and 2-src `(p, a)` with `p != b`).
                has_a_to_b = true;
            }
            (false, true, true, false) => {
                if op.nsrc == 1 && op.nguard == 0 {
                    has_uncond_b_to_a = true;
                }
            }
            _ => return (false, false, false),
        }
    }
    (true, has_a_to_b, has_uncond_b_to_a)
}

/// Detect conserved ping-pong pairs `(c_a, c_b)` with `c_a + c_b == const`.
fn detect_ping_pong_pairs(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    cut_zero: &[bool],
) -> Vec<(usize, usize, Nat, bool)> {
    let mut pairs = Vec::new();
    let mut seen = vec![vec![false; width]; width];
    for op in ops {
        if op.nsrc == 1 && op.nguard == 0 {
            let b = op.sources[0] as usize;
            for &t in op.target_slice() {
                let a = t as usize;
                if a == b || a >= width || b >= width {
                    continue;
                }
                let (lo, hi) = if a < b { (a, b) } else { (b, a) };
                if seen[lo][hi] {
                    continue;
                }
                let (conserved, a_to_b, b_to_a) = is_pair_conserved(ops, a as u32, b as u32);
                if conserved && a_to_b && b_to_a {
                    seen[lo][hi] = true;
                    let total = initial[a].add_ref(&initial[b]);
                    let cut_const_a = cut_zero[b];
                    pairs.push((a, b, total, cut_const_a));
                }
            }
        }
    }
    pairs.sort_by_key(|&(a, b, _, _)| (a, b));
    pairs
}

/// Detect bounded 1-token rollback scratch variables (such as `t2` in Petri stoichiometry-2
/// extraction): `initial[v] == 0`, only written by `((src,), (p,), (v, ...))` where `src` is in
/// a conserved ping-pong pair with `sum == 1`, and immediately consumed by `((p, v), (), ...)`
/// with no intervening decrement of `p`.
fn detect_bounded_rollback_cut_zero(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    ping_pong_raw: &[(usize, usize, Nat, bool)],
    cut_zero: &mut [bool],
) {
    let mut unit_bounded = vec![false; width];
    for &(a, b, ref sum, _) in ping_pong_raw {
        if sum.is_one() {
            unit_bounded[a] = true;
            unit_bounded[b] = true;
        }
    }
    for (v, init_v) in initial.iter().enumerate().take(width) {
        if cut_zero[v] || !init_v.is_zero() {
            continue;
        }
        let vu = v as u32;
        let mut writer_info: Option<(usize, u32)> = None;
        let mut consumer_idx: Option<usize> = None;
        let mut valid = true;
        for (idx, op) in ops.iter().enumerate() {
            if op.guard_slice().contains(&vu) {
                valid = false;
                break;
            }
            let in_tgt = op.target_slice().contains(&vu);
            let in_src = op.src_slice().contains(&vu);
            if in_tgt {
                if writer_info.is_some()
                    || op.nsrc != 1
                    || op.nguard != 1
                    || !unit_bounded[op.sources[0] as usize]
                {
                    valid = false;
                    break;
                }
                writer_info = Some((idx, op.guards[0]));
            } else if in_src {
                let Some((_, guard_p)) = writer_info else {
                    valid = false;
                    break;
                };
                if consumer_idx.is_some()
                    || op.nsrc != 2
                    || op.nguard != 0
                    || !op.src_slice().contains(&guard_p)
                {
                    valid = false;
                    break;
                }
                consumer_idx = Some(idx);
            }
        }
        if let (true, Some((wi, guard_p)), Some(ci)) = (valid, writer_info, consumer_idx) {
            if ci > wi {
                let p_untouched = ops[(wi + 1)..ci]
                    .iter()
                    .all(|op| !op.src_slice().contains(&guard_p));
                if p_untouched {
                    cut_zero[v] = true;
                }
            }
        }
    }
}

/// Check if a relay segment `(prod_idx, cons_idx)` can be directly fused into `cur_ops`
/// while preserving TIPL role-disjointness (`ntarget <= 2`, no duplicate targets, disjoint from
/// sources/guards) and exact intra-pass semantics.
fn try_build_fused_op(
    cur_ops: &[Option<CompactOp>],
    relay_var: u32,
    seg: &RelaySegment,
) -> Option<CompactOp> {
    let prod = cur_ops[seg.producer_op]?;
    let cons = cur_ops[seg.consumer_op]?;
    if cons.nsrc != 1 || cons.nguard != 0 || cons.sources[0] != relay_var {
        return None;
    }
    let mut new_tgts: Vec<u32> = prod
        .target_slice()
        .iter()
        .copied()
        .filter(|&t| t != relay_var)
        .collect();
    for &ft in cons.target_slice() {
        if new_tgts.contains(&ft)
            || prod.src_slice().contains(&ft)
            || prod.guard_slice().contains(&ft)
        {
            return None;
        }
        new_tgts.push(ft);
    }
    if new_tgts.len() > 2 {
        return None;
    }
    // Soundness: no intervening live op between `producer_op` and `consumer_op` may read
    // any forwarded target (as source or guard) — additions to targets commute!
    for op_opt in &cur_ops[(seg.producer_op + 1)..seg.consumer_op] {
        let Some(mid) = op_opt else {
            continue;
        };
        for &ft in cons.target_slice() {
            if mid.src_slice().contains(&ft) || mid.guard_slice().contains(&ft) {
                return None;
            }
        }
    }
    new_tgts.sort_unstable();
    Some(CompactOp::from_slices(
        prod.src_slice(),
        prod.guard_slice(),
        &new_tgts,
    ))
}

/// Pure internal IR analysis/reduction pass (`RelayFusion`):
/// 1. Detects pure intra-pass relay variables & cut-zero scratch registers.
/// 2. Detects conserved ping-pong constant pairs `(c_a, c_b)` with `c_a + c_b == const`.
/// 3. Directly fuses role-disjoint relay op pairs into `fused_ops`.
/// 4. Independently verifies 10-pass step-for-step equivalence on `real_vars` & `core_vars`
///    against literal `step_ops_nat`.
#[must_use]
pub fn fuse_relays(ops: &[CompactOp], width: usize, initial: &[Nat]) -> RelayFusionResult {
    if width == 0 || ops.is_empty() || initial.len() != width {
        let all: Vec<usize> = (0..width).collect();
        return RelayFusionResult {
            orig_width: width,
            orig_op_count: ops.len(),
            fused_ops: ops.to_vec(),
            relay_vars: Vec::new(),
            cut_zero_vars: Vec::new(),
            relay_eliminations: Vec::new(),
            ping_pong_pairs: Vec::new(),
            real_vars: all.clone(),
            core_vars: all,
            verified_passes: 0,
            verified_parity: true,
        };
    }

    let mut cut_zero = vec![false; width];
    let mut pure_relays: Vec<(usize, Vec<RelaySegment>)> = Vec::new();
    for (v, init_v) in initial.iter().enumerate().take(width) {
        if !init_v.is_zero() {
            continue;
        }
        if let Some(segs) = analyze_pure_relay(ops, v) {
            cut_zero[v] = true;
            pure_relays.push((v, segs));
        } else if is_unconditionally_cut_zero(ops, v) {
            cut_zero[v] = true;
        }
    }

    let ping_pong_raw = detect_ping_pong_pairs(ops, width, initial, &cut_zero);
    detect_bounded_rollback_cut_zero(ops, width, initial, &ping_pong_raw, &mut cut_zero);

    // Attempt direct role-disjoint target forwarding for each pure intra-pass relay.
    let mut cur_ops: Vec<Option<CompactOp>> = ops.iter().copied().map(Some).collect();
    let mut relay_eliminations = Vec::new();
    for (rv, segs) in &pure_relays {
        let mut candidate_updates: Vec<(usize, usize, CompactOp)> = Vec::with_capacity(segs.len());
        let mut all_fusible = true;
        for seg in segs {
            if let Some(fused_prod) = try_build_fused_op(&cur_ops, *rv as u32, seg) {
                candidate_updates.push((seg.producer_op, seg.consumer_op, fused_prod));
            } else {
                all_fusible = false;
                break;
            }
        }
        // Reject if two segments of the same relay target the same producer slot.
        if all_fusible {
            let mut touched = vec![false; cur_ops.len()];
            for &(pi, ci, _) in &candidate_updates {
                if touched[pi] || touched[ci] {
                    all_fusible = false;
                    break;
                }
                touched[pi] = true;
                touched[ci] = true;
            }
        }
        if all_fusible {
            for (pi, ci, fused_prod) in candidate_updates {
                cur_ops[pi] = Some(fused_prod);
                cur_ops[ci] = None;
            }
        }
        for seg in segs {
            relay_eliminations.push(RelayElimination {
                relay_var: *rv,
                producer_op: seg.producer_op,
                consumer_op: seg.consumer_op,
                forwarded_targets: seg.forwarded_targets.clone(),
                directly_fused: all_fusible,
            });
        }
    }

    let fused_ops: Vec<CompactOp> = cur_ops.into_iter().flatten().collect();
    let relay_vars: Vec<usize> = pure_relays.iter().map(|&(v, _)| v).collect();
    let cut_zero_vars: Vec<usize> = (0..width).filter(|&v| cut_zero[v]).collect();
    let mut cut_const_anchor = vec![false; width];
    let ping_pong_pairs: Vec<PingPongPair> = ping_pong_raw
        .iter()
        .map(|&(a, b, ref sum, cut_const_a)| {
            if cut_const_a {
                cut_const_anchor[a] = true;
            }
            PingPongPair {
                var_a: a,
                var_b: b,
                conserved_sum: sum.to_decimal_string(),
                cut_constant_a: cut_const_a,
            }
        })
        .collect();

    let real_vars: Vec<usize> = (0..width).filter(|&v| !cut_zero[v]).collect();
    let core_vars: Vec<usize> = real_vars
        .iter()
        .copied()
        .filter(|&v| !cut_const_anchor[v])
        .collect();

    // Independent 10-pass literal verification against `step_ops_nat`.
    let mut orig_st = initial.to_vec();
    let mut fused_st = initial.to_vec();
    let mut parity_ok = true;
    for pass in 0..=VERIFY_PASSES {
        if pass > 0 {
            step_ops_nat(ops, &mut orig_st);
            step_ops_nat(&fused_ops, &mut fused_st);
        }
        if !real_vars.iter().all(|&v| orig_st[v] == fused_st[v]) {
            parity_ok = false;
            break;
        }
        if !cut_zero_vars.iter().all(|&v| orig_st[v].is_zero()) {
            parity_ok = false;
            break;
        }
        for &(a, b, ref sum, cut_const_a) in &ping_pong_raw {
            if orig_st[a].add_ref(&orig_st[b]) != *sum {
                parity_ok = false;
                break;
            }
            if cut_const_a && orig_st[a] != *sum {
                parity_ok = false;
                break;
            }
        }
        if !parity_ok {
            break;
        }
    }

    if !parity_ok {
        let all: Vec<usize> = (0..width).collect();
        return RelayFusionResult {
            orig_width: width,
            orig_op_count: ops.len(),
            fused_ops: ops.to_vec(),
            relay_vars: Vec::new(),
            cut_zero_vars: Vec::new(),
            relay_eliminations: Vec::new(),
            ping_pong_pairs: Vec::new(),
            real_vars: all.clone(),
            core_vars: all,
            verified_passes: 0,
            verified_parity: false,
        };
    }

    RelayFusionResult {
        orig_width: width,
        orig_op_count: ops.len(),
        fused_ops,
        relay_vars,
        cut_zero_vars,
        relay_eliminations,
        ping_pong_pairs,
        real_vars,
        core_vars,
        verified_passes: VERIFY_PASSES,
        verified_parity: true,
    }
}
