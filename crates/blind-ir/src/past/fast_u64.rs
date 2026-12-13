//! Zero-churn `u64` fast path for concrete predecessor existence checks and `box_goe_permille`.
//!
//! Pre-analyzes sink operations, forward pieces, and static Garden-of-Eden filters ONCE per
//! program in [`PreparedPastOps`], then evaluates concrete states in place on a stack-first
//! `SmallVec<[u64; 8]>` buffer with exact `Nat` fallback for overflow or unresolved bounds.
//!
//! Zero floating-point arithmetic, zero `blind-core` dependency, `wasm32`-clean.

use blind_bigint::Nat;
use smallvec::{smallvec, SmallVec};

use super::sink::{fixed_pair, permits_unprobed};
use crate::ir::CompactOp;
use crate::past::concrete::{
    has_concrete_predecessor, is_conservative_ops, op_mentions_any, splitmix64,
    BOX_EXACT_MAX_STATES, BOX_SAMPLE_COUNT, EXACT_COUNT_STEP_BUDGET, SINK_PROBE_MAX_D,
};
use crate::past::symbolic::{enumerate_forward_pieces, ForwardPiece};

#[derive(Debug, Clone, Copy)]
struct RetryNat;

#[derive(Debug, Clone)]
enum SinkPrep {
    Independent,
    Fixed(usize, usize),
    Probe(Option<Vec<ForwardPiece>>),
}

/// Pre-analyzed flat TIPL program for high-throughput concrete predecessor existence queries.
///
/// Built once per program; amortizes sink analysis, forward-piece enumeration, and static
/// Garden-of-Eden bitmasks across thousands of states (e.g., inside `box_goe_permille`).
#[derive(Debug, Clone)]
pub struct PreparedPastOps {
    ops: SmallVec<[CompactOp; 16]>,
    width: usize,
    is_conservative: bool,
    /// When `width <= 64`, each mask holds all sources + guards of an op whose sources & guards
    /// are never written by any later op. If `(nz_mask & mask) == mask`, `y` is guaranteed GoE.
    static_goe_masks: SmallVec<[u64; 4]>,
    /// Fallback O(1) last-op GoE variables for `width > 64`.
    last_op_goe_vars: SmallVec<[u32; 4]>,
    /// Per-op sink analysis (empty when `is_conservative == true`).
    sink_preps: Vec<Option<SinkPrep>>,
}

impl PreparedPastOps {
    /// Pre-analyze `ops` once for repeated predecessor queries over states of length `width`.
    #[must_use]
    pub fn new(raw_ops: &[CompactOp], width: usize) -> Self {
        let ops: SmallVec<[CompactOp; 16]> =
            raw_ops.iter().copied().filter(|op| op.nsrc > 0).collect();
        let is_conservative = is_conservative_ops(&ops);

        let mut static_goe_masks: SmallVec<[u64; 4]> = SmallVec::new();
        let mut last_op_goe_vars: SmallVec<[u32; 4]> = SmallVec::new();

        if !ops.is_empty() {
            if width <= 64 {
                let mut written_after = 0u64;
                for op in ops.iter().rev() {
                    let mut req_mask = 0u64;
                    for &s in op.src_slice() {
                        req_mask |= 1u64 << s;
                    }
                    for &g in op.guard_slice() {
                        req_mask |= 1u64 << g;
                    }
                    if req_mask != 0
                        && (req_mask & written_after) == 0
                        && !static_goe_masks.contains(&req_mask)
                    {
                        static_goe_masks.push(req_mask);
                    }
                    for &s in op.src_slice() {
                        written_after |= 1u64 << s;
                    }
                    for &t in op.target_slice() {
                        written_after |= 1u64 << t;
                    }
                }
            } else if let Some(last) = ops.last() {
                for &g in last.guard_slice() {
                    last_op_goe_vars.push(g);
                }
                for &s in last.src_slice() {
                    last_op_goe_vars.push(s);
                }
            }
        }

        let mut sink_preps = Vec::new();
        if !is_conservative {
            sink_preps.resize_with(ops.len(), || None);
            for (idx, op) in ops.iter().enumerate() {
                if op.ntarget == 0 && idx > 0 {
                    let prefix = &ops[..idx];
                    let srcs = op.src_slice();
                    let prep = if !op_mentions_any(prefix, srcs) {
                        SinkPrep::Independent
                    } else {
                        let pieces = enumerate_forward_pieces(prefix, width, 64);
                        match pieces.as_deref().and_then(|p| fixed_pair(p, width, srcs)) {
                            Some((s, t)) => SinkPrep::Fixed(s, t),
                            None => SinkPrep::Probe(pieces),
                        }
                    };
                    sink_preps[idx] = Some(prep);
                }
            }
        }

        Self {
            ops,
            width,
            is_conservative,
            static_goe_masks,
            last_op_goe_vars,
            sink_preps,
        }
    }

    /// Returns `true` iff the prepared program contains no pure sink op.
    #[inline]
    #[must_use]
    pub const fn is_conservative(&self) -> bool {
        self.is_conservative
    }

    /// Returns `true` iff the state's nonzero bitmask triggers a static Garden-of-Eden filter.
    #[inline]
    #[must_use]
    pub fn is_static_goe_mask(&self, nz_mask: u64) -> bool {
        self.static_goe_masks.iter().any(|&m| (nz_mask & m) == m)
    }

    /// Conservative existence filter. Only proven absence returns false.
    ///
    /// Runs in place on a stack-first `SmallVec<[u64; 8]>` and falls back to exact `Nat`
    /// on overflow or when an unresolved search needs symbolic bounds.
    #[must_use]
    pub fn has_concrete_predecessor_u64(&self, y: &[u64]) -> bool {
        assert_eq!(y.len(), self.width, "state length must equal program width");
        if self.ops.is_empty() {
            return true;
        }
        let mut nz_mask = 0u64;
        if self.width <= 64 {
            for (i, &val) in y.iter().enumerate() {
                if val > 0 {
                    nz_mask |= 1u64 << i;
                }
            }
        }
        self.has_concrete_predecessor_u64_with_nz(y, nz_mask)
    }

    #[inline]
    fn has_concrete_predecessor_u64_with_nz(&self, y: &[u64], nz_mask: u64) -> bool {
        if self.ops.is_empty() {
            return true;
        }
        if self.width <= 64 {
            if self.is_static_goe_mask(nz_mask) {
                return false;
            }
        } else if !self.last_op_goe_vars.is_empty()
            && self.last_op_goe_vars.iter().all(|&v| y[v as usize] > 0)
        {
            return false;
        }

        let mut buf: SmallVec<[u64; 8]> = SmallVec::from_slice(y);
        match self.has_pred_rec_u64(self.ops.len() - 1, &mut buf) {
            Ok(ans) => ans,
            Err(RetryNat) => {
                let y_nat: Vec<Nat> = y.iter().copied().map(Nat::from_u64).collect();
                has_concrete_predecessor(&self.ops, self.width, &y_nat)
            }
        }
    }

    // On Ok every change to buf is undone. On RetryNat discard the entire
    // scratch buffer. Undoing an ancestor on a partially modified child can
    // itself overflow. The caller restarts with the untouched input.
    fn has_pred_rec_u64(&self, idx: usize, buf: &mut [u64]) -> Result<bool, RetryNat> {
        let op = &self.ops[idx];

        let guard_zero = op.guard_slice().iter().any(|&g| buf[g as usize] == 0);
        let src_zero = op.src_slice().iter().any(|&s| buf[s as usize] == 0);

        if !guard_zero && !src_zero {
            return Ok(false);
        }

        if guard_zero {
            return if idx == 0 {
                Ok(true)
            } else {
                self.has_pred_rec_u64(idx - 1, buf)
            };
        }

        // Here `!guard_zero && src_zero`: d = 0 and d >= 1 are both enabled.
        if idx == 0 {
            return Ok(true);
        }

        let srcs = op.src_slice();
        if op.ntarget > 0 {
            let tgts = op.target_slice();
            let max_d = if tgts.len() == 1 {
                buf[tgts[0] as usize]
            } else {
                buf[tgts[0] as usize].min(buf[tgts[1] as usize])
            };

            // Try d = 0 in place first.
            if self.has_pred_rec_u64(idx - 1, buf)? {
                return Ok(true);
            }
            if max_d == 0 {
                return Ok(false);
            }

            if max_d > EXACT_COUNT_STEP_BUDGET as u64 {
                return Err(RetryNat);
            }
            let mut applied = 0u64;
            let mut found = false;
            for _ in 1..=max_d {
                if !try_inc_srcs(buf, srcs) {
                    return Err(RetryNat);
                }
                for &t in tgts {
                    buf[t as usize] -= 1;
                }
                applied += 1;
                if self.has_pred_rec_u64(idx - 1, buf)? {
                    found = true;
                    break;
                }
            }
            if applied > 0 {
                for &s in srcs {
                    buf[s as usize] -= applied;
                }
                for &t in tgts {
                    buf[t as usize] += applied;
                }
            }
            return Ok(found);
        }

        // Pure sink op (`ntarget == 0`, `idx > 0`).
        // Always try d = 0 first; if it succeeds, no sink probing or LP checks are needed!
        if self.has_pred_rec_u64(idx - 1, buf)? {
            return Ok(true);
        }

        let Some(sink) = self.sink_preps.get(idx).and_then(Option::as_ref) else {
            return Ok(false);
        };
        let pieces = match sink {
            SinkPrep::Independent => return Ok(false),
            SinkPrep::Fixed(s, t) => {
                // d=0 was already rejected. No other candidate is possible.
                if buf[*t] <= buf[*s] {
                    return Ok(false);
                }
                let d = buf[*t] - buf[*s];
                for &s in srcs {
                    let x = &mut buf[s as usize];
                    *x = x.checked_add(d).ok_or(RetryNat)?;
                }
                let found = self.has_pred_rec_u64(idx - 1, buf)?;
                for &s in srcs {
                    buf[s as usize] -= d;
                }
                return Ok(found);
            }
            SinkPrep::Probe(pieces) => pieces,
        };

        // Probe d = 1..=SINK_PROBE_MAX_D in place.
        let mut applied = 0u64;
        let mut found = false;
        for _ in 1..=SINK_PROBE_MAX_D {
            if !try_inc_srcs(buf, srcs) {
                return Err(RetryNat);
            }
            applied += 1;
            if self.has_pred_rec_u64(idx - 1, buf)? {
                found = true;
                break;
            }
        }

        if applied > 0 {
            for &s in srcs {
                buf[s as usize] -= applied;
            }
        }
        if !found {
            // A recession direction can leave the sink amount fixed above
            // the probe window. Only a proven upper bound permits rejection.
            let pieces = pieces.as_deref().ok_or(RetryNat)?;
            let y: SmallVec<[Nat; 8]> = buf.iter().copied().map(Nat::from_u64).collect();
            if permits_unprobed(pieces, srcs, &y) {
                return Err(RetryNat);
            }
        }
        Ok(found)
    }
}

#[inline]
fn try_inc_srcs(buf: &mut [u64], srcs: &[u32]) -> bool {
    if srcs.len() == 1 {
        let s0 = srcs[0] as usize;
        if let Some(v) = buf[s0].checked_add(1) {
            buf[s0] = v;
            true
        } else {
            false
        }
    } else {
        let s0 = srcs[0] as usize;
        let s1 = srcs[1] as usize;
        if s0 == s1 {
            if let Some(v) = buf[s0].checked_add(2) {
                buf[s0] = v;
                true
            } else {
                false
            }
        } else if let (Some(v0), Some(v1)) = (buf[s0].checked_add(1), buf[s1].checked_add(1)) {
            buf[s0] = v0;
            buf[s1] = v1;
            true
        } else {
            false
        }
    }
}

/// Standalone zero-churn `u64` concrete predecessor check (builds [`PreparedPastOps`] once).
#[must_use]
pub fn has_concrete_predecessor_u64(ops: &[CompactOp], width: usize, y: &[u64]) -> bool {
    PreparedPastOps::new(ops, width).has_concrete_predecessor_u64(y)
}

/// Fast zero-churn implementation of [`crate::past::box_goe_permille`].
///
/// Produces bit-identical `(goe_permille, is_conservative)` results to the `Nat` reference
/// implementation while eliminating per-state heap churn and redundant sink/LP analysis.
#[must_use]
pub fn box_goe_permille_fast(ops: &[CompactOp], width: usize, bound: u64) -> (u32, bool) {
    let prep = PreparedPastOps::new(ops, width);
    let is_cons = prep.is_conservative();
    if width == 0 || prep.ops.is_empty() {
        return (0, is_cons);
    }

    let side = bound.saturating_add(1);
    let exact_total = if width <= 4 {
        side.checked_pow(width as u32)
            .filter(|&n| n <= BOX_EXACT_MAX_STATES)
    } else {
        None
    };

    if let Some(total) = exact_total {
        let mut goe = 0u64;
        let mut state: SmallVec<[u64; 8]> = smallvec![0u64; width];
        let mut nz_mask = 0u64;
        for _ in 0..total {
            if !prep.has_concrete_predecessor_u64_with_nz(&state, nz_mask) {
                goe += 1;
            }
            for v in 0..width {
                let next = state[v] + 1;
                if next < side {
                    state[v] = next;
                    nz_mask |= 1u64 << v;
                    break;
                }
                state[v] = 0;
                nz_mask &= !(1u64 << v);
            }
        }
        let permille = ((u128::from(goe) * 1000) / u128::from(total)) as u32;
        return (permille, is_cons);
    }

    // Deterministic sample over [0..=bound]^width (bit-identical RNG & state sequence).
    let mut rng = 0x51A7_E9C3_B04D_2211u64 ^ ((width as u64) << 32) ^ bound;
    let mut goe = 0u64;
    let mut state: SmallVec<[u64; 8]> = smallvec![0u64; width];
    let full_nz_mask = if width < 64 {
        (1u64 << width) - 1
    } else {
        u64::MAX
    };

    for s in 0..BOX_SAMPLE_COUNT {
        let mut nz_mask = 0u64;
        match s {
            0 => {
                state.fill(0);
            }
            1 => {
                let v = 1.min(bound);
                state.fill(v);
                if v > 0 && width <= 64 {
                    nz_mask = full_nz_mask;
                }
            }
            2 => {
                state.fill(bound);
                if bound > 0 && width <= 64 {
                    nz_mask = full_nz_mask;
                }
            }
            _ => {
                for (i, slot) in state.iter_mut().enumerate() {
                    let val = splitmix64(&mut rng) % side;
                    *slot = val;
                    if val > 0 && i < 64 {
                        nz_mask |= 1u64 << i;
                    }
                }
            }
        }
        if !prep.has_concrete_predecessor_u64_with_nz(&state, nz_mask) {
            goe += 1;
        }
    }
    let permille = ((u128::from(goe) * 1000) / u128::from(BOX_SAMPLE_COUNT)) as u32;
    (permille, is_cons)
}
