//! Zero-heap stack-bitmask `u64` L0 decoder and fast topology classifier (`ops <= 32`, `width <= 64`).
//! Guarantees 100% exact parity against `classify_region_engine` for `PureD0Unguarded`,
//! `GuardFlowD0`, `NonrenewableL0`, `FiniteSupplyL0`, and `ResourceLoop*`.

use crate::census::EngineClass;
use blind_codec::alphabet::ORDINARY_SHAPES;

pub(super) const MAX_STACK_OPS: usize = 32;
const MAX_STACK_VARS: usize = 64;

#[derive(Clone, Copy, Default)]
pub(super) struct StackOp {
    pub(super) src_mask: u64,
    pub(super) guard_mask: u64,
    pub(super) dst_mask: u64,
    pub(super) s0: u8,
    pub(super) s1: u8,
    pub(super) nsrc: u8,
    pub(super) nguard: u8,
    pub(super) ndst: u8,
}

#[inline]
const fn width_mask(width: usize) -> u64 {
    if width >= 64 {
        !0u64
    } else {
        (1u64 << width) - 1
    }
}

#[inline]
const fn d0_cls(has_guards: bool) -> EngineClass {
    if has_guards {
        EngineClass::GuardFlowD0
    } else {
        EngineClass::PureD0Unguarded
    }
}

#[inline]
fn fill_flat_alphabet(out: &mut [u8; 18], vars_limit: Option<u64>, allow_deltas: bool) -> usize {
    let mut len = 0usize;
    for (i, &(s, c, a)) in ORDINARY_SHAPES.iter().enumerate() {
        if (allow_deltas || s != 2) && vars_limit.is_none_or(|cap| (s + c + a) as u64 <= cap) {
            out[len] = i as u8;
            len += 1;
        }
    }
    len
}

#[inline]
fn map_rank(mut var: u32, prev: &[u32]) -> u32 {
    for &gap in prev {
        if gap > var {
            break;
        }
        var += 1;
    }
    var
}

#[inline]
fn push_group_var(op: &mut StackOp, gi: usize, var: u32) {
    let bit = 1u64 << var;
    match gi {
        0 => {
            op.src_mask |= bit;
            if op.nsrc == 0 {
                op.s0 = var as u8;
            } else {
                op.s1 = var as u8;
            }
            op.nsrc += 1;
        }
        1 => {
            op.guard_mask |= bit;
            op.nguard += 1;
        }
        _ => {
            op.dst_mask |= bit;
            op.ndst += 1;
        }
    }
}

struct RoleState {
    total: u32,
    available: u32,
    prev: [u32; 6],
    prev_len: usize,
}

impl RoleState {
    #[inline]
    fn commit(&mut self, op: &mut StackOp, gi: usize, old: &[u32], fresh: u32) -> Option<()> {
        if (self.total + fresh) as usize > MAX_STACK_VARS {
            return None;
        }
        for &v in old {
            push_group_var(op, gi, v);
        }
        (0..fresh).for_each(|off| push_group_var(op, gi, self.total + off));
        (self.total, self.available) = (self.total + fresh, self.available - old.len() as u32);
        for &v in old {
            let mut i = self.prev_len;
            while i > 0 && self.prev[i - 1] > v {
                self.prev[i] = self.prev[i - 1];
                i -= 1;
            }
            self.prev[i] = v;
            self.prev_len += 1;
        }
        Some(())
    }
}

#[inline]
pub(super) fn decode_roles_stack(
    cursor: &mut u64,
    shape: (u8, u8, u8),
    total: u32,
    vars_limit: Option<u64>,
) -> Option<(StackOp, u32)> {
    let mut rs = RoleState {
        total,
        available: total,
        prev: [0u32; 6],
        prev_len: 0,
    };
    let counts = [shape.0 as usize, shape.1 as usize, shape.2 as usize];
    let mut op = StackOp::default();
    for (gi, &count) in counts.iter().enumerate() {
        let (mut old, mut old_len, mut start) = ([0u32; 2], 0usize, 0u32);
        let fresh = if let Some(max_vars) = vars_limit {
            let (mut remaining, mut fr) = (count as u64, 0u32);
            while remaining > 0 {
                let budget = max_vars - (rs.total as u64);
                let can_fresh = budget >= remaining;
                let cut = remaining.saturating_sub(1 + budget);
                let radix = (rs.available - start) as u64 - cut + u64::from(can_fresh);
                let choice = *cursor % radix;
                *cursor /= radix;
                if can_fresh && choice == 0 {
                    fr = remaining as u32;
                    break;
                }
                start += (choice as u32) + u32::from(!can_fresh);
                old[old_len] = map_rank(start - 1, &rs.prev[..rs.prev_len]);
                old_len += 1;
                remaining -= 1;
            }
            fr
        } else {
            for _ in 0..count {
                if start == rs.available {
                    break;
                }
                let radix = (rs.available - start + 1) as u64;
                let choice = *cursor % radix;
                *cursor /= radix;
                if choice == 0 {
                    break;
                }
                start += choice as u32;
                old[old_len] = map_rank(start - 1, &rs.prev[..rs.prev_len]);
                old_len += 1;
            }
            (count - old_len) as u32
        };
        rs.commit(&mut op, gi, &old[..old_len], fresh)?;
    }
    Some((op, rs.total))
}

struct PruneState {
    wmask: u64,
    mz_mask: u64,
    has_cond_mask: u64,
    cond_mz: [[u64; 4]; MAX_STACK_VARS],
    cond_len: [u8; MAX_STACK_VARS],
    le: [u64; MAX_STACK_VARS],
}

impl PruneState {
    fn new(width: usize) -> Self {
        let mut le = [0u64; MAX_STACK_VARS];
        for (u, slot) in le.iter_mut().enumerate().take(width) {
            *slot = 1u64 << u;
        }
        Self {
            wmask: width_mask(width),
            mz_mask: 0,
            has_cond_mask: 0,
            cond_mz: [[0u64; 4]; MAX_STACK_VARS],
            cond_len: [0u8; MAX_STACK_VARS],
            le,
        }
    }

    #[inline]
    fn clear_le_col(&mut self, col: usize) {
        let clear_bit = !(1u64 << col);
        let mut m = ((!self.mz_mask) & self.wmask) & clear_bit;
        while m != 0 {
            let u = m.trailing_zeros() as usize;
            m &= m - 1;
            self.le[u] &= clear_bit;
        }
    }

    #[inline]
    fn mark_zero(&mut self, v: usize, unguarded: bool, guard_mask: u64) {
        if unguarded {
            self.mz_mask |= 1u64 << v;
            self.cond_len[v] = 0;
            self.has_cond_mask &= !(1u64 << v);
            self.le[v] = !0u64;
            self.clear_le_col(v);
        } else {
            let len = self.cond_len[v] as usize;
            if len < 4 && !self.cond_mz[v][..len].contains(&guard_mask) {
                self.cond_mz[v][len] = guard_mask;
                self.cond_len[v] = (len + 1) as u8;
                self.has_cond_mask |= 1u64 << v;
            }
        }
    }

    #[inline]
    fn is_dead(&self, req: u64) -> bool {
        if (req & self.mz_mask) != 0 {
            return true;
        }
        let mut chk = req & self.has_cond_mask;
        while chk != 0 {
            let r = chk.trailing_zeros() as usize;
            chk &= chk - 1;
            let len = self.cond_len[r] as usize;
            if self.cond_mz[r][..len].iter().any(|&gm| (gm & req) == gm) {
                return true;
            }
        }
        false
    }
}

fn prune_dead_at_cut_stack(
    ops: &[StackOp],
    width: usize,
    out: &mut [StackOp; MAX_STACK_OPS],
) -> usize {
    let mut st = PruneState::new(width);
    let mut out_len = 0usize;
    for &op in ops {
        if st.is_dead(op.src_mask | op.guard_mask) {
            continue;
        }
        out[out_len] = op;
        out_len += 1;
        if op.nsrc == 1 {
            let s = op.s0 as usize;
            st.mark_zero(s, op.nguard == 0, op.guard_mask);
            if op.nguard > 0 {
                st.clear_le_col(s);
            }
        } else {
            let (a, b) = (op.s0 as usize, op.s1 as usize);
            let (a_le_b, b_le_a) = (((st.le[a] >> b) & 1) != 0, ((st.le[b] >> a) & 1) != 0);
            if a_le_b {
                st.mark_zero(a, op.nguard == 0, op.guard_mask);
            }
            if b_le_a {
                st.mark_zero(b, op.nguard == 0, op.guard_mask);
            }
            st.clear_le_col(a);
            st.clear_le_col(b);
        }
        let tgt_mask = op.dst_mask;
        if tgt_mask != 0 {
            st.mz_mask &= !tgt_mask;
            let mut tm = tgt_mask;
            while tm != 0 {
                let t = tm.trailing_zeros() as usize;
                tm &= tm - 1;
                st.le[t] &= tgt_mask | (1u64 << t);
                st.cond_len[t] = 0;
            }
            st.has_cond_mask &= !tgt_mask;
            let mut cm = st.has_cond_mask;
            while cm != 0 {
                let v = cm.trailing_zeros() as usize;
                cm &= cm - 1;
                let (len, mut keep) = (st.cond_len[v] as usize, 0usize);
                for i in 0..len {
                    let gm = st.cond_mz[v][i];
                    if (gm & tgt_mask) == 0 {
                        st.cond_mz[v][keep] = gm;
                        keep += 1;
                    }
                }
                st.cond_len[v] = keep as u8;
                if keep == 0 {
                    st.has_cond_mask &= !(1u64 << v);
                }
            }
        }
    }
    out_len
}

/// Exact bitmask of vertices lying on at least one directed cycle (including self-loops) in `adj`.
fn cyclic_nodes_u64(
    adj: &[u64; MAX_STACK_VARS],
    preds: &[u64; MAX_STACK_VARS],
    active: u64,
) -> u64 {
    let mut rem = active;
    loop {
        let (mut peeled, mut m) = (0u64, rem);
        while m != 0 {
            let v = m.trailing_zeros() as usize;
            m &= m - 1;
            if (adj[v] & rem) == 0 || (preds[v] & rem) == 0 {
                peeled |= 1u64 << v;
            }
        }
        if peeled == 0 {
            break;
        }
        rem &= !peeled;
    }
    let (mut cyclic, mut m) = (0u64, rem);
    while m != 0 {
        let v = m.trailing_zeros() as usize;
        m &= m - 1;
        let vbit = 1u64 << v;
        let mut seen = adj[v] & rem;
        let mut frontier = seen;
        while frontier != 0 && (seen & vbit) == 0 {
            let u = frontier.trailing_zeros() as usize;
            frontier &= frontier - 1;
            let nxt = (adj[u] & rem) & !seen;
            seen |= nxt;
            frontier |= nxt;
        }
        if (seen & vbit) != 0 {
            cyclic |= vbit;
        }
    }
    cyclic
}

#[inline]
fn all_writers_finite_u32(mut wmask: u32, ops: &[StackOp], finite_mask: u64) -> bool {
    while wmask != 0 {
        let idx = wmask.trailing_zeros() as usize;
        wmask &= wmask - 1;
        if (ops[idx].src_mask & finite_mask) == 0 {
            return false;
        }
    }
    true
}

fn expand_finite_mask(
    seed: u64,
    allowed: u64,
    writers_of: &[u32; MAX_STACK_VARS],
    ops: &[StackOp],
) -> u64 {
    let mut finite = seed;
    loop {
        let (mut added, mut cand) = (0u64, allowed & !finite);
        while cand != 0 {
            let v = cand.trailing_zeros() as usize;
            cand &= cand - 1;
            if all_writers_finite_u32(writers_of[v], ops, finite) {
                added |= 1u64 << v;
            }
        }
        if added == 0 {
            return finite;
        }
        finite |= added;
    }
}

fn try_resource_loop_stack(
    ops: &[StackOp],
    delta_op_mask: u32,
    finite_mask: u64,
    d0_adj: &[u64; MAX_STACK_VARS],
    d0_preds: &[u64; MAX_STACK_VARS],
    d0_active: u64,
) -> Option<EngineClass> {
    let (mut other_mask, mut dm) = (0u64, delta_op_mask);
    while dm != 0 {
        let idx = dm.trailing_zeros() as usize;
        dm &= dm - 1;
        let sm = ops[idx].src_mask;
        if (sm & finite_mask) == 0 {
            return None;
        }
        other_mask |= sm & !finite_mask;
    }
    let d0_cyclic = cyclic_nodes_u64(d0_adj, d0_preds, d0_active);
    let (mut reaches, mut frontier) = (d0_cyclic, d0_cyclic);
    while frontier != 0 {
        let u = frontier.trailing_zeros() as usize;
        frontier &= frontier - 1;
        let nxt = d0_adj[u] & !reaches;
        reaches |= nxt;
        frontier |= nxt;
    }
    let (any_a, any_b) = ((other_mask & !reaches) != 0, (other_mask & reaches) != 0);
    Some(match (any_a, any_b) {
        (false, true) => EngineClass::ResourceLoopAutonomousD0,
        (true, true) => EngineClass::ResourceLoopMixed,
        _ => EngineClass::ResourceLoopDeltaClosed,
    })
}

/// Zero-heap stack-bitmask `u64` L0 decoder and fast topology classifier.
///
/// Returns `Some(EngineClass)` with 100% exact parity against `classify_region_engine` for all
/// covered L0 classes (`PureD0Unguarded`, `GuardFlowD0`, `NonrenewableL0`, `FiniteSupplyL0`,
/// `ResourceLoop*`) when `ops <= 32` and `width <= 64`, or `None` to fall back cleanly.
#[must_use]
pub fn try_classify_l0_u64_fast(
    pid: u64,
    deltas_limit: Option<u64>,
    vars_limit: Option<u64>,
) -> Option<EngineClass> {
    if pid == 0 || vars_limit == Some(0) {
        return None;
    }
    if vars_limit == Some(1) {
        return Some(EngineClass::PureD0Unguarded);
    }
    let mut alphabet = [0u8; 18];
    let mut alpha_len = fill_flat_alphabet(&mut alphabet, vars_limit, deltas_limit != Some(0));
    if alpha_len == 0 {
        return None;
    }

    let (mut ops, mut n_ops, mut total, mut deltas) =
        ([StackOp::default(); MAX_STACK_OPS], 0usize, 0u32, 0u64);
    let (mut has_deltas, mut has_guards, mut cursor) = (false, false, pid);
    while cursor != 0 {
        if n_ops == MAX_STACK_OPS {
            return None;
        }
        cursor -= 1;
        let choice = (cursor % (alpha_len as u64)) as usize;
        cursor /= alpha_len as u64;
        let sid = alphabet[choice];
        let (op, next_total) = decode_roles_stack(
            &mut cursor,
            ORDINARY_SHAPES[sid as usize],
            total,
            vars_limit,
        )?;
        total = next_total;
        has_deltas |= op.nsrc == 2;
        has_guards |= op.nguard > 0;
        ops[n_ops] = op;
        n_ops += 1;
        if (sid & 1) != 0 {
            deltas += 1;
            if Some(deltas) == deltas_limit {
                alpha_len = fill_flat_alphabet(&mut alphabet, vars_limit, false);
            }
        }
    }

    classify_decoded_l0_stack(&ops[..n_ops], total as usize, has_deltas, has_guards)
}

/// Outcome of zero-heap stack classification: either an exact covered class, or the already-pruned
/// stack ops (`width <= 64`, `ops <= 32`) ready for direct `GeneralL0` sub-classification.
#[allow(clippy::large_enum_variant)]
pub(super) enum StackClassifyOutcome {
    Classified(EngineClass),
    GeneralL0 {
        pruned: [StackOp; MAX_STACK_OPS],
        plen: usize,
        had_dead: bool,
    },
}

/// Fast zero-heap classifier on an already-decoded slice of `StackOp`s (`width <= 64`),
/// returning the pruned stack ops on `GeneralL0` fallthrough to avoid re-decoding.
#[inline]
pub(super) fn classify_decoded_l0_stack_or_pruned(
    ops: &[StackOp],
    width: usize,
    has_deltas: bool,
    has_guards: bool,
) -> StackClassifyOutcome {
    if ops.is_empty() || width == 0 {
        return StackClassifyOutcome::Classified(EngineClass::TrivialNoOp);
    }
    if !has_deltas {
        return StackClassifyOutcome::Classified(d0_cls(has_guards));
    }

    let mut pruned = [StackOp::default(); MAX_STACK_OPS];
    let plen = prune_dead_at_cut_stack(ops, width, &mut pruned);
    let pops = &pruned[..plen];
    let (mut delta_op_mask, mut any_guard, mut target_mask, mut delta_src_mask) =
        (0u32, false, 0u64, 0u64);
    for (idx, op) in pops.iter().enumerate() {
        target_mask |= op.dst_mask;
        any_guard |= op.nguard > 0;
        if op.nsrc == 2 {
            delta_op_mask |= 1u32 << idx;
            delta_src_mask |= op.src_mask;
        }
    }
    if delta_op_mask == 0 {
        return StackClassifyOutcome::Classified(d0_cls(any_guard));
    }
    if (delta_src_mask & target_mask) == 0 {
        return StackClassifyOutcome::Classified(EngineClass::NonrenewableL0);
    }

    let (mut full_adj, mut full_preds) = ([0u64; MAX_STACK_VARS], [0u64; MAX_STACK_VARS]);
    let (mut d0_adj, mut d0_preds) = ([0u64; MAX_STACK_VARS], [0u64; MAX_STACK_VARS]);
    let (mut writers_of, mut active_full, mut active_d0) = ([0u32; MAX_STACK_VARS], 0u64, 0u64);
    for (idx, op) in pops.iter().enumerate() {
        let dm = op.dst_mask;
        if dm == 0 {
            continue;
        }
        let (op_bit, sm, is_d0) = (1u32 << idx, op.src_mask, op.nsrc == 1);
        active_full |= sm | dm;
        full_adj[op.s0 as usize] |= dm;
        if is_d0 {
            active_d0 |= sm | dm;
            d0_adj[op.s0 as usize] |= dm;
        } else {
            full_adj[op.s1 as usize] |= dm;
        }
        let mut tm = dm;
        while tm != 0 {
            let t = tm.trailing_zeros() as usize;
            tm &= tm - 1;
            writers_of[t] |= op_bit;
            full_preds[t] |= sm;
            if is_d0 {
                d0_preds[t] |= sm;
            }
        }
    }

    let wmask = width_mask(width);
    let acyclic = wmask & !cyclic_nodes_u64(&full_adj, &full_preds, active_full);
    let strict_finite = expand_finite_mask(wmask & !target_mask, acyclic, &writers_of, pops);
    if (delta_src_mask & !strict_finite) == 0 {
        return StackClassifyOutcome::Classified(EngineClass::FiniteSupplyL0);
    }
    let rl = |fm| try_resource_loop_stack(pops, delta_op_mask, fm, &d0_adj, &d0_preds, active_d0);
    if let Some(cls) = rl(strict_finite)
        .or_else(|| rl(expand_finite_mask(strict_finite, wmask, &writers_of, pops)))
    {
        return StackClassifyOutcome::Classified(cls);
    }
    StackClassifyOutcome::GeneralL0 {
        pruned,
        plen,
        had_dead: plen < ops.len(),
    }
}

/// Fast zero-heap classifier on an already-decoded slice of `StackOp`s (`width <= 64`).
#[inline]
pub(super) fn classify_decoded_l0_stack(
    ops: &[StackOp],
    width: usize,
    has_deltas: bool,
    has_guards: bool,
) -> Option<EngineClass> {
    match classify_decoded_l0_stack_or_pruned(ops, width, has_deltas, has_guards) {
        StackClassifyOutcome::Classified(cls) => Some(cls),
        StackClassifyOutcome::GeneralL0 { .. } => None,
    }
}
