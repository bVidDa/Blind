//! Stack `u64` tree decoder, role-selection bitmask utilities, and `DecodedTreeTail`
//! scratch state for `census_fast_tree`.
//!
//! Zero `unsafe`, zero `f32`/`f64`, `wasm32`-clean, overflow-safe through `u64::MAX`.

use crate::census::FAST_L1H1_D0_REGIME_LABELS;
use crate::hierarchy::l1h1_d0::classify_l1h1_d0_body_regime_direct;
use blind_codec::alphabet::{shape_of, ORDINARY_SHAPES};
use blind_codec::Limits;
use blind_ir::CompactOp;
use rustc_hash::FxHashMap;
use smallvec::SmallVec;
use std::cell::RefCell;

pub(super) const MAX_TREE_OPS: usize = 32;
pub(super) const MAX_TREE_VARS: usize = 64;
pub(super) const MAX_TREE_DEPTH: usize = 16;
pub(super) const MAX_TOP_CALLS: usize = 16;
pub(super) const MAX_ROOT_DELTAS: usize = 16;
const L1H1_REGIME_CACHE_CAP: usize = 32_768;

type L1H1BodyKey = (SmallVec<[CompactOp; 8]>, u8, u8);
pub(super) type RawStackOp = (u64, u64, u64, u8, u8, u8, u8, u8);

thread_local! {
    static L1H1_REGIME_CACHE: RefCell<FxHashMap<L1H1BodyKey, Option<u8>>> =
        RefCell::new(FxHashMap::default());
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum FastTreeLimits {
    L0,
    D0,
    L1H1D0,
    Default,
}

impl FastTreeLimits {
    #[inline]
    pub(crate) fn from_limits(limits: &Limits) -> Option<Self> {
        if *limits == Limits::l0() {
            Some(Self::L0)
        } else if *limits == Limits::d0() {
            Some(Self::D0)
        } else if *limits == Limits::l1h1_d0() {
            Some(Self::L1H1D0)
        } else if *limits == Limits::default() {
            Some(Self::Default)
        } else {
            None
        }
    }

    #[inline]
    pub(super) const fn root_alpha(self) -> u64 {
        match self {
            Self::L0 => 18,
            Self::D0 | Self::L1H1D0 => 13,
            Self::Default => 22,
        }
    }

    #[inline]
    pub(super) fn to_limits(self) -> Limits {
        match self {
            Self::L0 => Limits::l0(),
            Self::D0 => Limits::d0(),
            Self::L1H1D0 => Limits::l1h1_d0(),
            Self::Default => Limits::default(),
        }
    }
}

#[derive(Clone, Copy, Default)]
pub(super) struct TreeOp {
    pub(super) src_mask: u64,
    pub(super) guard_mask: u64,
    pub(super) dst_mask: u64,
    pub(super) s0: u8,
    pub(super) s1: u8,
    pub(super) nsrc: u8,
    pub(super) nguard: u8,
    pub(super) ndst: u8,
}

impl TreeOp {
    #[inline]
    pub(super) const fn to_raw(self) -> RawStackOp {
        (
            self.src_mask,
            self.guard_mask,
            self.dst_mask,
            self.s0,
            self.s1,
            self.nsrc,
            self.nguard,
            self.ndst,
        )
    }
}

#[derive(Clone, Copy, Default)]
pub(super) struct TopCallInfo {
    pub(super) timer: u8,
    pub(super) guard: u8,
    pub(super) body_ops: u8,
    pub(super) header_mask: u64,
    pub(super) body_vars: u64,
    pub(super) child_has_deltas: bool,
    pub(super) child_has_guards: bool,
}

const fn make_first_tree_ops() -> [TreeOp; 18] {
    let mut out = [TreeOp {
        src_mask: 0,
        guard_mask: 0,
        dst_mask: 0,
        s0: 0,
        s1: 0,
        nsrc: 0,
        nguard: 0,
        ndst: 0,
    }; 18];
    let mut sid = 0usize;
    while sid < 18 {
        let (s, c, a) = ORDINARY_SHAPES[sid];
        let mut op = out[sid];
        op.nsrc = s;
        op.nguard = c;
        op.ndst = a;
        let mut v = 0u32;
        if s >= 1 {
            op.src_mask |= 1u64 << v;
            op.s0 = v as u8;
            v += 1;
        }
        if s >= 2 {
            op.src_mask |= 1u64 << v;
            op.s1 = v as u8;
            v += 1;
        }
        let mut i = 0;
        while i < c {
            op.guard_mask |= 1u64 << v;
            v += 1;
            i += 1;
        }
        i = 0;
        while i < a {
            op.dst_mask |= 1u64 << v;
            v += 1;
            i += 1;
        }
        out[sid] = op;
        sid += 1;
    }
    out
}

pub(super) const FIRST_TREE_OPS: [TreeOp; 18] = make_first_tree_ops();
pub(super) const L0_WIDTH_GROUPS: [(u32, &[usize]); 6] = [
    (1, &[0]),
    (2, &[1, 2, 6]),
    (3, &[3, 4, 7, 8, 12]),
    (4, &[5, 9, 10, 13, 14]),
    (5, &[11, 15, 16]),
    (6, &[17]),
];
pub(super) const D0_WIDTH_GROUPS: [(u32, &[usize]); 5] = [
    (1, &[0]),
    (2, &[1, 3]),
    (3, &[2, 4, 6]),
    (4, &[5, 7]),
    (5, &[8]),
];
pub(super) const FIRST_CALL_SPECS: [(u8, u8, u8, u32); 4] = [
    (0, 255, 255, 1),
    (0, 1, 255, 2),
    (0, 255, 1, 2),
    (0, 1, 2, 3),
];

#[inline]
pub(crate) const fn width_mask(total: u32) -> u64 {
    if total >= 64 {
        u64::MAX
    } else {
        (1u64 << total) - 1
    }
}

/// Portable zero-unsafe SWAR `n`-th set bit index (`0 <= n < x.count_ones()`), `wasm32`-clean.
#[inline]
pub(crate) fn nth_set_bit(x: u64, mut n: u32) -> u32 {
    let s2 = x - ((x >> 1) & 0x5555_5555_5555_5555);
    let s4 = (s2 & 0x3333_3333_3333_3333) + ((s2 >> 2) & 0x3333_3333_3333_3333);
    let s8 = (s4 + (s4 >> 4)) & 0x0F0F_0F0F_0F0F_0F0F;
    let s16 = s8 + (s8 >> 8);
    let s32 = s16 + (s16 >> 16);
    let mut pos = 0u32;
    let c32 = (s32 & 0xFF) as u32;
    if n >= c32 {
        n -= c32;
        pos += 32;
    }
    for (src, mask, step) in [(s16, 0xFF, 16), (s8, 0xFF, 8), (s4, 0x0F, 4), (s2, 0x03, 2)] {
        let c = ((src >> pos) & mask) as u32;
        if n >= c {
            n -= c;
            pos += step;
        }
    }
    pos + u32::from(n >= ((x >> pos) & 1) as u32)
}

#[inline]
fn push_tree_var(op: &mut TreeOp, gi: usize, var: u32) {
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

/// Fast division/remainder specializing small constant divisors (`2..=23`) to
/// compile-time magic multiplications instead of hardware `u64` `DIV`.
#[inline(always)]
fn div_rem_small(n: u64, d: u64) -> (u64, u64) {
    match d {
        1 => (n, 0),
        2 => (n >> 1, n & 1),
        3 => (n / 3, n % 3),
        4 => (n >> 2, n & 3),
        5 => (n / 5, n % 5),
        6 => (n / 6, n % 6),
        7 => (n / 7, n % 7),
        8 => (n >> 3, n & 7),
        9 => (n / 9, n % 9),
        10 => (n / 10, n % 10),
        11 => (n / 11, n % 11),
        12 => (n / 12, n % 12),
        13 => (n / 13, n % 13),
        14 => (n / 14, n % 14),
        18 => (n / 18, n % 18),
        22 => (n / 22, n % 22),
        23 => (n / 23, n % 23),
        _ => (n / d, n % d),
    }
}

#[inline]
fn read_roles_masked(
    cursor: &mut u64,
    shape: (u8, u8, u8),
    mut total: u32,
    blocked_mask: u64,
) -> Option<(TreeOp, u32)> {
    let mut avail_mask = width_mask(total) & !blocked_mask;
    let mut available = avail_mask.count_ones();
    let mut op = TreeOp::default();
    for (gi, count) in [shape.0 as usize, shape.1 as usize, shape.2 as usize]
        .into_iter()
        .enumerate()
    {
        let (mut old_mask, mut old_len, mut start) = (0u64, 0usize, 0u32);
        for _ in 0..count {
            if start == available {
                break;
            }
            let radix = u64::from(available - start + 1);
            let (q, choice) = div_rem_small(*cursor, radix);
            *cursor = q;
            if choice == 0 {
                break;
            }
            start += choice as u32;
            let var = nth_set_bit(avail_mask, start - 1);
            push_tree_var(&mut op, gi, var);
            old_mask |= 1u64 << var;
            old_len += 1;
        }
        let fresh = (count - old_len) as u32;
        if total + fresh > MAX_TREE_VARS as u32 {
            return None;
        }
        for off in 0..fresh {
            push_tree_var(&mut op, gi, total + off);
        }
        total += fresh;
        avail_mask &= !old_mask;
        available -= old_len as u32;
    }
    Some((op, total))
}

fn cached_l1h1_regime_slot(body_ops: &[TreeOp], call_guard: u8) -> Option<u8> {
    let (mut map, mut next_local) = ([255u8; MAX_TREE_VARS], 0u8);
    let mut intern = |pv: u32| -> u32 {
        let slot = &mut map[pv as usize];
        if *slot == 255 {
            *slot = next_local;
            next_local += 1;
        }
        u32::from(*slot)
    };
    let mut local_ops: SmallVec<[CompactOp; 8]> = SmallVec::with_capacity(body_ops.len());
    for op in body_ops {
        let s0 = intern(u32::from(op.s0));
        let (mut guards, mut gm, mut gi) = ([0u32; 2], op.guard_mask, 0usize);
        while gm != 0 {
            guards[gi] = intern(gm.trailing_zeros());
            gm &= gm - 1;
            gi += 1;
        }
        if gi == 2 && guards[0] > guards[1] {
            guards.swap(0, 1);
        }
        let (mut targets, mut dm, mut di) = ([0u32; 2], op.dst_mask, 0usize);
        while dm != 0 {
            targets[di] = intern(dm.trailing_zeros());
            dm &= dm - 1;
            di += 1;
        }
        if di == 2 && targets[0] > targets[1] {
            targets.swap(0, 1);
        }
        local_ops.push(CompactOp {
            sources: [s0, 0],
            guards,
            targets,
            nsrc: 1,
            nguard: gi as u8,
            ntarget: di as u8,
        });
    }
    let guard_local = if call_guard == 255 {
        255u8
    } else {
        map[call_guard as usize]
    };
    let key: L1H1BodyKey = (local_ops, next_local, guard_local);
    if let Some(hit) = L1H1_REGIME_CACHE.with(|c| c.borrow().get(&key).copied()) {
        return hit;
    }
    let gl_opt = (guard_local != 255).then_some(guard_local as usize);
    let rslot = classify_l1h1_d0_body_regime_direct(&key.0, next_local as usize, gl_opt)
        .and_then(|label| FAST_L1H1_D0_REGIME_LABELS.iter().position(|&l| l == label))
        .map(|idx| idx as u8);
    L1H1_REGIME_CACHE.with(|c| {
        let mut m = c.borrow_mut();
        if m.len() >= L1H1_REGIME_CACHE_CAP {
            m.clear();
        }
        m.insert(key, rslot);
    });
    rslot
}

/// Reusable scratch buffer holding decoded tree-tail facts across `q` groups.
pub(super) struct DecodedTreeTail {
    pub(super) width: usize,
    pub(super) max_depth: u8,
    pub(super) total_calls: u8,
    pub(super) has_deltas: bool,
    pub(super) has_guards: bool,
    pub(super) writes_mask: u64,
    pub(super) flat_ops: [RawStackOp; MAX_TREE_OPS],
    pub(super) flat_len: usize,
    pub(super) root_ordinary_ops: u16,
    pub(super) all_calls_single_op: bool,
    pub(super) lead_flat_vars: u64,
    pub(super) rest_once: u64,
    pub(super) rest_multi: u64,
    pub(super) root_flat_guards: u64,
    pub(super) root_in_d: u64,
    pub(super) root_non_r: u64,
    pub(super) root_deltas: [TreeOp; MAX_ROOT_DELTAS],
    pub(super) n_root_deltas: usize,
    pub(super) top_calls: [TopCallInfo; MAX_TOP_CALLS],
    pub(super) n_top_calls: usize,
    pub(super) l1h1_rslot: Option<u8>,
    body_ops: [TreeOp; MAX_TREE_OPS],
    frames: [u64; MAX_TREE_DEPTH],
}

impl DecodedTreeTail {
    pub(super) fn new() -> Self {
        Self {
            width: 0,
            max_depth: 0,
            total_calls: 0,
            has_deltas: false,
            has_guards: false,
            writes_mask: 0,
            flat_ops: [(0, 0, 0, 0, 0, 0, 0, 0); MAX_TREE_OPS],
            flat_len: 0,
            root_ordinary_ops: 0,
            all_calls_single_op: false,
            lead_flat_vars: 0,
            rest_once: 0,
            rest_multi: 0,
            root_flat_guards: 0,
            root_in_d: 0,
            root_non_r: 0,
            root_deltas: [TreeOp::default(); MAX_ROOT_DELTAS],
            n_root_deltas: 0,
            top_calls: [TopCallInfo::default(); MAX_TOP_CALLS],
            n_top_calls: 0,
            l1h1_rslot: None,
            body_ops: [TreeOp::default(); MAX_TREE_OPS],
            frames: [0u64; MAX_TREE_DEPTH],
        }
    }
}

/// Decodes a tree tail into the reusable scratch buffer `tail`, returning `false` on overflow.
pub(super) fn decode_tree_into(
    tail: &mut DecodedTreeTail,
    mode: FastTreeLimits,
    mut cursor: u64,
    mut total: u32,
    init_call: Option<(u8, u8, u8)>,
) -> bool {
    let (mut depth, mut blocked_mask) = (0usize, 0u64);
    let (mut first, mut children, mut max_depth, mut total_calls) = (false, 0u8, 0u8, 0u8);
    let (mut has_deltas, mut has_guards, mut writes_mask) = (false, false, 0u64);
    let mut flat_len = usize::from(init_call.is_none() && total > 0);
    let mut root_ordinary_ops = 0u16;
    let (mut lead_flat_vars, mut cur_flat_vars, mut rest_once, mut rest_multi) =
        (0u64, 0u64, 0u64, 0u64);
    let (mut root_flat_guards, mut root_in_d, mut root_non_r) = (0u64, 0u64, 0u64);
    let (mut n_root_deltas, mut n_top_calls, mut body_len, mut seen_call) =
        (0usize, 0usize, 0usize, false);

    if let Some((timer, guard, counter)) = init_call {
        let controls = (1u64 << timer) | if counter == 255 { 0 } else { 1u64 << counter };
        let gbit = if guard == 255 { 0 } else { 1u64 << guard };
        tail.frames[0] = controls;
        depth = 1;
        blocked_mask = controls;
        first = true;
        children = 1;
        max_depth = 1;
        total_calls = 1;
        seen_call = true;
        writes_mask = controls;
        has_guards = guard != 255;
        tail.top_calls[0] = TopCallInfo {
            timer,
            guard,
            body_ops: 0,
            header_mask: controls | gbit,
            body_vars: 0,
            child_has_deltas: false,
            child_has_guards: false,
        };
        n_top_calls = 1;
    }

    let allow_deltas = matches!(mode, FastTreeLimits::L0 | FastTreeLimits::Default);
    while cursor != 0 || first {
        let allow_calls = match mode {
            FastTreeLimits::L0 => false,
            FastTreeLimits::D0 | FastTreeLimits::Default => true,
            FastTreeLimits::L1H1D0 => depth == 0 && children == 0,
        };
        let alpha_len: u64 = match (allow_deltas, allow_calls) {
            (true, false) => 18,
            (false, false) => 9,
            (false, true) => 13,
            (true, true) => 22,
        };
        let radix = alpha_len + u64::from(depth > 0 && !first);
        if !first {
            cursor -= 1;
        }
        let (next_cursor, choice) = div_rem_small(cursor, radix);
        cursor = next_cursor;
        if choice == alpha_len {
            depth -= 1;
            blocked_mask &= !tail.frames[depth];
            cursor += 1;
            first = false;
            if depth == 0 {
                let tc = &tail.top_calls[n_top_calls - 1];
                let cm = tc.header_mask | tc.body_vars;
                rest_multi |= rest_once & cm;
                rest_once |= cm;
                root_non_r |= cm;
            }
            continue;
        }
        let sid: u8 = if allow_deltas {
            choice as u8
        } else if choice < 9 {
            (choice * 2) as u8
        } else {
            18 + (choice - 9) as u8
        };
        let Some((op, next_total)) =
            read_roles_masked(&mut cursor, shape_of(sid), total, blocked_mask)
        else {
            return false;
        };
        total = next_total;

        if sid < 18 {
            first = false;
            let (is_delta, is_guard) = (op.nsrc == 2, op.nguard > 0);
            has_deltas |= is_delta;
            has_guards |= is_guard;
            writes_mask |= op.src_mask | op.dst_mask;
            let vmask = op.src_mask | op.guard_mask | op.dst_mask;
            if depth == 0 {
                root_ordinary_ops = root_ordinary_ops.saturating_add(1);
                if !seen_call {
                    if flat_len == MAX_TREE_OPS {
                        return false;
                    }
                    lead_flat_vars |= vmask;
                    tail.flat_ops[flat_len] = op.to_raw();
                    flat_len += 1;
                } else {
                    cur_flat_vars |= vmask;
                }
                root_flat_guards |= op.guard_mask;
                root_non_r |= op.dst_mask;
                if is_delta {
                    if n_root_deltas == MAX_ROOT_DELTAS {
                        return false;
                    }
                    root_in_d |= op.src_mask;
                    tail.root_deltas[n_root_deltas] = op;
                    n_root_deltas += 1;
                } else {
                    root_non_r |= op.src_mask;
                }
            } else {
                let tc = &mut tail.top_calls[n_top_calls - 1];
                tc.body_vars |= vmask;
                tc.child_has_deltas |= is_delta;
                tc.child_has_guards |= is_guard;
                if depth == 1 {
                    tc.body_ops = tc.body_ops.saturating_add(1);
                    if total_calls == 1 && !has_deltas {
                        if body_len == MAX_TREE_OPS {
                            return false;
                        }
                        tail.body_ops[body_len] = op;
                        body_len += 1;
                    }
                }
            }
        } else {
            if depth == MAX_TREE_DEPTH {
                return false;
            }
            let guard = if op.nguard == 1 {
                op.guard_mask.trailing_zeros() as u8
            } else {
                255
            };
            let controls = op.src_mask | op.dst_mask;
            let hmask = controls | op.guard_mask;
            writes_mask |= controls;
            has_guards |= guard != 255;
            if depth == 0 {
                if seen_call && cur_flat_vars != 0 {
                    rest_multi |= rest_once & cur_flat_vars;
                    rest_once |= cur_flat_vars;
                    cur_flat_vars = 0;
                }
                seen_call = true;
                if n_top_calls == MAX_TOP_CALLS {
                    return false;
                }
                tail.top_calls[n_top_calls] = TopCallInfo {
                    timer: op.s0,
                    guard,
                    body_ops: 0,
                    header_mask: hmask,
                    body_vars: 0,
                    child_has_deltas: false,
                    child_has_guards: false,
                };
                n_top_calls += 1;
            } else {
                let tc = &mut tail.top_calls[n_top_calls - 1];
                tc.body_vars |= hmask;
                tc.child_has_guards |= guard != 255;
            }
            tail.frames[depth] = controls;
            depth += 1;
            blocked_mask |= controls;
            max_depth = max_depth.max(depth as u8);
            total_calls = total_calls.saturating_add(1);
            children = children.saturating_add(1);
            first = true;
        }
    }

    if depth > 0 {
        let tc = &tail.top_calls[n_top_calls - 1];
        let cm = tc.header_mask | tc.body_vars;
        rest_multi |= rest_once & cm;
        rest_once |= cm;
        root_non_r |= cm;
    } else if seen_call && cur_flat_vars != 0 {
        rest_multi |= rest_once & cur_flat_vars;
        rest_once |= cur_flat_vars;
    }

    let l1h1_rslot = if total_calls == 1 && max_depth == 1 && !has_deltas && body_len > 0 {
        cached_l1h1_regime_slot(&tail.body_ops[..body_len], tail.top_calls[0].guard)
    } else {
        None
    };

    let all_calls_single_op = max_depth == 1
        && n_top_calls > 0
        && tail.top_calls[..n_top_calls]
            .iter()
            .all(|tc| tc.body_ops == 1 && ((tc.body_vars >> tc.timer) & 1) == 0);

    tail.width = total as usize;
    tail.max_depth = max_depth;
    tail.total_calls = total_calls;
    tail.has_deltas = has_deltas;
    tail.has_guards = has_guards;
    tail.writes_mask = writes_mask;
    tail.flat_len = flat_len;
    tail.root_ordinary_ops = root_ordinary_ops;
    tail.all_calls_single_op = all_calls_single_op;
    tail.lead_flat_vars = lead_flat_vars;
    tail.rest_once = rest_once;
    tail.rest_multi = rest_multi;
    tail.root_flat_guards = root_flat_guards;
    tail.root_in_d = root_in_d;
    tail.root_non_r = root_non_r;
    tail.n_root_deltas = n_root_deltas;
    tail.n_top_calls = n_top_calls;
    tail.l1h1_rslot = l1h1_rslot;
    true
}
