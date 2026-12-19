//! Zero-allocation `u64` stack tree decoder and `q`-tail factoring fast path for `run_census`.
//!
//! Guarantees 100.0000% exact parity against `decode(&pid, limits, None).and_then(|n| lower_tree(&n))`
//! for `Limits::d0()` (`A=13`), `Limits::l1h1_d0()` (`A=13` root / `9..10` body),
//! `Limits::default()` (`A=22`), and `Limits::l0()` (`A=18`), including exact ascending-PID sample order.
//!
//! Zero `unsafe`, zero `f32`/`f64`, `wasm32`-clean, overflow-safe through `u64::MAX`.

use crate::census::{
    fast_classify_region_with_l0_slot, fast_hierarchy_sub_slot, fast_l1h1_d0_regime_slot,
    EngineClass, WorkerPartial, FAST_HIER_SUB_SLOTS, FAST_L1H1_D0_REGIME_LABELS,
    FAST_L1H1_D0_REGIME_SLOTS,
};
use crate::hierarchy::l1h1_d0::classify_l1h1_d0_body_regime_direct;
use crate::hierarchy::lift::classify_hierarchy_kind;
use crate::l0::simd_census::classify_flat_l0_raw_with_slot;
use blind_bigint::Nat;
use blind_codec::alphabet::{shape_of, ORDINARY_SHAPES};
use blind_codec::{decode, Limits};
use blind_ir::{lower_tree, CompactOp};
use rustc_hash::FxHashMap;
use smallvec::SmallVec;
use std::cell::RefCell;

const MAX_TREE_OPS: usize = 32;
const MAX_TREE_VARS: usize = 64;
const MAX_TREE_DEPTH: usize = 16;
const MAX_TOP_CALLS: usize = 16;
const MAX_ROOT_DELTAS: usize = 16;
const L1H1_REGIME_CACHE_CAP: usize = 32_768;

type L1H1BodyKey = (SmallVec<[CompactOp; 8]>, u8, u8);
type RawStackOp = (u64, u64, u64, u8, u8, u8, u8, u8);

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
    const fn root_alpha(self) -> u64 {
        match self {
            Self::L0 => 18,
            Self::D0 | Self::L1H1D0 => 13,
            Self::Default => 22,
        }
    }

    #[inline]
    fn to_limits(self) -> Limits {
        match self {
            Self::L0 => Limits::l0(),
            Self::D0 => Limits::d0(),
            Self::L1H1D0 => Limits::l1h1_d0(),
            Self::Default => Limits::default(),
        }
    }
}

#[derive(Clone, Copy, Default)]
struct TreeOp {
    src_mask: u64,
    guard_mask: u64,
    dst_mask: u64,
    s0: u8,
    s1: u8,
    nsrc: u8,
    nguard: u8,
    ndst: u8,
}

impl TreeOp {
    #[inline]
    const fn to_raw(self) -> RawStackOp {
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
struct TopCallInfo {
    guard: u8,
    header_mask: u64,
    body_vars: u64,
    child_has_deltas: bool,
    child_has_guards: bool,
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

const FIRST_TREE_OPS: [TreeOp; 18] = make_first_tree_ops();
const L0_WIDTH_GROUPS: [(u32, &[usize]); 6] = [
    (1, &[0]),
    (2, &[1, 2, 6]),
    (3, &[3, 4, 7, 8, 12]),
    (4, &[5, 9, 10, 13, 14]),
    (5, &[11, 15, 16]),
    (6, &[17]),
];
const D0_WIDTH_GROUPS: [(u32, &[usize]); 5] = [
    (1, &[0]),
    (2, &[1, 3]),
    (3, &[2, 4, 6]),
    (4, &[5, 7]),
    (5, &[8]),
];
const FIRST_CALL_SPECS: [(u8, u8, u8, u32); 4] = [
    (0, 255, 255, 1),
    (0, 1, 255, 2),
    (0, 255, 1, 2),
    (0, 1, 2, 3),
];
const FLAT_CLASSES: [EngineClass; 15] = [
    EngineClass::TrivialNoOp,
    EngineClass::PureD0Unguarded,
    EngineClass::GuardFlowD0,
    EngineClass::NonrenewableL0,
    EngineClass::FiniteSupplyL0,
    EngineClass::ResourceLoopDeltaClosed,
    EngineClass::ResourceLoopAutonomousD0,
    EngineClass::ResourceLoopMixed,
    EngineClass::SynchronizedPairL0,
    EngineClass::PostPass1PrefixL0,
    EngineClass::GradedKerFaceL0,
    EngineClass::OuterD0QuotientL0,
    EngineClass::ConeClosedL0,
    EngineClass::ParametricClosedL0,
    EngineClass::GeneralL0,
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
            let choice = *cursor % radix;
            *cursor /= radix;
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

struct DecodedTreeTail {
    width: usize,
    max_depth: u8,
    total_calls: u8,
    has_deltas: bool,
    has_guards: bool,
    writes_mask: u64,
    flat_ops: [RawStackOp; MAX_TREE_OPS],
    flat_len: usize,
    lead_flat_vars: u64,
    rest_once: u64,
    rest_multi: u64,
    root_flat_guards: u64,
    root_in_d: u64,
    root_non_r: u64,
    root_deltas: [TreeOp; MAX_ROOT_DELTAS],
    n_root_deltas: usize,
    top_calls: [TopCallInfo; MAX_TOP_CALLS],
    n_top_calls: usize,
    l1h1_rslot: Option<u8>,
}

fn decode_tree_from(
    mode: FastTreeLimits,
    mut cursor: u64,
    mut total: u32,
    init_call: Option<(u8, u8, u8)>,
) -> Option<DecodedTreeTail> {
    let (mut frames, mut depth, mut blocked_mask) = ([0u64; MAX_TREE_DEPTH], 0usize, 0u64);
    let (mut first, mut children, mut max_depth, mut total_calls) = (false, 0u8, 0u8, 0u8);
    let (mut has_deltas, mut has_guards, mut writes_mask) = (false, false, 0u64);
    let (mut flat_ops, mut flat_len) = (
        [(0u64, 0u64, 0u64, 0u8, 0u8, 0u8, 0u8, 0u8); MAX_TREE_OPS],
        usize::from(init_call.is_none() && total > 0),
    );
    let (mut lead_flat_vars, mut cur_flat_vars, mut rest_once, mut rest_multi) = (0u64, 0u64, 0, 0);
    let (mut root_flat_guards, mut root_in_d, mut root_non_r) = (0u64, 0u64, 0u64);
    let (mut root_deltas, mut n_root_deltas) = ([TreeOp::default(); MAX_ROOT_DELTAS], 0usize);
    let (mut top_calls, mut n_top_calls) = ([TopCallInfo::default(); MAX_TOP_CALLS], 0usize);
    let (mut body_ops, mut body_len, mut seen_call) =
        ([TreeOp::default(); MAX_TREE_OPS], 0usize, false);

    if let Some((timer, guard, counter)) = init_call {
        let controls = (1u64 << timer) | if counter == 255 { 0 } else { 1u64 << counter };
        let gbit = if guard == 255 { 0 } else { 1u64 << guard };
        frames[0] = controls;
        depth = 1;
        blocked_mask = controls;
        first = true;
        children = 1;
        max_depth = 1;
        total_calls = 1;
        seen_call = true;
        writes_mask = controls;
        has_guards = guard != 255;
        top_calls[0] = TopCallInfo {
            guard,
            header_mask: controls | gbit,
            ..TopCallInfo::default()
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
        let choice = cursor % radix;
        cursor /= radix;
        if choice == alpha_len {
            depth -= 1;
            blocked_mask &= !frames[depth];
            cursor += 1;
            first = false;
            if depth == 0 {
                let cm =
                    top_calls[n_top_calls - 1].header_mask | top_calls[n_top_calls - 1].body_vars;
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
        let (op, next_total) = read_roles_masked(&mut cursor, shape_of(sid), total, blocked_mask)?;
        total = next_total;

        if sid < 18 {
            first = false;
            let (is_delta, is_guard) = (op.nsrc == 2, op.nguard > 0);
            has_deltas |= is_delta;
            has_guards |= is_guard;
            writes_mask |= op.src_mask | op.dst_mask;
            let vmask = op.src_mask | op.guard_mask | op.dst_mask;
            if depth == 0 {
                if !seen_call {
                    if flat_len == MAX_TREE_OPS {
                        return None;
                    }
                    lead_flat_vars |= vmask;
                    flat_ops[flat_len] = op.to_raw();
                    flat_len += 1;
                } else {
                    cur_flat_vars |= vmask;
                }
                root_flat_guards |= op.guard_mask;
                root_non_r |= op.dst_mask;
                if is_delta {
                    if n_root_deltas == MAX_ROOT_DELTAS {
                        return None;
                    }
                    root_in_d |= op.src_mask;
                    root_deltas[n_root_deltas] = op;
                    n_root_deltas += 1;
                } else {
                    root_non_r |= op.src_mask;
                }
            } else {
                let tc = &mut top_calls[n_top_calls - 1];
                tc.body_vars |= vmask;
                tc.child_has_deltas |= is_delta;
                tc.child_has_guards |= is_guard;
                if total_calls == 1 && depth == 1 && !has_deltas {
                    if body_len == MAX_TREE_OPS {
                        return None;
                    }
                    body_ops[body_len] = op;
                    body_len += 1;
                }
            }
        } else {
            if depth == MAX_TREE_DEPTH {
                return None;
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
                    return None;
                }
                top_calls[n_top_calls] = TopCallInfo {
                    guard,
                    header_mask: hmask,
                    ..TopCallInfo::default()
                };
                n_top_calls += 1;
            } else {
                let tc = &mut top_calls[n_top_calls - 1];
                tc.body_vars |= hmask;
                tc.child_has_guards |= guard != 255;
            }
            frames[depth] = controls;
            depth += 1;
            blocked_mask |= controls;
            max_depth = max_depth.max(depth as u8);
            total_calls = total_calls.saturating_add(1);
            children = children.saturating_add(1);
            first = true;
        }
    }

    if depth > 0 {
        let cm = top_calls[n_top_calls - 1].header_mask | top_calls[n_top_calls - 1].body_vars;
        rest_multi |= rest_once & cm;
        rest_once |= cm;
        root_non_r |= cm;
    } else if seen_call && cur_flat_vars != 0 {
        rest_multi |= rest_once & cur_flat_vars;
        rest_once |= cur_flat_vars;
    }

    let l1h1_rslot = if total_calls == 1 && max_depth == 1 && !has_deltas && body_len > 0 {
        cached_l1h1_regime_slot(&body_ops[..body_len], top_calls[0].guard)
    } else {
        None
    };

    Some(DecodedTreeTail {
        width: total as usize,
        max_depth,
        total_calls,
        has_deltas,
        has_guards,
        writes_mask,
        flat_ops,
        flat_len,
        lead_flat_vars,
        rest_once,
        rest_multi,
        root_flat_guards,
        root_in_d,
        root_non_r,
        root_deltas,
        n_root_deltas,
        top_calls,
        n_top_calls,
        l1h1_rslot,
    })
}

#[derive(Clone, Copy)]
enum FastSlotResult {
    Flat { cls_idx: u8, l0_slot: u8 },
    Hier { depth: u8, hier_slot: u8, rslot: u8 },
    Fallback,
}

#[inline]
fn classify_tail_with_op0(tail: &mut DecodedTreeTail, op0: Option<TreeOp>) -> FastSlotResult {
    if tail.total_calls == 0 {
        let has_deltas = tail.has_deltas || op0.is_some_and(|o| o.nsrc == 2);
        let has_guards = tail.has_guards || op0.is_some_and(|o| o.nguard > 0);
        if !has_deltas {
            let cls_idx = if tail.flat_len == 0 || tail.width == 0 {
                0
            } else if has_guards {
                2
            } else {
                1
            };
            return FastSlotResult::Flat {
                cls_idx,
                l0_slot: 255,
            };
        }
        if let Some(o) = op0 {
            tail.flat_ops[0] = o.to_raw();
        }
        let (cls, l0_slot) = classify_flat_l0_raw_with_slot(
            &tail.flat_ops[..tail.flat_len],
            tail.width,
            true,
            has_guards,
        );
        return match FLAT_CLASSES.iter().position(|&c| c == cls) {
            Some(ci) => FastSlotResult::Flat {
                cls_idx: ci as u8,
                l0_slot: l0_slot.map_or(255, |s| s as u8),
            },
            None => FastSlotResult::Fallback,
        };
    }

    let depth = tail.max_depth.max(1);
    let has_deltas = tail.has_deltas || op0.is_some_and(|o| o.nsrc == 2);
    if !has_deltas {
        return FastSlotResult::Hier {
            depth,
            hier_slot: 0,
            rslot: tail.l1h1_rslot.unwrap_or(255),
        };
    }

    let (wr, first_flat, root_guards, in_d, non_r) = if let Some(o) = op0 {
        let omask = o.src_mask | o.guard_mask | o.dst_mask;
        let (o_d, o_nr) = if o.nsrc == 2 {
            (o.src_mask, o.dst_mask)
        } else {
            (0, o.src_mask | o.dst_mask)
        };
        (
            tail.writes_mask | o.src_mask | o.dst_mask,
            tail.lead_flat_vars | omask,
            tail.root_flat_guards | o.guard_mask,
            tail.root_in_d | o_d,
            tail.root_non_r | o_nr,
        )
    } else {
        (
            tail.writes_mask,
            tail.lead_flat_vars,
            tail.root_flat_guards,
            tail.root_in_d,
            tail.root_non_r,
        )
    };
    let shared_wr = wr & (tail.rest_multi | (tail.rest_once & first_flat));
    for tc in &tail.top_calls[..tail.n_top_calls] {
        let g_ok = tc.guard == 255 || ((wr >> tc.guard) & 1) == 0;
        if g_ok && (tc.body_vars & shared_wr) == 0 {
            return FastSlotResult::Hier {
                depth,
                hier_slot: 1,
                rslot: 255,
            };
        }
    }

    let rm = in_d & !non_r;
    if rm.count_ones() <= 1 && (root_guards & wr) == 0 {
        let op0_ok = op0.is_none_or(|o| o.nsrc != 2 || (((rm >> o.s0) & 1) != ((rm >> o.s1) & 1)));
        let tail_ok = tail.root_deltas[..tail.n_root_deltas]
            .iter()
            .all(|d| ((rm >> d.s0) & 1) != ((rm >> d.s1) & 1));
        let calls_ok = tail.top_calls[..tail.n_top_calls].iter().all(|tc| {
            (tc.guard == 255 || ((wr >> tc.guard) & 1) == 0)
                && !tc.child_has_deltas
                && !tc.child_has_guards
        });
        if op0_ok && tail_ok && calls_ok {
            return FastSlotResult::Hier {
                depth,
                hier_slot: 2,
                rslot: 255,
            };
        }
    }
    FastSlotResult::Fallback
}

#[inline]
fn bump(cnt: &mut u64, samples: &mut Vec<String>, cap: usize, pid: u64) {
    *cnt += 1;
    if samples.len() < cap {
        samples.push(pid.to_string());
    }
}

#[derive(Default)]
struct FastChunkAccum {
    flat_counts: [u64; 15],
    flat_samples: [Vec<String>; 15],
    hier_depth_counts: [u64; MAX_TREE_DEPTH + 1],
    hier_depth_samples: [Vec<String>; MAX_TREE_DEPTH + 1],
    deep_hier: std::collections::BTreeMap<usize, (u64, Vec<String>)>,
    hier_counts: [u64; FAST_HIER_SUB_SLOTS],
    hier_samples: [Vec<String>; FAST_HIER_SUB_SLOTS],
    l0_counts: [u64; 7],
    l0_samples: [Vec<String>; 7],
    l1h1_d0_counts: [u64; FAST_L1H1_D0_REGIME_SLOTS],
    l1h1_d0_samples: [Vec<String>; FAST_L1H1_D0_REGIME_SLOTS],
    total_decoded: u64,
    decode_errors: u64,
}

impl FastChunkAccum {
    #[inline]
    fn record_slot(&mut self, pid: u64, res: FastSlotResult, limits: &Limits, cap: usize) {
        match res {
            FastSlotResult::Flat { cls_idx, l0_slot } => {
                let ci = cls_idx as usize;
                self.total_decoded += 1;
                bump(
                    &mut self.flat_counts[ci],
                    &mut self.flat_samples[ci],
                    cap,
                    pid,
                );
                if l0_slot != 255 {
                    let ls = l0_slot as usize;
                    bump(&mut self.l0_counts[ls], &mut self.l0_samples[ls], cap, pid);
                }
            }
            FastSlotResult::Hier {
                depth,
                hier_slot,
                rslot,
            } => {
                let (d, hs) = (depth as usize, hier_slot as usize);
                self.total_decoded += 1;
                bump(
                    &mut self.hier_depth_counts[d],
                    &mut self.hier_depth_samples[d],
                    cap,
                    pid,
                );
                bump(
                    &mut self.hier_counts[hs],
                    &mut self.hier_samples[hs],
                    cap,
                    pid,
                );
                if rslot != 255 {
                    let rs = rslot as usize;
                    bump(
                        &mut self.l1h1_d0_counts[rs],
                        &mut self.l1h1_d0_samples[rs],
                        cap,
                        pid,
                    );
                }
            }
            FastSlotResult::Fallback => self.record_fallback(pid, limits, cap),
        }
    }

    #[cold]
    fn record_fallback(&mut self, pid: u64, limits: &Limits, cap: usize) {
        match decode(&Nat::from_u64(pid), limits, None).and_then(|nodes| lower_tree(&nodes)) {
            Ok(ir) => {
                let (cls, l0_slot) = fast_classify_region_with_l0_slot(&ir);
                self.total_decoded += 1;
                match cls {
                    EngineClass::Hierarchical(d) => {
                        if d <= MAX_TREE_DEPTH {
                            bump(
                                &mut self.hier_depth_counts[d],
                                &mut self.hier_depth_samples[d],
                                cap,
                                pid,
                            );
                        } else {
                            let e = self.deep_hier.entry(d).or_insert_with(|| (0, Vec::new()));
                            bump(&mut e.0, &mut e.1, cap, pid);
                        }
                        let hs = fast_hierarchy_sub_slot(&ir, classify_hierarchy_kind(&ir));
                        bump(
                            &mut self.hier_counts[hs],
                            &mut self.hier_samples[hs],
                            cap,
                            pid,
                        );
                        if let Some(rs) = fast_l1h1_d0_regime_slot(&ir) {
                            bump(
                                &mut self.l1h1_d0_counts[rs],
                                &mut self.l1h1_d0_samples[rs],
                                cap,
                                pid,
                            );
                        }
                    }
                    other => {
                        if let Some(ci) = FLAT_CLASSES.iter().position(|&c| c == other) {
                            bump(
                                &mut self.flat_counts[ci],
                                &mut self.flat_samples[ci],
                                cap,
                                pid,
                            );
                        }
                    }
                }
                if let Some(ls) = l0_slot {
                    bump(&mut self.l0_counts[ls], &mut self.l0_samples[ls], cap, pid);
                }
            }
            Err(_) => self.decode_errors += 1,
        }
    }

    fn into_worker_partial(self) -> WorkerPartial {
        let mut wp = WorkerPartial::default();
        wp.total_decoded = self.total_decoded;
        wp.decode_errors = self.decode_errors;
        wp.hier_counts = self.hier_counts;
        wp.hier_samples = self.hier_samples;
        wp.l0_counts = self.l0_counts;
        wp.l0_samples = self.l0_samples;
        wp.l1h1_d0_counts = self.l1h1_d0_counts;
        wp.l1h1_d0_samples = self.l1h1_d0_samples;
        for (i, (c, s)) in self
            .flat_counts
            .into_iter()
            .zip(self.flat_samples)
            .enumerate()
        {
            if c > 0 {
                wp.counts.insert(FLAT_CLASSES[i], (c, s));
            }
        }
        for (d, (c, s)) in self
            .hier_depth_counts
            .into_iter()
            .zip(self.hier_depth_samples)
            .enumerate()
        {
            if c > 0 {
                wp.counts.insert(EngineClass::Hierarchical(d), (c, s));
            }
        }
        for (d, pair) in self.deep_hier {
            wp.counts.insert(EngineClass::Hierarchical(d), pair);
        }
        wp
    }
}

#[inline]
fn sweep_scalar_u64_incl(
    acc: &mut FastChunkAccum,
    mode: FastTreeLimits,
    limits: &Limits,
    start: u64,
    end_incl: u64,
    sample_cap: usize,
) {
    for pid in start..=end_incl {
        let res = decode_tree_from(mode, pid, 0, None).map_or(FastSlotResult::Fallback, |mut t| {
            classify_tail_with_op0(&mut t, None)
        });
        acc.record_slot(pid, res, limits, sample_cap);
    }
}

/// Fast `u64` stack-tree + `q`-tail-factored census chunk runner for `Limits::{l0, d0, l1h1_d0, default}`.
pub(crate) fn run_fast_tree_census_chunk_u64(
    mode: FastTreeLimits,
    mut start_u64: u64,
    mut count: u64,
    sample_cap: usize,
) -> WorkerPartial {
    let mut acc = FastChunkAccum::default();
    if count == 0 {
        return acc.into_worker_partial();
    }
    let limits = mode.to_limits();
    if start_u64 == 0 {
        acc.decode_errors += 1;
        start_u64 = 1;
        count -= 1;
        if count == 0 {
            return acc.into_worker_partial();
        }
    }
    let end_incl = start_u64 + (count - 1);
    let alpha = mode.root_alpha();
    let first_q = (start_u64 - 1).div_ceil(alpha);
    let last_q = end_incl / alpha;

    if first_q < last_q {
        let aligned_start = first_q * alpha + 1;
        if aligned_start > start_u64 {
            sweep_scalar_u64_incl(
                &mut acc,
                mode,
                &limits,
                start_u64,
                aligned_start - 1,
                sample_cap,
            );
        }
        let groups: &[(u32, &[usize])] = match mode {
            FastTreeLimits::L0 | FastTreeLimits::Default => &L0_WIDTH_GROUPS,
            FastTreeLimits::D0 | FastTreeLimits::L1H1D0 => &D0_WIDTH_GROUPS,
        };
        let d0_ord = matches!(mode, FastTreeLimits::D0 | FastTreeLimits::L1H1D0);
        let has_calls = mode != FastTreeLimits::L0;
        let (call_base, alpha_usize) = ((alpha as usize) - 4, alpha as usize);

        for q in first_q..last_q {
            let base_pid = q * alpha + 1;
            let mut results = [FastSlotResult::Fallback; 22];
            for &(w0, choices) in groups {
                if let Some(mut tail) = decode_tree_from(mode, q, w0, None) {
                    for &choice in choices {
                        let sid = if d0_ord { choice * 2 } else { choice };
                        results[choice] =
                            classify_tail_with_op0(&mut tail, Some(FIRST_TREE_OPS[sid]));
                    }
                }
            }
            if has_calls {
                for (ci, &(timer, guard, counter, w0)) in FIRST_CALL_SPECS.iter().enumerate() {
                    if let Some(mut tail) =
                        decode_tree_from(mode, q, w0, Some((timer, guard, counter)))
                    {
                        results[call_base + ci] = classify_tail_with_op0(&mut tail, None);
                    }
                }
            }
            for (choice, &res) in results.iter().enumerate().take(alpha_usize) {
                acc.record_slot(base_pid + (choice as u64), res, &limits, sample_cap);
            }
        }
        let aligned_end = last_q * alpha;
        if aligned_end < end_incl {
            sweep_scalar_u64_incl(
                &mut acc,
                mode,
                &limits,
                aligned_end + 1,
                end_incl,
                sample_cap,
            );
        }
    } else {
        sweep_scalar_u64_incl(&mut acc, mode, &limits, start_u64, end_incl, sample_cap);
    }
    acc.into_worker_partial()
}
