use blind_codec::{Node, Row};
use blind_ir::CompactOp;
use smallvec::{smallvec, SmallVec};

use super::{Event, MacroBound};

#[inline]
pub(super) fn mask_of(sl: &[u32]) -> u128 {
    sl.iter().fold(0u128, |m, &v| m | (1u128 << v))
}

#[inline]
pub(super) fn mask_opt(v: Option<u32>) -> u128 {
    v.map_or(0, |x| 1u128 << x)
}

#[inline]
pub(super) fn op_mask(op: &CompactOp) -> u128 {
    mask_of(op.src_slice()) | mask_of(op.guard_slice()) | mask_of(op.target_slice())
}

#[inline]
pub(super) fn pair_or_one(a: u32, b: Option<u32>) -> SmallVec<[u32; 2]> {
    let mut v = smallvec![a];
    if let Some(x) = b.filter(|&x| x != a) {
        v.push(x);
        v.sort_unstable();
    }
    v
}

pub(super) struct BitsIter(pub(super) u128);

impl Iterator for BitsIter {
    type Item = usize;
    fn next(&mut self) -> Option<usize> {
        if self.0 == 0 {
            return None;
        }
        let tz = self.0.trailing_zeros() as usize;
        self.0 &= self.0 - 1;
        Some(tz)
    }
}

pub(crate) fn emit_gated(rows: &[CompactOp], flag: u32, scratch: u32, out: &mut Vec<CompactOp>) {
    for &op in rows {
        if op.nguard < 2 {
            let gs = pair_or_one(flag, op.guard_slice().first().copied());
            out.push(CompactOp::from_slices(
                op.src_slice(),
                &gs,
                op.target_slice(),
            ));
        } else {
            out.push(CompactOp::from_slices(
                &[flag],
                op.guard_slice(),
                &[scratch],
            ));
            out.push(CompactOp::from_slices(
                op.src_slice(),
                &[scratch],
                op.target_slice(),
            ));
            out.push(CompactOp::from_slices(&[scratch], &[], &[flag]));
        }
    }
}

pub(crate) fn ops_use_ge(ops: &[CompactOp], base: u32) -> bool {
    ops.iter().any(|op| {
        op.src_slice()
            .iter()
            .chain(op.guard_slice())
            .chain(op.target_slice())
            .any(|&v| v >= base)
    })
}

pub(crate) fn emit_k1_unguarded_prefix(
    timer: u32,
    guard: Option<u32>,
    rows: &[CompactOp],
    base: u32,
) -> Vec<CompactOp> {
    let gates = (1u128 << timer) | mask_opt(guard);
    let direct = rows.iter().all(|op| {
        (gates & (mask_of(op.src_slice()) | mask_of(op.target_slice()))) == 0
            && (gates | mask_of(op.guard_slice())).count_ones() <= 2
    });
    if direct {
        return rows
            .iter()
            .map(|op| {
                let gs: SmallVec<[u32; 2]> = BitsIter(gates | mask_of(op.guard_slice()))
                    .map(|v| v as u32)
                    .collect();
                CompactOp::from_slices(op.src_slice(), &gs, op.target_slice())
            })
            .collect();
    }
    let mut out = Vec::with_capacity(rows.len() * 3 + 2);
    out.push(CompactOp::from_slices(
        &[base],
        &pair_or_one(timer, guard),
        &[base + 2],
    ));
    emit_gated(rows, base + 2, base + 3, &mut out);
    out.push(CompactOp::from_slices(&[base + 2], &[], &[base]));
    out
}

pub(crate) fn emit_macro_pub(
    timer: u32,
    guard: Option<u32>,
    counter: Option<u32>,
    rows: &[CompactOp],
    bound: MacroBound,
    base: u32,
) -> Vec<CompactOp> {
    emit_macro(timer, guard, counter, rows, bound, base)
}

pub(super) fn emit_macro(
    timer: u32,
    guard: Option<u32>,
    counter: Option<u32>,
    rows: &[CompactOp],
    bound: MacroBound,
    base: u32,
) -> Vec<CompactOp> {
    let (g_sl, c_sl): (SmallVec<[u32; 1]>, SmallVec<[u32; 1]>) =
        (guard.into_iter().collect(), counter.into_iter().collect());
    let header = CompactOp::from_slices(&[timer], &g_sl, &c_sl);
    if bound.passes == 0 {
        return vec![header];
    }
    if bound.passes == 1 && bound.full {
        let gates = (1u128 << timer) | mask_opt(guard);
        let direct = rows.iter().all(|op| {
            (gates & (mask_of(op.src_slice()) | mask_of(op.target_slice()))) == 0
                && (gates | mask_of(op.guard_slice())).count_ones() <= 2
        });
        if direct {
            let mut out: Vec<_> = rows
                .iter()
                .map(|op| {
                    let gs: SmallVec<[u32; 2]> = BitsIter(gates | mask_of(op.guard_slice()))
                        .map(|v| v as u32)
                        .collect();
                    CompactOp::from_slices(op.src_slice(), &gs, op.target_slice())
                })
                .collect();
            out.push(header);
            return out;
        }
        let mut out = Vec::with_capacity(rows.len() * 3 + 3);
        out.push(CompactOp::from_slices(
            &[base],
            &pair_or_one(timer, guard),
            &[base + 2],
        ));
        emit_gated(rows, base + 2, base + 3, &mut out);
        out.push(CompactOp::from_slices(&[base + 2], &[], &[base]));
        out.push(header);
        return out;
    }
    let mut micro = Vec::with_capacity(rows.len() * 3 + 3);
    let mut debit = [timer, base];
    debit.sort_unstable();
    micro.push(CompactOp::from_slices(&debit, &g_sl, &[base + 1, base + 2]));
    micro.push(CompactOp::from_slices(&[base + 1], &[], &[base]));
    emit_gated(rows, base + 2, base + 3, &mut micro);
    micro.push(CompactOp::from_slices(&[base + 2], &[], &c_sl));
    let mut out = Vec::with_capacity(micro.len() * bound.passes + 1);
    for _ in 0..bound.passes {
        out.extend_from_slice(&micro);
    }
    out.push(header);
    out
}

pub(super) fn events_to_nodes(events: &[Event], idx: &mut usize) -> Vec<Node> {
    let mut nodes = Vec::new();
    let sv = |sl: &[u32]| sl.iter().copied().collect::<SmallVec<[u32; 2]>>();
    let opt = |v: Option<u32>| v.into_iter().collect::<SmallVec<[u32; 2]>>();
    while *idx < events.len() {
        match events[*idx] {
            Event::Flat(op) => {
                *idx += 1;
                nodes.push(Node::Ordinary(Row::new(
                    sv(op.src_slice()),
                    sv(op.guard_slice()),
                    sv(op.target_slice()),
                )));
            }
            Event::CallBegin {
                timer,
                guard,
                counter,
            } => {
                *idx += 1;
                let body = events_to_nodes(events, idx);
                nodes.push(Node::Call {
                    header: Row::new(smallvec![timer], opt(guard), opt(counter)),
                    body,
                });
            }
            Event::CallEnd => {
                *idx += 1;
                break;
            }
        }
    }
    nodes
}
