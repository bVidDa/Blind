//! Exact overflow-checked `i128` symbolic algebra for Axiom 19 (`PisanoDoublingCert`).

use blind_bigint::Nat;
use blind_ir::CompactOp;

use super::{PisanoDoublingCert, PisanoRegTemplate};
use crate::l0::periodic_stride::{DeltaBranch, StrideOpChoice};

pub(super) type Sym = ([i128; 5], Option<usize>);
pub(super) const SYM_ZERO: Sym = ([0; 5], None);

pub(super) fn tmpl(k: [i64; 5], aux: Option<usize>) -> PisanoRegTemplate {
    PisanoRegTemplate { k, aux }
}

pub(super) fn to_sym(t: &PisanoRegTemplate) -> Sym {
    (t.k.map(i128::from), t.aux)
}

pub(super) fn from_sym((sk, aux): Sym) -> Option<PisanoRegTemplate> {
    let mut k = [0i64; 5];
    for i in 0..5 {
        k[i] = i64::try_from(sk[i]).ok()?;
    }
    Some(tmpl(k, aux))
}

pub(super) fn sym_add((a, aa): Sym, (b, ba): Sym) -> Option<Sym> {
    if ba.is_some() {
        return None;
    }
    let mut k = [0i128; 5];
    for i in 0..5 {
        k[i] = a[i].checked_add(b[i])?;
    }
    Some((k, aa))
}

pub(super) fn sym_sub((a, aa): Sym, (b, ba): Sym) -> Option<Sym> {
    if aa != ba {
        return None;
    }
    let mut k = [0i128; 5];
    for i in 0..5 {
        k[i] = a[i].checked_sub(b[i])?;
    }
    Some((k, None))
}

pub(super) fn sym_ge((k, aux): Sym, bound: i128, m: u64, apos: &[bool]) -> bool {
    if k[3] < 0 || k[4] < 0 {
        return false;
    }
    let mm1 = i128::from(m - 1);
    let r0 = if k[1] < 0 {
        k[1].checked_mul(mm1)
    } else {
        Some(k[1])
    };
    let r1 = if k[2] < 0 {
        k[2].checked_mul(mm1)
    } else {
        Some(k[2])
    };
    let lb = i128::from(aux.is_some_and(|i| apos.get(i).copied().unwrap_or(false)));
    let (Some(a), Some(b)) = (r0, r1) else {
        return false;
    };
    k[0].checked_add(a)
        .and_then(|s| s.checked_add(b))
        .and_then(|s| s.checked_add(lb))
        .is_some_and(|s| s >= bound)
}

pub(super) fn ops_ok(ops: &[CompactOp], w: usize) -> bool {
    ops.iter().all(|o| {
        o.src_slice()
            .iter()
            .chain(o.guard_slice())
            .chain(o.target_slice())
            .all(|&v| (v as usize) < w)
    })
}

pub(super) fn parse_nat(s: &str, cap: u64) -> Option<Nat> {
    (!s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))
        .then(|| Nat::from_decimal_str(s).ok())
        .flatten()
        .filter(|n| n.to_decimal_string() == s && n.bit_len() <= cap)
}

pub(super) fn next_res(r: u64, rp: u64, ar: u64, arp: u64, ac: u64, m: u64) -> u64 {
    ((u128::from(ar) * u128::from(r) + u128::from(arp) * u128::from(rp) + u128::from(ac))
        % u128::from(m)) as u64
}

pub(super) fn apply_sym(
    op: &CompactOp,
    ch: StrideOpChoice,
    st: &mut [Sym],
    m: u64,
    apos: &[bool],
) -> bool {
    let gpos = op
        .guard_slice()
        .iter()
        .all(|&g| sym_ge(st[g as usize], 1, m, apos));
    match ch {
        StrideOpChoice::GuardZero { guard_idx: gi } => {
            gi < op.nguard as usize && st[op.guard_slice()[gi] as usize] == SYM_ZERO
        }
        StrideOpChoice::FireLinear => {
            let s = op.sources[0] as usize;
            if (op.is_delta() && op.sources[0] != op.sources[1]) || !gpos || st[s].1.is_some() {
                return false;
            }
            let amt = core::mem::replace(&mut st[s], SYM_ZERO);
            for &t in op.target_slice() {
                let Some(nx) = sym_add(st[t as usize], amt) else {
                    return false;
                };
                st[t as usize] = nx;
            }
            true
        }
        StrideOpChoice::FireDelta(br) => {
            let (u, v) = (op.sources[0] as usize, op.sources[1] as usize);
            if !op.is_delta() || u == v || !gpos || st[u].1.is_some() || st[v].1.is_some() {
                return false;
            }
            let (sm, bg) = if br == DeltaBranch::LeftLeRight {
                (u, v)
            } else {
                (v, u)
            };
            let Some(diff) = sym_sub(st[bg], st[sm]).filter(|&d| sym_ge(d, 0, m, apos)) else {
                return false;
            };
            let amt = core::mem::replace(&mut st[sm], SYM_ZERO);
            st[bg] = diff;
            for &t in op.target_slice() {
                let Some(nx) = sym_add(st[t as usize], amt) else {
                    return false;
                };
                st[t as usize] = nx;
            }
            true
        }
    }
}

pub(super) fn step_sym(
    ops: &[CompactOp],
    ch: &[StrideOpChoice],
    mut st: Vec<Sym>,
    m: u64,
    apos: &[bool],
) -> Option<Vec<Sym>> {
    if ch.len() != ops.len() {
        return None;
    }
    for (op, &c) in ops.iter().zip(ch) {
        if !apply_sym(op, c, &mut st, m, apos) {
            return None;
        }
    }
    Some(st)
}

pub(super) fn synth_pass(
    ops: &[CompactOp],
    mut st: Vec<Sym>,
    m: u64,
    apos: &[bool],
) -> Option<(Vec<StrideOpChoice>, Vec<Sym>)> {
    let mut ch = Vec::with_capacity(ops.len());
    for op in ops {
        let c = if let Some((gi, _)) = op
            .guard_slice()
            .iter()
            .enumerate()
            .find(|&(_, &g)| st[g as usize] == SYM_ZERO)
        {
            StrideOpChoice::GuardZero { guard_idx: gi }
        } else if !op
            .guard_slice()
            .iter()
            .all(|&g| sym_ge(st[g as usize], 1, m, apos))
        {
            return None;
        } else if !op.is_delta() || op.sources[0] == op.sources[1] {
            StrideOpChoice::FireLinear
        } else {
            let (u, v) = (op.sources[0] as usize, op.sources[1] as usize);
            if sym_ge(sym_sub(st[v], st[u])?, 0, m, apos) {
                StrideOpChoice::FireDelta(DeltaBranch::LeftLeRight)
            } else if sym_ge(sym_sub(st[u], st[v])?, 0, m, apos) {
                StrideOpChoice::FireDelta(DeltaBranch::RightLeLeft)
            } else {
                return None;
            }
        };
        if !apply_sym(op, c, &mut st, m, apos) {
            return None;
        }
        ch.push(c);
    }
    Some((ch, st))
}

pub(super) fn subst_drain(drain: &[Sym], src_idx: usize, add_c: i128) -> Option<Vec<Sym>> {
    drain
        .iter()
        .map(|&(k, aux)| {
            let c0 = k[0].checked_add(k[src_idx].checked_mul(add_c)?)?;
            Some(([c0, k[1], k[2], k[src_idx], 0], aux))
        })
        .collect()
}

pub(super) fn shift_coord(drain: &[Sym], idx: usize) -> Option<Vec<Sym>> {
    drain
        .iter()
        .map(|&(mut k, aux)| {
            k[0] = k[0].checked_add(k[idx])?;
            Some((k, aux))
        })
        .collect()
}

/// Compute exact symbolic increments `aux'_a - aux_a` across one epoch bounce for Lean 4 export.
pub(crate) fn bounce_aux_deltas(
    ops: &[CompactOp],
    cert: &PisanoDoublingCert,
) -> Option<Vec<PisanoRegTemplate>> {
    let entry: Vec<Sym> = cert.entry_template.iter().map(to_sym).collect();
    let drain: Vec<Sym> = cert.drain_template.iter().map(to_sym).collect();
    let rc = i128::from(1 - cert.lead_len as i64);
    let out = step_sym(
        ops,
        &cert.bounce_choices,
        subst_drain(&drain, 3, rc)?,
        cert.modulus,
        &cert.aux_min_pos,
    )?;
    cert.aux_vars
        .iter()
        .map(|&av| from_sym(sym_sub(out[av], entry[av])?))
        .collect()
}
