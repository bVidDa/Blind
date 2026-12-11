use super::*;

#[inline]
pub(crate) fn ordered_shape_indices(
    shapes: &[(usize, u8, u8, u8)],
    need_delta: bool,
    need_gain: bool,
) -> (SmallVec<[usize; 18]>, usize) {
    let mut out = SmallVec::new();
    if !need_delta && !need_gain {
        out.extend(0..shapes.len());
        return (out, shapes.len());
    }
    for (i, &(_, s, _, a)) in shapes.iter().enumerate() {
        if if need_delta { s == 2 } else { s == 1 && a == 2 } {
            out.push(i);
        }
    }
    let split = out.len();
    for (i, &(_, s, _, a)) in shapes.iter().enumerate() {
        if !(if need_delta { s == 2 } else { s == 1 && a == 2 }) {
            out.push(i);
        }
    }
    (out, split)
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn find_slots_u64<F: FnMut(&[u32]) -> bool>(
    ops: &[CompactOp],
    w: usize,
    ps: &PruneSpec,
    dirs: &[u8],
    roles: &[u8],
    gv: bool,
    mut verify: F,
) -> Option<Option<Vec<u32>>> {
    if w > 16 {
        return None;
    }
    let mut reach = [0u16; 16];
    for (v, slot) in reach.iter_mut().enumerate().take(w) {
        *slot = 1u16 << v;
    }
    let mut all_delta = true;
    for op in ops {
        all_delta &= op.is_delta();
        let mut d = 0u16;
        for &r in op.src_slice().iter().chain(op.guard_slice()) {
            d |= reach[r as usize];
        }
        if op.nsrc == 1 && op.guard_slice().is_empty() {
            reach[op.sources[0] as usize] = 0;
        } else {
            for &s in op.src_slice() {
                reach[s as usize] |= d;
            }
        }
        for &t in op.target_slice() {
            reach[t as usize] |= d;
        }
    }
    if ps.multi_dep_rows > 0
        && reach[..w].iter().filter(|&&m| m.count_ones() >= 2).count() < ps.multi_dep_rows
    {
        return Some(None);
    }
    let (totals, basis, probes) = (
        ps.totals_u64.as_ref()?,
        ps.basis_u64.as_ref()?,
        ps.probes_u64.as_ref()?,
    );
    let mut pre: SmallVec<[SmallVec<[usize; 16]>; 8]> = (0..ps.n)
        .map(|i| {
            (0..w)
                .filter(|&s| {
                    (!gv || (dirs[i] & !roles[s]) == 0)
                        && reach[s].count_ones() >= ps.dep_cnt[i]
                        && ((ps.dep_mask[i] & (1u16 << i)) == 0 || (reach[s] & (1u16 << s)) != 0)
                })
                .collect()
        })
        .collect();
    if pre.iter().any(SmallVec::is_empty) {
        return Some(None);
    }
    let (mut mass, mut cols) = ([0u64; 16], [[0u64; 16]; 16]);
    if all_delta {
        for i in 0..w {
            (mass[i], cols[i][i]) = (1, 1);
        }
    } else {
        for i in 0..w {
            cols[i][i] = 1;
            if !try_step_ops_u64(ops, &mut cols[i][..w]) {
                return None;
            }
            let mut s = 0u64;
            for &v in &cols[i][..w] {
                s = s.checked_add(v)?;
            }
            mass[i] = s;
        }
    }
    for (i, cands) in pre.iter_mut().enumerate() {
        cands.retain(|&mut s| mass[s] == totals[i] && cols[s][s] == basis[i][i]);
        if cands.is_empty() {
            return Some(None);
        }
    }
    let ch = pre;
    let (mut used, mut slots, mut overflow) = ([false; 16], SmallVec::<[u32; 8]>::new(), false);
    #[allow(clippy::too_many_arguments)]
    fn walk<F: FnMut(&[u32]) -> bool>(
        i: usize,
        ch: &[SmallVec<[usize; 16]>],
        cols: &[[u64; 16]; 16],
        basis: &[Vec<u64>],
        reach: &[u16; 16],
        dep: &[u16; 16],
        probes: &[(Vec<u64>, Vec<u64>)],
        ops: &[CompactOp],
        w: usize,
        gv: bool,
        used: &mut [bool; 16],
        slots: &mut SmallVec<[u32; 8]>,
        overflow: &mut bool,
        verify: &mut F,
    ) -> bool {
        if i == ch.len() {
            if !gv {
                return true;
            }
            for (inp, exp) in probes {
                let (mut st, mut want) = ([0u64; 16], [0u64; 16]);
                for (k, &s) in slots.iter().enumerate() {
                    (st[s as usize], want[s as usize]) = (inp[k], exp[k]);
                }
                if !try_step_ops_u64(ops, &mut st[..w]) {
                    *overflow = true;
                    return false;
                }
                if st[..w] != want[..w] {
                    return false;
                }
            }
            return verify(slots);
        }
        for &s in &ch[i] {
            if used[s]
                || slots.iter().enumerate().any(|(j, &o)| {
                    let ou = o as usize;
                    cols[ou][s] != basis[j][i]
                        || cols[s][ou] != basis[i][j]
                        || ((dep[i] & (1u16 << j)) != 0 && (reach[s] & (1u16 << ou)) == 0)
                        || ((dep[j] & (1u16 << i)) != 0 && (reach[ou] & (1u16 << s)) == 0)
                })
            {
                continue;
            }
            used[s] = true;
            slots.push(s as u32);
            if walk(
                i + 1,
                ch,
                cols,
                basis,
                reach,
                dep,
                probes,
                ops,
                w,
                gv,
                used,
                slots,
                overflow,
                verify,
            ) {
                return true;
            }
            if *overflow {
                return false;
            }
            slots.pop();
            used[s] = false;
        }
        false
    }
    let ok = walk(
        0,
        &ch,
        &cols,
        basis,
        &reach,
        &ps.dep_mask,
        probes,
        ops,
        w,
        gv,
        &mut used,
        &mut slots,
        &mut overflow,
        &mut verify,
    );
    if overflow {
        None
    } else {
        Some(ok.then(|| slots.to_vec()))
    }
}
