use super::*;

fn find_xor_pair(basis: &[u64], target: u64) -> Option<(usize, usize)> {
    for a in 0..basis.len() {
        let want = basis[a] ^ target;
        for (b, &bb) in basis.iter().enumerate().skip(a + 1) {
            if bb == want {
                return Some((a, b));
            }
        }
    }
    None
}

fn exact_dist_small(basis: &[u64], in_basis: &FxHashSet<u64>, target: u64, cap: usize) -> usize {
    if in_basis.contains(&target) {
        return 0;
    }
    if cap == 0 {
        return 1;
    }
    for &ba in basis {
        if in_basis.contains(&(target ^ ba)) {
            return 1;
        }
    }
    if cap == 1 {
        return 2;
    }
    for a in 0..basis.len() {
        let x = target ^ basis[a];
        for &bb in &basis[(a + 1)..] {
            if in_basis.contains(&(x ^ bb)) {
                return 2;
            }
        }
    }
    3
}

fn absorb_gf2_targets(
    basis: &mut Vec<u64>,
    in_basis: &mut FxHashSet<u64>,
    rem: &mut Vec<u64>,
    ops: &mut Vec<Gf2XorOp>,
) {
    loop {
        let mut progressed = false;
        let mut i = 0;
        while i < rem.len() {
            let t = rem[i];
            if in_basis.contains(&t) {
                rem.swap_remove(i);
                progressed = true;
                continue;
            }
            if let Some((a, b)) = find_xor_pair(basis, t) {
                ops.push(Gf2XorOp {
                    dst: basis.len(),
                    lhs: a,
                    rhs: b,
                    mask: t,
                });
                basis.push(t);
                in_basis.insert(t);
                rem.swap_remove(i);
                progressed = true;
            } else {
                i += 1;
            }
        }
        if !progressed {
            break;
        }
    }
}

/// Tier 1 exact iterative-deepening branch-and-bound for `GF(2)` XOR SLPs.
pub(crate) fn exact_gf2_idfs(
    basis: &[u64],
    in_basis: &FxHashSet<u64>,
    rem: &[u64],
    ops: &[Gf2XorOp],
    budget: usize,
    nodes_left: &mut usize,
) -> Option<Vec<Gf2XorOp>> {
    if *nodes_left == 0 {
        return None;
    }
    *nodes_left -= 1;

    let mut cur_basis = basis.to_vec();
    let mut cur_set = in_basis.clone();
    let mut cur_rem = rem.to_vec();
    let mut cur_ops = ops.to_vec();

    let ops_before = cur_ops.len();
    absorb_gf2_targets(&mut cur_basis, &mut cur_set, &mut cur_rem, &mut cur_ops);
    let used = cur_ops.len() - ops_before;
    if used > budget {
        return None;
    }
    let rem_budget = budget - used;

    if cur_rem.is_empty() {
        return Some(cur_ops);
    }
    if rem_budget <= cur_rem.len() {
        return None;
    }
    for &t in &cur_rem {
        if exact_dist_small(&cur_basis, &cur_set, t, rem_budget) > rem_budget {
            return None;
        }
    }

    if rem_budget == cur_rem.len() + 1 {
        let mut needed: FxHashSet<u64> = FxHashSet::default();
        for &t in &cur_rem {
            for &s in &cur_basis {
                let v = t ^ s;
                if v != 0 && !cur_set.contains(&v) {
                    needed.insert(v);
                }
            }
        }
        for v in needed {
            if let Some((a, b)) = find_xor_pair(&cur_basis, v) {
                let mut nb = cur_basis.clone();
                let mut ns = cur_set.clone();
                let mut nr = cur_rem.clone();
                let mut no = cur_ops.clone();
                no.push(Gf2XorOp {
                    dst: nb.len(),
                    lhs: a,
                    rhs: b,
                    mask: v,
                });
                nb.push(v);
                ns.insert(v);
                absorb_gf2_targets(&mut nb, &mut ns, &mut nr, &mut no);
                if nr.is_empty() && no.len() <= cur_ops.len() + rem_budget {
                    return Some(no);
                }
            }
        }
        return None;
    }

    let mut unlock_count: FxHashMap<u64, u32> = FxHashMap::default();
    for &t in &cur_rem {
        for &s in &cur_basis {
            let v = t ^ s;
            if v != 0 && !cur_set.contains(&v) {
                *unlock_count.entry(v).or_insert(0) += 1;
            }
        }
    }

    let mut seen: FxHashSet<u64> = FxHashSet::default();
    let mut cands: Vec<(u32, u64, usize, usize)> = Vec::new();
    for a in 0..cur_basis.len() {
        let ba = cur_basis[a];
        for (b, &bb) in cur_basis.iter().enumerate().skip(a + 1) {
            let v = ba ^ bb;
            if v != 0 && !cur_set.contains(&v) && seen.insert(v) {
                cands.push((unlock_count.get(&v).copied().unwrap_or(0), v, a, b));
            }
        }
    }
    cands.sort_unstable_by(|x, y| y.0.cmp(&x.0).then_with(|| x.1.cmp(&y.1)));

    for (_, v, a, b) in cands {
        if *nodes_left == 0 {
            return None;
        }
        cur_ops.push(Gf2XorOp {
            dst: cur_basis.len(),
            lhs: a,
            rhs: b,
            mask: v,
        });
        cur_basis.push(v);
        cur_set.insert(v);
        if let Some(sol) = exact_gf2_idfs(
            &cur_basis,
            &cur_set,
            &cur_rem,
            &cur_ops,
            rem_budget - 1,
            nodes_left,
        ) {
            return Some(sol);
        }
        cur_ops.pop();
        cur_set.remove(&v);
        cur_basis.pop();
    }
    None
}
