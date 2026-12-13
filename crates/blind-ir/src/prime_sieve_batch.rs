use crate::hash::Hasher128;
use crate::ir::CompactOp;

use super::{
    all_op_vars, backward_dead_targets_u64, drop_targets_matching, forward_pass1_u64_buf,
    hash_op, hash_strict_form, map_and_sort_op, op_key, op_masks64, prime_normalize_l0,
    tentative_op_key, AsymptoticConjugacy, ConstGuardBranch, PrimeFactor, PrimeFactorization,
    PrimeSieveClass, StrictNormalForm, EMPTY_COMPACT_OP, MAX_ROTATION_OPS,
};

fn remap_origins(mut nf: StrictNormalForm, parent_orig: &[u32]) -> StrictNormalForm {
    for v in &mut nf.canonical_to_orig {
        *v = parent_orig[*v as usize];
    }
    nf
}

fn classify_rw(ops: &[CompactOp], width: usize) -> (Vec<bool>, Vec<bool>) {
    let (mut is_read, mut is_written) = (vec![false; width], vec![false; width]);
    for op in ops {
        for &v in op.src_slice() {
            (is_read[v as usize], is_written[v as usize]) = (true, true);
        }
        for &v in op.guard_slice() {
            is_read[v as usize] = true;
        }
        for &v in op.target_slice() {
            is_written[v as usize] = true;
        }
    }
    (is_read, is_written)
}

fn strip_write_only_sinks(nf: &StrictNormalForm) -> StrictNormalForm {
    let (is_read, is_written) = classify_rw(&nf.ops, nf.active_width);
    let stripped: Vec<CompactOp> = nf
        .ops
        .iter()
        .map(|&op| {
            let mut copy = op;
            drop_targets_matching(&mut copy, |t| {
                is_written[t as usize] && !is_read[t as usize]
            });
            copy
        })
        .collect();
    remap_origins(
        prime_normalize_l0(&stripped, nf.active_width),
        &nf.canonical_to_orig,
    )
}

fn build_const_guard_branch(
    strict: &StrictNormalForm,
    orig_g: u32,
    canon_g: u32,
) -> ConstGuardBranch {
    let aw = strict.active_width;
    let ops_zero: Vec<CompactOp> = strict
        .ops
        .iter()
        .copied()
        .filter(|op| !op.guard_slice().contains(&canon_g))
        .collect();
    let ops_pos: Vec<CompactOp> = strict
        .ops
        .iter()
        .map(|&op| {
            let (mut kept, mut nk) = ([0u32; 2], 0usize);
            for &g in op.guard_slice().iter().filter(|&&g| g != canon_g) {
                (kept[nk], nk) = (g, nk + 1);
            }
            CompactOp {
                guards: kept,
                nguard: nk as u8,
                ..op
            }
        })
        .collect();
    let branch_if_zero =
        remap_origins(prime_normalize_l0(&ops_zero, aw), &strict.canonical_to_orig);
    let branch_if_pos = remap_origins(prime_normalize_l0(&ops_pos, aw), &strict.canonical_to_orig);
    let core_if_zero = strip_write_only_sinks(&branch_if_zero);
    let core_if_pos = strip_write_only_sinks(&branch_if_pos);
    ConstGuardBranch {
        guard_var: orig_g,
        branch_if_zero,
        branch_if_pos,
        core_if_zero,
        core_if_pos,
    }
}

fn uf_find(parent: &mut [usize], mut x: usize) -> usize {
    while parent[x] != x {
        parent[x] = parent[parent[x]];
        x = parent[x];
    }
    x
}

fn component_parents(strict: &StrictNormalForm) -> Vec<usize> {
    let (m, aw) = (strict.ops.len(), strict.active_width);
    let (mut parent, mut var_owner) = ((0..m).collect::<Vec<_>>(), vec![None::<usize>; aw]);
    for (idx, op) in strict.ops.iter().enumerate() {
        for v in all_op_vars(op) {
            if let Some(prev) = var_owner[v as usize] {
                let (ra, rb) = (uf_find(&mut parent, prev), uf_find(&mut parent, idx));
                if ra != rb {
                    parent[rb] = ra;
                }
            } else {
                var_owner[v as usize] = Some(idx);
            }
        }
    }
    parent
}

fn extract_factors(strict: &StrictNormalForm) -> Vec<PrimeFactor> {
    let (m, aw) = (strict.ops.len(), strict.active_width);
    let mut parent = component_parents(strict);
    let (mut root_to_group, mut groups) = (vec![None; m], Vec::<Vec<CompactOp>>::new());
    for (idx, &op) in strict.ops.iter().enumerate() {
        let r = uf_find(&mut parent, idx);
        let gid = *root_to_group[r].get_or_insert_with(|| {
            groups.push(Vec::new());
            groups.len() - 1
        });
        groups[gid].push(op);
    }
    let mut factors: Vec<PrimeFactor> = if groups.len() == 1 {
        vec![PrimeFactor {
            orig_vars: strict.canonical_to_orig.clone(),
            normal_form: strict.clone(),
        }]
    } else {
        groups
            .into_iter()
            .map(|comp_ops| {
                let nf = prime_normalize_l0(&comp_ops, aw);
                let orig_vars = nf
                    .canonical_to_orig
                    .iter()
                    .map(|&c| strict.canonical_to_orig[c as usize])
                    .collect();
                PrimeFactor {
                    normal_form: nf,
                    orig_vars,
                }
            })
            .collect()
    };
    factors.sort_by(|a, b| {
        let key = |f: &PrimeFactor| {
            (
                f.normal_form.active_width,
                f.normal_form.ops.len(),
                f.normal_form.strict_hash,
            )
        };
        key(a)
            .cmp(&key(b))
            .then_with(|| a.orig_vars.cmp(&b.orig_vars))
    });
    factors
}

#[inline]
fn assign_canon_op(
    op: &CompactOp,
    orig_to_canon: &mut [u8; 64],
    next_canon: &mut u32,
) -> CompactOp {
    map_and_sort_op(op, |v| {
        let slot = &mut orig_to_canon[v as usize];
        if *slot == u8::MAX {
            let c = *next_canon;
            (*slot, *next_canon) = (c as u8, c + 1);
            c
        } else {
            *slot as u32
        }
    })
}

#[inline]
fn for_each_bit(mut mask: u64, mut f: impl FnMut(usize)) {
    while mask != 0 {
        f(mask.trailing_zeros() as usize);
        mask &= mask - 1;
    }
}

#[inline]
fn is_connected_u64(masks: &[(u64, u64, u64)]) -> bool {
    let n = masks.len();
    let full = if n >= 64 { !0u64 } else { (1u64 << n) - 1 };
    let (mut reached, mut visited) = (masks[0].0 | masks[0].1, 1u64);
    while visited != full {
        let prev = visited;
        for_each_bit(full & !visited, |i| {
            let vm = masks[i].0 | masks[i].1;
            if (vm & reached) != 0 {
                (reached, visited) = (reached | vm, visited | (1u64 << i));
            }
        });
        if visited == prev {
            return false;
        }
    }
    true
}

fn mazurkiewicz_hash_stack<const N: usize>(
    ops: &[CompactOp],
    masks: &[(u64, u64, u64)],
    active_width: usize,
) -> [u8; 16] {
    let n = ops.len();
    let mut h = Hasher128::new();
    h.write_bytes(b"blind-prime-strict-v1");
    h.write_u64(active_width as u64);
    h.write_u64(n as u64);
    let (mut orig_to_canon, mut next_canon) = ([u8::MAX; 64], 0u32);
    if n == 1 {
        hash_op(
            &mut h,
            &assign_canon_op(&ops[0], &mut orig_to_canon, &mut next_canon),
        );
        return h.finish().0;
    }

    let (mut adj_mask, mut in_deg) = ([0u64; N], [0u8; N]);
    for i in 0..n {
        let (ri, wi, si) = masks[i];
        let mut row = 0u64;
        for (j, &(rj, wj, sj)) in masks.iter().enumerate().skip(i + 1) {
            if (wi & rj) != 0 || (wj & ri) != 0 || (si & sj) != 0 {
                row |= 1u64 << j;
                in_deg[j] += 1;
            }
        }
        adj_mask[i] = row;
    }

    let (mut reach, mut desc_count) = ([0u64; N], [0u32; N]);
    for i in (0..n).rev() {
        let mut m = adj_mask[i];
        for_each_bit(adj_mask[i], |v| m |= reach[v]);
        (reach[i], desc_count[i]) = (m, m.count_ones());
    }

    let mut ready_mask = (0..n).fold(0u64, |m, i| m | (u64::from(in_deg[i] == 0) << i));
    while ready_mask != 0 {
        let u = if (ready_mask & (ready_mask - 1)) == 0 {
            ready_mask.trailing_zeros() as usize
        } else {
            let lookup = |v: u32| {
                let c = orig_to_canon[v as usize];
                (c != u8::MAX).then_some(c as u32)
            };
            let cand_key = |idx: usize| {
                (
                    tentative_op_key(&ops[idx], lookup, next_canon),
                    adj_mask[idx].count_ones(),
                    desc_count[idx],
                    op_key(&ops[idx]),
                )
            };
            let first = ready_mask.trailing_zeros() as usize;
            let (mut best_u, mut best_key) = (first, cand_key(first));
            for_each_bit(ready_mask & !(1u64 << first), |c| {
                let k = cand_key(c);
                if k < best_key {
                    (best_u, best_key) = (c, k);
                }
            });
            best_u
        };
        ready_mask &= !(1u64 << u);
        hash_op(
            &mut h,
            &assign_canon_op(&ops[u], &mut orig_to_canon, &mut next_canon),
        );
        for_each_bit(adj_mask[u], |v| {
            in_deg[v] -= 1;
            ready_mask |= u64::from(in_deg[v] == 0) << v;
        });
    }
    debug_assert_eq!(next_canon as usize, active_width);
    h.finish().0
}

fn classify_prime_sieve_stack<const N: usize>(
    ops: &[CompactOp],
) -> Option<(PrimeSieveClass, [u8; 16])> {
    let (mut cur, mut len) = ([EMPTY_COMPACT_OP; N], ops.len());
    for (slot, op) in cur.iter_mut().zip(ops.iter()) {
        let norm = map_and_sort_op(op, |v| v);
        if all_op_vars(&norm).any(|v| v >= 64) {
            return None;
        }
        *slot = norm;
    }

    let (mut clauses, mut is_strictly_reduced) = ([0u64; N], false);
    while forward_pass1_u64_buf(&mut cur, &mut len, &mut clauses)
        + backward_dead_targets_u64(&mut cur[..len])
        > 0
    {
        is_strictly_reduced = true;
    }
    if len == 0 {
        return Some((PrimeSieveClass::StrictReducible, hash_strict_form(0, &[])));
    }

    let (mut masks, mut all_read, mut all_write) = ([(0u64, 0u64, 0u64); N], 0u64, 0u64);
    for (slot, op) in masks.iter_mut().zip(cur.iter()).take(len) {
        let m = op_masks64(op);
        *slot = m;
        (all_read, all_write) = (all_read | m.0, all_write | m.1);
    }

    let active_width = (all_read | all_write).count_ones() as usize;
    let hash = mazurkiewicz_hash_stack::<N>(&cur[..len], &masks[..len], active_width);
    let class = if active_width == 0 || is_strictly_reduced {
        PrimeSieveClass::StrictReducible
    } else if !is_connected_u64(&masks[..len]) {
        PrimeSieveClass::Composite
    } else if (all_write & !all_read) != 0 {
        PrimeSieveClass::PassiveSink
    } else if (all_read & !all_write) != 0 {
        PrimeSieveClass::ConstGuard
    } else {
        PrimeSieveClass::IrreduciblePrime
    };
    Some((class, hash))
}

fn classify_prime_sieve_wide(ops: &[CompactOp], width: usize) -> (PrimeSieveClass, [u8; 16]) {
    let strict = prime_normalize_l0(ops, width);
    let (hash, aw) = (strict.strict_hash, strict.active_width);
    if strict.ops.is_empty() || aw == 0 || strict.is_strictly_reduced() {
        return (PrimeSieveClass::StrictReducible, hash);
    }
    let parent = component_parents(&strict);
    if parent.iter().enumerate().filter(|(i, p)| *i == **p).count() > 1 {
        return (PrimeSieveClass::Composite, hash);
    }
    let (is_read, is_written) = classify_rw(&strict.ops, aw);
    let cls = if (0..aw).any(|v| is_written[v] && !is_read[v]) {
        PrimeSieveClass::PassiveSink
    } else if (0..aw).any(|v| is_read[v] && !is_written[v]) {
        PrimeSieveClass::ConstGuard
    } else {
        PrimeSieveClass::IrreduciblePrime
    };
    (cls, hash)
}

/// Zero-allocation (for `ops.len() <= 64, width <= 64`) exact prime-sieve classifier.
///
/// Matches [`prime_factorize_l0`] on both the priority-ordered [`PrimeSieveClass`] and
/// `strict.strict_hash`, without allocating factor payloads or const-guard branches.
#[must_use]
pub fn classify_prime_sieve_l0(ops: &[CompactOp], width: usize) -> (PrimeSieveClass, [u8; 16]) {
    if width <= 64 {
        let fast = match ops.len() {
            0..=8 => classify_prime_sieve_stack::<8>(ops),
            9..=16 => classify_prime_sieve_stack::<16>(ops),
            17..=64 => classify_prime_sieve_stack::<64>(ops),
            _ => None,
        };
        if let Some(res) = fast {
            return res;
        }
    }
    classify_prime_sieve_wide(ops, width)
}

/// Return the strict hash iff [`prime_factorize_l0`] would report an irreducible prime.
/// Atlas scans need neither the factor payloads nor the two branches of each static guard.
#[must_use]
pub fn irreducible_prime_hash_l0(ops: &[CompactOp], width: usize) -> Option<[u8; 16]> {
    let (cls, hash) = classify_prime_sieve_l0(ops, width);
    (cls == PrimeSieveClass::IrreduciblePrime).then_some(hash)
}

/// Level 2: Compute connected-component factorization, passive sinks, and const-guard branches.
#[must_use]
pub fn prime_factorize_l0(ops: &[CompactOp], width: usize) -> PrimeFactorization {
    let strict = prime_normalize_l0(ops, width);
    let aw = strict.active_width;
    if strict.ops.is_empty() || aw == 0 {
        return PrimeFactorization {
            strict,
            factors: Vec::new(),
            passive_sinks: Vec::new(),
            const_guards: Vec::new(),
            core_without_sinks: None,
            is_irreducible_prime: false,
        };
    }

    let (is_read, is_written) = classify_rw(&strict.ops, aw);
    let (mut passive_sinks, mut guard_pairs) = (Vec::new(), Vec::new());
    for v in 0..aw {
        if is_written[v] && !is_read[v] {
            passive_sinks.push(strict.canonical_to_orig[v]);
        } else if is_read[v] && !is_written[v] {
            guard_pairs.push((strict.canonical_to_orig[v], v as u32));
        }
    }
    passive_sinks.sort_unstable();
    guard_pairs.sort_unstable();

    let const_guards = guard_pairs
        .into_iter()
        .map(|(orig_g, canon_g)| build_const_guard_branch(&strict, orig_g, canon_g))
        .collect::<Vec<_>>();
    let core_without_sinks = (!passive_sinks.is_empty()).then(|| strip_write_only_sinks(&strict));
    let factors = extract_factors(&strict);
    let is_irreducible_prime = !strict.ops.is_empty()
        && !strict.is_strictly_reduced()
        && factors.len() == 1
        && passive_sinks.is_empty()
        && const_guards.is_empty();

    PrimeFactorization {
        strict,
        factors,
        passive_sinks,
        const_guards,
        core_without_sinks,
        is_irreducible_prime,
    }
}

/// Level 3: Compute the asymptotic-only cyclic conjugacy invariant across pass rotations.
///
/// **NEVER valid for direct `STOP` or single-pass `apply` equivalence.**
#[must_use]
pub fn asymptotic_conjugacy_l0(ops: &[CompactOp], width: usize) -> AsymptoticConjugacy {
    let strict = prime_normalize_l0(ops, width);
    let n = strict.ops.len();
    if n == 0 || n > MAX_ROTATION_OPS {
        return AsymptoticConjugacy {
            asymptotic_min_rotation_hash: None,
            best_rotation: 0,
            rotations_checked: 0,
        };
    }

    let mut best_key = (strict.active_width, strict.ops.len(), strict.strict_hash);
    let mut best_rot = 0usize;
    let mut rotated = Vec::with_capacity(n);
    for r in 1..n {
        rotated.clear();
        rotated.extend_from_slice(&strict.ops[r..]);
        rotated.extend_from_slice(&strict.ops[..r]);
        let nf = prime_normalize_l0(&rotated, strict.active_width);
        let key = (nf.active_width, nf.ops.len(), nf.strict_hash);
        if key < best_key {
            (best_key, best_rot) = (key, r);
        }
    }

    AsymptoticConjugacy {
        asymptotic_min_rotation_hash: Some(best_key.2),
        best_rotation: best_rot,
        rotations_checked: n,
    }
}
