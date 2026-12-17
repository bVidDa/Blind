//! Hierarchical Prime PID Sieve & Rewrite Algebra across `L0`, `L1H1-D0`, `L1`, and `L2+`.
//!
//! - For `depth == 0`, delegates bit-identically to [`crate::prime_sieve`] (`b"blind-prime-strict-v1"`).
//! - For `depth >= 1`, hashes under `b"blind-prime-hier-v1"` after post-order child normalization
//!   (collapsing empty-body `CallNode`s to flat `(t|g?->c?)`), cross-level `must_zero` restricted
//!   to the greatest inductive subset `Z_ind` preserved by 1 pass of each child, backward
//!   dead-target & dead-counter elimination, op-level Mazurkiewicz sliding, and unified
//!   Mazurkiewicz canonical topological ordering + incremental alpha-renaming.
//!
//! Zero floating-point arithmetic, zero `blind-core` dependency, `wasm32`-clean.

#[path = "hier_prime_sieve_passes.rs"]
mod passes;

use std::sync::Arc;

use crate::hash::Hasher128;
use crate::ir::{CompactOp, RegionIr};
use crate::lower::region_from_flat_ops;
use crate::mazurkiewicz::{
    build_region_from_items, items_commute_general, op_commutes_with_item, slide_ops_mazurkiewicz,
};
use crate::past::wcc_past::partition_region_static_wccs;
use crate::prime_sieve::{
    classify_prime_sieve_l0, hash_op, map_and_sort_op, op_key, ops_commute, prime_factorize_l0,
    prime_normalize_l0, tentative_op_key, OpLexKey, PrimeSieveClass,
};

use passes::{
    backward_dead_targets_and_counters, coalesce_units, explode_items, forward_cross_level_pass,
    normalize_children_pass, HierUnit,
};

/// Level 1 hierarchical exact `N^W`-equivalent canonical normal form.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RegionStrictNormalForm {
    pub region: Arc<RegionIr>,
    pub original_width: usize,
    pub active_width: usize,
    pub canonical_to_orig: Vec<u32>,
    pub strict_hash: [u8; 16],
    pub removed_dead_ops: usize,
    pub removed_dead_targets: usize,
    pub commuted_swaps: usize,
    pub fixpoint_iters: usize,
}

impl RegionStrictNormalForm {
    #[must_use]
    pub const fn is_strictly_reduced(&self) -> bool {
        self.removed_dead_ops > 0 || self.removed_dead_targets > 0
    }
}

/// One disjoint-variable connected-component factor in a hierarchical Level 2 factorization.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RegionPrimeFactor {
    pub normal_form: RegionStrictNormalForm,
    pub orig_vars: Vec<u32>,
}

/// Level 2 hierarchical connected-component factorization, passive sinks, and const guards.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RegionPrimeFactorization {
    pub strict: RegionStrictNormalForm,
    pub factors: Vec<RegionPrimeFactor>,
    pub passive_sinks: Vec<u32>,
    pub const_guards: Vec<u32>,
    pub is_irreducible_prime: bool,
}

fn units_commute(eff_width: usize, a: &HierUnit, b: &HierUnit) -> bool {
    match (a, b) {
        (HierUnit::Op(oa), HierUnit::Op(ob)) => ops_commute(oa, ob),
        (HierUnit::Op(oa), cb @ HierUnit::Call { .. }) => {
            op_commutes_with_item(eff_width, oa, &cb.to_region_item())
        }
        (ca @ HierUnit::Call { .. }, HierUnit::Op(ob)) => {
            op_commutes_with_item(eff_width, ob, &ca.to_region_item())
        }
        (ca @ HierUnit::Call { .. }, cb @ HierUnit::Call { .. }) => {
            items_commute_general(eff_width, &ca.to_region_item(), &cb.to_region_item())
        }
    }
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum UnitLexKey {
    Op(OpLexKey),
    Call([u8; 16], u32, Option<u32>, Option<u32>, Vec<u32>),
}

fn tentative_unit_key(
    unit: &HierUnit,
    lookup: impl Fn(u32) -> Option<u32>,
    mut cur_next: u32,
) -> UnitLexKey {
    match unit {
        HierUnit::Op(op) => UnitLexKey::Op(tentative_op_key(op, lookup, cur_next)),
        HierUnit::Call {
            timer,
            guard,
            counter,
            child_hash,
            local_to_parent,
            ..
        } => {
            let mut fresh: Vec<(u32, u32)> = Vec::new();
            let mut resolve = |v: u32| -> u32 {
                if let Some(c) = lookup(v) {
                    return c;
                }
                if let Some(&(_, cv)) = fresh.iter().find(|&&(ov, _)| ov == v) {
                    return cv;
                }
                let cv = cur_next;
                cur_next += 1;
                fresh.push((v, cv));
                cv
            };
            let t = resolve(*timer);
            let g = guard.map(&mut resolve);
            let c = counter.map(&mut resolve);
            let l2p = local_to_parent.iter().map(|&pv| resolve(pv)).collect();
            UnitLexKey::Call(*child_hash, t, g, c, l2p)
        }
    }
}

fn raw_unit_key(unit: &HierUnit) -> UnitLexKey {
    match unit {
        HierUnit::Op(op) => UnitLexKey::Op(op_key(op)),
        HierUnit::Call {
            timer,
            guard,
            counter,
            child_hash,
            local_to_parent,
            ..
        } => UnitLexKey::Call(
            *child_hash,
            *timer,
            *guard,
            *counter,
            local_to_parent.clone(),
        ),
    }
}

fn hash_hier_strict(active_width: usize, units: &[HierUnit]) -> [u8; 16] {
    let mut h = Hasher128::new();
    h.write_bytes(b"blind-prime-hier-v1");
    h.write_u64(active_width as u64);
    h.write_u64(units.len() as u64);
    for u in units {
        match u {
            HierUnit::Op(op) => {
                h.write_u8(0);
                hash_op(&mut h, op);
            }
            HierUnit::Call {
                timer,
                guard,
                counter,
                child_hash,
                local_to_parent,
                ..
            } => {
                h.write_u8(1);
                h.write_u32(*timer);
                h.write_u8(u8::from(guard.is_some()));
                if let Some(g) = guard {
                    h.write_u32(*g);
                }
                h.write_u8(u8::from(counter.is_some()));
                if let Some(c) = counter {
                    h.write_u32(*c);
                }
                h.write_bytes(child_hash);
                h.write_u64(local_to_parent.len() as u64);
                for &pv in local_to_parent {
                    h.write_u32(pv);
                }
            }
        }
    }
    h.finish().0
}

fn canonicalize_hier_units(
    units: &[HierUnit],
    eff_width: usize,
) -> (Vec<HierUnit>, Vec<u32>, usize) {
    let n = units.len();
    if n == 0 {
        return (Vec::new(), Vec::new(), 0);
    }
    let (mut adj, mut in_deg) = (vec![Vec::new(); n], vec![0usize; n]);
    for i in 0..n {
        for j in (i + 1)..n {
            if !units_commute(eff_width, &units[i], &units[j]) {
                adj[i].push(j);
                in_deg[j] += 1;
            }
        }
    }
    let mut desc_count: Vec<u32> = adj.iter().map(|a| a.len() as u32).collect();
    if n <= 64 {
        let mut reach = vec![0u64; n];
        for i in (0..n).rev() {
            let m = adj[i].iter().fold(0u64, |a, &v| a | (1u64 << v) | reach[v]);
            (reach[i], desc_count[i]) = (m, m.count_ones());
        }
    }

    let mut ready: Vec<usize> = (0..n).filter(|&i| in_deg[i] == 0).collect();
    let mut orig_to_canon: Vec<Option<u32>> = vec![None; eff_width];
    let mut canonical_to_orig: Vec<u32> = Vec::new();
    let (mut out_units, mut order) = (Vec::with_capacity(n), Vec::with_capacity(n));

    while !ready.is_empty() {
        let next_canon = canonical_to_orig.len() as u32;
        let best_pos = (0..ready.len())
            .min_by_key(|&pos| {
                let u = ready[pos];
                (
                    tentative_unit_key(&units[u], |v| orig_to_canon[v as usize], next_canon),
                    adj[u].len(),
                    desc_count[u],
                    raw_unit_key(&units[u]),
                )
            })
            .unwrap_or(0);
        let u = ready.swap_remove(best_pos);
        order.push(u);
        let mut assign = |v: u32| -> u32 {
            *orig_to_canon[v as usize].get_or_insert_with(|| {
                canonical_to_orig.push(v);
                (canonical_to_orig.len() - 1) as u32
            })
        };
        let mapped = match &units[u] {
            HierUnit::Op(op) => HierUnit::Op(map_and_sort_op(op, &mut assign)),
            HierUnit::Call {
                timer,
                guard,
                counter,
                child,
                child_hash,
                local_to_parent,
            } => {
                let t = assign(*timer);
                let g = guard.map(&mut assign);
                let c = counter.map(&mut assign);
                let l2p = local_to_parent.iter().map(|&pv| assign(pv)).collect();
                HierUnit::Call {
                    timer: t,
                    guard: g,
                    counter: c,
                    child: Arc::clone(child),
                    child_hash: *child_hash,
                    local_to_parent: l2p,
                }
            }
        };
        out_units.push(mapped);
        for &v in &adj[u] {
            in_deg[v] -= 1;
            if in_deg[v] == 0 {
                ready.push(v);
            }
        }
    }

    let swaps = order
        .iter()
        .enumerate()
        .map(|(a, &oa)| order[(a + 1)..].iter().filter(|&&ob| oa > ob).count())
        .sum();
    (out_units, canonical_to_orig, swaps)
}

fn wrap_flat_nf(nf: crate::prime_sieve::StrictNormalForm) -> RegionStrictNormalForm {
    RegionStrictNormalForm {
        region: region_from_flat_ops(nf.ops, nf.active_width),
        original_width: nf.original_width,
        active_width: nf.active_width,
        canonical_to_orig: nf.canonical_to_orig,
        strict_hash: nf.strict_hash,
        removed_dead_ops: nf.removed_dead_ops,
        removed_dead_targets: nf.removed_dead_targets,
        commuted_swaps: nf.commuted_swaps,
        fixpoint_iters: nf.fixpoint_iters,
    }
}

/// Level 1: Exact `N^W`-equivalent canonical normal form across `L0`, `L1H1-D0`, `L1`, `L2+`.
///
/// For `depth == 0`, delegates bit-identically to [`prime_normalize_l0`].
#[must_use]
pub fn prime_normalize_region(ir: &RegionIr) -> RegionStrictNormalForm {
    if ir.depth == 0 {
        return wrap_flat_nf(prime_normalize_l0(ir.flat_ops().unwrap_or(&[]), ir.width));
    }

    let eff_width = ir.width;
    let slid_init = slide_ops_mazurkiewicz(ir);
    let mut units = explode_items(&slid_init.as_deref().unwrap_or(ir).items);
    let (mut rem_ops, mut rem_tgts, mut iters) = (0usize, 0usize, 0usize);

    loop {
        iters += 1;
        let (c_ops, c_tgts) = normalize_children_pass(&mut units);
        let f_ops = forward_cross_level_pass(&mut units, eff_width);
        let b_tgts = backward_dead_targets_and_counters(&mut units, eff_width);
        rem_ops += c_ops + f_ops;
        rem_tgts += c_tgts + b_tgts;

        if c_ops == 0 && c_tgts == 0 && f_ops == 0 && b_tgts == 0 {
            break;
        }
        if units.iter().any(|u| matches!(u, HierUnit::Call { .. })) {
            let tmp_ir = build_region_from_items(eff_width, coalesce_units(&units));
            if let Some(opt) = slide_ops_mazurkiewicz(&tmp_ir) {
                units = explode_items(&opt.items);
            }
        }
    }

    for u in &mut units {
        if let HierUnit::Call {
            child, child_hash, ..
        } = u
        {
            if *child_hash == [0u8; 16] {
                *child_hash = prime_normalize_region(child).strict_hash;
            }
        }
    }

    if !units.iter().any(|u| matches!(u, HierUnit::Call { .. })) {
        let flat_ops: Vec<CompactOp> = units
            .into_iter()
            .filter_map(|u| match u {
                HierUnit::Op(op) => Some(op),
                HierUnit::Call { .. } => None,
            })
            .collect();
        let mut res = wrap_flat_nf(prime_normalize_l0(&flat_ops, ir.width));
        res.original_width = ir.width;
        res.removed_dead_ops += rem_ops;
        res.removed_dead_targets += rem_tgts;
        res.fixpoint_iters = iters;
        return res;
    }

    let (canon_units, canonical_to_orig, commuted_swaps) =
        canonicalize_hier_units(&units, eff_width);
    let active_width = canonical_to_orig.len();
    let strict_hash = hash_hier_strict(active_width, &canon_units);
    let region = build_region_from_items(active_width, coalesce_units(&canon_units));

    RegionStrictNormalForm {
        region,
        original_width: ir.width,
        active_width,
        canonical_to_orig,
        strict_hash,
        removed_dead_ops: rem_ops,
        removed_dead_targets: rem_tgts,
        commuted_swaps,
        fixpoint_iters: iters,
    }
}

/// Level 2 coarse classifier across `L0`, `L1H1-D0`, `L1`, `L2+`.
///
/// For `depth == 0`, delegates bit-identically to [`classify_prime_sieve_l0`].
#[must_use]
pub fn classify_prime_sieve_region(ir: &RegionIr) -> (PrimeSieveClass, [u8; 16]) {
    if ir.depth == 0 {
        return classify_prime_sieve_l0(ir.flat_ops().unwrap_or(&[]), ir.width);
    }
    let strict = prime_normalize_region(ir);
    let hash = strict.strict_hash;
    if strict.region.items.is_empty() || strict.active_width == 0 || strict.is_strictly_reduced() {
        return (PrimeSieveClass::StrictReducible, hash);
    }
    if partition_region_static_wccs(&strict.region).len() > 1 {
        return (PrimeSieveClass::Composite, hash);
    }
    let ports = &strict.region.ports;
    if ports.write_only().len() > 0 {
        return (PrimeSieveClass::PassiveSink, hash);
    }
    if ports.reads().any(|v| !ports.writes().contains(&v)) {
        return (PrimeSieveClass::ConstGuard, hash);
    }
    (PrimeSieveClass::IrreduciblePrime, hash)
}

/// Level 2 full hierarchical prime factorization across `L0`, `L1H1-D0`, `L1`, `L2+`.
///
/// For `depth == 0`, delegates bit-identically to [`prime_factorize_l0`].
#[must_use]
pub fn prime_factorize_region(ir: &RegionIr) -> RegionPrimeFactorization {
    if ir.depth == 0 {
        let f = prime_factorize_l0(ir.flat_ops().unwrap_or(&[]), ir.width);
        let factors = f
            .factors
            .into_iter()
            .map(|pf| RegionPrimeFactor {
                normal_form: wrap_flat_nf(pf.normal_form),
                orig_vars: pf.orig_vars,
            })
            .collect();
        return RegionPrimeFactorization {
            strict: wrap_flat_nf(f.strict),
            factors,
            passive_sinks: f.passive_sinks,
            const_guards: f.const_guards.into_iter().map(|cg| cg.guard_var).collect(),
            is_irreducible_prime: f.is_irreducible_prime,
        };
    }

    let strict = prime_normalize_region(ir);
    if strict.region.items.is_empty() || strict.active_width == 0 {
        return RegionPrimeFactorization {
            strict,
            factors: Vec::new(),
            passive_sinks: Vec::new(),
            const_guards: Vec::new(),
            is_irreducible_prime: false,
        };
    }

    let ports = &strict.region.ports;
    let mut passive_sinks: Vec<u32> = ports
        .write_only()
        .map(|v| strict.canonical_to_orig[v as usize])
        .collect();
    passive_sinks.sort_unstable();
    let mut const_guards: Vec<u32> = ports
        .reads()
        .filter(|v| !ports.writes().contains(v))
        .map(|v| strict.canonical_to_orig[v as usize])
        .collect();
    const_guards.sort_unstable();

    let comps = partition_region_static_wccs(&strict.region);
    let mut factors: Vec<RegionPrimeFactor> = if comps.len() == 1 {
        vec![RegionPrimeFactor {
            orig_vars: strict.canonical_to_orig.clone(),
            normal_form: strict.clone(),
        }]
    } else {
        comps
            .into_iter()
            .map(|c| {
                let nf = prime_normalize_region(&c.region);
                let orig_vars = nf
                    .canonical_to_orig
                    .iter()
                    .map(|&cv| strict.canonical_to_orig[c.orig_vars[cv as usize] as usize])
                    .collect();
                RegionPrimeFactor {
                    normal_form: nf,
                    orig_vars,
                }
            })
            .collect()
    };
    factors.sort_by(|a, b| {
        (
            a.normal_form.active_width,
            a.normal_form.region.items.len(),
            a.normal_form.strict_hash,
        )
            .cmp(&(
                b.normal_form.active_width,
                b.normal_form.region.items.len(),
                b.normal_form.strict_hash,
            ))
            .then_with(|| a.orig_vars.cmp(&b.orig_vars))
    });

    let is_irreducible_prime = !strict.region.items.is_empty()
        && !strict.is_strictly_reduced()
        && factors.len() == 1
        && passive_sinks.is_empty()
        && const_guards.is_empty();

    RegionPrimeFactorization {
        strict,
        factors,
        passive_sinks,
        const_guards,
        is_irreducible_prime,
    }
}
