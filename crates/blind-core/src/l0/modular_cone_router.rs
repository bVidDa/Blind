//! `ModularConeRouter` (Axiom 20): Exact polyhedral cone + finite mod-`m` residue-set
//! automaton solver & independent micro-verifier.
//!
//! Extends `ConeRouterLock` (Axiom 17) by pairing each homogeneous polyhedral cone `C_q`
//! (`q in 0..K`) with a finite set of reachable core residue vectors `R_q ⊆ (Z/mZ)^k`:
//! 1. **Exact mod-`m` equality pruning**: a symbolic pass leaf `(leaf.cone, leaf.core)` is pruned
//!    for residue `r ∈ R_q` ONLY when `leaf.cone` enforces a homogeneous equality `a · x == 0`
//!    (`zero_mask` or `Sign::Zero`) whose residue `a · r mod m != 0` is provably UNSAT mod `m`.
//! 2. **Modular positivity strengthening (`leaf_enters_cone_mod`)**: a target `pos_mask` bit `i`
//!    (or strict inequality `a · x' > 0`) is satisfied whenever `leaf.cone` proves `Sign::Pos`
//!    OR (`Sign::NonNeg` AND `r'[i] != 0` / `(a · r') mod m != 0`).

use std::collections::VecDeque;

use blind_bigint::Nat;
use blind_ir::CompactOp;
use serde::Serialize;
use smallvec::SmallVec;

use crate::l0::cone_algebra::{
    split_core_and_sinks, step_symbolic_ops, Cone, Feas, LinExpr, PassOut, Sign, MAX_CORE_VARS,
};
use crate::l0::parametric_util::{
    build_var_indices, component_for_var, cone_from_spec, cone_to_ineqs_vec, core_vec,
    resolve_ro_guards_for_state, WorkBudgetReset,
};
use crate::literal::step_ops_nat;

pub const MAX_MOD_ROUTER_CONES: usize = 8;
pub const MAX_MOD_ROUTER_INEQS: usize = 10;
pub const MAX_MOD_ROUTER_MOD: u64 = 256;
pub const MAX_MOD_RESIDUES_PER_CONE: usize = 128;
pub const MAX_MOD_ROUTER_BRANCHES: usize = 8;
pub const MAX_MOD_VERIFY_TRANSIENT: u64 = 64;

const ROUTER_WORK_BUDGET: u32 = 32_000;
const MAX_DETECT_TRANSIENT: usize = 16;
const DETECT_BIT_HEADROOM: u64 = 512;
const VERIFY_BIT_HEADROOM: u64 = 16_384;

/// One declared transition leaving a modular router cone phase.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ModularRouterTransition {
    pub guard_ineqs: Vec<(Vec<i64>, bool)>,
    pub target_cone: usize,
}

/// One homogeneous cone phase paired with its finite set of reachable core residues mod `m`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ModularRouterConeNode {
    pub zero_mask: u8,
    pub pos_mask: u8,
    pub ineqs: Vec<(Vec<i64>, bool)>,
    pub residues: Vec<Vec<u64>>,
    pub transitions: Vec<ModularRouterTransition>,
}

/// Independently verifiable `ModularConeRouter` certificate proving `x[stop_var] > 0` forever.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ModularConeRouterCert {
    pub stop_var: usize,
    pub transient_steps: u64,
    pub modulus: u64,
    pub core_vars: Vec<usize>,
    pub cones: Vec<ModularRouterConeNode>,
}

#[inline]
fn eval_expr_mod(e: &LinExpr, r: &[u64], k: usize, m: u64) -> u64 {
    let acc = (0..k).fold(0i128, |a, i| a + i128::from(e.c[i]) * i128::from(r[i]));
    acc.rem_euclid(i128::from(m)) as u64
}

#[inline]
fn map_residue(core: &[LinExpr], r: &[u64], k: usize, m: u64) -> Vec<u64> {
    (0..k).map(|i| eval_expr_mod(&core[i], r, k, m)).collect()
}

/// Returns `true` ONLY when `cone` enforces an exact homogeneous equality `a · x == 0`
/// that is provably UNSAT modulo `m` for residue vector `r`.
fn leaf_is_unsat_mod(cone: &Cone, r: &[u64], m: u64) -> bool {
    let k = cone.k;
    if r.iter()
        .enumerate()
        .take(k)
        .any(|(i, &ri)| ((cone.zero_mask >> i) & 1) != 0 && ri % m != 0)
    {
        return true;
    }
    cone.ineqs.iter().any(|&(e, strict)| {
        !strict
            && (e
                .neg(k)
                .is_some_and(|ne| cone.ineqs.iter().any(|&(u, st)| !st && u == ne))
                || matches!(cone.classify_sign(&e), Sign::Zero))
            && eval_expr_mod(&e, r, k, m) != 0
    })
}

/// Exact modular cone entry check `M(leaf.cone ∩ {x ≡ r mod m}) ⊆ target`:
/// allows `Sign::NonNeg` to satisfy `pos_mask` (or a strict target inequality) whenever the
/// image residue modulo `m` is provably nonzero.
fn leaf_enters_cone_mod(leaf: &PassOut, r_next: &[u64], target: &Cone, m: u64) -> bool {
    let k = target.k;
    if leaf.cone.k != k || leaf.core.len() < k || r_next.len() != k {
        return false;
    }
    for (i, expr) in leaf.core.iter().enumerate().take(k) {
        if ((target.zero_mask >> i) & 1) != 0
            && (r_next[i] != 0 || !matches!(leaf.cone.classify_sign(expr), Sign::Zero))
        {
            return false;
        }
        if ((target.pos_mask >> i) & 1) != 0 {
            let s = leaf.cone.classify_sign(expr);
            let ok = matches!(s, Sign::Pos) || (matches!(s, Sign::NonNeg) && r_next[i] != 0);
            if !ok {
                return false;
            }
        }
    }
    for &(ineq, strict) in &target.ineqs {
        let Some(sub) = ineq.compose(&leaf.core, k) else {
            return false;
        };
        let s = leaf.cone.classify_sign(&sub);
        let ok = if strict {
            matches!(s, Sign::Pos)
                || (matches!(s, Sign::NonNeg) && eval_expr_mod(&ineq, r_next, k, m) != 0)
        } else {
            matches!(s, Sign::Zero | Sign::Pos | Sign::NonNeg)
        };
        if !ok {
            return false;
        }
    }
    true
}

fn cone_guarantees_sv_pos_one(
    cone: &Cone,
    r: &[u64],
    core_vars: &[usize],
    stop_var: usize,
    t0_state: &[Nat],
    comp_ops: &[CompactOp],
) -> bool {
    if let Some(ci) = core_vars.iter().position(|&v| v == stop_var) {
        ((cone.pos_mask >> ci) & 1) != 0
            || matches!(cone.classify_sign(&LinExpr::unit(ci)), Sign::Pos)
            || r[ci] != 0
    } else {
        !t0_state[stop_var].is_zero()
            && comp_ops
                .iter()
                .all(|op| !op.src_slice().contains(&(stop_var as u32)))
    }
}

fn padic_val(n: &Nat, p: u64) -> u32 {
    if n.is_zero() || p < 2 {
        return 0;
    }
    let (mut cur, mut v) = (n.clone(), 0u32);
    while let (q, 0) = cur.div_rem_u64(p) {
        cur = q;
        v = v.saturating_add(1);
    }
    v
}

fn candidate_moduli(st: &[Nat], core_vars: &[usize], stop_var: usize) -> Vec<u64> {
    let mut mods: Vec<u64> = Vec::with_capacity(16);
    let mut push_mod = |m: u64| {
        if (2..=MAX_MOD_ROUTER_MOD).contains(&m) && !mods.contains(&m) {
            mods.push(m);
        }
    };
    for p in [2u64, 3, 5, 7] {
        let v_core = core_vars
            .iter()
            .filter(|&&v| !st[v].is_zero())
            .map(|&v| padic_val(&st[v], p))
            .min()
            .unwrap_or(0);
        if let Some(m1) = p
            .checked_pow(v_core + 1)
            .filter(|&m| m <= MAX_MOD_ROUTER_MOD)
        {
            push_mod(m1);
            for q in [2u64, 3] {
                if let Some(qm) = q.checked_mul(m1).filter(|&v| v <= 64) {
                    push_mod(qm);
                }
            }
        }
        if !st[stop_var].is_zero() {
            if let Some(m2) = p.checked_pow(padic_val(&st[stop_var], p) + 1) {
                push_mod(m2);
            }
        }
    }
    mods.sort_unstable();
    mods
}

fn leaf_guard_ineqs(cur_cone: &Cone, leaf_cone: &Cone, k: usize) -> Vec<(Vec<i64>, bool)> {
    let (new_zero, new_pos) = (
        leaf_cone.zero_mask & !cur_cone.zero_mask,
        leaf_cone.pos_mask & !cur_cone.pos_mask,
    );
    let mut out = Vec::new();
    for ci in 0..k {
        let (val, strict) = if ((new_zero >> ci) & 1) != 0 {
            (-1, false)
        } else if ((new_pos >> ci) & 1) != 0 {
            (1, true)
        } else {
            continue;
        };
        let mut v = vec![0i64; k];
        v[ci] = val;
        out.push((v, strict));
    }
    out.extend(
        leaf_cone
            .ineqs
            .iter()
            .skip(cur_cone.ineqs.len())
            .map(|&(e, s)| (e.c[..k].to_vec(), s)),
    );
    out
}

fn post_masks_mod(leaf: &PassOut, r_next: &[u64], k: usize) -> (u8, u8) {
    let (mut nzm, mut npm) = (0u8, 0u8);
    for (ci, expr) in leaf.core.iter().enumerate().take(k) {
        match leaf.cone.classify_sign(expr) {
            Sign::Zero => nzm |= 1 << ci,
            Sign::Pos => npm |= 1 << ci,
            Sign::NonNeg if r_next[ci] != 0 => npm |= 1 << ci,
            _ => {}
        }
    }
    (nzm, npm)
}

fn push_pair_eq(ineqs: &mut SmallVec<[(LinExpr, bool); 10]>, i: usize, j: usize) -> bool {
    if ineqs.len() + 2 > MAX_MOD_ROUTER_INEQS {
        return false;
    }
    let (mut e, mut ne) = (LinExpr::ZERO, LinExpr::ZERO);
    (e.c[i], e.c[j], ne.c[i], ne.c[j]) = (1, -1, -1, 1);
    ineqs.push((e, false));
    ineqs.push((ne, false));
    true
}

fn push_pair_ord(ineqs: &mut SmallVec<[(LinExpr, bool); 10]>, hi: usize, lo: usize, strict: bool) {
    if ineqs.len() < MAX_MOD_ROUTER_INEQS {
        let mut e = LinExpr::ZERO;
        (e.c[hi], e.c[lo]) = (1, -1);
        ineqs.push((e, strict));
    }
}

fn unfold_cone_leaves(
    comp_ops: &[CompactOp],
    core_idx: &[Option<usize>],
    sink_idx: &[Option<usize>],
    cone: &Cone,
    k: usize,
    sink_len: usize,
) -> Option<Vec<PassOut>> {
    let mut leaves: Vec<PassOut> = Vec::new();
    let id_core: SmallVec<[LinExpr; MAX_CORE_VARS]> = (0..k).map(LinExpr::unit).collect();
    let id_sinks: Vec<LinExpr> = vec![LinExpr::ZERO; sink_len];
    step_symbolic_ops(
        comp_ops,
        0,
        0,
        core_idx,
        sink_idx,
        cone.clone(),
        id_core,
        id_sinks,
        &mut leaves,
        MAX_MOD_ROUTER_BRANCHES + 1,
    )?;
    (!leaves.is_empty() && leaves.len() <= MAX_MOD_ROUTER_BRANCHES).then_some(leaves)
}

fn build_order_cone_from_pairs(
    k: usize,
    zm: u8,
    pm: u8,
    mut cmp_pair: impl FnMut(usize, usize) -> Option<(i8, bool)>,
) -> Cone {
    let (mut ineqs, mut ords, mut has_eq, mut eq_seen) = (
        SmallVec::new(),
        SmallVec::<[(usize, usize, bool); 16]>::new(),
        false,
        0u8,
    );
    for i in 0..k {
        for j in (i + 1)..k {
            if (((zm >> i) | (zm >> j)) & 1) != 0 {
                continue;
            }
            match cmp_pair(i, j) {
                Some((0, _)) if ((eq_seen >> i) & 1) == 0 => {
                    has_eq |= push_pair_eq(&mut ineqs, i, j);
                    eq_seen |= 1 << j;
                }
                Some((1, s)) => ords.push((i, j, s)),
                Some((-1, s)) => ords.push((j, i, s)),
                _ => {}
            }
        }
    }
    for (hi, lo, strict) in ords {
        push_pair_ord(&mut ineqs, hi, lo, strict);
    }
    Cone::from_parts(k, zm, pm, has_eq, ineqs)
}

fn build_order_cone_from_state(st: &[Nat], core_vars: &[usize], r0: &[u64]) -> Cone {
    let (zm, pm) = core_vars
        .iter()
        .enumerate()
        .fold((0u8, 0u8), |(z, p), (ci, &v)| {
            if st[v].is_zero() {
                (z | (1 << ci), p)
            } else {
                (z, p | (1 << ci))
            }
        });
    build_order_cone_from_pairs(core_vars.len(), zm, pm, |i, j| {
        Some(match st[core_vars[i]].cmp(&st[core_vars[j]]) {
            std::cmp::Ordering::Equal => (0, false),
            std::cmp::Ordering::Greater => (1, r0[i] != r0[j]),
            std::cmp::Ordering::Less => (-1, r0[i] != r0[j]),
        })
    })
}

fn build_order_cone_from_leaf(leaf: &PassOut, r_next: &[u64], k: usize, m: u64) -> Cone {
    let (nzm, npm) = post_masks_mod(leaf, r_next, k);
    build_order_cone_from_pairs(k, nzm, npm, |i, j| {
        let diff = leaf.core[i].sub(&leaf.core[j], k)?;
        let ne = r_next[i] != r_next[j] % m;
        match leaf.cone.classify_sign(&diff) {
            Sign::Zero => Some((0, false)),
            Sign::Pos => Some((1, true)),
            Sign::NonNeg => Some((1, ne)),
            Sign::Neg => Some((-1, true)),
            Sign::NonPos => Some((-1, ne)),
            Sign::Unknown => None,
        }
    })
}

struct BfsCtx<'a> {
    comp_ops: &'a [CompactOp],
    width: usize,
    core_vars: &'a [usize],
    sink_len: usize,
    core_idx: &'a [Option<usize>],
    sink_idx: &'a [Option<usize>],
    initial: &'a [Nat],
    stop_var: usize,
}

fn run_mod_bfs(
    ctx: &BfsCtx<'_>,
    t0_state: &[Nat],
    t0: usize,
    modulus: u64,
    c0: Cone,
    use_order_ineqs: bool,
) -> Option<ModularConeRouterCert> {
    let k = ctx.core_vars.len();
    let r0: Vec<u64> = ctx
        .core_vars
        .iter()
        .map(|&v| t0_state[v].div_rem_u64(modulus).1)
        .collect();
    let safe = |c: &Cone, r: &[u64]| {
        cone_guarantees_sv_pos_one(c, r, ctx.core_vars, ctx.stop_var, t0_state, ctx.comp_ops)
    };
    if !safe(&c0, &r0) {
        return None;
    }
    let (mut cones, mut residues) = (vec![c0], vec![vec![r0]]);
    let (mut leaves_cache, mut trans_sets) = (vec![None], vec![Vec::new()]);
    let mut queue = VecDeque::from([(0usize, 0usize)]);

    while let Some((q, r_idx)) = queue.pop_front() {
        if leaves_cache[q].is_none() {
            leaves_cache[q] = Some(unfold_cone_leaves(
                ctx.comp_ops,
                ctx.core_idx,
                ctx.sink_idx,
                &cones[q],
                k,
                ctx.sink_len,
            )?);
        }
        let r = residues[q][r_idx].clone();
        for li in 0..leaves_cache[q].as_ref().unwrap().len() {
            let (r_next, guard_ineqs, existing, cand_opt) = {
                let leaf = &leaves_cache[q].as_ref().unwrap()[li];
                if leaf_is_unsat_mod(&leaf.cone, &r, modulus) {
                    continue;
                }
                let rn = map_residue(&leaf.core, &r, k, modulus);
                let gi = leaf_guard_ineqs(&cones[q], &leaf.cone, k);
                let ex = cones
                    .iter()
                    .position(|tc| leaf_enters_cone_mod(leaf, &rn, tc, modulus) && safe(tc, &rn));
                let co = ex.is_none().then(|| {
                    let cand = if use_order_ineqs {
                        build_order_cone_from_leaf(leaf, &rn, k, modulus)
                    } else {
                        let (nzm, npm) = post_masks_mod(leaf, &rn, k);
                        Cone::from_masks(k, nzm, npm)
                    };
                    (cones.len() < MAX_MOD_ROUTER_CONES
                        && safe(&cand, &rn)
                        && leaf_enters_cone_mod(leaf, &rn, &cand, modulus)
                        && cand.is_feasible() == Feas::Sat)
                        .then_some(cand)
                });
                (rn, gi, ex, co.flatten())
            };
            let target_cone = if let Some(idx) = existing {
                if !residues[idx].contains(&r_next) {
                    if residues[idx].len() >= MAX_MOD_RESIDUES_PER_CONE {
                        return None;
                    }
                    residues[idx].push(r_next);
                    queue.push_back((idx, residues[idx].len() - 1));
                }
                idx
            } else {
                let idx = cones.len();
                cones.push(cand_opt?);
                residues.push(vec![r_next]);
                leaves_cache.push(None);
                trans_sets.push(Vec::new());
                queue.push_back((idx, 0));
                idx
            };
            let tr = ModularRouterTransition {
                guard_ineqs,
                target_cone,
            };
            if !trans_sets[q].contains(&tr) {
                trans_sets[q].push(tr);
            }
        }
    }

    let nodes: Vec<ModularRouterConeNode> = cones
        .iter()
        .enumerate()
        .map(|(q, c)| {
            let mut rs = residues[q].clone();
            rs.sort();
            ModularRouterConeNode {
                zero_mask: c.zero_mask,
                pos_mask: c.pos_mask,
                ineqs: cone_to_ineqs_vec(c),
                residues: rs,
                transitions: trans_sets[q].clone(),
            }
        })
        .collect();
    if nodes.iter().any(|n| n.transitions.is_empty()) {
        return None;
    }
    let cert = ModularConeRouterCert {
        stop_var: ctx.stop_var,
        transient_steps: t0 as u64,
        modulus,
        core_vars: ctx.core_vars.to_vec(),
        cones: nodes,
    };
    verify_modular_cone_router_cert(ctx.comp_ops, ctx.width, ctx.initial, &cert).then_some(cert)
}

/// Discover an independently verified `ModularConeRouterCert` (Tier 1 + Tier 2 BFS).
#[must_use]
pub fn try_prove_never_modular_cone_router(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    stop_var: usize,
) -> Option<ModularConeRouterCert> {
    if width == 0 || initial.len() != width || stop_var >= width || initial[stop_var].is_zero() {
        return None;
    }
    let eff = resolve_ro_guards_for_state(ops, width, initial);
    let comp_ops = component_for_var(&eff, width, stop_var)?;
    let (core_vars, sink_vars, _) = split_core_and_sinks(&comp_ops, width);
    let k = core_vars.len();
    if comp_ops.is_empty() || k == 0 || k > MAX_CORE_VARS {
        return None;
    }
    let (core_idx, sink_idx) = build_var_indices(width, &core_vars, &sink_vars);
    let _budget = WorkBudgetReset::new(ROUTER_WORK_BUDGET);

    let bit_cap = initial
        .iter()
        .map(Nat::bit_len)
        .max()
        .unwrap_or(0)
        .saturating_add(DETECT_BIT_HEADROOM);
    let (mut states, mut st) = (
        Vec::with_capacity(MAX_DETECT_TRANSIENT + 1),
        initial.to_vec(),
    );
    for t0 in 0..=MAX_DETECT_TRANSIENT {
        if st[stop_var].is_zero() || st.iter().any(|v| v.bit_len() > bit_cap) {
            break;
        }
        states.push(st.clone());
        if t0 < MAX_DETECT_TRANSIENT {
            step_ops_nat(&comp_ops, &mut st);
        }
    }
    let mut all_mods = Vec::with_capacity(24);
    for t0_st in states.iter().take(9) {
        for m in candidate_moduli(t0_st, &core_vars, stop_var) {
            if !all_mods.contains(&m) {
                all_mods.push(m);
            }
        }
    }
    all_mods.sort_unstable();
    let ctx = BfsCtx {
        comp_ops: &comp_ops,
        width,
        core_vars: &core_vars,
        sink_len: sink_vars.len(),
        core_idx: &core_idx,
        sink_idx: &sink_idx,
        initial,
        stop_var,
    };

    for use_order in [false, true] {
        let lim = if use_order { 9 } else { states.len() };
        for &m in &all_mods {
            for (t0, t0_st) in states.iter().enumerate().take(lim) {
                let c0 = if use_order {
                    let r0: Vec<u64> = core_vars
                        .iter()
                        .map(|&v| t0_st[v].div_rem_u64(m).1)
                        .collect();
                    build_order_cone_from_state(t0_st, &core_vars, &r0)
                } else {
                    let (zm0, pm0) =
                        core_vars
                            .iter()
                            .enumerate()
                            .fold((0u8, 0u8), |(z, p), (ci, &v)| {
                                if t0_st[v].is_zero() {
                                    (z | (1 << ci), p)
                                } else {
                                    (z, p | (1 << ci))
                                }
                            });
                    Cone::from_masks(k, zm0, pm0)
                };
                if let Some(cert) = run_mod_bfs(&ctx, t0_st, t0, m, c0, use_order) {
                    return Some(cert);
                }
            }
        }
    }
    None
}

/// Independent exact micro-verifier for `ModularConeRouterCert`.
#[must_use]
pub fn verify_modular_cone_router_cert(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    cert: &ModularConeRouterCert,
) -> bool {
    let (sv, k) = (cert.stop_var, cert.core_vars.len());
    if width == 0
        || initial.len() != width
        || sv >= width
        || initial[sv].is_zero()
        || cert.transient_steps > MAX_MOD_VERIFY_TRANSIENT
        || !(2..=MAX_MOD_ROUTER_MOD).contains(&cert.modulus)
        || cert.cones.is_empty()
        || cert.cones.len() > MAX_MOD_ROUTER_CONES
        || k == 0
        || k > MAX_CORE_VARS
        || cert
            .core_vars
            .iter()
            .enumerate()
            .any(|(i, &v)| v >= width || cert.core_vars[..i].contains(&v))
    {
        return false;
    }
    let eff = resolve_ro_guards_for_state(ops, width, initial);
    let Some(comp_ops) = component_for_var(&eff, width, sv) else {
        return false;
    };
    let (expected_core, sink_vars, _) = split_core_and_sinks(&comp_ops, width);
    if cert.core_vars != expected_core.as_slice() {
        return false;
    }
    let (core_idx, sink_idx) = build_var_indices(width, &cert.core_vars, &sink_vars);
    let bit_cap = initial
        .iter()
        .map(Nat::bit_len)
        .max()
        .unwrap_or(0)
        .saturating_add(VERIFY_BIT_HEADROOM);
    let mut st = initial.to_vec();
    for _ in 0..cert.transient_steps {
        step_ops_nat(ops, &mut st);
        if st[sv].is_zero() || st.iter().any(|v| v.bit_len() > bit_cap) {
            return false;
        }
    }

    let _budget = WorkBudgetReset::new(ROUTER_WORK_BUDGET);
    let mut cones = Vec::with_capacity(cert.cones.len());
    for node in &cert.cones {
        if node.ineqs.len() > MAX_MOD_ROUTER_INEQS
            || node.residues.is_empty()
            || node.residues.len() > MAX_MOD_RESIDUES_PER_CONE
            || node.transitions.is_empty()
            || node
                .residues
                .iter()
                .any(|r| r.len() != k || r.iter().any(|&v| v >= cert.modulus))
        {
            return false;
        }
        let Some(c) = cone_from_spec(k, node.zero_mask, node.pos_mask, &node.ineqs) else {
            return false;
        };
        if c.is_feasible() != Feas::Sat
            || !node
                .residues
                .iter()
                .all(|r| cone_guarantees_sv_pos_one(&c, r, &cert.core_vars, sv, &st, &comp_ops))
        {
            return false;
        }
        cones.push(c);
    }

    let r0: Vec<u64> = cert
        .core_vars
        .iter()
        .map(|&v| st[v].div_rem_u64(cert.modulus).1)
        .collect();
    if !cones[0].matches_nat(&core_vec(&cert.core_vars, &st))
        || !cert.cones[0].residues.contains(&r0)
    {
        return false;
    }
    for (q, node) in cert.cones.iter().enumerate() {
        if node
            .transitions
            .iter()
            .any(|tr| tr.target_cone >= cones.len())
        {
            return false;
        }
        let Some(leaves) = unfold_cone_leaves(
            &comp_ops,
            &core_idx,
            &sink_idx,
            &cones[q],
            k,
            sink_vars.len(),
        ) else {
            return false;
        };
        for r in &node.residues {
            for leaf in &leaves {
                if leaf_is_unsat_mod(&leaf.cone, r, cert.modulus) {
                    continue;
                }
                let r_next = map_residue(&leaf.core, r, k, cert.modulus);
                if !node.transitions.iter().any(|tr| {
                    leaf_enters_cone_mod(leaf, &r_next, &cones[tr.target_cone], cert.modulus)
                        && cert.cones[tr.target_cone].residues.contains(&r_next)
                }) {
                    return false;
                }
            }
        }
    }
    true
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum ModBranchKind {
    Unchanged,
    FireOne(usize),
    FireDelta(usize, usize),
}

pub(crate) enum ModStepNode {
    Unsat,
    UnsatModAll {
        zero_expr: Vec<i64>,
    },
    SkipNonComp {
        op_idx: usize,
        next: Box<ModStepNode>,
    },
    SplitGuard {
        op_idx: usize,
        is_first_split: bool,
        then_node: Box<ModStepNode>,
        else_node: Box<ModStepNode>,
    },
    FinishOp {
        op_idx: usize,
        need_unfold: bool,
        branch_kind: ModBranchKind,
        next: Box<ModStepNode>,
    },
    SplitDelta {
        op_idx: usize,
        need_unfold: bool,
        le_node: Box<ModStepNode>,
        gt_node: Box<ModStepNode>,
    },
    Leaf {
        core_exprs: Vec<Vec<i64>>,
        extra_ineqs: Vec<(Vec<i64>, bool)>,
        residue_targets: Vec<Option<(usize, usize)>>,
    },
}

struct TraceCtx<'a> {
    ops: &'a [CompactOp],
    in_comp_op: &'a [bool],
    ro_guards: &'a [usize],
    initial: &'a [Nat],
    core_idx: &'a [Option<usize>],
    cert: &'a ModularConeRouterCert,
    cones: &'a [Cone],
    q: usize,
}

fn push_cone_ineq(cone: &Cone, expr: LinExpr, strict: bool, k: usize) -> Option<Cone> {
    let mut c = cone.clone();
    let e = expr.mask_zeros(c.zero_mask, k).normalize(k);
    if e.is_zero(k) {
        return (!strict).then_some(c);
    }
    if c.ineqs.len() < MAX_MOD_ROUTER_INEQS + 8 {
        c.ineqs.push((e, strict));
    }
    (c.is_feasible() != Feas::Unsat).then_some(c)
}

fn build_mod_step_tree_rec(
    ctx: &TraceCtx<'_>,
    op_idx: usize,
    gp: usize,
    cone: Cone,
    sym: SmallVec<[LinExpr; MAX_CORE_VARS]>,
) -> ModStepNode {
    let k = ctx.cert.core_vars.len();
    let finish = |nu, bk, c, s| ModStepNode::FinishOp {
        op_idx,
        need_unfold: nu,
        branch_kind: bk,
        next: Box::new(build_mod_step_tree_rec(ctx, op_idx + 1, 0, c, s)),
    };
    if op_idx == ctx.ops.len() {
        let m = ctx.cert.modulus;
        let extra_ineqs = leaf_guard_ineqs(&ctx.cones[ctx.q], &cone, k);
        let core_exprs = sym.iter().take(k).map(|e| e.c[..k].to_vec()).collect();
        let leaf = PassOut {
            cone,
            core: sym,
            sinks: Vec::new(),
        };
        let node = &ctx.cert.cones[ctx.q];
        let residue_targets = node
            .residues
            .iter()
            .map(|r| {
                if leaf_is_unsat_mod(&leaf.cone, r, m) {
                    return None;
                }
                let rn = map_residue(&leaf.core, r, k, m);
                node.transitions.iter().find_map(|tr| {
                    let tc = tr.target_cone;
                    leaf_enters_cone_mod(&leaf, &rn, &ctx.cones[tc], m).then(|| {
                        ctx.cert.cones[tc]
                            .residues
                            .iter()
                            .position(|x| x == &rn)
                            .map(|rj| (tc, rj))
                    })?
                })
            })
            .collect();
        return ModStepNode::Leaf {
            core_exprs,
            extra_ineqs,
            residue_targets,
        };
    }
    if !ctx.in_comp_op[op_idx] {
        return ModStepNode::SkipNonComp {
            op_idx,
            next: Box::new(build_mod_step_tree_rec(ctx, op_idx + 1, 0, cone, sym)),
        };
    }

    let op = ctx.ops[op_idx];
    let mut guards: SmallVec<[usize; 2]> = SmallVec::new();
    for &g in op.guard_slice() {
        if !guards.contains(&(g as usize)) {
            guards.push(g as usize);
        }
    }
    if gp < guards.len() {
        let g = guards[gp];
        let (tn, en) = if ctx.ro_guards.contains(&g) {
            if !ctx.initial[g].is_zero() {
                (
                    build_mod_step_tree_rec(ctx, op_idx, gp + 1, cone, sym),
                    ModStepNode::Unsat,
                )
            } else {
                (
                    ModStepNode::Unsat,
                    finish(false, ModBranchKind::Unchanged, cone, sym),
                )
            }
        } else {
            let ge = sym[ctx.core_idx[g].expect("guard in core")];
            let sign = cone.classify_sign(&ge);
            let tn = match sign {
                Sign::Zero | Sign::Neg | Sign::NonPos => ModStepNode::Unsat,
                Sign::Pos => {
                    build_mod_step_tree_rec(ctx, op_idx, gp + 1, cone.clone(), sym.clone())
                }
                _ => push_cone_ineq(&cone, ge, true, k).map_or(ModStepNode::Unsat, |c1| {
                    build_mod_step_tree_rec(ctx, op_idx, gp + 1, c1, sym.clone())
                }),
            };
            let en = match sign {
                Sign::Pos => ModStepNode::Unsat,
                Sign::Zero => finish(false, ModBranchKind::Unchanged, cone, sym),
                _ => cone.with_eq_zero(ge).map_or(ModStepNode::Unsat, |c0| {
                    if ctx.cert.cones[ctx.q]
                        .residues
                        .iter()
                        .all(|r| leaf_is_unsat_mod(&c0, r, ctx.cert.modulus))
                    {
                        ModStepNode::UnsatModAll {
                            zero_expr: ge.c[..k].to_vec(),
                        }
                    } else {
                        finish(false, ModBranchKind::Unchanged, c0, sym)
                    }
                }),
            };
            (tn, en)
        };
        return ModStepNode::SplitGuard {
            op_idx,
            is_first_split: gp == 0,
            then_node: Box::new(tn),
            else_node: Box::new(en),
        };
    }

    let add_tgt = |amt: &LinExpr, s: &mut [LinExpr]| {
        for &t in op.target_slice() {
            if let Some(ct) = ctx.core_idx[t as usize] {
                if let Some(sum) = s[ct].add(amt, k) {
                    s[ct] = sum;
                }
            }
        }
    };
    let need_unfold = guards.is_empty();
    if op.nsrc == 1 || op.sources[0] == op.sources[1] {
        let src = op.sources[0] as usize;
        let mut ns = sym;
        let amt = core::mem::replace(&mut ns[ctx.core_idx[src].expect("src")], LinExpr::ZERO);
        add_tgt(&amt, &mut ns);
        return finish(need_unfold, ModBranchKind::FireOne(src), cone, ns);
    }

    let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
    let (ac, bc) = (ctx.core_idx[a].expect("a"), ctx.core_idx[b].expect("b"));
    let diff = sym[bc].sub(&sym[ac], k).unwrap_or(LinExpr::ZERO);
    let nd = diff.neg(k).unwrap_or(LinExpr::ZERO);
    let sign = cone.classify_sign(&diff);
    let ca = match sign {
        Sign::Neg => None,
        Sign::Zero | Sign::Pos | Sign::NonNeg => Some(cone.clone()),
        _ => push_cone_ineq(&cone, diff, false, k),
    };
    let cb = match sign {
        Sign::Zero | Sign::Pos | Sign::NonNeg => None,
        Sign::Neg => Some(cone),
        _ => push_cone_ineq(&cone, nd, true, k),
    };
    let arm = |co: Option<Cone>,
               mut s: SmallVec<[LinExpr; MAX_CORE_VARS]>,
               sm: (usize, usize),
               bg: (usize, usize),
               rem| {
        let Some(c) = co else {
            return ModStepNode::Unsat;
        };
        let amt = core::mem::replace(&mut s[sm.1], LinExpr::ZERO);
        s[bg.1] = rem;
        add_tgt(&amt, &mut s);
        finish(false, ModBranchKind::FireDelta(sm.0, bg.0), c, s)
    };
    ModStepNode::SplitDelta {
        op_idx,
        need_unfold,
        le_node: Box::new(arm(ca, sym.clone(), (a, ac), (b, bc), diff)),
        gt_node: Box::new(arm(cb, sym, (b, bc), (a, ac), nd)),
    }
}

/// Build the symbolic pass tree for cone `q` of a verified `ModularConeRouterCert`.
pub(crate) fn build_mod_cone_step_tree(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    in_comp_op: &[bool],
    ro_guards: &[usize],
    cert: &ModularConeRouterCert,
    q: usize,
) -> ModStepNode {
    let k = cert.core_vars.len();
    let _budget = WorkBudgetReset::new(ROUTER_WORK_BUDGET);
    let cones: Vec<Cone> = cert
        .cones
        .iter()
        .map(|n| cone_from_spec(k, n.zero_mask, n.pos_mask, &n.ineqs).expect("verified cone"))
        .collect();
    let mut core_idx = vec![None; width];
    for (ci, &v) in cert.core_vars.iter().enumerate() {
        core_idx[v] = Some(ci);
    }
    let ctx = TraceCtx {
        ops,
        in_comp_op,
        ro_guards,
        initial,
        core_idx: &core_idx,
        cert,
        cones: &cones,
        q,
    };
    build_mod_step_tree_rec(
        &ctx,
        0,
        0,
        cones[q].clone(),
        (0..k).map(LinExpr::unit).collect(),
    )
}
