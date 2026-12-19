#[path = "quotient.rs"]
pub mod quotient;

pub use quotient::{alpha_normalize, quotient_key, AlphaNorm, QuotientKey, QuotientSummary};

use blind_bigint::{BitBudget, Nat, SignedInt};
use blind_ir::{classify_l0_topology, CompactOp, L0Topology, RegionIr, RegionItem};
use rustc_hash::FxHashMap;
use smallvec::SmallVec;
use std::sync::Arc;

use self::quotient::{
    ctx_peek, ctx_put, mask_tag128, permute_mask_to_canon, permute_nat_matrix_to_canon,
    unipotent_order_up_to_three, PureD0TreeEntry,
};
use crate::d0::{MaskKey, MatrixHash, NatMatrix, SupportGraph, SupportHash, SupportMatrix};
use crate::hierarchy::lift::{build_tree_pass, verify_timers};
use crate::l0::dynamic::NewtonPoly;
use crate::pool::evict::EvictKey;
use crate::pool::Pool;
use crate::types::{EvalError, StopResult};

/// Cached structural & algebraic summary of a child `RegionIr` keyed by `IrHash`.
#[derive(Clone, Debug)]
pub enum ChildSummary {
    PureD0 {
        mat_hash: MatrixHash,
        support_hash: SupportHash,
        is_unipotent_order2: bool,
    },
    General {
        topology: Option<L0Topology>,
    },
}

impl ChildSummary {
    #[must_use]
    pub fn approx_bytes(&self) -> usize {
        core::mem::size_of::<Self>()
    }
}

/// Inspect a `RegionIr` and build its reusable `ChildSummary` (and register matrix/support if PureD0).
pub fn build_child_summary<F>(region: &RegionIr, mut intern_matrix: F) -> ChildSummary
where
    F: FnMut(NatMatrix) -> (MatrixHash, SupportHash, Arc<NatMatrix>),
{
    let Some(ops) = region.flat_ops() else {
        return ChildSummary::General { topology: None };
    };
    let topo = classify_l0_topology(ops, region.width);
    if matches!(topo, L0Topology::PureD0) && !region.has_guards {
        let mat = NatMatrix::from_d0_ops(ops, region.width);
        let is_unipotent_order2 = is_unipotent_order_two(&mat);
        let (mat_hash, support_hash, _) = intern_matrix(mat);
        return ChildSummary::PureD0 {
            mat_hash,
            support_hash,
            is_unipotent_order2,
        };
    }
    ChildSummary::General {
        topology: Some(topo),
    }
}

fn mul_i128_mat(a: &[i128], b: &[i128], n: usize) -> Option<Vec<i128>> {
    let mut out = vec![0i128; n * n];
    for r in 0..n {
        for (k, &av) in a[r * n..][..n].iter().enumerate().filter(|&(_, &v)| v != 0) {
            for c in 0..n {
                if b[k * n + c] != 0 {
                    out[r * n + c] = out[r * n + c].checked_add(av.checked_mul(b[k * n + c])?)?;
                }
            }
        }
    }
    Some(out)
}

#[must_use]
pub fn is_unipotent_order_two(m: &NatMatrix) -> bool {
    m.rows == m.cols
        && check_uni_idx(m, &(0..m.rows).collect::<Vec<_>>()).is_some_and(|d| d.2.is_none())
}

#[must_use]
pub fn is_unipotent_order_three(m: &NatMatrix) -> bool {
    m.rows == m.cols && check_uni_idx(m, &(0..m.rows).collect::<Vec<_>>()).is_some()
}

type Uni3Data = (Vec<usize>, Vec<i128>, Option<Vec<i128>>);
type TracedStep = (Vec<NewtonPoly>, Vec<(NewtonPoly, u8)>, bool);

fn check_uni_idx(m: &NatMatrix, idx: &[usize]) -> Option<Uni3Data> {
    let p = idx.len();
    if p == 0 {
        return Some((vec![], vec![], None));
    }
    let mut n1 = vec![0i128; p * p];
    for (ri, &r) in idx.iter().enumerate() {
        for (ci, &c) in idx.iter().enumerate() {
            let v = m.get(r, c).to_u64()? as i128;
            n1[ri * p + ci] = if ri == ci { v - 1 } else { v };
        }
    }
    let n2 = mul_i128_mat(&n1, &n1, p)?;
    if n2.iter().all(|&v| v == 0) {
        return Some((idx.to_vec(), n1, None));
    }
    let n3 = mul_i128_mat(&n2, &n1, p)?;
    n3.iter()
        .all(|&v| v == 0)
        .then(|| (idx.to_vec(), n1, Some(n2)))
}

fn extract_uni3(m: &NatMatrix, sub_in: &[NewtonPoly]) -> Option<Uni3Data> {
    let n = m.rows;
    if n != m.cols || sub_in.len() != n {
        return None;
    }
    if let Some(d) = check_uni_idx(m, &(0..n).collect::<Vec<_>>()) {
        return Some(d);
    }
    let mut zv = vec![false; n];
    while let Some(r) = (0..n).find(|&r| !zv[r] && (0..n).all(|c| zv[c] || m.get(r, c).is_zero())) {
        if !sub_in[r].is_identically_zero() {
            return None;
        }
        zv[r] = true;
    }
    let act: Vec<usize> = (0..n).filter(|&i| !zv[i]).collect();
    (act.len() < n).then(|| check_uni_idx(m, &act)).flatten()
}

#[inline]
pub fn shrink_horizon(k_safe: &mut Option<Nat>, poly: &NewtonPoly, cap: &Nat) {
    if let Some(h) = poly.same_sign_horizon(k_safe.as_ref().unwrap_or(cap)) {
        let next = k_safe
            .as_ref()
            .map_or_else(|| h.clone(), |k| k.min_ref(&h).clone());
        *k_safe = Some(next);
    }
}

fn add_scaled(slot: &mut NewtonPoly, xc: &NewtonPoly, s: &SignedInt, deg: usize) {
    for i in 0..=deg {
        if !xc.c[i].is_zero() {
            slot.c[i] = slot.c[i].add_ref(&xc.c[i].mul_ref(s));
        }
    }
}

#[must_use]
pub fn apply_nat_matrix_to_polys(m: &NatMatrix, x: &[NewtonPoly], deg: usize) -> Vec<NewtonPoly> {
    let mut out = vec![NewtonPoly::zero(deg); m.rows];
    for (r, slot) in out.iter_mut().enumerate() {
        for (c, xc) in x.iter().enumerate() {
            if !m.get(r, c).is_zero() {
                add_scaled(slot, xc, &SignedInt::from_nat(m.get(r, c)), deg);
            }
        }
    }
    out
}

#[inline]
pub(crate) fn poly_true_degree(p: &NewtonPoly) -> usize {
    p.c.iter().rposition(|x| !x.is_zero()).unwrap_or(0)
}

pub(crate) fn samples_to_newton(mut row: Vec<SignedInt>, deg: usize) -> NewtonPoly {
    let mut c = vec![SignedInt::ZERO; deg + 1];
    c[0] = row[0].clone();
    for slot in c.iter_mut().skip(1) {
        row = row.windows(2).map(|w| w[1].sub_ref(&w[0])).collect();
        *slot = row[0].clone();
    }
    NewtonPoly { c }
}

/// Evaluate `M^B(k) * sub_in(k)` symbolically for unipotent order-2/order-3 matrices.
pub fn apply_unipotent_poly_timer(
    mat: &NatMatrix,
    sub_in: &[NewtonPoly],
    tpoly: &NewtonPoly,
    deg: usize,
) -> Option<Vec<NewtonPoly>> {
    let (act, n1, n2_opt) = extract_uni3(mat, sub_in)?;
    let (p, deg_b) = (act.len(), poly_true_degree(tpoly));
    let sub_mul = |m: &[i128]| -> Vec<NewtonPoly> {
        let mut out = vec![NewtonPoly::zero(deg); p];
        for (ai, slot) in out.iter_mut().enumerate() {
            for (aj, &c) in act.iter().enumerate() {
                let v = m[ai * p + aj];
                if v != 0 {
                    add_scaled(slot, &sub_in[c], &SignedInt::from_i128(v), deg);
                }
            }
        }
        out
    };
    let (nx, n2x) = (sub_mul(&n1), n2_opt.as_ref().map(|m| sub_mul(m)));
    if nx
        .iter()
        .any(|x| !x.is_identically_zero() && deg_b + poly_true_degree(x) > deg)
        || n2x.as_ref().is_some_and(|v| {
            v.iter()
                .any(|x| !x.is_identically_zero() && 2 * deg_b + poly_true_degree(x) > deg)
        })
    {
        return None;
    }
    let mut out = vec![NewtonPoly::zero(deg); mat.rows];
    for (ai, &r) in act.iter().enumerate() {
        let x2z = n2x.as_ref().is_none_or(|v| v[ai].is_identically_zero());
        if nx[ai].is_identically_zero() && x2z {
            out[r] = sub_in[r].clone();
            continue;
        }
        let mut row = Vec::with_capacity(deg + 1);
        for k in 0..=deg as u64 {
            let kn = Nat::from_u64(k);
            let bv = tpoly.eval(&kn);
            let mut v = sub_in[r].eval(&kn);
            if !nx[ai].is_identically_zero() {
                v = v.add_ref(&bv.mul_ref(&nx[ai].eval(&kn)));
            }
            if !x2z {
                let cb2 = bv
                    .mul_ref(&bv.sub_ref(&SignedInt::ONE))
                    .div_exact(2)
                    .unwrap();
                v = v.add_ref(&cb2.mul_ref(&n2x.as_ref().unwrap()[ai].eval(&kn)));
            }
            row.push(v);
        }
        out[r] = samples_to_newton(row, deg);
    }
    Some(out)
}

fn start_mask_nonneg(sub_in: &[NewtonPoly], width: usize) -> Option<MaskKey> {
    if sub_in.iter().any(|p| p.c[0].is_negative()) {
        return None;
    }
    let mut m = MaskKey::zeros(width);
    for (li, p) in sub_in.iter().enumerate() {
        if p.c[0].is_positive() {
            m.set(li);
        }
    }
    Some(m)
}

fn perm_polys(x: &[NewtonPoly], map: &[u32]) -> Vec<NewtonPoly> {
    map.iter().map(|&i| x[i as usize].clone()).collect()
}

fn resolve_tree_matrices(
    child: &RegionIr,
    vals: &[Option<Nat>],
    c2o: &[u32],
    budget: &BitBudget,
) -> Option<(NatMatrix, Option<NatMatrix>)> {
    let (m1, _, t1) = build_tree_pass(child, vals, budget).ok()??;
    if verify_timers(&t1, &m1, vals, budget).ok()? {
        return Some((permute_nat_matrix_to_canon(&m1, c2o), None));
    }
    let vn: Vec<Nat> = vals.iter().cloned().collect::<Option<_>>()?;
    let v2: Vec<_> = m1
        .apply_power(&vn, &Nat::ONE, budget)
        .ok()?
        .into_iter()
        .map(Some)
        .collect();
    let (m2, _, t2) = build_tree_pass(child, &v2, budget).ok()??;
    let pc = |m: &NatMatrix| permute_nat_matrix_to_canon(m, c2o);
    verify_timers(&t2, &m2, &v2, budget)
        .ok()?
        .then(|| (pc(&m2), Some(pc(&m1))))
}

type ResolvedD0 = (
    AlphaNorm,
    MaskKey,
    Arc<NatMatrix>,
    Option<Arc<NatMatrix>>,
    SupportGraph,
);

fn resolve_pure_d0(
    pool: &mut Pool,
    child: &RegionIr,
    sub_in: &[NewtonPoly],
    is_tree: bool,
) -> Option<ResolvedD0> {
    let sm = start_mask_nonneg(sub_in, child.width)?;
    if !is_tree {
        let (norm, summary) = pool.get_or_build_quotient_summary(child);
        let QuotientSummary::PureD0 {
            mat_hash,
            support_hash,
            ..
        } = summary
        else {
            return None;
        };
        let em = permute_mask_to_canon(&sm, &norm.canon_to_orig);
        let mat = pool
            .get_matrix(&mat_hash)
            .map(Arc::clone)
            .unwrap_or_else(|| {
                let m = NatMatrix::from_d0_ops(child.flat_ops().unwrap(), child.width);
                pool.intern_matrix_and_support_opt(
                    permute_nat_matrix_to_canon(&m, &norm.canon_to_orig),
                    false,
                )
                .2
            });
        let sg = pool
            .get_support(&support_hash)
            .cloned()
            .unwrap_or_else(|| SupportGraph::new(SupportMatrix::from_nat_matrix(&mat)));
        return Some((norm, em, mat, None, sg));
    }
    if child.has_deltas || child.has_guards {
        return None;
    }
    let vals: Vec<_> = sub_in
        .iter()
        .map(|p| {
            p.c[1..]
                .iter()
                .all(SignedInt::is_zero)
                .then(|| p.c[0].to_nat().unwrap())
        })
        .collect();
    let norm = alpha_normalize(child);
    let mut tpairs: SmallVec<[(u32, Nat); 4]> = SmallVec::new();
    for it in &child.items {
        if let RegionItem::CallNode { timer, .. } = it {
            tpairs.push((
                norm.orig_to_canon[*timer as usize],
                vals.get(*timer as usize)?.as_ref()?.clone(),
            ));
        }
    }
    tpairs.sort_unstable_by_key(|p| p.0);
    let tsig: SmallVec<[Nat; 4]> = tpairs.into_iter().map(|p| p.1).collect();
    let em = permute_mask_to_canon(&sm, &norm.canon_to_orig);
    let (bk, budget) = (mask_tag128(3, &norm.key.0, &em), pool.config().bit_budget);
    let ev = EvictKey::PureD0Tree(bk);
    let finder = |(_, v): &self::quotient::TreeBucket| {
        v.iter()
            .find(|t| t.timer_sig == tsig)
            .map(|f| (f.mat_hash, f.support_hash, f.first_mat_hash))
    };
    if let Some((mh, sh, fmh)) = ctx_peek(pool, |q| &mut q.pure_d0_trees, bk, ev, finder) {
        let fm = fmh.and_then(|fh| pool.get_matrix(&fh).map(Arc::clone));
        let (cm, sg) = (
            pool.get_matrix(&mh).map(Arc::clone),
            pool.get_support(&sh).cloned(),
        );
        if let (true, Some(cm), Some(sg)) = (fmh.is_none() || fm.is_some(), cm, sg) {
            pool.with_qctx(|c| c.stats.summary_hits += 1);
            return Some((norm, em, cm, fm, sg));
        }
    }
    let (mc, mf) = resolve_tree_matrices(child, &vals, &norm.canon_to_orig, &budget)?;
    let uo = unipotent_order_up_to_three(&mc);
    let (mh, sh, cm) = pool.intern_matrix_and_support_opt(mc, false);
    let (fmh, fm_arc) = mf.map_or((None, None), |f| {
        let (fh, _, fa) = pool.intern_matrix_and_support_opt(f, false);
        (Some(fh), Some(fa))
    });
    let sg = pool.get_support(&sh)?.clone();
    pool.with_qctx(|c| c.stats.summary_misses += 1);
    let (em_c, norm_k) = (em.clone(), norm.key);
    let entry = PureD0TreeEntry {
        entry_mask: em.clone(),
        timer_sig: tsig,
        mat_hash: mh,
        support_hash: sh,
        unipotent_order: uo,
        first_mat_hash: fmh,
    };
    ctx_put(
        pool,
        |q| &mut q.pure_d0_trees,
        bk,
        ev,
        || ((norm_k, em_c), Vec::new()),
        |(_, v)| {
            if v.len() < 16 {
                v.push(entry);
            }
            48 + v.len() * 128
        },
    );
    Some((norm, em, cm, fm_arc, sg))
}

#[allow(clippy::too_many_arguments)]
fn pure_d0_const_impl(
    pool: &mut Pool,
    child: &RegionIr,
    sub_in: &[NewtonPoly],
    b_nat: &Nat,
    gl: Option<usize>,
    ks: &mut Option<Nat>,
    cap: &Nat,
    deg: usize,
    is_tree: bool,
) -> Option<(Vec<NewtonPoly>, Nat)> {
    if is_tree && b_nat.is_zero() {
        return Some((sub_in.to_vec(), Nat::ZERO));
    }
    let (norm, em, cm, fm, mut sg) = resolve_pure_d0(pool, child, sub_in, is_tree)?;
    let budget = pool.config().bit_budget;
    if fm.is_some() && gl.is_some() {
        return None;
    }
    let exec = if b_nat.is_one() {
        Nat::ONE
    } else if let Some(g) = gl {
        let ex = match sg.first_zero(&em, norm.orig_to_canon[g] as usize) {
            StopResult::Found(k) if &k < b_nat => k,
            _ => b_nat.clone(),
        };
        for p in sub_in {
            if &ex != b_nat || p.c[0].is_positive() {
                shrink_horizon(ks, p, cap);
            }
        }
        ex
    } else {
        b_nat.clone()
    };
    let mpow = match fm.as_deref() {
        Some(f) if exec.is_one() => f.clone(),
        Some(f) => pool
            .pow_matrix_cached_ephemeral(&cm, &exec.sub_u64_checked(1).unwrap())
            .ok()?
            .mul_mat(f, &budget)
            .ok()?,
        None => pool.pow_matrix_cached_ephemeral(&cm, &exec).ok()?,
    };
    let out = apply_nat_matrix_to_polys(&mpow, &perm_polys(sub_in, &norm.canon_to_orig), deg);
    Some((perm_polys(&out, &norm.orig_to_canon), exec))
}

#[allow(clippy::too_many_arguments)]
fn pure_d0_poly_impl(
    pool: &mut Pool,
    child: &RegionIr,
    sub_in: &[NewtonPoly],
    tpoly: &NewtonPoly,
    gl: Option<usize>,
    ks: &mut Option<Nat>,
    cap: &Nat,
    deg: usize,
    is_tree: bool,
) -> Option<Vec<NewtonPoly>> {
    let (norm, em, cm, fm, mut sg) = resolve_pure_d0(pool, child, sub_in, is_tree)?;
    if fm.is_some() {
        return None;
    }
    if let Some(g) = gl {
        if !matches!(
            sg.first_zero(&em, norm.orig_to_canon[g] as usize),
            StopResult::Never
        ) {
            return None;
        }
        sub_in
            .iter()
            .filter(|p| p.c[0].is_positive())
            .for_each(|p| shrink_horizon(ks, p, cap));
    }
    let c_in = perm_polys(sub_in, &norm.canon_to_orig);
    let c_out = apply_unipotent_poly_timer(&cm, &c_in, tpoly, deg).or_else(|| {
        if is_tree || !tpoly.c[0].is_positive() {
            return None;
        }
        let mut one = NewtonPoly::zero(deg);
        one.c[0] = SignedInt::ONE;
        let nxt = apply_nat_matrix_to_polys(&cm, &c_in, deg);
        apply_unipotent_poly_timer(&cm, &nxt, &tpoly.sub_ref(&one), deg)
    })?;
    Some(perm_polys(&c_out, &norm.orig_to_canon))
}

#[allow(clippy::too_many_arguments)]
pub fn eval_pure_d0_child_power(
    pool: &mut Pool,
    child: &RegionIr,
    sub_in: &[NewtonPoly],
    b_nat: &Nat,
    gl: Option<usize>,
    ks: &mut Option<Nat>,
    cap: &Nat,
    deg: usize,
) -> Option<(Vec<NewtonPoly>, Nat)> {
    pure_d0_const_impl(pool, child, sub_in, b_nat, gl, ks, cap, deg, false)
}
#[allow(clippy::too_many_arguments)]
pub fn eval_pure_d0_child_poly_timer(
    pool: &mut Pool,
    child: &RegionIr,
    sub_in: &[NewtonPoly],
    tpoly: &NewtonPoly,
    gl: Option<usize>,
    ks: &mut Option<Nat>,
    cap: &Nat,
    deg: usize,
) -> Option<Vec<NewtonPoly>> {
    pure_d0_poly_impl(pool, child, sub_in, tpoly, gl, ks, cap, deg, false)
}
#[allow(clippy::too_many_arguments)]
pub fn eval_pure_d0_tree_const_timer_cached(
    pool: &mut Pool,
    child: &RegionIr,
    sub_in: &[NewtonPoly],
    b_nat: &Nat,
    gl: Option<usize>,
    ks: &mut Option<Nat>,
    cap: &Nat,
    deg: usize,
) -> Option<(Vec<NewtonPoly>, Nat)> {
    pure_d0_const_impl(pool, child, sub_in, b_nat, gl, ks, cap, deg, true)
}
#[allow(clippy::too_many_arguments)]
pub fn eval_pure_d0_tree_poly_timer_cached(
    pool: &mut Pool,
    child: &RegionIr,
    sub_in: &[NewtonPoly],
    tpoly: &NewtonPoly,
    gl: Option<usize>,
    ks: &mut Option<Nat>,
    cap: &Nat,
    deg: usize,
) -> Option<Vec<NewtonPoly>> {
    pure_d0_poly_impl(pool, child, sub_in, tpoly, gl, ks, cap, deg, true)
}

pub fn eval_pure_d0_call(
    mat: &NatMatrix,
    sgraph: &mut SupportGraph,
    sub_state: &mut Vec<Nat>,
    budget_passes: &Nat,
    guard_local: Option<usize>,
    bit_budget: &BitBudget,
) -> Result<Nat, EvalError> {
    if budget_passes.is_zero() {
        return Ok(Nat::ZERO);
    }
    let exec = match guard_local {
        Some(gl) => match sgraph.first_zero(&MaskKey::from_state(sub_state), gl) {
            StopResult::Found(k) if &k <= budget_passes => k,
            _ => budget_passes.clone(),
        },
        None => budget_passes.clone(),
    };
    if !exec.is_zero() {
        *sub_state = mat.apply_power(sub_state, &exec, bit_budget)?;
    }
    Ok(exec)
}

#[must_use]
pub fn guard_relevant_mask(ops: &[CompactOp], width: usize, guard_local: Option<usize>) -> MaskKey {
    let mut rel = vec![false; width];
    if let Some(gl) = guard_local {
        rel[gl] = true;
    }
    ops.iter()
        .flat_map(|o| o.guard_slice())
        .for_each(|&g| rel[g as usize] = true);
    while ops.iter().rev().fold(false, |mut ch, op| {
        if op.target_slice().iter().any(|&t| rel[t as usize]) {
            for &s in op.src_slice().iter().chain(op.guard_slice()) {
                ch |= !core::mem::replace(&mut rel[s as usize], true);
            }
        }
        ch
    }) {}
    let mut mask = MaskKey::zeros(width);
    rel.iter()
        .enumerate()
        .filter(|&(_, &r)| r)
        .for_each(|(i, _)| mask.set(i));
    mask
}

#[must_use]
pub fn compile_guard_face_and_next(
    ops: &[CompactOp],
    width: usize,
    mask: &MaskKey,
    rel: &MaskKey,
) -> (MaskKey, NatMatrix) {
    let mut pos: Vec<_> = (0..width).map(|i| mask.test(i)).collect();
    let mut active_ops = Vec::with_capacity(ops.len());
    for op in ops {
        if op.guard_slice().iter().all(|&g| pos[g as usize]) {
            if core::mem::replace(&mut pos[op.sources[0] as usize], false) {
                op.target_slice()
                    .iter()
                    .for_each(|&d| pos[d as usize] = true);
            }
            active_ops.push(*op);
        }
    }
    let mat = NatMatrix::from_d0_ops(&active_ops, width);
    let mut next = MaskKey::zeros(width);
    for r in 0..width {
        if rel.test(r) && (0..width).any(|c| mask.test(c) && !mat.get(r, c).is_zero()) {
            next.set(r);
        }
    }
    (next, mat)
}

/// Compute the exact `b_nat`-pass linear transition matrix for a flat `GuardedD0` body `ops`
/// given constant `sub_vals` on all `guard_relevant_mask` coordinates, returning `(mat, rel_vars)`
/// so callers (e.g. `lift.rs`) can certify invariance of `rel_vars` via `verify_timers`.
pub(crate) fn eval_guarded_d0_const_matrix(
    ops: &[CompactOp],
    width: usize,
    sub_vals: &[Option<Nat>],
    b_nat: &Nat,
    budget: &BitBudget,
) -> Option<(NatMatrix, Vec<(usize, Nat)>)> {
    if b_nat.is_zero() {
        return Some((NatMatrix::identity(width), Vec::new()));
    }
    let rel = guard_relevant_mask(ops, width, None);
    let mut cur_mask = MaskKey::zeros(width);
    let mut rel_consts = Vec::new();
    for (i, ov) in sub_vals.iter().enumerate().take(width) {
        if rel.test(i) {
            let v = ov.as_ref()?.clone();
            if !v.is_zero() {
                cur_mask.set(i);
            }
            rel_consts.push((i, v));
        }
    }
    let mut hist: Vec<(MaskKey, NatMatrix)> = Vec::new();
    let mut visited: FxHashMap<MaskKey, usize> = FxHashMap::default();
    let mut rem = b_nat.clone();
    let mul_seq = |ms: &[(MaskKey, NatMatrix)]| {
        ms.iter().try_fold(NatMatrix::identity(width), |a, (_, m)| {
            m.mul_mat(&a, budget).ok()
        })
    };
    while !rem.is_zero() {
        if let Some(&cs) = visited.get(&cur_mask) {
            let clen = hist.len() - cs;
            let mut acc = mul_seq(&hist)?;
            let cm = mul_seq(&hist[cs..])?;
            let (laps, tail) = rem.div_rem_u64(clen as u64);
            if !laps.is_zero() {
                acc = cm.pow(&laps, budget).ok()?.mul_mat(&acc, budget).ok()?;
            }
            for (_, m) in &hist[cs..cs + tail as usize] {
                acc = m.mul_mat(&acc, budget).ok()?;
            }
            return Some((acc, rel_consts));
        }
        if visited.len() >= 64 {
            return None;
        }
        visited.insert(cur_mask.clone(), hist.len());
        let (nm, fm) = compile_guard_face_and_next(ops, width, &cur_mask, &rel);
        hist.push((cur_mask, fm));
        cur_mask = nm;
        rem = rem.sub_u64_checked(1).unwrap();
    }
    Some((mul_seq(&hist)?, rel_consts))
}

#[allow(clippy::too_many_arguments)]
pub fn eval_guarded_d0_const_timer(
    pool: &mut Pool,
    child: &RegionIr,
    sub_in: &[NewtonPoly],
    b_nat: &Nat,
    gl: Option<usize>,
    ks: &mut Option<Nat>,
    cap: &Nat,
    deg: usize,
) -> Option<(Vec<NewtonPoly>, Nat)> {
    let (ops, width) = (child.flat_ops()?, child.width);
    if b_nat.is_zero() {
        return start_mask_nonneg(sub_in, width).map(|_| (sub_in.to_vec(), Nat::ZERO));
    }
    let (rel, mut cur_mask) = (
        guard_relevant_mask(ops, width, gl),
        start_mask_nonneg(sub_in, width)?,
    );
    for (w, rw) in cur_mask.words.iter_mut().zip(&rel.words) {
        *w &= *rw;
    }
    sub_in
        .iter()
        .enumerate()
        .filter(|(i, _)| rel.test(*i))
        .for_each(|(_, p)| shrink_horizon(ks, p, cap));
    let (gk, budget) = (
        pool.ensure_guarded_d0_key(child, ops),
        pool.config().bit_budget,
    );
    let mut hist: Vec<(MaskKey, Arc<NatMatrix>)> = Vec::new();
    let (mut visited, mut rem, mut exec) = (FxHashMap::default(), b_nat.clone(), Nat::ZERO);
    let mul_seq = |ms: &[(MaskKey, Arc<NatMatrix>)]| {
        ms.iter().try_fold(NatMatrix::identity(width), |a, (_, m)| {
            m.mul_mat(&a, &budget).ok()
        })
    };
    while !rem.is_zero() {
        if gl.is_some_and(|g| !cur_mask.test(g)) {
            break;
        }
        if let Some(&cs) = visited.get(&cur_mask) {
            let clen = hist.len() - cs;
            let mut acc = mul_seq(&hist[..cs])?;
            let smask = &hist[cs].0;
            let cm = match pool.lookup_guarded_d0_cycle(gk, &rel, smask) {
                Some(m) => m,
                None => pool.insert_guarded_d0_cycle(gk, &rel, smask, clen, mul_seq(&hist[cs..])?),
            };
            let (laps, tail) = rem.div_rem_u64(clen as u64);
            if !laps.is_zero() {
                acc = pool
                    .pow_matrix_cached_ephemeral(&cm, &laps)
                    .ok()?
                    .mul_mat(&acc, &budget)
                    .ok()?;
            }
            for (_, m) in &hist[cs..cs + tail as usize] {
                acc = m.mul_mat(&acc, &budget).ok()?;
            }
            return Some((apply_nat_matrix_to_polys(&acc, sub_in, deg), b_nat.clone()));
        }
        if visited.len() >= 64 {
            return None;
        }
        visited.insert(cur_mask.clone(), hist.len());
        let (nm, fm) = match pool.lookup_guarded_d0_transition(gk, &rel, &cur_mask) {
            Some(hit) => hit,
            None => {
                let (nm, built) = compile_guard_face_and_next(ops, width, &cur_mask, &rel);
                let arc = pool.insert_guarded_d0_transition(gk, &rel, &cur_mask, &nm, built);
                (nm, arc)
            }
        };
        hist.push((cur_mask, fm));
        cur_mask = nm;
        exec = exec.add_u64(1);
        rem = rem.sub_u64_checked(1).unwrap();
    }
    let res = apply_nat_matrix_to_polys(&mul_seq(&hist)?, sub_in, deg);
    Some((res, exec))
}

fn step_traced(
    ops: &[CompactOp],
    src: &[NewtonPoly],
    gl: Option<usize>,
    ks: &mut Option<Nat>,
    cap: &Nat,
) -> Option<TracedStep> {
    let mut cur = src.to_vec();
    if cur.iter().any(|p| p.c[0].is_negative()) {
        return None;
    }
    for p in &cur {
        if !p.c[1..].iter().all(SignedInt::is_zero) {
            shrink_horizon(ks, p, cap);
        }
    }
    let (deg, mut tr) = (cur[0].c.len() - 1, Vec::new());
    for op in ops {
        let mut gz = false;
        for &g in op.guard_slice() {
            let gp = cur[g as usize].clone();
            if gp.c[0].is_negative() {
                return None;
            }
            shrink_horizon(ks, &gp, cap);
            let k = u8::from(!gp.c[0].is_zero());
            gz |= k == 0;
            tr.push((gp, k));
        }
        if gz {
            continue;
        }
        let amt = if !op.is_delta() {
            core::mem::replace(&mut cur[op.sources[0] as usize], NewtonPoly::zero(deg))
        } else {
            let (s0, s1) = (op.sources[0] as usize, op.sources[1] as usize);
            let diff = cur[s0].sub_ref(&cur[s1]);
            shrink_horizon(ks, &diff, cap);
            let kind = 1 + u8::from(!diff.c[0].is_positive());
            tr.push((
                if kind == 1 {
                    diff
                } else {
                    cur[s1].sub_ref(&cur[s0])
                },
                kind,
            ));
            let mp = cur[if kind == 1 { s1 } else { s0 }].clone();
            (cur[s0], cur[s1]) = (cur[s0].sub_ref(&mp), cur[s1].sub_ref(&mp));
            mp
        };
        for &d in op.target_slice() {
            cur[d as usize] = cur[d as usize].add_ref(&amt);
        }
    }
    if gl.is_some_and(|g| cur[g].c[0].is_negative()) {
        return None;
    }
    let glz = gl.is_some_and(|g| {
        shrink_horizon(ks, &cur[g], cap);
        cur[g].c[0].is_zero()
    });
    Some((cur, tr, glz))
}

fn mul_polys(a: &NewtonPoly, b: &NewtonPoly, deg: usize) -> Option<NewtonPoly> {
    if a.is_identically_zero() || b.is_identically_zero() {
        return Some(NewtonPoly::zero(deg));
    }
    if poly_true_degree(a) + poly_true_degree(b) > deg {
        return None;
    }
    let row = (0..=deg as u64)
        .map(|k| {
            a.eval(&Nat::from_u64(k))
                .mul_ref(&b.eval(&Nat::from_u64(k)))
        })
        .collect();
    Some(samples_to_newton(row, deg))
}

fn try_affine_tail(
    st: [&[NewtonPoly]; 3],
    tr: [&[(NewtonPoly, u8)]; 2],
    gl: Option<usize>,
    bounds: (&NewtonPoly, &NewtonPoly),
    ctx: (&mut Option<Nat>, &Nat, usize),
) -> Option<Vec<NewtonPoly>> {
    let ([base, n1, n2], [tr0, tr1], (br, ba), (ks, cap, deg)) = (st, tr, bounds, ctx);
    let d: Vec<_> = n1.iter().zip(base).map(|(x, y)| x.sub_ref(y)).collect();
    if tr0.len() != tr1.len()
        || n2
            .iter()
            .zip(n1)
            .zip(&d)
            .any(|((x, y), dv)| x.sub_ref(y) != *dv)
    {
        return None;
    }
    let mut check = |e0: &NewtonPoly, e1: &NewtonPoly, kind: u8| -> bool {
        let de = e1.sub_ref(e0);
        if de.is_identically_zero() || (kind != 0 && !de.c.iter().any(SignedInt::is_negative)) {
            return true;
        }
        if kind == 0 {
            return false;
        }
        let Some(s) = mul_polys(br, &de, deg) else {
            return false;
        };
        let el = e0.add_ref(&s);
        if (kind == 1 && !el.c[0].is_positive()) || el.c[0].is_negative() {
            return false;
        }
        if kind == 1 || el.c.iter().any(SignedInt::is_negative) {
            shrink_horizon(ks, &el, cap);
        }
        true
    };
    if gl.is_some_and(|g| !check(&base[g], &n1[g], 1))
        || !tr0
            .iter()
            .zip(tr1)
            .all(|((a, ka), (b, kb))| ka == kb && check(a, b, *ka))
        || d.iter()
            .enumerate()
            .any(|(v, dv)| !dv.is_identically_zero() && !check(&base[v], &n1[v], 2))
    {
        return None;
    }
    d.iter()
        .enumerate()
        .map(|(v, dv)| {
            if dv.is_identically_zero() {
                Some(base[v].clone())
            } else {
                Some(base[v].add_ref(&mul_polys(ba, dv, deg)?))
            }
        })
        .collect()
}

pub fn step_flat_delta_call_symbolic(
    ops: &[CompactOp],
    sub_in: &[NewtonPoly],
    gl: Option<usize>,
    tpoly: &NewtonPoly,
    ks: &mut Option<Nat>,
    cap: &Nat,
) -> Option<(Vec<NewtonPoly>, NewtonPoly)> {
    let deg = sub_in[0].c.len() - 1;
    let (mut one, mut two) = (NewtonPoly::zero(deg), NewtonPoly::zero(deg));
    (one.c[0], two.c[0]) = (SignedInt::ONE, SignedInt::from_i64(2));
    let (s1, tr1, gl1z) = step_traced(ops, sub_in, gl, ks, cap)?;
    if gl1z {
        return Some((s1, one));
    }
    if tpoly == &one {
        return Some((s1, tpoly.clone()));
    }
    let (s2, tr2, _) = step_traced(ops, &s1, None, ks, cap)?;
    if s2 == s1 {
        return Some((s1, tpoly.clone()));
    }
    let sub_pos = |a: &NewtonPoly, ks: &mut Option<Nat>| {
        let d = a.sub_ref(&one);
        if d.c[0].is_negative() {
            return None;
        }
        shrink_horizon(ks, &d, cap);
        Some(d)
    };
    let b_m1 = sub_pos(tpoly, ks)?;
    let c1 = (&b_m1, tpoly);
    if let Some(o) = try_affine_tail([sub_in, &s1, &s2], [&tr1, &tr2], gl, c1, (ks, cap, deg)) {
        return Some((o, tpoly.clone()));
    }
    if tpoly == &two {
        return Some((s2, tpoly.clone()));
    }
    let b_m2 = sub_pos(&b_m1, ks)?;
    if gl.is_some_and(|g| !s2[g].c[0].is_positive()) {
        return None;
    }
    if let Some(g) = gl {
        shrink_horizon(ks, &s2[g], cap);
    }
    let (s3, tr3, _) = step_traced(ops, &s2, None, ks, cap)?;
    let c2 = (&b_m2, &b_m1);
    let o2 = try_affine_tail([&s1, &s2, &s3], [&tr2, &tr3], gl, c2, (ks, cap, deg))?;
    Some((o2, tpoly.clone()))
}
