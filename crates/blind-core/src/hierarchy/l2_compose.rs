use blind_bigint::{BitBudget, Nat, SignedInt};
use blind_ir::{CompactOp, RegionIr, RegionItem};
use rustc_hash::FxHashMap;
use smallvec::SmallVec;

use crate::d0::{GuardFlowPlan, MaskKey, NatMatrix, SupportGraph, SupportMatrix};
use crate::hierarchy::eval_pure_d0_tree_const_timer;
use crate::hierarchy::inductive::{
    compile_guard_face_and_next, compose_mats, mask_from_flags, step_symbolic_ops,
    step_symbolic_region_body, tree_control_mask,
};
use crate::hierarchy::lift::{build_tree_pass, verify_timers};
use crate::hierarchy::region_summary::{compile_k_pass_matrix, get_or_build_region_summary};
use crate::hierarchy::summary::{
    apply_nat_matrix_to_polys, apply_unipotent_poly_timer, shrink_horizon,
};
use crate::l0::dynamic::NewtonPoly;
use crate::pool::Pool;
use crate::types::{EvalError, EvalResult, StopResult};

pub type Z = SignedInt;

pub(crate) struct SymCtx<'a> {
    pub(crate) pool: &'a mut Pool,
    pub(crate) ks: &'a mut Option<Nat>,
    pub(crate) cap: &'a Nat,
    pub(crate) deg: usize,
}

struct Tc<'a> {
    sv: &'a [Option<Nat>],
    gl: Option<usize>,
    b: &'a BitBudget,
    d: usize,
}

pub(crate) fn z(v: i64) -> Z {
    Z::from_i64(v)
}

pub(crate) fn div_ex(v: &Z, d: &Z) -> Option<Z> {
    (!d.is_zero())
        .then(|| v.div_floor(d))
        .filter(|q| q.mul_ref(d) == *v)
}

pub(crate) fn np_off(p: &NewtonPoly, d: &Z) -> NewtonPoly {
    let mut r = p.clone();
    r.c[0] = r.c[0].add_ref(d);
    r
}

pub(crate) fn np_scale(p: &NewtonPoly, s: &Z) -> NewtonPoly {
    NewtonPoly {
        c: p.c.iter().map(|c| c.mul_ref(s)).collect(),
    }
}

pub(crate) fn const_poly(v: &Nat, deg: usize) -> NewtonPoly {
    let mut p = NewtonPoly::zero(deg);
    p.c[0] = Z::from_nat(v);
    p
}

fn samples_to_newton(mut row: Vec<Z>, deg: usize) -> NewtonPoly {
    let mut c = vec![Z::ZERO; deg + 1];
    c[0] = row[0].clone();
    for slot in c.iter_mut().skip(1) {
        row = (0..row.len() - 1)
            .map(|i| row[i + 1].sub_ref(&row[i]))
            .collect();
        *slot = row[0].clone();
    }
    NewtonPoly { c }
}

pub(crate) fn fit_polys(pts: &[&[Nat]], deg: usize) -> Vec<NewtonPoly> {
    let n = pts.len().min(deg + 1);
    let one = |v: usize| -> NewtonPoly {
        let mut np =
            samples_to_newton(pts[..n].iter().map(|s| Z::from_nat(&s[v])).collect(), n - 1);
        np.c.resize(deg + 1, Z::ZERO);
        np
    };
    (0..pts[0].len()).map(one).collect()
}

pub(crate) fn poly_fence_horizon(p: &NewtonPoly, max_k: &Nat) -> Result<Option<Nat>, ()> {
    if p.c[0].is_negative() {
        return Err(());
    }
    if p.c.iter().all(|c| !c.is_negative()) {
        return Ok(None);
    }
    Ok(np_off(p, &Z::ONE).same_sign_horizon(max_k))
}

pub(crate) fn poly_sv_check(p: &NewtonPoly, max_k: &Nat) -> (Option<Nat>, Option<Nat>, bool) {
    if p.c[0].is_zero() {
        return (Some(Nat::ZERO), None, false);
    }
    if p.c[0].is_negative() {
        return (None, Some(Nat::ZERO), false);
    }
    match p.same_sign_horizon(max_k) {
        None => (None, None, true),
        Some(h) if &h.add_u64(1) <= max_k && p.eval(&h.add_u64(1)).is_zero() => {
            (Some(h.add_u64(1)), None, false)
        }
        Some(h) => (None, Some(h), false),
    }
}

fn poly_mul_exact(a: &NewtonPoly, b: &NewtonPoly, deg: usize) -> Option<NewtonPoly> {
    if a.is_identically_zero() || b.is_identically_zero() {
        return Some(NewtonPoly::zero(deg));
    }
    let td = |p: &NewtonPoly| p.c.iter().rposition(|x| !x.is_zero()).unwrap_or(0);
    let (da, db) = (td(a), td(b));
    (da + db <= deg).then_some(())?;
    if da == 0 || db == 0 {
        let (p, s) = if db == 0 { (a, &b.c[0]) } else { (b, &a.c[0]) };
        let mut out = if *s == Z::ONE {
            p.clone()
        } else {
            np_scale(p, s)
        };
        out.c.resize(deg + 1, Z::ZERO);
        return Some(out);
    }
    let pts = (0..=deg as u64).map(|k| {
        a.eval(&Nat::from_u64(k))
            .mul_ref(&b.eval(&Nat::from_u64(k)))
    });
    Some(samples_to_newton(pts.collect(), deg))
}

fn check_nonneg(polys: &[NewtonPoly], ks: &mut Option<Nat>, cap: &Nat, ge1: bool) -> bool {
    polys.iter().all(|p| {
        let ok = if ge1 {
            p.c[0].is_positive()
        } else {
            !p.c[0].is_negative()
        };
        // This is a lower bound, not a zero test. A nonnegative Newton
        // tail can only increase the value relative to its initial term.
        if ok && p.c[1..].iter().any(Z::is_negative) {
            if ge1 {
                shrink_horizon(ks, &np_off(p, &z(-1)), cap);
            } else {
                shrink_horizon(ks, p, cap);
            }
        }
        ok
    })
}

fn sub_one_poly(p: &NewtonPoly, ks: &mut Option<Nat>, cap: &Nat) -> Option<NewtonPoly> {
    p.c[0].is_positive().then(|| {
        let r = np_off(p, &z(-1));
        if r.c[1..].iter().any(Z::is_negative) {
            shrink_horizon(ks, &r, cap);
        }
        r
    })
}

fn const_vals(sub_in: &[NewtonPoly]) -> Vec<Option<Nat>> {
    let f = |p: &NewtonPoly| {
        if p.c[1..].iter().all(Z::is_zero) {
            p.c[0].to_nat()
        } else {
            None
        }
    };
    sub_in.iter().map(f).collect()
}

fn apply_mat_poly_timer(
    mat: &NatMatrix,
    sub: &[NewtonPoly],
    tp: &NewtonPoly,
    sx: &mut SymCtx<'_>,
    b: &BitBudget,
) -> Option<Vec<NewtonPoly>> {
    if tp.c[1..].iter().all(Z::is_zero) {
        let mp = sx
            .pool
            .pow_matrix_cached_ephemeral(mat, &tp.c[0].to_nat()?)
            .ok()?;
        return Some(apply_nat_matrix_to_polys(&mp, sub, sx.deg));
    }
    if let Some(o) = apply_unipotent_poly_timer(mat, sub, tp, sx.deg) {
        return Some(o);
    }
    let mut ks1 = sx.ks.clone();
    if let Some(rt) = sub_one_poly(tp, &mut ks1, sx.cap) {
        let s1 = apply_nat_matrix_to_polys(mat, sub, sx.deg);
        if let Some(o) = apply_unipotent_poly_timer(mat, &s1, &rt, sx.deg) {
            *sx.ks = ks1;
            return Some(o);
        }
    }
    (mat.rows <= 32).then_some(())?;
    let mut pows = vec![NatMatrix::identity(mat.rows)];
    for _ in 0..10 {
        pows.push(mat.mul_mat(pows.last().unwrap(), b).ok()?);
    }
    for (p0, per) in (0..=2).flat_map(|p0| (1..=8).map(move |per| (p0, per))) {
        let pz = z(per as i64);
        if p0 + per > 10
            || pows[p0 + per] != pows[p0]
            || (per > 1 && !tp.c[1..].iter().all(|c| div_ex(c, &pz).is_some()))
        {
            continue;
        }
        let (mut ksp, ta) = (sx.ks.clone(), np_off(tp, &z(-(p0 as i64))));
        if ta.c[0].is_negative() {
            continue;
        }
        if p0 > 0 {
            shrink_horizon(&mut ksp, &ta, sx.cap);
        }
        let q0 = ta.c[0].div_floor(&pz);
        let r = ta.c[0].sub_ref(&q0.mul_ref(&pz)).to_nat()?.to_u64()? as usize;
        *sx.ks = ksp;
        return Some(apply_nat_matrix_to_polys(&pows[p0 + r], sub, sx.deg));
    }
    None
}

fn eval_const_dot(
    row: &[Nat],
    vals: &[Option<Nat>],
    b: &BitBudget,
) -> Result<Option<Nat>, EvalError> {
    let mut acc = Nat::ZERO;
    for (a, ov) in row.iter().zip(vals).filter(|(a, _)| !a.is_zero()) {
        let Some(v) = ov else { return Ok(None) };
        acc.add_assign_owned(&a.checked_mul_budget(v, b)?);
        b.check_value_bits(acc.bit_len())?;
    }
    Ok(Some(acc))
}

fn add_scaled(dst: &mut [Nat], src: &[Nat], sc: &Nat, b: &BitBudget) -> Result<(), EvalError> {
    if sc.is_zero() {
        return Ok(());
    }
    for (d, s) in dst.iter_mut().zip(src).filter(|(_, s)| !s.is_zero()) {
        d.add_assign_owned(&if sc.is_one() {
            s.clone()
        } else {
            sc.checked_mul_budget(s, b)?
        });
        b.check_value_bits(d.bit_len())?;
    }
    Ok(())
}

fn build_guarded_tree_pass(r: &RegionIr, mask: &MaskKey, tc: &Tc<'_>) -> Option<NatMatrix> {
    (tc.d <= 6 && !r.has_deltas).then_some(())?;
    let w = r.width;
    let mut rows = NatMatrix::identity(w).data;
    let mut pos: Vec<bool> = (0..w).map(|i| mask.test(i)).collect();
    for item in &r.items {
        if let RegionItem::FlatBlock(ops) = item {
            for op in ops {
                if !op.guard_slice().iter().all(|&g| pos[g as usize]) {
                    continue;
                }
                let s = op.sources[0] as usize;
                let (wp, cp) = (
                    core::mem::replace(&mut pos[s], false),
                    rows[s * w..][..w].to_vec(),
                );
                rows[s * w..][..w].fill(Nat::ZERO);
                for &tg in op.target_slice() {
                    pos[tg as usize] |= wp;
                    add_scaled(&mut rows[tg as usize * w..][..w], &cp, &Nat::ONE, tc.b).ok()?;
                }
            }
        } else if let RegionItem::CallNode {
            timer,
            guard,
            counter,
            child,
            local_to_parent: l2p,
        } = item
        {
            if guard.is_some_and(|gv| !pos[gv as usize]) {
                continue;
            }
            let (t, t_row) = (*timer as usize, rows[*timer as usize * w..][..w].to_vec());
            let b_val = eval_const_dot(&t_row, tc.sv, tc.b).ok()??;
            if b_val.is_zero() {
                continue;
            }
            let entry: Vec<_> = l2p
                .iter()
                .map(|&p| rows[p as usize * w..][..w].to_vec())
                .collect();
            let ep: Vec<_> = l2p.iter().map(|&p| pos[p as usize]).collect();
            let sv: Vec<_> = entry
                .iter()
                .map(|r| eval_const_dot(r, tc.sv, tc.b))
                .collect::<Result<_, _>>()
                .ok()?;
            let gl = guard.and_then(|gv| l2p.iter().position(|&p| p == gv));
            let sub_tc = Tc {
                sv: &sv,
                gl,
                b: tc.b,
                d: tc.d + 1,
            };
            let (pm, exec) =
                eval_guarded_tree_matrix(child, &mask_from_flags(&ep), &b_val, &sub_tc)?;
            (exec == b_val).then_some(())?;
            rows[t * w..][..w].fill(Nat::ZERO);
            pos[t] = false;
            for (li, &pv) in l2p.iter().enumerate() {
                let dst = &mut rows[pv as usize * w..][..w];
                dst.fill(Nat::ZERO);
                pos[pv as usize] = false;
                for (lj, sr) in entry.iter().enumerate() {
                    if !pm.get(li, lj).is_zero() {
                        pos[pv as usize] |= ep[lj];
                        add_scaled(dst, sr, pm.get(li, lj), tc.b).ok()?;
                    }
                }
            }
            if let Some(cv) = *counter {
                pos[cv as usize] = true;
                add_scaled(&mut rows[cv as usize * w..][..w], &t_row, &Nat::ONE, tc.b).ok()?;
            }
        }
    }
    Some(NatMatrix::from_dense(w, w, rows))
}

enum GuardOrbit {
    Early(usize, Vec<NatMatrix>),
    Cycle(usize, Vec<NatMatrix>),
}

fn trace_guarded_orbit(
    r: &RegionIr,
    sm: &MaskKey,
    lim: Option<&Nat>,
    tc: &Tc<'_>,
) -> Option<GuardOrbit> {
    (tc.d <= 6 && !r.has_deltas).then_some(())?;
    let (w, rel) = (r.width, tree_control_mask(r, tc.gl));
    let (mut cm, mut cv, mut hist) = (sm.bit_and(&rel), tc.sv.to_vec(), Vec::new());
    let mut vis = FxHashMap::default();
    for step in 0..64usize {
        if lim.is_some_and(|l| Nat::from_u64(step as u64) == *l)
            || tc.gl.is_some_and(|g| !cm.test(g))
        {
            return Some(GuardOrbit::Early(step, hist));
        }
        let kv = if r.has_calls {
            (0..w)
                .map(|i| rel.test(i).then(|| cv[i].clone()).flatten())
                .collect()
        } else {
            Vec::new()
        };
        let sk = (cm.clone(), kv);
        if let Some(&cs) = vis.get(&sk) {
            return Some(GuardOrbit::Cycle(cs, hist));
        }
        vis.insert(sk, hist.len());
        let (nm, pm) = if !r.has_calls {
            compile_guard_face_and_next(r.flat_ops()?, w, &cm, &rel)
        } else {
            let ntc = Tc {
                sv: &cv,
                gl: tc.gl,
                b: tc.b,
                d: tc.d,
            };
            let pm = build_guarded_tree_pass(r, &cm, &ntc)?;
            let flags: Vec<_> = (0..w)
                .map(|row| rel.test(row) && (0..w).any(|c| cm.test(c) && !pm.get(row, c).is_zero()))
                .collect();
            cv = (0..w)
                .map(|row| eval_const_dot(&pm.data[row * w..][..w], &cv, tc.b).ok()?)
                .collect();
            (mask_from_flags(&flags), pm)
        };
        hist.push(pm);
        cm = nm;
    }
    None
}

fn eval_guarded_tree_matrix(
    r: &RegionIr,
    sm: &MaskKey,
    b_nat: &Nat,
    tc: &Tc<'_>,
) -> Option<(NatMatrix, Nat)> {
    let w = r.width;
    if b_nat.is_zero() {
        return Some((NatMatrix::identity(w), Nat::ZERO));
    }
    match trace_guarded_orbit(r, sm, Some(b_nat), tc)? {
        GuardOrbit::Early(ex, hist) => {
            Some((compose_mats(&hist, w, tc.b)?, Nat::from_u64(ex as u64)))
        }
        GuardOrbit::Cycle(cs, hist) => {
            let mut acc = compose_mats(&hist[..cs], w, tc.b)?;
            let rem = b_nat.sub_u64_checked(cs as u64).unwrap();
            let (laps, tail) = rem.div_rem_u64((hist.len() - cs) as u64);
            if !laps.is_zero() {
                let cyc = compose_mats(&hist[cs..], w, tc.b)?;
                acc = cyc.pow(&laps, tc.b).ok()?.mul_mat(&acc, tc.b).ok()?;
            }
            let tm = compose_mats(&hist[cs..cs + tail as usize], w, tc.b)?;
            Some((tm.mul_mat(&acc, tc.b).ok()?, b_nat.clone()))
        }
    }
}

fn finish_early(
    mat: &NatMatrix,
    sub: &[NewtonPoly],
    tp: &NewtonPoly,
    zn: &Nat,
    sx: &mut SymCtx<'_>,
) -> Option<(Vec<NewtonPoly>, NewtonPoly)> {
    let ts = np_off(tp, &Z::from_nat(zn).neg_ref());
    (!ts.c[0].is_negative()).then_some(())?;
    shrink_horizon(sx.ks, &ts, sx.cap);
    Some((
        apply_nat_matrix_to_polys(mat, sub, sx.deg),
        const_poly(zn, sx.deg),
    ))
}

pub(crate) fn eval_pure_d0_poly_or_tree(
    sx: &mut SymCtx<'_>,
    child: &RegionIr,
    sub_in: &[NewtonPoly],
    tp: &NewtonPoly,
    gl: Option<usize>,
) -> Option<(Vec<NewtonPoly>, NewtonPoly)> {
    let csum = get_or_build_region_summary(sx.pool, child);
    csum.is_pure_d0_tree.then_some(())?;
    let (w, deg, t_const) = (child.width, sx.deg, tp.c[1..].iter().all(Z::is_zero));
    let b = sx.pool.config().bit_budget;
    if !child.has_guards {
        if t_const && child.has_calls {
            let bn = tp.c[0].to_nat()?;
            if let Some((out, ex)) =
                eval_pure_d0_tree_const_timer(sx.pool, child, sub_in, &bn, gl, sx.ks, sx.cap, deg)
            {
                return Some((out, const_poly(&ex, deg)));
            }
            if gl.is_none() {
                let vals = const_vals(sub_in);
                if let Some(m) = compile_k_pass_matrix(sx.pool, child, &vals, &bn, &b).ok()? {
                    return Some((
                        apply_nat_matrix_to_polys(&m, sub_in, deg),
                        const_poly(&bn, deg),
                    ));
                }
            }
            return None;
        }
        let (bm, bs, et) = if !child.has_calls {
            check_nonneg(sub_in, sx.ks, sx.cap, false).then_some(())?;
            (
                NatMatrix::from_d0_ops(child.flat_ops()?, w),
                sub_in.to_vec(),
                tp.clone(),
            )
        } else {
            let mut vals = const_vals(sub_in);
            let (mut m, _, mut t) = build_tree_pass(child, &vals, &b).ok()??;
            let (mut bs, mut et) = (sub_in.to_vec(), tp.clone());
            if !verify_timers(&t, &m, &vals, &b).ok()? {
                let mut ks = sx.ks.clone();
                et = sub_one_poly(tp, &mut ks, sx.cap)?;
                vals = (0..w)
                    .map(|r| eval_const_dot(&m.data[r * w..][..w], &vals, &b).ok()?)
                    .collect();
                bs = apply_nat_matrix_to_polys(&m, sub_in, deg);
                (m, _, t) = build_tree_pass(child, &vals, &b).ok()??;
                verify_timers(&t, &m, &vals, &b).ok()?.then_some(())?;
                *sx.ks = ks;
            }
            (m, bs, et)
        };
        if let Some(g) = gl {
            let flags: Vec<_> = bs.iter().map(|p| p.c[0].is_positive()).collect();
            let mut sg = SupportGraph::new(SupportMatrix::from_nat_matrix(&bm));
            match sg.first_zero(&mask_from_flags(&flags), g) {
                StopResult::Found(zn) if !child.has_calls => {
                    let mp = sx.pool.pow_matrix_cached_ephemeral(&bm, &zn).ok()?;
                    if let Some(hit) = finish_early(&mp, sub_in, tp, &zn, sx) {
                        return Some(hit);
                    }
                    t_const.then_some(())?;
                }
                StopResult::Never => {}
                _ => return None,
            }
        }
        return Some((apply_mat_poly_timer(&bm, &bs, &et, sx, &b)?, tp.clone()));
    }
    (!sub_in.iter().any(|p| p.c[0].is_negative())).then_some(())?;
    let rel = tree_control_mask(child, gl);
    let mut sm = MaskKey::zeros(w);
    let vals = const_vals(sub_in);
    for (i, p) in sub_in.iter().enumerate() {
        if rel.test(i) {
            shrink_horizon(sx.ks, p, sx.cap);
            if p.c[0].is_positive() {
                sm.set(i);
            }
        }
    }
    let lim = t_const.then(|| tp.c[0].to_nat()).flatten();
    let tc = Tc {
        sv: &vals,
        gl,
        b: &b,
        d: 0,
    };
    match trace_guarded_orbit(child, &sm, lim.as_ref(), &tc)? {
        GuardOrbit::Early(0, _) => Some((sub_in.to_vec(), NewtonPoly::zero(deg))),
        GuardOrbit::Early(ex, hist) => finish_early(
            &compose_mats(&hist, w, &b)?,
            sub_in,
            tp,
            &Nat::from_u64(ex as u64),
            sx,
        ),
        GuardOrbit::Cycle(cs, hist) => {
            let t_rem = if cs > 0 {
                let tr = np_off(tp, &z(-(cs as i64)));
                (!tr.c[0].is_negative()).then_some(())?;
                shrink_horizon(sx.ks, &tr, sx.cap);
                tr
            } else {
                tp.clone()
            };
            let sub_mid =
                apply_nat_matrix_to_polys(&compose_mats(&hist[..cs], w, &b)?, sub_in, deg);
            let (cyc, cl_z) = (
                compose_mats(&hist[cs..], w, &b)?,
                z((hist.len() - cs) as i64),
            );
            let q0 = t_rem.c[0].div_floor(&cl_z);
            let r_u = t_rem.c[0].sub_ref(&q0.mul_ref(&cl_z)).to_nat()?.to_u64()? as usize;
            let rest = (1..=deg)
                .map(|i| div_ex(&t_rem.c[i], &cl_z))
                .collect::<Option<Vec<_>>>()?;
            let q_c: Vec<_> = core::iter::once(q0).chain(rest).collect();
            let mut out = apply_mat_poly_timer(&cyc, &sub_mid, &NewtonPoly { c: q_c }, sx, &b)?;
            if r_u > 0 {
                out = apply_nat_matrix_to_polys(
                    &compose_mats(&hist[cs..cs + r_u], w, &b)?,
                    &out,
                    deg,
                );
            }
            Some((out, tp.clone()))
        }
    }
}

fn trace_compat(a: &[u8], b: &[u8]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(&x, &y)| x == y || x == 2 || y == 2)
}

fn trace_merge(acc: &mut [u8], rhs: &[u8]) -> bool {
    if acc.len() != rhs.len() {
        return false;
    }
    for (a, &b) in acc.iter_mut().zip(rhs) {
        if *a == 2 {
            *a = b;
        } else if b != 2 && *a != b {
            return false;
        }
    }
    true
}

fn affine_step(
    ops: &[CompactOp],
    s: &mut [NewtonPoly],
    ks: &mut Option<Nat>,
    cap: &Nat,
) -> Option<Vec<u8>> {
    let mut tr = Vec::new();
    (check_nonneg(s, ks, cap, false) && step_symbolic_ops(ops, s, ks, cap, Some(&mut tr)))
        .then_some(tr)
}

fn try_affine_flat_delta_from_base(
    ops: &[CompactOp],
    base: &[NewtonPoly],
    gl: Option<usize>,
    t_rem: &NewtonPoly,
    sx: &mut SymCtx<'_>,
) -> Option<(Vec<NewtonPoly>, NewtonPoly)> {
    let (deg, mut ks1, mut n1) = (sx.deg, sx.ks.clone(), base.to_vec());
    let mut tr0 = affine_step(ops, &mut n1, &mut ks1, sx.cap)?;
    if n1 == base {
        gl.is_none_or(|g| check_nonneg(&[base[g].clone()], &mut ks1, sx.cap, true))
            .then_some(())?;
        *sx.ks = ks1;
        return Some((base.to_vec(), t_rem.clone()));
    }
    let d: Vec<_> = n1.iter().zip(base).map(|(a, b)| a.sub_ref(b)).collect();
    let td = |p: &NewtonPoly| p.c.iter().rposition(|x| !x.is_zero()).unwrap_or(0);
    (!d.iter()
        .any(|dv| !dv.is_identically_zero() && td(dv) + td(t_rem) > deg))
    .then_some(())?;
    let mut n2 = n1.clone();
    let tr1 = affine_step(ops, &mut n2, &mut ks1, sx.cap)?;
    let ok2 = trace_merge(&mut tr0, &tr1)
        && n2
            .iter()
            .zip(&n1)
            .zip(&d)
            .all(|((a, b), dv)| a.sub_ref(b) == *dv);
    ok2.then_some(())?;
    let mut done_rem = t_rem.clone();
    if let Some(g) = gl {
        let t_m1 = sub_one_poly(t_rem, &mut ks1, sx.cap)?;
        let end_gl = base[g].add_ref(&poly_mul_exact(&t_m1, &d[g], deg)?);
        let mut ks_gl = ks1.clone();
        if check_nonneg(&[base[g].clone(), end_gl], &mut ks_gl, sx.cap, true) {
            ks1 = ks_gl;
        } else if d[g].c[0].is_negative() && d[g].c[1..].iter().all(Z::is_zero) {
            let sc_d = d[g].c[0].neg_ref();
            let c = (0..=deg)
                .map(|i| div_ex(&base[g].c[i], &sc_d))
                .collect::<Option<_>>()?;
            let k_stop = NewtonPoly { c };
            let rd = t_rem.sub_ref(&k_stop);
            (!rd.c[0].is_negative()).then_some(())?;
            shrink_horizon(&mut ks1, &rd, sx.cap);
            done_rem = k_stop;
        } else {
            return None;
        }
    }
    let step_lin = |t: &NewtonPoly| -> Option<Vec<NewtonPoly>> {
        let one = |bv: &NewtonPoly, dv: &NewtonPoly| -> Option<NewtonPoly> {
            Some(if dv.is_identically_zero() {
                bv.clone()
            } else {
                bv.add_ref(&poly_mul_exact(t, dv, deg)?)
            })
        };
        base.iter().zip(&d).map(|(bv, dv)| one(bv, dv)).collect()
    };
    let mut last_s = step_lin(&sub_one_poly(&done_rem, &mut ks1, sx.cap)?)?;
    let tr_last = affine_step(ops, &mut last_s, &mut ks1, sx.cap)?;
    trace_compat(&tr0, &tr_last).then_some(())?;
    let out = step_lin(&done_rem)?;
    check_nonneg(&out, &mut ks1, sx.cap, false).then_some(())?;
    *sx.ks = ks1;
    Some((out, done_rem))
}

impl<'a> SymCtx<'a> {
    fn new(pool: &'a mut Pool, ks: &'a mut Option<Nat>, cap: &'a Nat, deg: usize) -> Self {
        Self { pool, ks, cap, deg }
    }
}

pub(crate) fn eval_delta_call_symbolic(
    sx: &mut SymCtx<'_>,
    child: &RegionIr,
    sub_in: &[NewtonPoly],
    gl: Option<usize>,
    tp: &NewtonPoly,
    depth: usize,
) -> Option<(Vec<NewtonPoly>, NewtonPoly)> {
    let deg = sx.deg;
    if tp.is_identically_zero() {
        return Some((sub_in.to_vec(), NewtonPoly::zero(deg)));
    }
    if let Some(g) = gl {
        if sub_in[g].c[0].is_zero() {
            shrink_horizon(sx.ks, &sub_in[g], sx.cap);
            return Some((sub_in.to_vec(), NewtonPoly::zero(deg)));
        }
    }
    let (mut ks1, mut sub_1) = (sx.ks.clone(), sub_in.to_vec());
    let ok1 = check_nonneg(&sub_1, &mut ks1, sx.cap, false)
        && match child.flat_ops() {
            Some(ops) => step_symbolic_ops(ops, &mut sub_1, &mut ks1, sx.cap, None),
            None => {
                step_symbolic_region_body(sx.pool, child, &mut sub_1, &mut ks1, sx.cap, depth + 1)
            }
        };
    ok1.then_some(())?;
    if let Some(g) = gl {
        (!sub_1[g].c[0].is_negative()).then_some(())?;
        shrink_horizon(&mut ks1, &sub_1[g], sx.cap);
        if sub_1[g].c[0].is_zero() {
            sub_one_poly(tp, &mut ks1, sx.cap)?;
            *sx.ks = ks1;
            return Some((sub_1, const_poly(&Nat::ONE, deg)));
        }
    }
    if tp.c[0] == Z::ONE && tp.c[1..].iter().all(Z::is_zero) {
        *sx.ks = ks1;
        return Some((sub_1, tp.clone()));
    }
    if let Some(ops) = child.flat_ops() {
        if let Some(res) = try_affine_flat_delta_from_base(ops, sub_in, gl, tp, sx) {
            return Some(res);
        }
        let rem = sub_one_poly(tp, &mut ks1, sx.cap)?;
        let mut sx1 = SymCtx::new(sx.pool, &mut ks1, sx.cap, deg);
        let res = try_affine_flat_delta_from_base(ops, &sub_1, gl, &rem, &mut sx1)?;
        *sx.ks = ks1;
        return Some((res.0, res.1.add_ref(&const_poly(&Nat::ONE, deg))));
    }
    let (mut ks2, mut sub_2) = (ks1.clone(), sub_1.clone());
    let fp = check_nonneg(&sub_2, &mut ks2, sx.cap, false)
        && step_symbolic_region_body(sx.pool, child, &mut sub_2, &mut ks2, sx.cap, depth + 1)
        && sub_2 == sub_1
        && gl.is_none_or(|g| check_nonneg(&[sub_1[g].clone()], &mut ks2, sx.cap, true));
    fp.then(|| {
        *sx.ks = ks2;
        (sub_1, tp.clone())
    })
}

pub(crate) fn sym_eval_call_poly(
    pool: &mut Pool,
    child: &RegionIr,
    sub_in: &[NewtonPoly],
    tp: &NewtonPoly,
    gl: Option<usize>,
    last: &mut Nat,
    fenced: &mut bool,
) -> Option<(Vec<NewtonPoly>, NewtonPoly)> {
    let (cap, mut k_safe) = (last.clone(), None);
    let csum = get_or_build_region_summary(pool, child);
    let mut sx = SymCtx::new(pool, &mut k_safe, &cap, 4);
    let res = if !csum.is_pure_d0_tree {
        eval_delta_call_symbolic(&mut sx, child, sub_in, gl, tp, 0)?
    } else {
        eval_pure_d0_poly_or_tree(&mut sx, child, sub_in, tp, gl)?
    };
    if let Some(ks) = k_safe {
        *fenced = true;
        *last = last.min_ref(&ks).clone();
    }
    Some(res)
}

pub(crate) fn try_proj_cycle_multi_phase(
    cycle: &[Vec<CompactOp>],
    w: usize,
    cur: &[Nat],
    sd: &Nat,
    rem_p: &Nat,
    sv: usize,
    budget: &BitBudget,
) -> Result<Option<EvalResult>, EvalError> {
    let (period, mut ring) = (cycle.len(), Vec::new());
    let bad = !(2..=8).contains(&period) || w + period + 1 > 64;
    if bad
        || cycle
            .iter()
            .any(|ph| ph.iter().any(|o| o.is_delta() || o.nguard > 1))
    {
        return Ok(None);
    }
    let cop = |s: &[u32], g: &[u32], t: &[u32]| CompactOp::from_slices(s, g, t);
    for (j, ph) in cycle.iter().enumerate() {
        for op in ph {
            let mut g: SmallVec<[u32; 2]> = op.guard_slice().into();
            g.push((w + j) as u32);
            ring.push(cop(op.src_slice(), &g, op.target_slice()));
        }
    }
    let tmp = (w + period) as u32;
    ring.push(cop(&[(w + period - 1) as u32], &[], &[tmp]));
    for j in (0..period - 1).rev() {
        ring.push(cop(&[(w + j) as u32], &[], &[(w + j + 1) as u32]));
    }
    ring.push(cop(&[tmp], &[], &[w as u32]));
    let mut init_ext = cur.to_vec();
    init_ext.push(Nat::ONE);
    init_ext.resize(w + period + 1, Nat::ZERO);
    let mut plan = GuardFlowPlan::new(ring, w + period + 1);
    let mut res = plan.evaluate(&init_ext, rem_p, Some(sv), budget)?;
    if !res.terminated && matches!(res.first_zero, StopResult::Found(_)) {
        res.first_zero = StopResult::UpTo(rem_p.clone());
    }
    res.values.truncate(w);
    res.steps = sd.add_ref(&res.steps);
    if let StopResult::Found(t) | StopResult::UpTo(t) = &mut res.first_zero {
        *t = sd.add_ref(t);
    }
    Ok(Some(res))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn poly(c: [i64; 3]) -> NewtonPoly {
        NewtonPoly {
            c: c.into_iter().map(z).collect(),
        }
    }

    #[test]
    fn delta_ties_allow_weak_order_but_guards_require_exact_zero() {
        let cap = Nat::from_u64(100);
        for (c, choice) in [([1, 1, 1], 0), ([1, 0, 0], 2), ([1, 0, 1], 0)] {
            for reverse in [false, true] {
                let mut state = [poly(c), poly([1, 0, 0]), NewtonPoly::zero(2)];
                if reverse {
                    state.swap(0, 1);
                }
                let op = CompactOp::from_slices(&[0, 1], &[], &[2]);
                let mut trace = Vec::new();
                let mut ks = None;
                assert!(step_symbolic_ops(
                    &[op],
                    &mut state,
                    &mut ks,
                    &cap,
                    Some(&mut trace)
                ));
                assert_eq!(trace, [if reverse && choice == 0 { 1 } else { choice }]);
                assert_eq!(ks, None);
                assert_eq!(state[2], poly([1, 0, 0]));
            }
        }
        let mut changing = [poly([1, 1, 0]), poly([1, 0, 1]), NewtonPoly::zero(2)];
        let mut ks = None;
        let delta = CompactOp::from_slices(&[0, 1], &[], &[2]);
        assert!(step_symbolic_ops(
            &[delta],
            &mut changing,
            &mut ks,
            &cap,
            None
        ));
        assert_eq!(ks, Some(Nat::ZERO));
        let mut state = [poly([1, 0, 0]), poly([0, 1, 0]), NewtonPoly::zero(2)];
        let mut ks = None;
        assert!(check_nonneg(&state, &mut ks, &cap, false));
        assert_eq!(
            sub_one_poly(&poly([1, 1, 0]), &mut ks, &cap),
            Some(state[1].clone())
        );
        assert_eq!(ks, None);
        let guarded = CompactOp::from_slices(&[0], &[1], &[2]);
        assert!(step_symbolic_ops(
            &[guarded],
            &mut state,
            &mut ks,
            &cap,
            None
        ));
        assert_eq!(ks, Some(Nat::ZERO));
    }
}
