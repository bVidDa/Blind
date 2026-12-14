//! Outer `L2` algebraic loop recognizers (`IteratedDiv`, `IteratedMul`, `ValP`) over `RegionIr`.

use blind_ir::{CompactOp, RegionIr, RegionItem};
use smallvec::SmallVec;

use crate::hierarchy::lift::has_no_duplicates;

use super::sym::{
    classify_l1_divmod, classify_l1_mul, flat_roles, step_flat, DmMode, L1DivMod, L1MulAdd, Mode,
    Sym,
};
use super::{AccRate, L2AlgKind, L2AlgPlan, LoopFrame, ValPZeroMode, MAX_L2_WIDTH};

struct Roles {
    wo: Vec<bool>,
    ro: Vec<bool>,
    rbw: Vec<bool>,
    pdf: Vec<bool>,
    tch: Vec<bool>,
}

fn region_roles(region: &RegionIr) -> Roles {
    let w = region.width;
    let (mut wo, mut wr, mut rd) = (vec![false; w], vec![false; w], vec![false; w]);
    region
        .ports
        .write_only()
        .for_each(|v| wo[v as usize] = true);
    region.ports.writes().for_each(|v| wr[v as usize] = true);
    region.ports.reads().for_each(|v| rd[v as usize] = true);
    let (mut rbw, mut pdf, mut seen) = (vec![false; w], vec![false; w], vec![false; w]);
    for item in &region.items {
        match item {
            RegionItem::FlatBlock(ops) => {
                for op in ops {
                    let pd = op.nsrc == 1 && op.nguard == 0 && op.ntarget == 0;
                    for &g in op.guard_slice() {
                        if !core::mem::replace(&mut seen[g as usize], true) {
                            rbw[g as usize] = true;
                        }
                    }
                    for &s in op.src_slice() {
                        if !core::mem::replace(&mut seen[s as usize], true) {
                            if pd {
                                pdf[s as usize] = true;
                            } else {
                                rbw[s as usize] = true;
                            }
                        }
                    }
                    op.target_slice()
                        .iter()
                        .for_each(|&t| seen[t as usize] = true);
                }
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                child,
                local_to_parent: l2p,
            } => {
                for v in core::iter::once(*timer).chain(*guard) {
                    if !core::mem::replace(&mut seen[v as usize], true) {
                        rbw[v as usize] = true;
                    }
                }
                if let Some(ops) = child.flat_ops() {
                    let (_, _, crbw) = flat_roles(ops, child.width);
                    for (li, &pv) in l2p.iter().enumerate() {
                        if !core::mem::replace(&mut seen[pv as usize], true) && crbw[li] {
                            rbw[pv as usize] = true;
                        }
                    }
                }
                if let Some(cv) = *counter {
                    seen[cv as usize] = true;
                }
            }
        }
    }
    Roles {
        wo,
        ro: (0..w).map(|v| rd[v] && !wr[v]).collect(),
        rbw,
        pdf,
        tch: (0..w).map(|v| rd[v] || wr[v]).collect(),
    }
}

pub(super) fn wiring_ok(t: u32, g: Option<u32>, c: Option<u32>, l2p: &[u32]) -> bool {
    has_no_duplicates(l2p)
        && !l2p.contains(&t)
        && c.is_none_or(|cv| cv != t && !l2p.contains(&cv))
        && g.is_none_or(|gv| gv != t && c != Some(gv))
}

fn step_outer_div(r: &RegionIr, dm_i: usize, dm: &L1DivMod, st: &mut [Sym], m: Mode) -> Option<()> {
    for (idx, item) in r.items.iter().enumerate() {
        match item {
            RegionItem::FlatBlock(ops) => step_flat(ops, st, m)?,
            RegionItem::CallNode {
                timer,
                counter,
                local_to_parent: l2p,
                ..
            } => {
                if idx != dm_i {
                    return None;
                }
                let (tv, dp, bp) = (
                    *timer as usize,
                    l2p[dm.div_l] as usize,
                    l2p[dm.d_l] as usize,
                );
                let want_div = match m {
                    Mode::DivExact => Sym::lin([1, 0, 0, 0, 0]),
                    Mode::DivRem => Sym::lin([1, 0, 1, 0, 0]),
                    _ => Sym::Z,
                };
                if !st[dp].eq_in(want_div, m)
                    || !st[bp].eq_in(Sym::D, m)
                    || !dm
                        .ones
                        .iter()
                        .all(|&c| st[l2p[c] as usize].eq_in(Sym::ONE, m))
                    || !dm.pos_guards.iter().all(|&g| st[l2p[g] as usize].ge(m, 1))
                    || !dm.scratch.iter().all(|&s| st[l2p[s] as usize].is_zero(m))
                {
                    return None;
                }
                let cv_in = st[tv];
                match dm.mode {
                    DmMode::Ceil { rc, rd } => {
                        if m == Mode::DivZero || cv_in.is_zero(m) {
                            continue;
                        }
                        let need = Sym::lin([0, 1, 0, 0, i64::from(m == Mode::DivRem)]);
                        let rem_t = cv_in.sub(need)?;
                        if !rem_t.ge(m, 0) {
                            return None;
                        }
                        (st[tv], st[dp]) = (rem_t, Sym::Z);
                        if let Some(c) = *counter {
                            st[c as usize] = st[c as usize].add(need)?;
                        }
                        if m == Mode::DivRem {
                            if let Some(v) = rc {
                                st[l2p[v] as usize] = Sym::lin([0, 0, -1, 1, 0]);
                            }
                            if let Some(v) = rd {
                                st[l2p[v] as usize] = Sym::lin([0, 0, 1, 0, 0]);
                            }
                        }
                        for &(al, d_gt, d_eq, d_lt) in &dm.accs {
                            let (off, last) = if m == Mode::DivExact {
                                (-1, d_eq)
                            } else {
                                (0, d_lt)
                            };
                            let dl = Sym::lin([0, 1, 0, 0, off]).scale(d_gt)?.add(Sym::lin([
                                0,
                                0,
                                0,
                                0,
                                i64::try_from(last).ok()?,
                            ]))?;
                            st[l2p[al] as usize] = st[l2p[al] as usize].add(dl)?;
                        }
                    }
                    DmMode::Floor { go_l } => {
                        let gp = l2p[go_l] as usize;
                        if !st[gp].eq_in(Sym::ONE, m) {
                            return None;
                        }
                        if cv_in.is_zero(m) {
                            continue;
                        }
                        let need = if m == Mode::DivZero {
                            Sym::ONE
                        } else {
                            Sym::lin([0, 1, 0, 0, 1])
                        };
                        let rem_t = cv_in.sub(need)?;
                        if !rem_t.ge(m, 0) {
                            return None;
                        }
                        (st[tv], st[gp]) = (rem_t, Sym::Z);
                        st[dp] = if m == Mode::DivRem {
                            Sym::lin([0, 0, 1, 0, 0])
                        } else {
                            Sym::Z
                        };
                        if let Some(c) = *counter {
                            st[c as usize] = st[c as usize].add(need)?;
                        }
                        for &(al, d_step, _, d_stop) in &dm.accs {
                            let qt = if m == Mode::DivZero {
                                Sym::Z
                            } else {
                                Sym::lin([0, 1, 0, 0, 0]).scale(d_step)?
                            };
                            let dl = qt.add(Sym::lin([0, 0, 0, 0, i64::try_from(d_stop).ok()?]))?;
                            st[l2p[al] as usize] = st[l2p[al] as usize].add(dl)?;
                        }
                    }
                }
            }
        }
    }
    Some(())
}

fn make_frame(
    roles: &Roles,
    w: usize,
    x: usize,
    base: usize,
    go: Option<usize>,
    rbw: &[usize],
) -> LoopFrame {
    let pos_guards: SmallVec<[usize; 4]> = (0..w).filter(|&v| roles.ro[v] && v != base).collect();
    let const_ones: SmallVec<[usize; 4]> = rbw
        .iter()
        .copied()
        .filter(|&v| v != x && v != base && go != Some(v) && !pos_guards.contains(&v))
        .collect();
    let scratch: SmallVec<[usize; 16]> = (0..w)
        .filter(|&v| {
            roles.tch[v]
                && v != x
                && v != base
                && go != Some(v)
                && !const_ones.contains(&v)
                && !pos_guards.contains(&v)
                && !roles.wo[v]
        })
        .collect();
    LoopFrame {
        x_var: x,
        base_var: base,
        const_ones,
        pos_guards,
        scratch,
    }
}

fn make_entry(f: &LoopFrame, wo: &[bool], w: usize, x_sym: Sym, go: Option<usize>) -> Vec<Sym> {
    let mut st = vec![Sym::Z; w];
    (st[f.x_var], st[f.base_var]) = (x_sym, Sym::D);
    if let Some(g) = go {
        st[g] = Sym::ONE;
    }
    f.const_ones.iter().for_each(|&c| st[c] = Sym::ONE);
    f.pos_guards.iter().for_each(|&p| st[p] = Sym::POS);
    (0..w).filter(|&v| wo[v]).for_each(|v| st[v] = Sym::acc(v));
    st
}

fn frame_ok(
    f: &LoopFrame,
    st: &[Sym],
    x_want: Sym,
    go_want: Option<(usize, Sym)>,
    m: Mode,
) -> bool {
    st[f.x_var].eq_in(x_want, m)
        && st[f.base_var].eq_in(Sym::D, m)
        && go_want.is_none_or(|(g, s)| st[g].eq_in(s, m))
        && f.const_ones.iter().all(|&c| st[c].eq_in(Sym::ONE, m))
        && f.scratch.iter().all(|&s| st[s].is_zero(m))
}

fn extract_accs(
    wo: &[bool],
    sp: &[Sym],
    sr: Option<&[Sym]>,
    sz: Option<&[Sym]>,
    forbid_k0: bool,
) -> Option<SmallVec<[AccRate; 4]>> {
    let mut accs = SmallVec::new();
    for (v, &is_wo) in wo.iter().enumerate() {
        if !is_wo {
            continue;
        }
        let ap = sr.map_or(sp[v], |r| r[v]);
        if sp[v].init != Some(v as u8)
            || ap.init != Some(v as u8)
            || (forbid_k0 && ap.k[0] != 0)
            || ap.k.iter().any(|&c| c < 0)
        {
            return None;
        }
        if sr.is_some()
            && (sp[v].k[0] != ap.k[0]
                || sp[v].k[1] != ap.k[1]
                || sp[v].k[3] != ap.k[3]
                || sp[v].k[4] != ap.k[4])
        {
            return None;
        }
        let zero = if let Some(z) = sz {
            if z[v].init != Some(v as u8) || z[v].k[3] < 0 || z[v].k[4] < 0 {
                return None;
            }
            [z[v].k[3] as u64, z[v].k[4] as u64]
        } else {
            [0, 0]
        };
        let pos = [
            ap.k[0] as u64,
            ap.k[1] as u64,
            if sr.is_some() { ap.k[2] as u64 } else { 0 },
            ap.k[3] as u64,
            ap.k[4] as u64,
        ];
        accs.push(AccRate { var: v, pos, zero });
    }
    Some(accs)
}

fn try_recognize_div_or_valp(region: &RegionIr, roles: &Roles) -> Option<L2AlgPlan> {
    let mut call_info = None;
    for (idx, item) in region.items.iter().enumerate() {
        if let RegionItem::CallNode {
            timer,
            guard,
            counter,
            child,
            local_to_parent: l2p,
        } = item
        {
            if call_info.is_some() || !wiring_ok(*timer, *guard, *counter, l2p) {
                return None;
            }
            let gl = guard.and_then(|gv| l2p.iter().position(|&p| p == gv));
            call_info = Some((idx, classify_l1_divmod(child, gl)?, l2p.as_slice()));
        }
    }
    let (dm_i, dm, l2p) = call_info?;
    let (w, base) = (region.width, l2p[dm.d_l] as usize);
    if roles.wo[base] {
        return None;
    }
    let rbw: SmallVec<[usize; 12]> = (0..w)
        .filter(|&v| roles.rbw[v] && !roles.ro[v] && !roles.wo[v])
        .collect();
    let gos: SmallVec<[usize; 16]> = (0..w)
        .filter(|&v| (roles.rbw[v] || roles.pdf[v]) && !roles.ro[v] && !roles.wo[v] && v != base)
        .collect();

    // 1. IteratedDiv.
    for &x in rbw.iter().filter(|&&v| v != base) {
        let f = make_frame(roles, w, x, base, None, &rbw);
        let mut se = make_entry(&f, &roles.wo, w, Sym::lin([1, 0, 0, 0, 0]), None);
        let mut sr = make_entry(&f, &roles.wo, w, Sym::lin([1, 0, 1, 0, 0]), None);
        if step_outer_div(region, dm_i, &dm, &mut se, Mode::DivExact).is_none()
            || step_outer_div(region, dm_i, &dm, &mut sr, Mode::DivRem).is_none()
            || !frame_ok(&f, &se, Sym::lin([0, 1, 0, 0, 0]), None, Mode::DivExact)
            || !frame_ok(&f, &sr, Sym::lin([0, 1, 0, 0, 0]), None, Mode::DivRem)
        {
            continue;
        }
        let mut sz = make_entry(&f, &roles.wo, w, Sym::Z, None);
        let z_ok = step_outer_div(region, dm_i, &dm, &mut sz, Mode::DivZero).is_some()
            && frame_ok(&f, &sz, Sym::Z, None, Mode::DivZero);
        if let Some(accs) = extract_accs(&roles.wo, &se, Some(&sr), z_ok.then_some(&sz), false) {
            return Some(L2AlgPlan {
                kind: L2AlgKind::IteratedDiv {
                    frame: f,
                    accs,
                    div_zero_ok: z_ok,
                },
            });
        }
    }

    // 2. ValP.
    for &x in rbw.iter().filter(|&&v| v != base) {
        for &go in gos.iter().filter(|&&v| v != x) {
            let f = make_frame(roles, w, x, base, Some(go), &rbw);
            let mut se = make_entry(&f, &roles.wo, w, Sym::lin([1, 0, 0, 0, 0]), Some(go));
            let mut sr = make_entry(&f, &roles.wo, w, Sym::lin([1, 0, 1, 0, 0]), Some(go));
            if step_outer_div(region, dm_i, &dm, &mut se, Mode::DivExact).is_none()
                || step_outer_div(region, dm_i, &dm, &mut sr, Mode::DivRem).is_none()
                || !frame_ok(
                    &f,
                    &se,
                    Sym::lin([0, 1, 0, 0, 0]),
                    Some((go, Sym::ONE)),
                    Mode::DivExact,
                )
                || !sr[go].is_zero(Mode::DivRem)
            {
                continue;
            }
            let mut sz = make_entry(&f, &roles.wo, w, Sym::Z, Some(go));
            let zm = if step_outer_div(region, dm_i, &dm, &mut sz, Mode::DivZero).is_some() {
                if sz[go].is_zero(Mode::DivZero) {
                    ValPZeroMode::StopInOne
                } else if frame_ok(&f, &sz, Sym::Z, Some((go, Sym::ONE)), Mode::DivZero) {
                    ValPZeroMode::Continue
                } else {
                    ValPZeroMode::Unsupported
                }
            } else {
                ValPZeroMode::Unsupported
            };
            let z_ref = (zm == ValPZeroMode::Continue).then_some(sz.as_slice());
            if let Some(accs) = extract_accs(&roles.wo, &se, None, z_ref, false) {
                return Some(L2AlgPlan {
                    kind: L2AlgKind::ValP {
                        frame: f,
                        go_var: go,
                        accs,
                        zero_mode: zm,
                    },
                });
            }
        }
    }
    None
}

fn step_outer_mul(
    r: &RegionIr,
    calls: &[(usize, L1MulAdd)],
    st: &mut [Sym],
    m: Mode,
) -> Option<()> {
    let mut ci = 0usize;
    for (idx, item) in r.items.iter().enumerate() {
        match item {
            RegionItem::FlatBlock(ops) => {
                if ops.iter().any(CompactOp::is_delta) {
                    return None;
                }
                step_flat(ops, st, m)?;
            }
            RegionItem::CallNode {
                timer,
                guard,
                counter,
                local_to_parent: l2p,
                ..
            } => {
                let (cidx, ma) = calls.get(ci)?;
                if *cidx != idx {
                    return None;
                }
                ci += 1;
                if let Some(gv) = *guard {
                    if st[gv as usize].is_zero(m) {
                        continue;
                    }
                    if !st[gv as usize].ge(m, 1) {
                        return None;
                    }
                }
                if !ma.scratch.iter().all(|&s| st[l2p[s] as usize].is_zero(m))
                    || !ma.pos_guards.iter().all(|&g| st[l2p[g] as usize].ge(m, 1))
                {
                    return None;
                }
                let (tv, bv) = (st[*timer as usize], st[l2p[ma.base_l] as usize]);
                if tv.pos || tv.init.is_some() {
                    return None;
                }
                st[*timer as usize] = Sym::Z;
                if let Some(cv) = *counter {
                    st[cv as usize] = st[cv as usize].add(tv)?;
                }
                if !tv.is_zero(m) {
                    for &(al, coeff) in &ma.accs {
                        let ap = l2p[al] as usize;
                        st[ap] = st[ap].add(tv.mul_poly(bv, coeff)?)?;
                    }
                }
            }
        }
    }
    Some(())
}

fn try_recognize_mul(region: &RegionIr, roles: &Roles) -> Option<L2AlgPlan> {
    if region.has_deltas {
        return None;
    }
    let mut calls = Vec::new();
    for (idx, item) in region.items.iter().enumerate() {
        if let RegionItem::CallNode {
            timer,
            guard,
            counter,
            child,
            local_to_parent: l2p,
        } = item
        {
            if !wiring_ok(*timer, *guard, *counter, l2p) {
                return None;
            }
            let gl = guard.and_then(|gv| l2p.iter().position(|&p| p == gv));
            calls.push((idx, classify_l1_mul(child, gl)?));
        }
    }
    if calls.is_empty() {
        return None;
    }
    let w = region.width;
    let rbw: SmallVec<[usize; 12]> = (0..w).filter(|&v| roles.rbw[v] && !roles.wo[v]).collect();
    for &x in rbw.iter().filter(|&&v| !roles.ro[v]) {
        for &base in rbw.iter().filter(|&&v| v != x) {
            let f = make_frame(roles, w, x, base, None, &rbw);
            let mut sp = make_entry(&f, &roles.wo, w, Sym::lin([0, 1, 0, 0, 0]), None);
            if step_outer_mul(region, &calls, &mut sp, Mode::MulPos).is_none() {
                continue;
            }
            let fac = sp[x].k[0];
            if fac <= 0 || !frame_ok(&f, &sp, Sym::lin([fac, 0, 0, 0, 0]), None, Mode::MulPos) {
                continue;
            }
            let mut sz = make_entry(&f, &roles.wo, w, Sym::Z, None);
            let z_ok = step_outer_mul(region, &calls, &mut sz, Mode::MulZero).is_some()
                && frame_ok(&f, &sz, Sym::Z, None, Mode::MulZero);
            if let Some(accs) = extract_accs(&roles.wo, &sp, None, z_ok.then_some(&sz), true) {
                return Some(L2AlgPlan {
                    kind: L2AlgKind::IteratedMul {
                        frame: f,
                        factor: fac as u64,
                        accs,
                        zero_x_ok: z_ok,
                    },
                });
            }
        }
    }
    None
}

/// Purely structural/symbolic recognizer for `L2` algebraic loop bodies (`depth == 1`).
#[must_use]
pub fn analyze_l2_alg_plan(region: &RegionIr) -> Option<L2AlgPlan> {
    if !region.has_calls || region.depth != 1 || region.width == 0 || region.width > MAX_L2_WIDTH {
        return None;
    }
    let roles = region_roles(region);
    try_recognize_div_or_valp(region, &roles).or_else(|| try_recognize_mul(region, &roles))
}
