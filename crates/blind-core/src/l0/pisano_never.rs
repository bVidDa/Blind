//! Axiom 19 (`PisanoDoublingOrbit`): zero-float Pisano–Fibonacci macro-epoch doubling
//! non-termination certificates and independent exact symbolic micro-verifier.

use blind_bigint::{Nat, SignedInt};
use blind_ir::CompactOp;
use serde::Serialize;

use crate::l0::periodic_stride::StrideOpChoice;
use crate::literal::{step_ops_nat, try_step_ops_u64};
use crate::proof_cert::ProofError;

mod sym;
pub(crate) use sym::bounce_aux_deltas;
use sym::{
    from_sym, next_res, ops_ok, parse_nat, shift_coord, step_sym, subst_drain, sym_ge, sym_sub,
    synth_pass, tmpl, to_sym, Sym,
};

pub const MAX_PISANO_WIDTH: usize = 16;
pub const MAX_PISANO_OPS: usize = 24;
pub const MAX_PISANO_PREFIX: usize = 64;
pub const MAX_PISANO_MOD: u64 = 1024;
pub const MAX_PISANO_ORBIT: usize = 1024;
const DETECT_SIM_STEPS: usize = 192;
const VERIFY_BIT_HEADROOM: u64 = 16_384;
const ERR: ProofError = ProofError::InvalidPisanoDoublingCertificate;

/// Exact affine template for one register: `k[0] + k[1]*r + k[2]*r' + k[3]*j + k[4]*rem + s_aux`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct PisanoRegTemplate {
    pub k: [i64; 5],
    pub aux: Option<usize>,
}

/// Complete, serializable, independently micro-verifiable Axiom 19 certificate.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct PisanoDoublingCert {
    pub stop_var: usize,
    pub prefix_steps: usize,
    pub modulus: u64,
    pub x_var: usize,
    pub lead_len: usize,
    pub aux_vars: Vec<usize>,
    pub aux_min_pos: Vec<bool>,
    pub init_q1: String,
    pub init_aux: Vec<String>,
    pub entry_template: Vec<PisanoRegTemplate>,
    pub drain_template: Vec<PisanoRegTemplate>,
    pub lead_choices: Vec<Vec<StrideOpChoice>>,
    pub drain_choices: Vec<StrideOpChoice>,
    pub bounce_choices: Vec<StrideOpChoice>,
    pub next_x_q: u64,
    pub next_x_r: u64,
    pub next_x_rp: u64,
    pub next_x_c: u64,
    pub orbit: Vec<(u64, u64)>,
}

/// Completely independent exact zero-float symbolic micro-verifier for `PisanoDoublingCert`.
pub fn verify_pisano_doubling_cert(
    ops: &[CompactOp],
    w: usize,
    initial: &[Nat],
    sv: usize,
    cert: &PisanoDoublingCert,
) -> Result<(), ProofError> {
    if w == 0 || w > MAX_PISANO_WIDTH || initial.len() != w || sv >= w {
        return Err(ProofError::DimensionMismatch);
    }
    if initial[sv].is_zero() {
        return Err(ProofError::InitialZero);
    }
    let m = cert.modulus;
    let ok_hdr = cert.stop_var == sv
        && !ops.is_empty()
        && ops.len() <= MAX_PISANO_OPS
        && ops_ok(ops, w)
        && cert.prefix_steps <= MAX_PISANO_PREFIX
        && (2..=MAX_PISANO_MOD).contains(&m)
        && cert.x_var < w
        && cert.lead_len <= 1
        && cert.lead_choices.len() == cert.lead_len
        && cert.drain_choices.len() == ops.len()
        && cert.bounce_choices.len() == ops.len()
        && cert.aux_vars.len() == cert.aux_min_pos.len()
        && cert.aux_vars.len() == cert.init_aux.len()
        && cert.aux_vars.len() <= w
        && cert.entry_template.len() == w
        && cert.drain_template.len() == w
        && cert.next_x_q >= 1
        && (1..=MAX_PISANO_ORBIT).contains(&cert.orbit.len());
    if !ok_hdr {
        return Err(ERR);
    }
    for (a, &av) in cert.aux_vars.iter().enumerate() {
        if av >= w
            || av == cert.x_var
            || cert.aux_vars[..a].contains(&av)
            || ops.iter().any(|o| o.src_slice().contains(&(av as u32)))
        {
            return Err(ERR);
        }
    }
    for v in 0..w {
        let exp = cert.aux_vars.iter().position(|&av| av == v);
        if cert.entry_template[v].aux != exp
            || cert.drain_template[v].aux != exp
            || cert.entry_template[v].k[4] != 0
        {
            return Err(ERR);
        }
    }
    let m_i = i64::try_from(m).map_err(|_| ERR)?;
    if cert.entry_template[cert.x_var] != tmpl([m_i, 0, 1, m_i, 0], None) {
        return Err(ERR);
    }
    for (i, &(r, rp)) in cert.orbit.iter().enumerate() {
        let nr = next_res(r, rp, cert.next_x_r, cert.next_x_rp, cert.next_x_c, m);
        if r == 0
            || r >= m
            || rp == 0
            || rp >= m
            || cert.orbit[..i].contains(&(r, rp))
            || nr == 0
            || !cert.orbit.contains(&(rp, nr))
        {
            return Err(ERR);
        }
    }
    let cap = initial
        .iter()
        .map(Nat::bit_len)
        .max()
        .unwrap_or(0)
        .saturating_add(VERIFY_BIT_HEADROOM);
    let q1 = parse_nat(&cert.init_q1, cap).ok_or(ERR)?;
    let aux_v: Vec<Nat> = cert
        .init_aux
        .iter()
        .zip(&cert.aux_min_pos)
        .map(|(s, &p)| parse_nat(s, cap).filter(|v| !p || !v.is_zero()))
        .collect::<Option<_>>()
        .ok_or(ERR)?;
    let mut st = initial.to_vec();
    for _ in 0..cert.prefix_steps {
        step_ops_nat(ops, &mut st);
        if st[sv].is_zero() || st.iter().any(|v| v.bit_len() > cap) {
            return Err(ERR);
        }
    }
    let (r0, rp0) = cert.orbit[0];
    let (rs, rps, q1s) = (
        SignedInt::from_i64(r0 as i64),
        SignedInt::from_i64(rp0 as i64),
        SignedInt::from_nat(&q1),
    );
    for (v, t) in cert.entry_template.iter().enumerate() {
        let mut val = SignedInt::from_i64(t.k[0])
            .add_ref(&SignedInt::from_i64(t.k[1]).mul_ref(&rs))
            .add_ref(&SignedInt::from_i64(t.k[2]).mul_ref(&rps))
            .add_ref(&SignedInt::from_i64(t.k[3]).mul_ref(&q1s));
        if let Some(a) = t.aux {
            val = val.add_ref(&SignedInt::from_nat(&aux_v[a]));
        }
        if val.to_nat().as_ref() != Some(&st[v]) {
            return Err(ERR);
        }
    }
    let entry: Vec<Sym> = cert.entry_template.iter().map(to_sym).collect();
    let drain: Vec<Sym> = cert.drain_template.iter().map(to_sym).collect();
    let ap = &cert.aux_min_pos;
    if entry.iter().chain(&drain).any(|&s| !sym_ge(s, 0, m, ap))
        || !sym_ge(entry[sv], 1, m, ap)
        || !sym_ge(drain[sv], 1, m, ap)
    {
        return Err(ERR);
    }
    let rc = i128::from(1 - cert.lead_len as i64);
    let after_lead = if cert.lead_len == 0 {
        entry.clone()
    } else {
        step_sym(ops, &cert.lead_choices[0], entry.clone(), m, ap).ok_or(ERR)?
    };
    if after_lead != subst_drain(&drain, 4, rc).ok_or(ERR)?
        || step_sym(
            ops,
            &cert.drain_choices,
            shift_coord(&drain, 4).ok_or(ERR)?,
            m,
            ap,
        )
        .ok_or(ERR)?
            != shift_coord(&drain, 3).ok_or(ERR)?
    {
        return Err(ERR);
    }
    let out = step_sym(
        ops,
        &cert.bounce_choices,
        subst_drain(&drain, 3, rc).ok_or(ERR)?,
        m,
        ap,
    )
    .ok_or(ERR)?;
    let qm = i128::from(cert.next_x_q)
        .checked_mul(i128::from(m))
        .ok_or(ERR)?;
    let nx: Sym = (
        [
            qm.checked_add(i128::from(cert.next_x_c)).ok_or(ERR)?,
            i128::from(cert.next_x_r),
            i128::from(cert.next_x_rp),
            qm,
            0,
        ],
        None,
    );
    if out[cert.x_var] != nx || !sym_ge(nx, i128::from(m), m, ap) {
        return Err(ERR);
    }
    for v in 0..w {
        if v == cert.x_var {
            continue;
        }
        if let Some(a) = entry[v].1 {
            if out[v].1 != Some(a) || !sym_ge(sym_sub(out[v], entry[v]).ok_or(ERR)?, 0, m, ap) {
                return Err(ERR);
            }
        } else if entry[v].0[2] != 0
            || entry[v].0[3] != 0
            || entry[v].0[4] != 0
            || out[v] != ([entry[v].0[0], 0, entry[v].0[1], 0, 0], None)
        {
            return Err(ERR);
        }
    }
    Ok(())
}

fn infer_reg(v1: u64, v2: u64, r1: u64, r2: u64, m: u64) -> Option<PisanoRegTemplate> {
    if v1 == v2 {
        Some(tmpl([i64::try_from(v1).ok()?, 0, 0, 0, 0], None))
    } else if v1 == r1 && v2 == r2 {
        Some(tmpl([0, 1, 0, 0, 0], None))
    } else if v1 + r1 == m && v2 + r2 == m {
        Some(tmpl([i64::try_from(m).ok()?, -1, 0, 0, 0], None))
    } else {
        None
    }
}

/// Discover and independently micro-verify a `PisanoDoublingCert` (Axiom 19).
#[must_use]
pub fn try_prove_never_pisano_doubling(
    ops: &[CompactOp],
    w: usize,
    initial: &[Nat],
    sv: usize,
) -> Option<PisanoDoublingCert> {
    if !(3..=MAX_PISANO_WIDTH).contains(&w)
        || initial.len() != w
        || sv >= w
        || initial[sv].is_zero()
        || !(2..=MAX_PISANO_OPS).contains(&ops.len())
        || !ops_ok(ops, w)
        || !ops
            .iter()
            .any(|o| o.is_delta() && o.sources[0] != o.sources[1])
    {
        return None;
    }
    let mut st_u = [0u64; MAX_PISANO_WIDTH];
    for (i, v) in initial.iter().enumerate() {
        st_u[i] = v.to_u64()?;
    }
    let aux_vars: Vec<usize> = (0..w)
        .filter(|&v| !ops.iter().any(|o| o.src_slice().contains(&(v as u32))))
        .collect();
    if w.saturating_sub(aux_vars.len()) < 3 {
        return None;
    }
    let mut traj = Vec::with_capacity(DETECT_SIM_STEPS + 1);
    traj.push(st_u);
    for _ in 0..DETECT_SIM_STEPS {
        let mut nx = st_u;
        if !try_step_ops_u64(ops, &mut nx[..w]) {
            break;
        }
        if nx[sv] == 0 {
            return None;
        }
        st_u = nx;
        traj.push(st_u);
    }
    if traj.len() < 6 {
        return None;
    }
    let d_at = |t: usize| {
        let mut d = [0i128; MAX_PISANO_WIDTH];
        for v in 0..w {
            d[v] = i128::from(traj[t + 1][v]) - i128::from(traj[t][v]);
        }
        d
    };
    let (x_var, m, dd) = (0..traj.len().saturating_sub(2)).find_map(|t| {
        let d0 = d_at(t);
        if d0[..w] != d_at(t + 1)[..w] {
            return None;
        }
        let negs: Vec<(usize, i128)> = (0..w)
            .filter_map(|v| (d0[v] < 0).then_some((v, -d0[v])))
            .collect();
        (negs.len() == 1 && !aux_vars.contains(&negs[0].0))
            .then(|| {
                u64::try_from(negs[0].1)
                    .ok()
                    .filter(|&mm| (2..=MAX_PISANO_MOD).contains(&mm))
                    .map(|mm| (negs[0].0, mm, d0))
            })
            .flatten()
    })?;
    let (mut entries, mut t) = (Vec::new(), 1usize);
    while t + 1 < traj.len() {
        if d_at(t)[..w] == dd[..w] {
            while t + 1 < traj.len() && d_at(t)[..w] == dd[..w] {
                t += 1;
            }
            if t + 1 < traj.len() {
                entries.push(t + 1);
            }
        }
        t += 1;
    }
    if entries.len() < 2 {
        return None;
    }
    let (t_e1, t_e2, m_i) = (entries[0], entries[1], i64::try_from(m).ok()?);
    let lead_len = if t_e2 + 1 < traj.len() && d_at(t_e2)[..w] == dd[..w] {
        0
    } else if t_e2 + 2 < traj.len() && d_at(t_e2 + 1)[..w] == dd[..w] {
        1
    } else {
        return None;
    };
    let (e1, e2) = (&traj[t_e1][..w], &traj[t_e2][..w]);
    if e1[x_var] < m || e2[x_var] < m || e1[x_var] % m == 0 || e2[x_var] % m == 0 {
        return None;
    }
    let rp1 = e1[x_var] % m;
    let r1 = (1..m).find(|&rr| {
        (0..w).all(|v| {
            v == x_var || aux_vars.contains(&v) || infer_reg(e1[v], e2[v], rr, rp1, m).is_some()
        })
    })?;
    let apos: Vec<bool> = aux_vars
        .iter()
        .map(|&av| ops.iter().any(|o| o.guard_slice().contains(&(av as u32))))
        .collect();
    let entry_tmpl: Vec<PisanoRegTemplate> = (0..w)
        .map(|v| {
            if v == x_var {
                Some(tmpl([m_i, 0, 1, m_i, 0], None))
            } else if let Some(a) = aux_vars.iter().position(|&av| av == v) {
                Some(tmpl([0; 5], Some(a)))
            } else {
                infer_reg(e1[v], e2[v], r1, rp1, m)
            }
        })
        .collect::<Option<_>>()?;
    let entry_sym: Vec<Sym> = entry_tmpl.iter().map(to_sym).collect();
    let (lead_choices, after_lead) = if lead_len == 0 {
        (Vec::new(), entry_sym)
    } else {
        let (c, o) = synth_pass(ops, entry_sym, m, &apos)?;
        (vec![c], o)
    };
    let rc = (1 - lead_len) as i64;
    let mut drain_tmpl = Vec::with_capacity(w);
    for v in 0..w {
        let mut tm = from_sym(after_lead[v])?;
        if v == x_var {
            if tm.k != [m_i * rc, 0, 1, m_i, 0] {
                return None;
            }
            tm.k = [0, 0, 1, 0, m_i];
        } else {
            if tm.k[3] != 0 || tm.k[4] != 0 {
                return None;
            }
            tm.k[3] = i64::try_from(dd[v]).ok()?;
        }
        drain_tmpl.push(tm);
    }
    let drain_sym: Vec<Sym> = drain_tmpl.iter().map(to_sym).collect();
    let (drain_choices, after_drain) = synth_pass(ops, shift_coord(&drain_sym, 4)?, m, &apos)?;
    if after_drain != shift_coord(&drain_sym, 3)? {
        return None;
    }
    let (bounce_choices, out) =
        synth_pass(ops, subst_drain(&drain_sym, 3, i128::from(rc))?, m, &apos)?;
    let (bk, m128) = (out[x_var].0, i128::from(m));
    if bk[3] <= 0 || bk[3] % m128 != 0 {
        return None;
    }
    let (nxq, nxr, nxrp, nxc) = (
        u64::try_from(bk[3] / m128).ok()?,
        u64::try_from(bk[1]).ok()?,
        u64::try_from(bk[2]).ok()?,
        u64::try_from(bk[0] - bk[3]).ok()?,
    );
    let (mut pfx, mut r0, mut rp0) = (t_e1, r1, rp1);
    for (ti, full) in traj
        .iter()
        .enumerate()
        .take(t_e1.min(MAX_PISANO_PREFIX) + 1)
    {
        let row = &full[..w];
        if row[x_var] >= m
            && row[x_var] % m != 0
            && aux_vars
                .iter()
                .zip(&apos)
                .all(|(&av, &p)| !p || row[av] > 0)
        {
            if let Some(rr) = (1..m).find(|&rr| {
                (0..w).all(|v| {
                    v == x_var
                        || aux_vars.contains(&v)
                        || i128::from(entry_tmpl[v].k[0])
                            + i128::from(entry_tmpl[v].k[1]) * i128::from(rr)
                            == i128::from(row[v])
                })
            }) {
                (pfx, r0, rp0) = (ti, rr, row[x_var] % m);
                break;
            }
        }
    }
    if pfx > MAX_PISANO_PREFIX {
        return None;
    }
    let (mut orbit, mut cur) = (Vec::new(), (r0, rp0));
    while !orbit.contains(&cur) {
        if orbit.len() >= MAX_PISANO_ORBIT {
            return None;
        }
        orbit.push(cur);
        let nr = next_res(cur.0, cur.1, nxr, nxrp, nxc, m);
        if nr == 0 {
            return None;
        }
        cur = (cur.1, nr);
    }
    let row0 = &traj[pfx][..w];
    let cert = PisanoDoublingCert {
        stop_var: sv,
        prefix_steps: pfx,
        modulus: m,
        x_var,
        lead_len,
        aux_vars: aux_vars.clone(),
        aux_min_pos: apos,
        init_q1: (row0[x_var] / m - 1).to_string(),
        init_aux: aux_vars.iter().map(|&av| row0[av].to_string()).collect(),
        entry_template: entry_tmpl,
        drain_template: drain_tmpl,
        lead_choices,
        drain_choices,
        bounce_choices,
        next_x_q: nxq,
        next_x_r: nxr,
        next_x_rp: nxrp,
        next_x_c: nxc,
        orbit,
    };
    verify_pisano_doubling_cert(ops, w, initial, sv, &cert)
        .ok()
        .map(|()| cert)
}
