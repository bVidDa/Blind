//! Lazy per-entry-support-mask orbit analysis for delta-free `L1H1-D0` `CALL` bodies.

use blind_bigint::{BitBudget, Nat};
use rustc_hash::FxHashMap;

use crate::d0::budget_bound::BudgetWitness;
use crate::d0::{
    classify_semigroup_growth, GuardFlowPlan, MaskKey, NatMatrix, SemigroupGrowth,
    TransientPeelPlan, UnipotentPlan,
};
use crate::types::EvalError;

use super::{build_prefix_products, compile_budget, cyclic_scc_lcm, low_bits_mask, L1H1D0Plan};

const MAX_ORBIT_STEPS: usize = 256;
const MAX_R1_CYCLE_POWERS: usize = 128;
const MAX_SUB_PERIOD: usize = 64;

/// Shared prefix/remainder tables for lasso orbits (`masks[0..k0 + base_period]`).
#[derive(Clone, Debug)]
pub(crate) struct LassoMats {
    pub(crate) k0: usize,
    pub(crate) base_period: usize,
    pub(crate) support_masks: Vec<u64>,
    pub(crate) small_pref: Vec<NatMatrix>,
    pub(crate) rem_mats: Vec<NatMatrix>,
}

impl LassoMats {
    fn approx_bytes(&self) -> usize {
        self.support_masks.capacity() * 8
            + mats_bytes(&self.small_pref)
            + mats_bytes(&self.rem_mats)
    }

    fn split_qr(&self, k: &Nat) -> Result<usize, (Nat, usize)> {
        if let Some(ku) = k.to_u64().filter(|&u| (u as usize) < self.k0) {
            return Ok(ku as usize);
        }
        let (q, r) = k
            .sub_u64_checked(self.k0 as u64)
            .unwrap()
            .div_rem_u64(self.base_period as u64);
        Err((q, r as usize))
    }
}

/// R2 polynomial/unipotent orbit payload (`UnipotentPlan` always satisfies `scalar == 1`).
#[derive(Clone, Debug)]
pub(crate) struct PolyOrbit {
    pub(crate) lasso: LassoMats,
    pub(crate) sub_period: usize,
    pub(crate) degree: usize,
    pub(crate) live_coords: Vec<usize>,
    pub(crate) c_live: NatMatrix,
    pub(crate) transient: Option<TransientPeelPlan>,
    pub(crate) unipotent: Option<UnipotentPlan>,
    pub(crate) sub_pows: Vec<NatMatrix>,
}

impl PolyOrbit {
    fn from_cycle(
        lasso: LassoMats,
        live_coords: Vec<usize>,
        c_live: NatMatrix,
        deg: Option<u32>,
        b: &BitBudget,
    ) -> Box<Self> {
        let (transient, sub_period, unipotent, sub_pows, degree) = if let Some(d) = deg {
            let tr = TransientPeelPlan::detect(&c_live, b, true);
            let core_ref = tr.as_ref().map_or(&c_live, |tp| &tp.core_mat);
            let (s, u, p) = detect_sub_unipotent(core_ref, b)
                .map_or((1, None, Vec::new()), |(s, u, p)| (s, Some(u), p));
            let deg_out = u.as_ref().map_or(d as usize, |up| up.degree);
            (tr, s, u, p, deg_out)
        } else {
            (None, 1, None, Vec::new(), 0)
        };
        Box::new(Self {
            lasso,
            sub_period,
            degree,
            live_coords,
            c_live,
            transient,
            unipotent,
            sub_pows,
        })
    }

    fn approx_bytes(&self) -> usize {
        self.lasso.approx_bytes()
            + self.live_coords.capacity() * 8
            + self.c_live.approx_bytes()
            + self
                .transient
                .as_ref()
                .map_or(0, TransientPeelPlan::approx_bytes)
            + self
                .unipotent
                .as_ref()
                .map_or(0, UnipotentPlan::approx_bytes)
            + mats_bytes(&self.sub_pows)
    }

    fn apply_unip(
        &self,
        x: &[Nat],
        s: &Nat,
        up: &UnipotentPlan,
        b: &BitBudget,
    ) -> Result<Vec<Nat>, EvalError> {
        if s.is_zero() {
            return Ok(x.to_vec());
        }
        let (q, r) = s.div_rem_u64(self.sub_period as u64);
        let base = if r == 0 {
            x.to_vec()
        } else {
            self.sub_pows[r as usize].mul_vec(x, b)?
        };
        up.apply_vec(&base, &q, b)
    }

    fn apply(&self, v: &[Nat], k: &Nat, budget: &BitBudget) -> Result<Vec<Nat>, EvalError> {
        let (q_nat, r) = match self.lasso.split_qr(k) {
            Ok(ku) => return self.lasso.small_pref[ku].mul_vec(v, budget),
            Err(qr) => qr,
        };
        let y = self.lasso.small_pref[self.lasso.k0].mul_vec(v, budget)?;
        if self.live_coords.is_empty() {
            return self.lasso.rem_mats[r].mul_vec(&y, budget);
        }
        let y_live: Vec<Nat> = self.live_coords.iter().map(|&i| y[i].clone()).collect();
        let z_live = if q_nat.is_zero() {
            y_live
        } else if let Some(ref up) = self.unipotent {
            match self.transient.as_ref().and_then(|tp| {
                tp.apply_with(&self.c_live, &y_live, &q_nat, budget, |_, cx, cs| {
                    self.apply_unip(cx, cs, up, budget)
                })
                .transpose()
            }) {
                Some(res) => res?,
                None if self.transient.is_some() => {
                    self.c_live.apply_power(&y_live, &q_nat, budget)?
                }
                None => self.apply_unip(&y_live, &q_nat, up, budget)?,
            }
        } else {
            self.c_live.apply_power(&y_live, &q_nat, budget)?
        };
        let mut z = vec![Nat::ZERO; v.len()];
        for (&coord, val) in self.live_coords.iter().zip(z_live) {
            z[coord] = val;
        }
        self.lasso.rem_mats[r].mul_vec(&z, budget)
    }
}

fn mats_bytes(v: &[NatMatrix]) -> usize {
    v.iter().map(NatMatrix::approx_bytes).sum()
}

/// Exact algebraic summary of `Body^k(v)` for all `v >= 0` with initial support mask `m0`.
#[derive(Clone, Debug)]
pub(crate) enum BodyOrbitSummary {
    GuardTerminating {
        k_stop: usize,
        prefix_mats: Vec<NatMatrix>,
    },
    Periodic {
        lasso: LassoMats,
        q0: usize,
        q_period: usize,
        k0_eff: usize,
        p_eff: usize,
        c_pows: Vec<NatMatrix>,
    },
    Polynomial(Box<PolyOrbit>),
    Exponential {
        lasso: LassoMats,
        cycle_mat: NatMatrix,
        exp_witness: Option<BudgetWitness>,
    },
    Fallback,
}

impl BodyOrbitSummary {
    #[must_use]
    pub(crate) fn regime_label(&self) -> &'static str {
        match self {
            Self::GuardTerminating { .. } => "GuardTerminating",
            Self::Periodic { .. } => "R1_Periodic",
            Self::Polynomial(_) => "R2_Polynomial",
            Self::Exponential { .. } => "R3_Exponential",
            Self::Fallback => "General",
        }
    }

    #[allow(dead_code)]
    #[must_use]
    pub(crate) fn poly_degree(&self) -> Option<usize> {
        match self {
            Self::Polynomial(p) => Some(p.degree),
            _ => None,
        }
    }

    #[must_use]
    pub(crate) fn approx_bytes(&self) -> usize {
        core::mem::size_of::<Self>()
            + match self {
                Self::GuardTerminating { prefix_mats, .. } => mats_bytes(prefix_mats),
                Self::Periodic { lasso, c_pows, .. } => lasso.approx_bytes() + mats_bytes(c_pows),
                Self::Polynomial(p) => core::mem::size_of::<PolyOrbit>() + p.approx_bytes(),
                Self::Exponential {
                    lasso, cycle_mat, ..
                } => lasso.approx_bytes() + cycle_mat.approx_bytes(),
                Self::Fallback => 0,
            }
    }

    #[must_use]
    pub(crate) fn constant_positive_support(&self) -> Option<u64> {
        let masks = match self {
            Self::Periodic { lasso, .. } | Self::Exponential { lasso, .. } => &lasso.support_masks,
            Self::Polynomial(p) => &p.lasso.support_masks,
            Self::GuardTerminating { .. } | Self::Fallback => return None,
        };
        if masks.len() < 2 {
            return masks.first().copied();
        }
        let first = masks[1];
        masks[2..].iter().all(|&m| m == first).then_some(first)
    }

    pub(crate) fn periodic_matrix(
        &self,
        ge_k0_eff: bool,
        k_or_rem: usize,
        budget: &BitBudget,
    ) -> Result<Option<NatMatrix>, EvalError> {
        let Self::Periodic {
            lasso,
            q0,
            q_period,
            k0_eff,
            c_pows,
            ..
        } = self
        else {
            return Ok(None);
        };
        if !ge_k0_eff && k_or_rem < lasso.k0 {
            return Ok(Some(lasso.small_pref[k_or_rem].clone()));
        }
        let off = if ge_k0_eff {
            (*k0_eff - lasso.k0) + k_or_rem
        } else {
            k_or_rem - lasso.k0
        };
        let (q, r) = (off / lasso.base_period, off % lasso.base_period);
        let q_eff = if ge_k0_eff && q >= *q0 {
            *q0 + (q - *q0) % *q_period
        } else {
            q
        };
        let cp = c_pows[q_eff].mul_mat(&lasso.small_pref[lasso.k0], budget)?;
        Ok(Some(lasso.rem_mats[r].mul_mat(&cp, budget)?))
    }

    /// Apply `Body^k(v)` with exact `BitBudget` enforcement, returning `(v', completed_passes)`.
    pub(crate) fn apply(
        &self,
        v: &[Nat],
        k: &Nat,
        budget: &BitBudget,
    ) -> Result<Option<(Vec<Nat>, Nat)>, EvalError> {
        if k.is_zero() {
            return Ok(Some((v.to_vec(), Nat::ZERO)));
        }
        match self {
            Self::Fallback => Ok(None),
            Self::GuardTerminating {
                k_stop,
                prefix_mats,
            } => {
                let comp = k.to_u64().map_or(*k_stop, |ku| (ku as usize).min(*k_stop));
                Ok(Some((
                    prefix_mats[comp].mul_vec(v, budget)?,
                    Nat::from_u64(comp as u64),
                )))
            }
            Self::Periodic {
                lasso,
                q0,
                q_period,
                c_pows,
                ..
            } => {
                let (q_nat, r) = match lasso.split_qr(k) {
                    Ok(ku) => {
                        return Ok(Some((lasso.small_pref[ku].mul_vec(v, budget)?, k.clone())))
                    }
                    Err(qr) => qr,
                };
                let y = lasso.small_pref[lasso.k0].mul_vec(v, budget)?;
                let q_eff = q_nat.to_u64().filter(|&u| (u as usize) < *q0).map_or_else(
                    || {
                        *q0 + (q_nat
                            .sub_u64_checked(*q0 as u64)
                            .unwrap()
                            .div_rem_u64(*q_period as u64)
                            .1 as usize)
                    },
                    |qu| qu as usize,
                );
                let z = c_pows[q_eff].mul_vec(&y, budget)?;
                Ok(Some((lasso.rem_mats[r].mul_vec(&z, budget)?, k.clone())))
            }
            Self::Polynomial(poly) => Ok(Some((poly.apply(v, k, budget)?, k.clone()))),
            Self::Exponential {
                lasso,
                cycle_mat,
                exp_witness,
            } => {
                let (q_nat, r) = match lasso.split_qr(k) {
                    Ok(ku) => {
                        return Ok(Some((lasso.small_pref[ku].mul_vec(v, budget)?, k.clone())))
                    }
                    Err(qr) => qr,
                };
                if let Some(w) = exp_witness {
                    w.check_support(&q_nat, budget)?;
                }
                let y = lasso.small_pref[lasso.k0].mul_vec(v, budget)?;
                if let Some(w) = exp_witness {
                    w.check_vec(&y, &q_nat, budget)?;
                }
                let z = if q_nat.is_zero() {
                    y
                } else {
                    cycle_mat.apply_power(&y, &q_nat, budget)?
                };
                Ok(Some((lasso.rem_mats[r].mul_vec(&z, budget)?, k.clone())))
            }
        }
    }
}

fn detect_sub_unipotent(
    core: &NatMatrix,
    budget: &BitBudget,
) -> Option<(usize, UnipotentPlan, Vec<NatMatrix>)> {
    if core.rows == 0 {
        return None;
    }
    let s = cyclic_scc_lcm(core, MAX_SUB_PERIOD)?;
    let mut pows = vec![NatMatrix::identity(core.rows)];
    for _ in 1..s {
        pows.push(core.mul_mat(pows.last().unwrap(), budget).ok()?);
    }
    let core_s = core.mul_mat(pows.last().unwrap(), budget).ok()?;
    let up = UnipotentPlan::detect(&core_s).filter(|u| u.scalar.is_one())?;
    Some((s, up, pows))
}

/// Compile the exact [`BodyOrbitSummary`] for entry support mask `entry_mask` using `gf`.
pub(crate) fn compile_body_orbit(
    plan: &L1H1D0Plan,
    gf: &mut GuardFlowPlan,
    entry_mask: u64,
) -> BodyOrbitSummary {
    let (bw, rel, cbudget) = (plan.body_width, plan.body_relevant_mask, compile_budget());
    let (mut masks, mut step_mats, mut seen) = (Vec::new(), Vec::new(), FxHashMap::default());
    let mut cur = entry_mask & low_bits_mask(bw);

    let (k0, base_period) = loop {
        if let Some(&prev) = seen.get(&cur) {
            break (prev, masks.len() - prev);
        }
        if masks.len() >= MAX_ORBIT_STEPS {
            return BodyOrbitSummary::Fallback;
        }
        seen.insert(cur, masks.len());
        masks.push(cur);
        let fk = MaskKey::from_u64(cur & rel);
        gf.compile_face_support(&fk);
        let next = gf.face_support(&fk).step_u64(cur);
        step_mats.push(gf.ensure_face_matrix(&fk));
        if plan.guard_local.is_some_and(|gl| ((next >> gl) & 1) == 0) {
            return match build_prefix_products(bw, &step_mats, &cbudget) {
                Some(prefix_mats) => BodyOrbitSummary::GuardTerminating {
                    k_stop: masks.len(),
                    prefix_mats,
                },
                None => BodyOrbitSummary::Fallback,
            };
        }
        cur = next;
    };

    let Some(small_pref) = build_prefix_products(bw, &step_mats[..k0], &cbudget) else {
        return BodyOrbitSummary::Fallback;
    };
    let Some(mut rem_mats) = build_prefix_products(bw, &step_mats[k0..k0 + base_period], &cbudget)
    else {
        return BodyOrbitSummary::Fallback;
    };
    let cycle_mat = rem_mats.pop().unwrap();
    let m_cycle = masks[k0];
    let lasso = LassoMats {
        k0,
        base_period,
        support_masks: masks,
        small_pref,
        rem_mats,
    };
    let live_coords: Vec<usize> = (0..bw).filter(|&i| ((m_cycle >> i) & 1) != 0).collect();
    if live_coords.is_empty() {
        return BodyOrbitSummary::Periodic {
            k0_eff: k0,
            p_eff: base_period,
            lasso,
            q0: 0,
            q_period: 1,
            c_pows: vec![NatMatrix::zeros(bw, bw)],
        };
    }
    let c_live = cycle_mat.submatrix(&live_coords);
    match classify_semigroup_growth(core::slice::from_ref(&c_live)) {
        SemigroupGrowth::Zero | SemigroupGrowth::Bounded => {
            let mut live_pows = vec![NatMatrix::identity(live_coords.len())];
            let mut full_pows = vec![NatMatrix::identity(bw)];
            for _ in 0..MAX_R1_CYCLE_POWERS {
                let Ok(nxt_live) = c_live.mul_mat(live_pows.last().unwrap(), &cbudget) else {
                    break;
                };
                if let Some(q0) = live_pows.iter().position(|p| p == &nxt_live) {
                    let q_period = live_pows.len() - q0;
                    return BodyOrbitSummary::Periodic {
                        k0_eff: k0 + q0 * base_period,
                        p_eff: q_period * base_period,
                        lasso,
                        q0,
                        q_period,
                        c_pows: full_pows,
                    };
                }
                let Ok(nxt_full) = cycle_mat.mul_mat(full_pows.last().unwrap(), &cbudget) else {
                    break;
                };
                live_pows.push(nxt_live);
                full_pows.push(nxt_full);
            }
            BodyOrbitSummary::Polynomial(PolyOrbit::from_cycle(
                lasso,
                live_coords,
                c_live,
                None,
                &cbudget,
            ))
        }
        SemigroupGrowth::Polynomial(deg) => BodyOrbitSummary::Polynomial(PolyOrbit::from_cycle(
            lasso,
            live_coords,
            c_live,
            Some(deg),
            &cbudget,
        )),
        SemigroupGrowth::Exponential => {
            let exp_witness = BudgetWitness::extract(&c_live, low_bits_mask(live_coords.len()))
                .map(|mut w| {
                    w.coord = live_coords[w.coord as usize] as u8;
                    w.src_coord = live_coords[w.src_coord as usize] as u8;
                    w
                });
            BodyOrbitSummary::Exponential {
                lasso,
                cycle_mat,
                exp_witness,
            }
        }
    }
}
