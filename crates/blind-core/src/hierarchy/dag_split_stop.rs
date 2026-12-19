//! Downstream `stop_variable` synchronization and unified memoized topological `PeeledClock`
//! queries (`O(S)` on `D <= 8` diamonds) for `dag_split`.
//!
//! Preserves strict `STOP`-before-`BitBudget` semantics: inside `PeeledClock::{ticks,
//! first_reaching}` and orbit sampling, `Err(EvalError::Budget(_))` ALWAYS maps to `Ok(None)`
//! (even when `has_shadow == false`).

use blind_bigint::Nat;
use blind_ir::RegionIr;

use super::{build_sub_in, PeeledStage, StageKind};
use crate::d0::MaskKey;
use crate::hierarchy::clock_query::ClockQuery;
use crate::hierarchy::region_summary::{build_support_orbit, get_or_build_region_summary};
use crate::hierarchy::{eval_call_fast, eval_region_with_pool};
use crate::pool::Pool;
use crate::types::{EvalError, StopResult};

const MAX_SYNC_ITERS: usize = 8;

#[inline]
fn mask_u64(vals: &[Nat]) -> u64 {
    vals.iter()
        .enumerate()
        .take(64)
        .fold(0u64, |m, (i, v)| m | (u64::from(!v.is_zero()) << i))
}

pub(super) struct PeeledClock<'a> {
    pub(super) drv: Option<(&'a RegionIr, &'a [Nat])>,
    pub(super) initial: &'a [Nat],
    pub(super) stages: &'a [PeeledStage<'a>],
    pub(super) target: usize,
}

impl<'a> PeeledClock<'a> {
    #[inline]
    fn direct_query(&self) -> Option<ClockQuery<'a>> {
        let st = &self.stages[self.target];
        if !st.feeders.is_empty() {
            return None;
        }
        let StageKind::Call { acc, .. } = st.kind else {
            return None;
        };
        let (drv_region, drv_init) = self.drv?;
        Some(ClockQuery {
            driver_region: drv_region,
            driver_init: drv_init,
            paid_slot: acc,
        })
    }

    fn eval_drv_safe(
        drv: Option<(&RegionIr, &[Nat])>,
        pool: &mut Pool,
        t: &Nat,
    ) -> Result<Option<Vec<Nat>>, EvalError> {
        let Some((reg, init)) = drv else {
            return Ok(Some(Vec::new()));
        };
        match eval_region_with_pool(pool, reg, init, t, None) {
            Ok(r) => Ok(Some(r.values)),
            Err(EvalError::Budget(_)) => Ok(None),
            Err(e) => Err(e),
        }
    }

    fn ticks(&self, pool: &mut Pool, t: &Nat) -> Result<Option<Nat>, EvalError> {
        if let Some(cq) = self.direct_query() {
            return match cq.ticks(pool, t) {
                Ok(v) => Ok(Some(v)),
                Err(EvalError::Budget(_)) => Ok(None),
                Err(e) => Err(e),
            };
        }
        if t.is_zero() {
            return Ok(Some(Nat::ZERO));
        }
        let n = self.target + 1;
        let mut want_t = vec![false; n];
        let mut want_tm1 = vec![false; n];
        want_t[self.target] = true;
        for u in (0..n).rev() {
            if !want_t[u] && !want_tm1[u] {
                continue;
            }
            for &(src, _lvar, ra) in &self.stages[u].feeders {
                if want_t[u] {
                    if ra {
                        want_tm1[src] = true;
                    } else {
                        want_t[src] = true;
                    }
                }
                if want_tm1[u] {
                    want_tm1[src] = true;
                }
            }
        }

        let need_drv_t =
            (0..n).any(|u| want_t[u] && matches!(self.stages[u].kind, StageKind::Call { .. }));
        let need_drv_tm1 =
            (0..n).any(|u| want_tm1[u] && matches!(self.stages[u].kind, StageKind::Call { .. }));
        let drv_t = if need_drv_t {
            let Some(v) = Self::eval_drv_safe(self.drv, pool, t)? else {
                return Ok(None);
            };
            Some(v)
        } else {
            None
        };
        let tm1 = t.sub_u64_checked(1).unwrap();
        let drv_tm1 = if need_drv_tm1 && !tm1.is_zero() {
            let Some(v) = Self::eval_drv_safe(self.drv, pool, &tm1)? else {
                return Ok(None);
            };
            Some(v)
        } else {
            None
        };

        let mut vals_tm1: Vec<Option<Vec<Nat>>> = vec![None; n];
        let mut vals_t: Vec<Option<Vec<Nat>>> = vec![None; n];

        for u in 0..n {
            let st = &self.stages[u];
            if want_tm1[u] {
                if tm1.is_zero() {
                    vals_tm1[u] = Some(st.zeroed_init(self.initial));
                } else {
                    match &st.kind {
                        StageKind::SourceScc { region, init } => {
                            match eval_region_with_pool(pool, region, init, &tm1, None) {
                                Ok(r) => vals_tm1[u] = Some(r.values),
                                Err(EvalError::Budget(_)) => return Ok(None),
                                Err(e) => return Err(e),
                            }
                        }
                        StageKind::Call { child, acc, .. } => {
                            let mut p = drv_tm1.as_ref().map_or(Nat::ZERO, |v| v[*acc].clone());
                            for &(src, lvar, _ra) in &st.feeders {
                                p.add_assign_owned(&vals_tm1[src].as_ref().unwrap()[lvar]);
                            }
                            let sub_in = build_sub_in(&st.l2p, self.initial, &st.wo, &st.feeds);
                            if p.is_zero() {
                                vals_tm1[u] = Some(sub_in);
                            } else {
                                match eval_call_fast(pool, child, &sub_in, &p, None) {
                                    Ok(r) => vals_tm1[u] = Some(r.values),
                                    Err(EvalError::Budget(_)) => return Ok(None),
                                    Err(e) => return Err(e),
                                }
                            }
                        }
                    }
                }
            }
            if want_t[u] {
                match &st.kind {
                    StageKind::SourceScc { region, init } => {
                        match eval_region_with_pool(pool, region, init, t, None) {
                            Ok(r) => vals_t[u] = Some(r.values),
                            Err(EvalError::Budget(_)) => return Ok(None),
                            Err(e) => return Err(e),
                        }
                    }
                    StageKind::Call { child, acc, .. } => {
                        let mut p = drv_t.as_ref().map_or(Nat::ZERO, |v| v[*acc].clone());
                        for &(src, lvar, ra) in &st.feeders {
                            let src_vals = if ra {
                                vals_tm1[src].as_ref().unwrap()
                            } else {
                                vals_t[src].as_ref().unwrap()
                            };
                            p.add_assign_owned(&src_vals[lvar]);
                        }
                        if u == self.target {
                            return Ok(Some(p));
                        }
                        let sub_in = build_sub_in(&st.l2p, self.initial, &st.wo, &st.feeds);
                        if p.is_zero() {
                            vals_t[u] = Some(sub_in);
                        } else {
                            match eval_call_fast(pool, child, &sub_in, &p, None) {
                                Ok(r) => vals_t[u] = Some(r.values),
                                Err(EvalError::Budget(_)) => return Ok(None),
                                Err(e) => return Err(e),
                            }
                        }
                    }
                }
            }
        }
        Ok(None)
    }

    fn first_reaching(
        &self,
        pool: &mut Pool,
        wanted: &Nat,
        horizon: &Nat,
        mut lo: Nat,
    ) -> Result<Option<Option<Nat>>, EvalError> {
        if let Some(cq) = self.direct_query() {
            return match cq.first_tick_reaching(pool, wanted, horizon, lo) {
                Ok(v) => Ok(Some(v)),
                Err(EvalError::Budget(_)) => Ok(None),
                Err(e) => Err(e),
            };
        }
        if wanted.is_zero() {
            return Ok(Some(Some(Nat::ZERO)));
        }
        let mut hi = horizon.clone();
        if lo >= hi {
            let Some(v) = self.ticks(pool, &hi)? else {
                return Ok(None);
            };
            return Ok(Some((&v >= wanted).then_some(hi)));
        }
        let mut step = Nat::ONE;
        loop {
            let probe = lo.add_ref(&step).min_ref(&hi).clone();
            let Some(v) = self.ticks(pool, &probe)? else {
                return Ok(None);
            };
            if &v >= wanted {
                hi = probe;
                break;
            }
            if probe == hi {
                return Ok(Some(None));
            }
            lo = probe;
            step = step.mul_ref(&Nat::from_u64(2));
        }
        while lo.add_u64(1) < hi {
            let mid = lo.add_ref(&hi).div_rem_u64(2).0;
            let Some(v) = self.ticks(pool, &mid)? else {
                return Ok(None);
            };
            if &v >= wanted {
                hi = mid;
            } else {
                lo = mid;
            }
        }
        Ok(Some(Some(hi)))
    }
}

pub(super) fn resolve_peeled_stop(
    pool: &mut Pool,
    child: &RegionIr,
    sub_in: &[Nat],
    lsv: usize,
    horizon: &Nat,
    clk: &PeeledClock<'_>,
) -> Result<Option<StopResult>, EvalError> {
    if !child.ports.consumes().contains(&(lsv as u32)) {
        return Ok(Some(StopResult::Never));
    }
    if sub_in[lsv].is_zero() {
        return Ok(Some(StopResult::Found(Nat::ZERO)));
    }
    let summary = get_or_build_region_summary(pool, child);
    let absorbing = summary.is_absorbing(lsv) || !child.ports.writes().contains(&(lsv as u32));

    if !absorbing {
        if let Some(cq) = clk.direct_query() {
            if let Some(res) = build_support_orbit(pool, child, sub_in, lsv)
                .and_then(|o| cq.sample_orbit(&o, horizon))
            {
                return match res {
                    Ok(sr) => Ok(Some(sr)),
                    Err(EvalError::Budget(_)) => Ok(None),
                    Err(e) => Err(e),
                };
            }
        }
    }

    if absorbing {
        if let Some(sh) = summary
            .support
            .flat_support_hash
            .filter(|_| lsv < 64 && ((summary.support.d0_exact_mask >> lsv) & 1) != 0)
        {
            if let Some(mut sg) = pool.get_support(&sh).cloned() {
                match sg.first_zero(&MaskKey::from_u64(mask_u64(sub_in)), lsv) {
                    StopResult::Never => return Ok(Some(StopResult::Never)),
                    StopResult::Found(z) => {
                        let Some(r) = clk.first_reaching(pool, &z, horizon, Nat::ZERO)? else {
                            return Ok(None);
                        };
                        return Ok(Some(r.map_or_else(
                            || StopResult::UpTo(horizon.clone()),
                            StopResult::Found,
                        )));
                    }
                    StopResult::UpTo(_) => {}
                }
            }
        }
    }

    let Some(limit) = clk.ticks(pool, horizon)? else {
        return Ok(None);
    };
    if limit.is_zero() {
        return Ok(Some(StopResult::UpTo(horizon.clone())));
    }

    if absorbing {
        let res = match eval_call_fast(pool, child, sub_in, &limit, Some(lsv)) {
            Ok(r) => r,
            Err(EvalError::Budget(_)) => return Ok(None),
            Err(e) => return Err(e),
        };
        return match res.first_zero {
            StopResult::Never => Ok(Some(StopResult::Never)),
            StopResult::UpTo(u) if u == limit => Ok(Some(StopResult::UpTo(horizon.clone()))),
            StopResult::UpTo(_) => Ok(None),
            StopResult::Found(z) => {
                let Some(r) = clk.first_reaching(pool, &z, horizon, Nat::ZERO)? else {
                    return Ok(None);
                };
                Ok(Some(r.map_or_else(
                    || StopResult::UpTo(horizon.clone()),
                    StopResult::Found,
                )))
            }
        };
    }

    let (mut cur_tick, mut prior_root, mut cur_sub) = (Nat::ZERO, Nat::ZERO, sub_in.to_vec());
    for _ in 0..MAX_SYNC_ITERS {
        let rem = limit.sub_checked(&cur_tick).unwrap();
        if rem.is_zero() {
            return Ok(Some(StopResult::UpTo(horizon.clone())));
        }
        let delta = match eval_call_fast(pool, child, &cur_sub, &rem, Some(lsv)) {
            Ok(r) => match r.first_zero {
                StopResult::Found(d) => d,
                StopResult::Never => return Ok(Some(StopResult::Never)),
                StopResult::UpTo(u) if u == rem => {
                    return Ok(Some(StopResult::UpTo(horizon.clone())));
                }
                StopResult::UpTo(_) => return Ok(None),
            },
            Err(EvalError::Budget(_)) => return Ok(None),
            Err(e) => return Err(e),
        };
        let wanted = cur_tick.add_ref(&delta);
        let Some(root_opt) = clk.first_reaching(pool, &wanted, horizon, prior_root)? else {
            return Ok(None);
        };
        let Some(root) = root_opt else {
            return Ok(Some(StopResult::UpTo(horizon.clone())));
        };
        let Some(actual) = clk.ticks(pool, &root)? else {
            return Ok(None);
        };
        if actual == wanted {
            return Ok(Some(StopResult::Found(root)));
        }
        let dt = actual.sub_checked(&cur_tick).unwrap();
        cur_sub = match eval_call_fast(pool, child, &cur_sub, &dt, None) {
            Ok(r) => r.values,
            Err(EvalError::Budget(_)) => return Ok(None),
            Err(e) => return Err(e),
        };
        if cur_sub[lsv].is_zero() {
            return Ok(Some(StopResult::Found(root)));
        }
        (prior_root, cur_tick) = (root, actual);
    }
    Ok(None)
}
