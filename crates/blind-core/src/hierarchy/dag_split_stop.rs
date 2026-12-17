//! Downstream `stop_variable` synchronization and `PeeledClock` queries for `dag_split`.

use blind_bigint::Nat;
use blind_ir::RegionIr;

use super::{build_sub_in, eval_drv, Stage1, Stage2};
use crate::d0::MaskKey;
use crate::hierarchy::clock_query::ClockQuery;
use crate::hierarchy::eval_call_fast;
use crate::hierarchy::region_summary::{build_support_orbit, get_or_build_region_summary};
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

pub(super) enum PeeledClock<'a> {
    Stage1 {
        clk: ClockQuery<'a>,
        has_shadow: bool,
    },
    Stage2 {
        drv: &'a RegionIr,
        drv_init: &'a [Nat],
        has_shadow: bool,
        initial: &'a [Nat],
        stage1: &'a [Stage1<'a>],
        s2: &'a Stage2<'a>,
    },
}

impl PeeledClock<'_> {
    fn ticks(&self, pool: &mut Pool, t: &Nat) -> Result<Option<Nat>, EvalError> {
        match self {
            Self::Stage1 { clk, has_shadow } => match clk.ticks(pool, t) {
                Ok(v) => Ok(Some(v)),
                Err(EvalError::Budget(_)) if *has_shadow => Ok(None),
                Err(e) => Err(e),
            },
            Self::Stage2 {
                drv,
                drv_init,
                has_shadow,
                initial,
                stage1,
                s2,
            } => {
                if t.is_zero() {
                    return Ok(Some(Nat::ZERO));
                }
                let Some(r) = eval_drv(pool, drv, drv_init, t, None, *has_shadow)? else {
                    return Ok(None);
                };
                let mut total = r.values[s2.acc].clone();
                let tm1 = t.sub_u64_checked(1).unwrap();
                let mut drv_tm1: Option<Vec<Nat>> = None;
                for &(s1_i, lvar, ra) in &s2.feeders {
                    let s1 = &stage1[s1_i];
                    let p1 = if !ra {
                        r.values[s1.acc].clone()
                    } else if tm1.is_zero() {
                        Nat::ZERO
                    } else {
                        if drv_tm1.is_none() {
                            let Some(rm) = eval_drv(pool, drv, drv_init, &tm1, None, *has_shadow)?
                            else {
                                return Ok(None);
                            };
                            drv_tm1 = Some(rm.values);
                        }
                        drv_tm1.as_ref().unwrap()[s1.acc].clone()
                    };
                    if !p1.is_zero() {
                        let sub1 = build_sub_in(s1.l2p, initial, &s1.wo, &s1.feeds);
                        match eval_call_fast(pool, s1.child, &sub1, &p1, None) {
                            Ok(cr) => total.add_assign_owned(&cr.values[lvar]),
                            Err(EvalError::Budget(_)) => return Ok(None),
                            Err(e) => return Err(e),
                        }
                    }
                }
                Ok(Some(total))
            }
        }
    }

    fn first_reaching(
        &self,
        pool: &mut Pool,
        wanted: &Nat,
        horizon: &Nat,
        mut lo: Nat,
    ) -> Result<Option<Option<Nat>>, EvalError> {
        if let Self::Stage1 { clk, has_shadow } = self {
            return match clk.first_tick_reaching(pool, wanted, horizon, lo) {
                Ok(v) => Ok(Some(v)),
                Err(EvalError::Budget(_)) if *has_shadow => Ok(None),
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
        if let PeeledClock::Stage1 {
            clk: cq,
            has_shadow,
        } = clk
        {
            if let Some(res) = build_support_orbit(pool, child, sub_in, lsv)
                .and_then(|o| cq.sample_orbit(&o, horizon))
            {
                return match res {
                    Ok(sr) => Ok(Some(sr)),
                    Err(EvalError::Budget(_)) if *has_shadow => Ok(None),
                    Err(e) => Err(e),
                };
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
        if let Some(sh) = summary
            .support
            .flat_support_hash
            .filter(|_| lsv < 64 && ((summary.support.d0_exact_mask >> lsv) & 1) != 0)
        {
            if let Some(mut sg) = pool.get_support(&sh).cloned() {
                match sg.first_zero(&MaskKey::from_u64(mask_u64(sub_in)), lsv) {
                    StopResult::Never => return Ok(Some(StopResult::Never)),
                    StopResult::Found(z) if z > limit => {
                        return Ok(Some(StopResult::UpTo(horizon.clone())));
                    }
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
