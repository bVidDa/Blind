//! Runtime choice of power plan. The v5 store only sees ordinary plans.
//! A periodic certificate can always be regenerated from a canonical matrix.
use super::{EvalError, MatrixPowerPlan, NatMatrix, PowerPlanEntry};
use crate::d0::periodic::SparsePeriod;
use blind_bigint::{BitBudget, Nat};

// The common case already stores a MatrixPowerPlan inline. Boxing it
// would add an allocation and an indirection to every ordinary plan.
#[allow(clippy::large_enum_variant)]
#[derive(Clone, Debug)]
pub(crate) enum CachedPlan {
    Matrix(MatrixPowerPlan),
    Periodic(SparsePeriod),
}

impl CachedPlan {
    pub(super) fn new(mat: &NatMatrix, budget: &BitBudget, max_bytes: usize) -> Self {
        match SparsePeriod::detect(mat) {
            Some(p) => Self::Periodic(p),
            None => Self::Matrix(MatrixPowerPlan::new(mat, budget, max_bytes)),
        }
    }

    pub(crate) fn loaded(plan: MatrixPowerPlan, matrix: Option<&NatMatrix>) -> Self {
        // Older stores may already contain the dense transient reduction.
        // Leave any persisted ladders intact.
        if plan.transient.is_some() && plan.ch.is_none() && plan.doubling_ladder.is_empty() {
            if let Some(p) = matrix.and_then(SparsePeriod::detect) {
                return Self::Periodic(p);
            }
        }
        Self::Matrix(plan)
    }

    pub(crate) fn persistent(&self) -> Option<&MatrixPowerPlan> {
        match self {
            Self::Matrix(plan) => Some(plan),
            Self::Periodic(_) => None,
        }
    }

    pub(crate) fn approx_bytes(&self) -> usize {
        match self {
            Self::Matrix(plan) => {
                plan.approx_bytes() + size_of::<Self>() - size_of::<MatrixPowerPlan>()
            }
            Self::Periodic(plan) => size_of::<Self>() + plan.heap_bytes(),
        }
    }
}

impl PowerPlanEntry<CachedPlan> {
    pub(super) fn eval_periodic(
        &mut self,
        mat: &NatMatrix,
        x: &[Nat],
        steps: &Nat,
        budget: &BitBudget,
        max_b: usize,
        tracked: &mut usize,
    ) -> Result<Vec<Nat>, EvalError> {
        let CachedPlan::Periodic(cert) = &self.plan else {
            unreachable!()
        };
        if let Some(out) = cert.apply(x, steps, budget) {
            return Ok(out);
        }

        // Unsupported horizons and tight budgets may still succeed via
        // the general plan. A failed request must not evict a certificate.
        super::check_matrix_power_budget(mat, x, steps, budget)?;
        let mut fallback = MatrixPowerPlan::new(mat, budget, max_b);
        let overhead = size_of::<CachedPlan>() - size_of::<MatrixPowerPlan>();
        if fallback.approx_bytes() + overhead > max_b {
            return mat.apply_power(x, steps, budget);
        }
        let out = fallback.apply_vec(mat, x, steps, budget, max_b)?;
        let bytes = fallback.approx_bytes() + overhead;
        if bytes <= max_b {
            *tracked = tracked.saturating_sub(self.bytes) + bytes;
            self.bytes = bytes;
            self.plan = CachedPlan::Matrix(fallback);
        }
        Ok(out)
    }
}
