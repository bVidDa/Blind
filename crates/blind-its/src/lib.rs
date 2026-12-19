//! Nondeterministic Integer Transition Systems (`NondetIts`) and relational/modular
//! safety & termination verification (Wave 46).
//!
//! All analysis, certificate discovery, micro-verification, SMT-LIB2 (`LIA`) export,
//! and Lean 4.37.0 export are strictly **zero-float** (`i64`/`i128` exact arithmetic).

mod engines;
pub mod export;
pub mod multiloc;
mod ranking;
mod solver;
mod solver_search;
pub mod verify;

use serde::{Deserialize, Serialize};

pub use export::{export_its_lean4, export_its_smt2};
pub use multiloc::{
    accelerate_self_loops, export_multiloc_lean4, export_multiloc_smt2, verify_multiloc_cert,
    verify_multiloc_its, MultiLocCert, MultiLocIts, MultiLocMode, MultiLocReport, MultiLocRule,
    MultiLocSafetyQuery, MultiLocSpec, MultiLocVerdict,
};
pub use verify::{verify_its, verify_its_cert};

/// Exact affine linear expression `sum_i coeffs[i] * x_i + constant` over `Z^n`.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct ItsLinExpr {
    pub coeffs: Vec<i64>,
    #[serde(default)]
    pub constant: i64,
}

impl ItsLinExpr {
    /// Construct an affine expression `coeffs · x + constant`.
    #[must_use]
    pub fn new(coeffs: Vec<i64>, constant: i64) -> Self {
        Self { coeffs, constant }
    }

    /// Constant expression `0` over `n` variables.
    #[must_use]
    pub fn zero(n: usize) -> Self {
        Self {
            coeffs: vec![0; n],
            constant: 0,
        }
    }

    /// Coordinate expression `x_idx` over `n` variables.
    #[must_use]
    pub fn var(n: usize, idx: usize) -> Self {
        let mut coeffs = vec![0; n];
        coeffs[idx] = 1;
        Self {
            coeffs,
            constant: 0,
        }
    }

    /// Evaluate `coeffs · state + constant` in exact `i128` arithmetic.
    #[must_use]
    pub fn eval(&self, state: &[i128]) -> Option<i128> {
        if self.coeffs.len() != state.len() {
            return None;
        }
        let mut acc = i128::from(self.constant);
        for (&c, &x) in self.coeffs.iter().zip(state.iter()) {
            acc = acc.checked_add(i128::from(c).checked_mul(x)?)?;
        }
        Some(acc)
    }

    /// Compose `self(update(x))`, returning the exact affine expression in `x` (or `(x, q)` when
    /// `update` carries auxiliary division-witness variables `q_0..q_{k-1}`).
    #[must_use]
    pub fn compose_update(&self, update: &[ItsLinExpr]) -> Option<ItsLinExpr> {
        let n = self.coeffs.len();
        if update.len() != n {
            return None;
        }
        let out_dim = update.first().map_or(n, |u| u.coeffs.len());
        let mut out_coeffs = vec![0i128; out_dim];
        let mut out_const = i128::from(self.constant);
        for (&c, u) in self.coeffs.iter().zip(update.iter()) {
            if u.coeffs.len() != out_dim {
                return None;
            }
            if c == 0 {
                continue;
            }
            let c128 = i128::from(c);
            out_const = out_const.checked_add(c128.checked_mul(i128::from(u.constant))?)?;
            for (slot, &uc) in out_coeffs.iter_mut().zip(u.coeffs.iter()) {
                *slot = slot.checked_add(c128.checked_mul(i128::from(uc))?)?;
            }
        }
        let coeffs: Option<Vec<i64>> = out_coeffs
            .into_iter()
            .map(|v| i64::try_from(v).ok())
            .collect();
        Some(ItsLinExpr {
            coeffs: coeffs?,
            constant: i64::try_from(out_const).ok()?,
        })
    }

    /// Subtract another affine expression: `self - other`.
    #[must_use]
    pub fn sub(&self, other: &Self) -> Option<Self> {
        if self.coeffs.len() != other.coeffs.len() {
            return None;
        }
        let mut coeffs = Vec::with_capacity(self.coeffs.len());
        for (&a, &b) in self.coeffs.iter().zip(other.coeffs.iter()) {
            coeffs.push(a.checked_sub(b)?);
        }
        Some(Self {
            coeffs,
            constant: self.constant.checked_sub(other.constant)?,
        })
    }
}

/// Exact linear inequality `sum_i coeffs[i] * x_i <= rhs` over `Z^n`.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct ItsLinIneq {
    pub coeffs: Vec<i64>,
    pub rhs: i64,
}

impl ItsLinIneq {
    /// Construct `coeffs · x <= rhs`.
    #[must_use]
    pub fn new(coeffs: Vec<i64>, rhs: i64) -> Self {
        Self { coeffs, rhs }
    }

    /// Construct `coeffs · x >= bound` as `(-coeffs) · x <= -bound`.
    #[must_use]
    pub fn ge(coeffs: Vec<i64>, bound: i64) -> Option<Self> {
        let neg: Option<Vec<i64>> = coeffs.into_iter().map(i64::checked_neg).collect();
        Some(Self {
            coeffs: neg?,
            rhs: bound.checked_neg()?,
        })
    }

    /// Negate inequality `a^T x <= rhs` to its integer complement `a^T x >= rhs + 1`,
    /// written as `(-a)^T x <= -(rhs + 1)`.
    #[must_use]
    pub fn negate_int(&self) -> Option<Self> {
        let neg: Option<Vec<i64>> = self.coeffs.iter().map(|&c| c.checked_neg()).collect();
        let rhs1 = self.rhs.checked_add(1)?.checked_neg()?;
        Some(Self {
            coeffs: neg?,
            rhs: rhs1,
        })
    }

    /// Flip sign of both sides (`(-a)^T x <= -rhs`), used for representing equalities.
    #[must_use]
    pub fn flipped(&self) -> Option<Self> {
        let neg: Option<Vec<i64>> = self.coeffs.iter().map(|&c| c.checked_neg()).collect();
        Some(Self {
            coeffs: neg?,
            rhs: self.rhs.checked_neg()?,
        })
    }

    /// Substitute `x' = update(x)` into `a^T x' <= rhs`, yielding `a'^T x <= rhs'`.
    #[must_use]
    pub fn compose_update(&self, update: &[ItsLinExpr]) -> Option<Self> {
        let expr = ItsLinExpr::new(self.coeffs.clone(), 0).compose_update(update)?;
        let rhs = self.rhs.checked_sub(expr.constant)?;
        Some(Self {
            coeffs: expr.coeffs,
            rhs,
        })
    }

    /// Evaluate whether `coeffs · state <= rhs`.
    #[must_use]
    pub fn holds(&self, state: &[i128]) -> Option<bool> {
        let lhs = ItsLinExpr::new(self.coeffs.clone(), 0).eval(state)?;
        Some(lhs <= i128::from(self.rhs))
    }

    /// Evaluate whether `coeffs · state == rhs`.
    #[must_use]
    pub fn holds_eq(&self, state: &[i128]) -> Option<bool> {
        let lhs = ItsLinExpr::new(self.coeffs.clone(), 0).eval(state)?;
        Some(lhs == i128::from(self.rhs))
    }

    /// Check if this inequality is strictly octagonal (at most 2 nonzero coeffs, all in `{-1, 1}`).
    #[must_use]
    pub fn is_octagonal(&self) -> bool {
        let mut nz = 0usize;
        for &c in &self.coeffs {
            if c == 0 {
                continue;
            }
            if c != 1 && c != -1 {
                return false;
            }
            nz += 1;
            if nz > 2 {
                return false;
            }
        }
        true
    }
}

/// Exact Euclidean linear congruence `(sum_i coeffs[i] * x_i) mod modulus == residue`,
/// with `modulus >= 2` and `0 <= residue < modulus`.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct ItsModGuard {
    pub coeffs: Vec<i64>,
    pub modulus: i64,
    pub residue: i64,
}

impl ItsModGuard {
    /// Construct a normalized congruence `(coeffs · x) mod modulus == residue`.
    #[must_use]
    pub fn new(coeffs: Vec<i64>, modulus: i64, residue: i64) -> Self {
        let r = if modulus > 0 {
            residue.rem_euclid(modulus)
        } else {
            residue
        };
        Self {
            coeffs,
            modulus,
            residue: r,
        }
    }

    /// Evaluate whether `(coeffs · state) mod modulus == residue` (Euclidean mod).
    #[must_use]
    pub fn holds(&self, state: &[i128]) -> Option<bool> {
        if self.modulus < 2 {
            return None;
        }
        let lhs = ItsLinExpr::new(self.coeffs.clone(), 0).eval(state)?;
        Some(lhs.rem_euclid(i128::from(self.modulus)) == i128::from(self.residue))
    }

    /// Substitute `x' = update(x)` into `(a^T x') mod m == r`, yielding `(a'^T x) mod m == r'`.
    #[must_use]
    pub fn compose_update(&self, update: &[ItsLinExpr]) -> Option<Self> {
        if self.modulus < 2 {
            return None;
        }
        let expr = ItsLinExpr::new(self.coeffs.clone(), 0).compose_update(update)?;
        let m = i128::from(self.modulus);
        let r = (i128::from(self.residue) - i128::from(expr.constant)).rem_euclid(m);
        Some(Self {
            coeffs: expr.coeffs,
            modulus: self.modulus,
            residue: i64::try_from(r).ok()?,
        })
    }
}

/// Conjunction of exact linear inequalities and Euclidean linear congruences.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct ItsConjunction {
    #[serde(default)]
    pub ineqs: Vec<ItsLinIneq>,
    #[serde(default)]
    pub mods: Vec<ItsModGuard>,
}

impl ItsConjunction {
    /// Empty conjunction (`true`).
    #[must_use]
    pub fn truth() -> Self {
        Self::default()
    }

    /// Check if this conjunction is syntactically empty (`true`).
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.ineqs.is_empty() && self.mods.is_empty()
    }

    /// Evaluate whether all inequalities and congruences hold at `state`.
    #[must_use]
    pub fn holds(&self, state: &[i128]) -> Option<bool> {
        for iq in &self.ineqs {
            if !iq.holds(state)? {
                return Some(false);
            }
        }
        for mg in &self.mods {
            if !mg.holds(state)? {
                return Some(false);
            }
        }
        Some(true)
    }

    /// Substitute `x' = update(x)` into every constraint in this conjunction.
    #[must_use]
    pub fn compose_update(&self, update: &[ItsLinExpr]) -> Option<Self> {
        let mut ineqs = Vec::with_capacity(self.ineqs.len());
        for iq in &self.ineqs {
            ineqs.push(iq.compose_update(update)?);
        }
        let mut mods = Vec::with_capacity(self.mods.len());
        for mg in &self.mods {
            mods.push(mg.compose_update(update)?);
        }
        Some(Self { ineqs, mods })
    }
}

/// Exact Euclidean division witness `divisor * q = expr(x) - remainder` (`divisor >= 2`,
/// `0 <= remainder < divisor`) introducing an auxiliary integer quotient variable `q`.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct ItsDivWitness {
    pub divisor: i64,
    pub expr: ItsLinExpr,
    pub remainder: i64,
}

impl ItsDivWitness {
    /// Evaluate the exact integer quotient `q = (expr(state) - remainder) / divisor`,
    /// returning `None` if `expr(state) - remainder` is not divisible by `divisor`.
    #[must_use]
    pub fn eval_quotient(&self, state: &[i128]) -> Option<i128> {
        if self.divisor < 2 || self.remainder < 0 || self.remainder >= self.divisor {
            return None;
        }
        let val = self.expr.eval(state)?;
        let num = val.checked_sub(i128::from(self.remainder))?;
        let d = i128::from(self.divisor);
        if num.rem_euclid(d) != 0 {
            return None;
        }
        Some(num.div_euclid(d))
    }
}

/// Evaluate auxiliary division witnesses and build the extended concrete state `(x, q)` of length `n + k`.
pub(crate) fn eval_ext_state(state: &[i128], div_witnesses: &[ItsDivWitness]) -> Option<Vec<i128>> {
    if div_witnesses.is_empty() {
        return Some(state.to_vec());
    }
    let mut ext = Vec::with_capacity(state.len() + div_witnesses.len());
    ext.extend_from_slice(state);
    for dw in div_witnesses {
        ext.push(dw.eval_quotient(state)?);
    }
    Some(ext)
}

/// Validate a slice of [`ItsDivWitness`] constraints against state dimension `n`.
pub(crate) fn validate_div_witnesses(
    witnesses: &[ItsDivWitness],
    n: usize,
    ctx: &str,
) -> Result<(), String> {
    for (j, dw) in witnesses.iter().enumerate() {
        if dw.divisor < 2 {
            return Err(format!(
                "{ctx}.div_witnesses[{j}].divisor must be >= 2, got {}",
                dw.divisor
            ));
        }
        if dw.remainder < 0 || dw.remainder >= dw.divisor {
            return Err(format!(
                "{ctx}.div_witnesses[{j}].remainder {} out of range [0, {})",
                dw.remainder, dw.divisor
            ));
        }
        if dw.expr.coeffs.len() != n {
            return Err(format!(
                "{ctx}.div_witnesses[{j}].expr.coeffs length {} != dim {n}",
                dw.expr.coeffs.len()
            ));
        }
    }
    Ok(())
}

/// One nondeterministic guarded affine transition rule `guard(x) => x' = update(x, q)`.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct ItsRule {
    #[serde(default)]
    pub name: String,
    #[serde(default)]
    pub guard: ItsConjunction,
    pub update: Vec<ItsLinExpr>,
    #[serde(default)]
    pub div_witnesses: Vec<ItsDivWitness>,
}

impl ItsRule {
    /// Apply this rule's affine (or exact-division-witnessed) update to a concrete state.
    #[must_use]
    pub fn apply(&self, state: &[i128]) -> Option<Vec<i128>> {
        let ext = eval_ext_state(state, &self.div_witnesses)?;
        let mut next = Vec::with_capacity(self.update.len());
        for expr in &self.update {
            next.push(expr.eval(&ext)?);
        }
        Some(next)
    }
}

/// Nondeterministic Integer Transition System (ITS) over `Z^n`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct NondetIts {
    pub vars: Vec<String>,
    #[serde(default)]
    pub init: ItsConjunction,
    pub rules: Vec<ItsRule>,
}

impl NondetIts {
    /// Number of integer state variables.
    #[must_use]
    pub fn dim(&self) -> usize {
        self.vars.len()
    }

    /// Validate structural consistency of dimensions and modular guard parameters.
    pub fn validate(&self) -> Result<(), String> {
        let n = self.vars.len();
        if n == 0 {
            return Err("NondetIts must have at least one variable".to_owned());
        }
        validate_conjunction(&self.init, n, "init")?;
        for (idx, rule) in self.rules.iter().enumerate() {
            let label = if rule.name.is_empty() {
                format!("rules[{idx}]")
            } else {
                format!("rule '{}'", rule.name)
            };
            validate_conjunction(&rule.guard, n, &format!("{label}.guard"))?;
            validate_div_witnesses(&rule.div_witnesses, n, &label)?;
            let ext_dim = n + rule.div_witnesses.len();
            if rule.update.len() != n {
                return Err(format!(
                    "{label}.update length {} != dim {n}",
                    rule.update.len()
                ));
            }
            for (v, expr) in rule.update.iter().enumerate() {
                if expr.coeffs.len() != ext_dim {
                    return Err(format!(
                        "{label}.update[{v}].coeffs length {} != ext_dim {ext_dim}",
                        expr.coeffs.len()
                    ));
                }
            }
        }
        Ok(())
    }
}

pub(crate) fn validate_conjunction(
    conj: &ItsConjunction,
    n: usize,
    ctx: &str,
) -> Result<(), String> {
    for (i, iq) in conj.ineqs.iter().enumerate() {
        if iq.coeffs.len() != n {
            return Err(format!(
                "{ctx}.ineqs[{i}].coeffs length {} != dim {n}",
                iq.coeffs.len()
            ));
        }
    }
    for (i, mg) in conj.mods.iter().enumerate() {
        if mg.coeffs.len() != n {
            return Err(format!(
                "{ctx}.mods[{i}].coeffs length {} != dim {n}",
                mg.coeffs.len()
            ));
        }
        if mg.modulus < 2 {
            return Err(format!(
                "{ctx}.mods[{i}].modulus must be >= 2, got {}",
                mg.modulus
            ));
        }
        if mg.residue < 0 || mg.residue >= mg.modulus {
            return Err(format!(
                "{ctx}.mods[{i}].residue {} out of range [0, {})",
                mg.residue, mg.modulus
            ));
        }
    }
    Ok(())
}

/// Verification query on a [`NondetIts`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum ItsSafetyQuery {
    /// Safety: prove that no reachable state satisfies any cube in `unsafe_disjuncts`.
    Safety {
        unsafe_disjuncts: Vec<ItsConjunction>,
    },
    /// Termination: prove that no infinite execution starts from `init`.
    Termination,
}

impl ItsSafetyQuery {
    /// Validate dimensions against `n`.
    pub fn validate(&self, n: usize) -> Result<(), String> {
        match self {
            Self::Safety { unsafe_disjuncts } => {
                for (i, cube) in unsafe_disjuncts.iter().enumerate() {
                    validate_conjunction(cube, n, &format!("unsafe_disjuncts[{i}]"))?;
                }
                Ok(())
            }
            Self::Termination => Ok(()),
        }
    }
}

/// Independently micro-verifiable formal certificate for a [`NondetIts`] query.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "engine", rename_all = "snake_case")]
pub enum ItsCert {
    /// Universal octagonal invariant (`±x_i ± x_j <= c`, `±x_i <= c`).
    Octagon { ineqs: Vec<ItsLinIneq> },
    /// Universal affine hyperplane / polyhedron invariant (`a^T x == c` and `a^T x <= c`).
    FarkasPolyhedron {
        #[serde(default)]
        equalities: Vec<ItsLinIneq>,
        #[serde(default)]
        ineqs: Vec<ItsLinIneq>,
    },
    /// Exact linear congruence invariant (`a^T x ≡ r (mod m)`) plus optional linear bounds.
    ModularInvariant {
        congruences: Vec<ItsModGuard>,
        #[serde(default)]
        ineqs: Vec<ItsLinIneq>,
    },
    /// Exact linear ranking function `R(x) = w^T x + c` with supporting inductive invariant.
    RankingTermination {
        ranking: ItsLinExpr,
        lower_bound: i64,
        #[serde(default)]
        inv_equalities: Vec<ItsLinIneq>,
        #[serde(default)]
        inv_ineqs: Vec<ItsLinIneq>,
        #[serde(default)]
        inv_mods: Vec<ItsModGuard>,
    },
    /// Exact finite-step guard-disabling termination (post-state disables all guards).
    FiniteStepTermination {
        max_steps: usize,
        #[serde(default)]
        inv_ineqs: Vec<ItsLinIneq>,
        #[serde(default)]
        witness_notes: Vec<String>,
    },
}

/// One step in a concrete counterexample execution trace.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ItsTraceStep {
    pub rule_index: usize,
    pub rule_name: String,
    pub state: Vec<i64>,
}

/// Exact verification verdict returned by [`verify_its`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum ItsVerdict {
    Safe {
        cert: ItsCert,
    },
    Terminating {
        cert: ItsCert,
    },
    Counterexample {
        initial_state: Vec<i64>,
        steps: Vec<ItsTraceStep>,
    },
    Unknown {
        reason: String,
    },
}

/// Self-contained JSON-serializable input specification for [`verify_its_report`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ItsSpec {
    pub vars: Vec<String>,
    #[serde(default)]
    pub init: ItsConjunction,
    pub rules: Vec<ItsRule>,
    pub query: ItsSafetyQuery,
}

/// Concrete counterexample trace payload inside [`ItsReport`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ItsCounterexample {
    pub initial_state: Vec<i64>,
    pub steps: Vec<ItsTraceStep>,
}

/// Canonical report returned identically across Rust, FFI, PyO3, and MCP.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ItsReport {
    pub status: String,
    pub verdict: ItsVerdict,
    pub certificate: Option<ItsCert>,
    pub counterexample: Option<ItsCounterexample>,
    pub reason: Option<String>,
    pub smt2: Option<String>,
    pub lean4: Option<String>,
}

/// Validate an [`ItsSpec`], run [`verify_its`], and optionally export SMT-LIB2 / Lean 4 proofs.
pub fn verify_its_report(
    spec: &ItsSpec,
    emit_smt2: bool,
    emit_lean4: bool,
) -> Result<ItsReport, String> {
    let its = NondetIts {
        vars: spec.vars.clone(),
        init: spec.init.clone(),
        rules: spec.rules.clone(),
    };
    its.validate()?;
    spec.query.validate(its.dim())?;

    let verdict = verify_its(&its, &spec.query);
    let (status, certificate, counterexample, reason, smt2, lean4) = match &verdict {
        ItsVerdict::Safe { cert } => (
            "safe".to_owned(),
            Some(cert.clone()),
            None,
            None,
            emit_smt2.then(|| export_its_smt2(&its, &spec.query, cert)),
            emit_lean4.then(|| export_its_lean4(&its, &spec.query, cert)),
        ),
        ItsVerdict::Terminating { cert } => (
            "terminating".to_owned(),
            Some(cert.clone()),
            None,
            None,
            emit_smt2.then(|| export_its_smt2(&its, &spec.query, cert)),
            emit_lean4.then(|| export_its_lean4(&its, &spec.query, cert)),
        ),
        ItsVerdict::Counterexample {
            initial_state,
            steps,
        } => (
            "counterexample".to_owned(),
            None,
            Some(ItsCounterexample {
                initial_state: initial_state.clone(),
                steps: steps.clone(),
            }),
            None,
            None,
            None,
        ),
        ItsVerdict::Unknown { reason } => (
            "unknown".to_owned(),
            None,
            None,
            Some(reason.clone()),
            None,
            None,
        ),
    };

    Ok(ItsReport {
        status,
        verdict,
        certificate,
        counterexample,
        reason,
        smt2,
        lean4,
    })
}
