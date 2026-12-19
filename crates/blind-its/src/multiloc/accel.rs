//! SCC-local active variable projection and exact symbolic self-loop acceleration
//! using pure-`LIA` [`ItsDivWitness`] (Wave 4 Upgrade D).
//!
//! Strictly zero-float (`i64`/`i128` exact arithmetic), `wasm32`-clean.

use crate::solver::is_unsat;
use crate::{ItsConjunction, ItsDivWitness, ItsLinExpr, ItsLinIneq, ItsModGuard};

use super::{MultiLocIts, MultiLocRule};

/// Return sorted indices of variables actively read, written, or constrained by `rules`,
/// `extra_ineqs`, and `extra_mods`.
pub(crate) fn active_vars_for_rules(
    n: usize,
    rules: &[&MultiLocRule],
    extra_ineqs: &[ItsLinIneq],
    extra_mods: &[ItsModGuard],
) -> Vec<usize> {
    let mut active = vec![false; n];
    let mark_coeffs = |cs: &[i64], act: &mut [bool]| {
        for (i, &c) in cs.iter().take(n).enumerate() {
            if c != 0 {
                act[i] = true;
            }
        }
    };
    for iq in extra_ineqs {
        mark_coeffs(&iq.coeffs, &mut active);
    }
    for mg in extra_mods {
        mark_coeffs(&mg.coeffs, &mut active);
    }
    for &rule in rules {
        for iq in &rule.guard.ineqs {
            mark_coeffs(&iq.coeffs, &mut active);
        }
        for mg in rule.all_mods() {
            mark_coeffs(&mg.coeffs, &mut active);
        }
        for dw in &rule.div_witnesses {
            mark_coeffs(&dw.expr.coeffs, &mut active);
        }
        for (v, upd) in rule.update.iter().enumerate() {
            let is_id = upd.constant == 0
                && upd
                    .coeffs
                    .iter()
                    .enumerate()
                    .all(|(j, &c)| if j == v { c == 1 } else { c == 0 });
            if !is_id {
                active[v] = true;
                mark_coeffs(&upd.coeffs, &mut active);
            }
        }
    }
    (0..n).filter(|&i| active[i]).collect()
}

/// Close `active` under any constraints in `conj` that couple an active variable with an
/// inactive variable, so projecting `conj` onto `active` loses zero information about `active`.
pub(crate) fn close_active_vars_with_conj(
    n: usize,
    active: &mut Vec<usize>,
    conj: &ItsConjunction,
) {
    let mut flags = vec![false; n];
    for &v in active.iter() {
        if v < n {
            flags[v] = true;
        }
    }
    loop {
        let mut changed = false;
        for iq in &conj.ineqs {
            let touches_act = iq
                .coeffs
                .iter()
                .take(n)
                .enumerate()
                .any(|(i, &c)| c != 0 && flags[i]);
            if touches_act {
                for (i, &c) in iq.coeffs.iter().take(n).enumerate() {
                    if c != 0 && !flags[i] {
                        flags[i] = true;
                        changed = true;
                    }
                }
            }
        }
        for mg in &conj.mods {
            let touches_act = mg
                .coeffs
                .iter()
                .take(n)
                .enumerate()
                .any(|(i, &c)| c != 0 && flags[i]);
            if touches_act {
                for (i, &c) in mg.coeffs.iter().take(n).enumerate() {
                    if c != 0 && !flags[i] {
                        flags[i] = true;
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    *active = (0..n).filter(|&i| flags[i]).collect();
}

/// Build octagonal forms `±e_v` and `±e_u ± e_v` (`u < v`) restricted to `active` variables,
/// embedded directly in `Z^n`.
pub(crate) fn projected_octagonal_forms(n: usize, active: &[usize]) -> Vec<Vec<i64>> {
    let m = active.len();
    let mut forms = Vec::with_capacity(2 * m + 2 * m * m.saturating_sub(1));
    for &i in active {
        for s in [1i64, -1] {
            let mut v = vec![0i64; n];
            v[i] = s;
            forms.push(v);
        }
    }
    for (ai, &i) in active.iter().enumerate() {
        for &j in active.iter().skip(ai + 1) {
            for si in [1i64, -1] {
                for sj in [1i64, -1] {
                    let mut v = vec![0i64; n];
                    v[i] = si;
                    v[j] = sj;
                    forms.push(v);
                }
            }
        }
    }
    forms
}

/// Lift a linear expression over `active` variables (length `active.len()`) back to `Z^n`.
pub(crate) fn lift_expr_from_active(n: usize, active: &[usize], expr: &ItsLinExpr) -> ItsLinExpr {
    let mut coeffs = vec![0i64; n];
    for (&orig, &c) in active.iter().zip(expr.coeffs.iter()) {
        coeffs[orig] = c;
    }
    ItsLinExpr::new(coeffs, expr.constant)
}

/// Project a linear inequality over `Z^n` onto `active` if it only mentions `active` vars.
pub(crate) fn project_ineq_to_active(
    n: usize,
    active: &[usize],
    iq: &ItsLinIneq,
) -> Option<ItsLinIneq> {
    let mut is_act = vec![false; n];
    for &v in active {
        is_act[v] = true;
    }
    for (i, &c) in iq.coeffs.iter().take(n).enumerate() {
        if c != 0 && !is_act[i] {
            return None;
        }
    }
    let coeffs: Vec<i64> = active.iter().map(|&v| iq.coeffs[v]).collect();
    Some(ItsLinIneq::new(coeffs, iq.rhs))
}

/// Project a modular guard over `Z^n` onto `active` if it only mentions `active` vars.
pub(crate) fn project_mod_to_active(
    n: usize,
    active: &[usize],
    mg: &ItsModGuard,
) -> Option<ItsModGuard> {
    let mut is_act = vec![false; n];
    for &v in active {
        is_act[v] = true;
    }
    for (i, &c) in mg.coeffs.iter().take(n).enumerate() {
        if c != 0 && !is_act[i] {
            return None;
        }
    }
    let coeffs: Vec<i64> = active.iter().map(|&v| mg.coeffs[v]).collect();
    Some(ItsModGuard {
        coeffs,
        modulus: mg.modulus,
        residue: mg.residue,
    })
}

/// Project a conjunction over `Z^n` onto `active`, keeping all constraints supported on `active`.
pub(crate) fn project_conj_to_active(
    n: usize,
    active: &[usize],
    conj: &ItsConjunction,
) -> ItsConjunction {
    ItsConjunction {
        ineqs: conj
            .ineqs
            .iter()
            .filter_map(|iq| project_ineq_to_active(n, active, iq))
            .collect(),
        mods: conj
            .mods
            .iter()
            .filter_map(|mg| project_mod_to_active(n, active, mg))
            .collect(),
    }
}

/// Project a [`MultiLocRule`] onto `active` variables (keeping its `div_witnesses` projected).
pub(crate) fn project_rule_to_active(
    n: usize,
    active: &[usize],
    rule: &MultiLocRule,
) -> Option<MultiLocRule> {
    let m = active.len();
    let k = rule.div_witnesses.len();
    let mut is_act = vec![false; n];
    for &v in active {
        is_act[v] = true;
    }
    let mut div_witnesses = Vec::with_capacity(k);
    for dw in &rule.div_witnesses {
        for (i, &c) in dw.expr.coeffs.iter().enumerate() {
            if c != 0 && !is_act[i] {
                return None;
            }
        }
        let coeffs: Vec<i64> = active.iter().map(|&v| dw.expr.coeffs[v]).collect();
        div_witnesses.push(ItsDivWitness {
            divisor: dw.divisor,
            expr: ItsLinExpr::new(coeffs, dw.expr.constant),
            remainder: dw.remainder,
        });
    }
    let mut update = Vec::with_capacity(m);
    for &v in active {
        let upd = &rule.update[v];
        for (i, &c) in upd.coeffs.iter().take(n).enumerate() {
            if c != 0 && !is_act[i] {
                return None;
            }
        }
        let mut coeffs = Vec::with_capacity(m + k);
        for &a in active {
            coeffs.push(upd.coeffs[a]);
        }
        for j in 0..k {
            coeffs.push(upd.coeffs[n + j]);
        }
        update.push(ItsLinExpr::new(coeffs, upd.constant));
    }
    Some(MultiLocRule {
        name: rule.name.clone(),
        from_loc: rule.from_loc,
        to_loc: rule.to_loc,
        guard: project_conj_to_active(n, active, &rule.guard),
        mod_guards: rule
            .mod_guards
            .iter()
            .filter_map(|mg| project_mod_to_active(n, active, mg))
            .collect(),
        update,
        div_witnesses,
    })
}

const MAX_ACCEL_SLOPE: i64 = 16;

/// Exact symbolic self-loop acceleration using pure-`LIA` [`ItsDivWitness`].
///
/// For any constant-delta self-loop `r: loc -> loc` (`x' = x + d`, `d != 0`, no modular guards or
/// existing div witnesses) that:
/// 1. is mutually exclusive with every other outgoing rule from `loc` (`r.guard ∧ other.guard` UNSAT),
/// 2. has a unique strictly approaching guard inequality `a · x <= b` with positive slope `s = a · d`
///    (`1 <= s <= 16`) while all other guard inequalities satisfy `a_m · d <= 0` (preserved by `r`),
///
/// replaces `r` with exact transitive-closure transition(s) executing all `t = floor((b - a·x)/s) + 1`
/// iterations in one step:
/// - when `s == 1`: single exact affine transition `x' = x + d * (b + 1 - a·x)`,
/// - when `2 <= s <= 16`: `s` exact [`ItsDivWitness`] transitions (`rem = 0..s`) with
///   `s * q = (b - a·x) - rem` and `x' = x + d * q + d`.
///
/// Any self-loop not meeting these exact criteria is preserved unchanged.
#[must_use]
pub fn accelerate_self_loops(spec: &MultiLocIts) -> MultiLocIts {
    if spec.validate().is_err() {
        return spec.clone();
    }
    let n = spec.num_vars;
    let mut out_rules: Vec<MultiLocRule> = Vec::with_capacity(spec.rules.len());

    for (rj, rule) in spec.rules.iter().enumerate() {
        if let Some(accel) = try_accelerate_rule(spec, rj, rule, n) {
            out_rules.extend(accel);
        } else {
            out_rules.push(rule.clone());
        }
    }

    MultiLocIts {
        num_locs: spec.num_locs,
        num_vars: spec.num_vars,
        init_loc: spec.init_loc,
        init_constraints: spec.init_constraints.clone(),
        rules: out_rules,
    }
}

fn try_accelerate_rule(
    spec: &MultiLocIts,
    rj: usize,
    rule: &MultiLocRule,
    n: usize,
) -> Option<Vec<MultiLocRule>> {
    if rule.from_loc != rule.to_loc || !rule.div_witnesses.is_empty() || !rule.all_mods().is_empty()
    {
        return None;
    }

    // Must be a pure constant-delta update: x'_i = x_i + d_i with some d_i != 0.
    let mut deltas = Vec::with_capacity(n);
    for (i, expr) in rule.update.iter().enumerate() {
        let is_id = expr
            .coeffs
            .iter()
            .enumerate()
            .all(|(j, &c)| if i == j { c == 1 } else { c == 0 });
        if !is_id {
            return None;
        }
        deltas.push(expr.constant);
    }
    if deltas.iter().all(|&d| d == 0) {
        return None;
    }

    // Must be mutually exclusive with all other outgoing rules from `rule.from_loc`.
    for (oi, other) in spec.rules.iter().enumerate() {
        if oi == rj || other.from_loc != rule.from_loc {
            continue;
        }
        let mut both_ineqs = rule.guard.ineqs.clone();
        both_ineqs.extend(other.guard.ineqs.iter().cloned());
        let both_mods = other.all_mods();
        if !is_unsat(n, &[], &both_ineqs, &both_mods) {
            return None;
        }
    }

    // Identify unique approaching guard inequality `a · x <= b` with slope `s = a · d > 0`,
    // while every other guard inequality satisfies `a_m · d <= 0`.
    let mut approaching: Option<(usize, i64)> = None;
    for (gi, iq) in rule.guard.ineqs.iter().enumerate() {
        let mut slope = 0i128;
        for (&a, &d) in iq.coeffs.iter().zip(deltas.iter()) {
            slope = slope.checked_add(i128::from(a).checked_mul(i128::from(d))?)?;
        }
        if slope > 0 {
            if approaching.is_some() || slope > i128::from(MAX_ACCEL_SLOPE) {
                return None;
            }
            approaching = Some((gi, i64::try_from(slope).ok()?));
        }
    }
    let (gi, slope) = approaching?;
    let iq = &rule.guard.ineqs[gi];

    // gap(x) = b - a · x >= 0 whenever guard holds.
    let gap_coeffs: Option<Vec<i64>> = iq.coeffs.iter().map(|&a| a.checked_neg()).collect();
    let gap_expr = ItsLinExpr::new(gap_coeffs?, iq.rhs);

    if slope == 1 {
        // Exact affine acceleration: t = gap(x) + 1 = (b + 1) - a · x.
        // x'_i = x_i + d_i * ((b + 1) - a · x).
        let b_plus_1 = iq.rhs.checked_add(1)?;
        let mut update = Vec::with_capacity(n);
        for (i, &d) in deltas.iter().enumerate() {
            let mut coeffs = vec![0i64; n];
            coeffs[i] = 1;
            for (j, &gc) in gap_expr.coeffs.iter().enumerate() {
                let term = d.checked_mul(gc)?;
                coeffs[j] = coeffs[j].checked_add(term)?;
            }
            let constant = d.checked_mul(b_plus_1)?;
            update.push(ItsLinExpr::new(coeffs, constant));
        }
        let name = if rule.name.is_empty() {
            format!("rule_{rj}_accel")
        } else {
            format!("{}_accel", rule.name)
        };
        return Some(vec![MultiLocRule {
            name,
            from_loc: rule.from_loc,
            to_loc: rule.to_loc,
            guard: rule.guard.clone(),
            mod_guards: Vec::new(),
            update,
            div_witnesses: Vec::new(),
        }]);
    }

    // Exact pure-LIA ItsDivWitness acceleration for `2 <= slope <= 16`:
    // For each `rem in 0..slope`: `slope * q0 = gap(x) - rem`, `x'_i = x_i + d_i * q0 + d_i`.
    let mut accel_rules = Vec::with_capacity(slope as usize);
    for rem in 0..slope {
        let dw = ItsDivWitness {
            divisor: slope,
            expr: gap_expr.clone(),
            remainder: rem,
        };
        let mut update = Vec::with_capacity(n);
        for (i, &d) in deltas.iter().enumerate() {
            let mut coeffs = vec![0i64; n + 1];
            coeffs[i] = 1;
            coeffs[n] = d;
            update.push(ItsLinExpr::new(coeffs, d));
        }
        let name = if rule.name.is_empty() {
            format!("rule_{rj}_accel_r{rem}")
        } else {
            format!("{}_accel_r{rem}", rule.name)
        };
        accel_rules.push(MultiLocRule {
            name,
            from_loc: rule.from_loc,
            to_loc: rule.to_loc,
            guard: rule.guard.clone(),
            mod_guards: Vec::new(),
            update,
            div_witnesses: vec![dw],
        });
    }
    Some(accel_rules)
}
