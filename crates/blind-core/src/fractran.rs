//! Thin native FRACTRAN -> `MultiLocIts` frontend & Lean 4.37.0 simulation bridge.
//!
//! 100% powered by `blind-its` (no standalone solver zoo, zero floats, `wasm32`-clean).
//!
//! **CRITICAL SEMANTICS INVARIANT**: Fractions `num / den` are NEVER reduced by
//! `gcd(num, den)`. For example, `4 / 2` requires `x_2 >= 1` and increments `x_2`
//! by `1`; it halts when `x_2 = 0`, unlike `2 / 1` which never halts.

mod export_lean;
pub use export_lean::export_fractran_lean4;

use blind_its::{
    export_multiloc_smt2, verify_multiloc_its, ItsConjunction, ItsLinExpr, ItsLinIneq,
    MultiLocCert, MultiLocIts, MultiLocMode, MultiLocRule, MultiLocSafetyQuery, MultiLocSpec,
    MultiLocVerdict,
};
use serde::{Deserialize, Serialize};

/// Prime-exponent list `(prime, exponent)` for a numerator or denominator.
pub type PrimeExps = Vec<(u64, u32)>;

/// A single FRACTRAN fraction `num / den` stored as raw unreduced prime-exponent
/// vectors (NEVER reduced by `gcd`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FractranFraction {
    pub num_exps: PrimeExps,
    pub den_exps: PrimeExps,
}

impl FractranFraction {
    /// Construct from raw `(num, den)` (`num >= 1`, `den >= 1`) WITHOUT reducing by `gcd`.
    pub fn from_pair(num: u64, den: u64) -> Option<Self> {
        if num == 0 || den == 0 {
            return None;
        }
        Some(Self {
            num_exps: factorize_u64(num),
            den_exps: factorize_u64(den),
        })
    }

    /// Construct directly from prime-exponent pairs (preserves unreduced num/den).
    /// Panics if duplicate prime exponents overflow `u32`.
    pub fn from_exps(num_exps: Vec<(u64, u32)>, den_exps: Vec<(u64, u32)>) -> Self {
        Self::try_from_exps(num_exps, den_exps).expect("FRACTRAN prime exponent overflow in u32")
    }

    /// Fallible constructor from prime-exponent pairs (preserves unreduced num/den).
    /// Returns `None` if duplicate prime exponents overflow `u32`.
    pub fn try_from_exps(num_exps: Vec<(u64, u32)>, den_exps: Vec<(u64, u32)>) -> Option<Self> {
        Some(Self {
            num_exps: try_normalize_exps(num_exps).ok()?,
            den_exps: try_normalize_exps(den_exps).ok()?,
        })
    }
}

/// A FRACTRAN program: priority-ordered list of unreduced fractions.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FractranProgram {
    pub fractions: Vec<FractranFraction>,
}

impl FractranProgram {
    /// Construct from raw `(num, den)` pairs WITHOUT reducing by `gcd`.
    pub fn from_pairs(pairs: &[(u64, u64)]) -> Option<Self> {
        let mut fractions = Vec::with_capacity(pairs.len());
        for &(num, den) in pairs {
            fractions.push(FractranFraction::from_pair(num, den)?);
        }
        Some(Self { fractions })
    }

    pub fn from_exps(fracs: Vec<(PrimeExps, PrimeExps)>) -> Self {
        Self::try_from_exps(fracs).expect("FRACTRAN prime exponent overflow in u32")
    }

    /// Fallible constructor from raw prime-exponent pairs.
    /// Returns `None` if any fraction has duplicate prime exponents overflowing `u32`.
    pub fn try_from_exps(fracs: Vec<(PrimeExps, PrimeExps)>) -> Option<Self> {
        let mut fractions = Vec::with_capacity(fracs.len());
        for (n, d) in fracs {
            fractions.push(FractranFraction::try_from_exps(n, d)?);
        }
        Some(Self { fractions })
    }

    /// Conway's 14-fraction `PRIMEGAME` (never halts from `2^1`).
    pub fn conway_primegame() -> Self {
        Self::from_pairs(&[
            (17, 91),
            (78, 85),
            (19, 51),
            (23, 38),
            (29, 33),
            (77, 29),
            (95, 23),
            (77, 19),
            (1, 17),
            (11, 13),
            (13, 11),
            (15, 14),
            (15, 2),
            (55, 1),
        ])
        .expect("PRIMEGAME fractions are positive")
    }

    /// Conway's 1-fraction `ADDER` (`[3/2]`, terminates for all `2^a * 3^b`).
    pub fn conway_adder() -> Self {
        Self::from_pairs(&[(3, 2)]).expect("ADDER fraction is positive")
    }

    /// Conway's 6-fraction `MULT` (terminates for all `2^a * 3^b`, computing `5^(a*b)`).
    pub fn conway_mult() -> Self {
        Self::from_pairs(&[(455, 33), (11, 13), (1, 11), (3, 7), (11, 2), (1, 3)])
            .expect("MULT fractions are positive")
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ExpBound {
    Exact(i64),
    AtLeast(i64),
}

/// Initial prime-exponent specification (unlisted primes default to `Exact(0)`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FractranInit {
    pub bounds: Vec<(u64, ExpBound)>,
}

impl FractranInit {
    pub fn from_nat(n: u64) -> Option<Self> {
        (n > 0).then(|| Self {
            bounds: factorize_u64(n)
                .into_iter()
                .map(|(p, e)| (p, ExpBound::Exact(i64::from(e))))
                .collect(),
        })
    }

    pub fn from_exact(exps: &[(u64, i64)]) -> Self {
        Self {
            bounds: exps
                .iter()
                .map(|&(p, v)| (p, ExpBound::Exact(v.max(0))))
                .collect(),
        }
    }

    pub fn symbolic_nonneg(free_primes: &[u64]) -> Self {
        Self {
            bounds: free_primes
                .iter()
                .map(|&p| (p, ExpBound::AtLeast(0)))
                .collect(),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum FractranVerdict {
    NeverHalts,
    Terminates,
    Unknown,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FractranLowering {
    pub primes: Vec<u64>,
    pub state_prime_indices: Vec<usize>,
    pub init_phase: usize,
    pub halt_loc: usize,
    pub phases: Vec<PhaseLayout>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PhaseLayout {
    pub entry_loc: usize,
    pub nodes: Vec<PhaseNode>,
    pub ends_unconditional: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PhaseNode {
    pub loc: usize,
    pub frac_idx: usize,
    pub fire_rule_idx: usize,
    pub fire_target_phase: usize,
    pub fall_rules: Vec<(usize, i64, usize)>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FractranAnalysis {
    pub verdict: FractranVerdict,
    pub spec: MultiLocSpec,
    pub lowering: FractranLowering,
    pub cert: Option<MultiLocCert>,
    pub smt2: Option<String>,
    pub lean4: Option<String>,
}

// =========================================================================
// Factorization, Dense Table & At-Most-1-Hot State-Prime Detector
// =========================================================================

fn factorize_u64(mut n: u64) -> Vec<(u64, u32)> {
    let mut out = Vec::new();
    let mut d: u64 = 2;
    while d <= n / d {
        if n.is_multiple_of(d) {
            let mut cnt = 0u32;
            while n.is_multiple_of(d) {
                n /= d;
                cnt += 1;
            }
            out.push((d, cnt));
        }
        d = if d == 2 { 3 } else { d + 2 };
    }
    if n > 1 {
        out.push((n, 1));
    }
    out
}

fn try_normalize_exps(mut exps: Vec<(u64, u32)>) -> Result<Vec<(u64, u32)>, &'static str> {
    exps.retain(|&(_, e)| e > 0);
    exps.sort_unstable_by_key(|&(p, _)| p);
    let mut merged: Vec<(u64, u32)> = Vec::with_capacity(exps.len());
    for (p, e) in exps {
        if let Some(last) = merged.last_mut().filter(|l| l.0 == p) {
            last.1 = last
                .1
                .checked_add(e)
                .ok_or("FRACTRAN prime exponent overflow in u32")?;
        } else {
            merged.push((p, e));
        }
    }
    Ok(merged)
}

struct DenseProgram {
    primes: Vec<u64>,
    num: Vec<Vec<i64>>,
    den: Vec<Vec<i64>>,
    init: Vec<ExpBound>,
}

fn build_dense(prog: &FractranProgram, init: &FractranInit) -> DenseProgram {
    let mut primes: Vec<u64> = Vec::new();
    for f in &prog.fractions {
        primes.extend(f.num_exps.iter().map(|&(p, _)| p));
        primes.extend(f.den_exps.iter().map(|&(p, _)| p));
    }
    primes.extend(init.bounds.iter().map(|&(p, _)| p));
    primes.sort_unstable();
    primes.dedup();
    if primes.is_empty() {
        primes.push(2);
    }
    let n = primes.len();
    let idx_of = |p: u64| primes.binary_search(&p).expect("prime collected");
    let mut num = Vec::with_capacity(prog.fractions.len());
    let mut den = Vec::with_capacity(prog.fractions.len());
    for f in &prog.fractions {
        let (mut nv, mut dv) = (vec![0i64; n], vec![0i64; n]);
        for &(p, e) in &f.num_exps {
            nv[idx_of(p)] = i64::from(e);
        }
        for &(p, e) in &f.den_exps {
            dv[idx_of(p)] = i64::from(e);
        }
        num.push(nv);
        den.push(dv);
    }
    let mut init_vec = vec![ExpBound::Exact(0); n];
    for &(p, b) in &init.bounds {
        init_vec[idx_of(p)] = b;
    }
    DenseProgram {
        primes,
        num,
        den,
        init: init_vec,
    }
}

fn phase_of_state_vals(vals: &[i64]) -> Option<usize> {
    let mut active = None;
    for (idx, &v) in vals.iter().enumerate() {
        if !(0..=1).contains(&v) || (v == 1 && active.replace(idx).is_some()) {
            return None;
        }
    }
    Some(active.map_or(0, |k| k + 1))
}

fn compute_phase_fracs(
    dense: &DenseProgram,
    subset: &[usize],
    in_subset: &[bool],
    ph: usize,
) -> Option<(Vec<(usize, usize)>, bool)> {
    let k = subset.len();
    let n = dense.primes.len();
    let mut cur = vec![0i64; k];
    if ph > 0 {
        cur[ph - 1] = 1;
    }
    let mut fracs = Vec::new();
    let mut ends_uncond = false;
    for fi in 0..dense.num.len() {
        if !subset
            .iter()
            .enumerate()
            .all(|(si, &v)| cur[si] >= dense.den[fi][v])
        {
            continue;
        }
        let target_ph = if k == 0 {
            0
        } else {
            let post: Vec<i64> = subset
                .iter()
                .enumerate()
                .map(|(si, &v)| cur[si] - dense.den[fi][v] + dense.num[fi][v])
                .collect();
            phase_of_state_vals(&post)?
        };
        fracs.push((fi, target_ph));
        if !(0..n).any(|v| !in_subset[v] && dense.den[fi][v] > 0) {
            ends_uncond = true;
            break;
        }
    }
    Some((fracs, ends_uncond))
}

fn is_valid_state_prime_subset(dense: &DenseProgram, subset: &[usize]) -> bool {
    let k = subset.len();
    if k == 0 {
        return false;
    }
    let mut init_vals = Vec::with_capacity(k);
    for &v in subset {
        match dense.init[v] {
            ExpBound::Exact(val @ (0 | 1)) => init_vals.push(val),
            _ => return false,
        }
    }
    let Some(init_phase) = phase_of_state_vals(&init_vals) else {
        return false;
    };
    let mut in_subset = vec![false; dense.primes.len()];
    for &v in subset {
        in_subset[v] = true;
    }
    if (0..dense.num.len()).any(|fi| {
        subset
            .iter()
            .any(|&v| dense.den[fi][v] > 1 || dense.num[fi][v] > 1)
    }) {
        return false;
    }
    let mut reachable = vec![false; k + 1];
    let mut stack = vec![init_phase];
    reachable[init_phase] = true;
    while let Some(ph) = stack.pop() {
        let Some((fracs, _)) = compute_phase_fracs(dense, subset, &in_subset, ph) else {
            return false;
        };
        for (_, next_ph) in fracs {
            if !reachable[next_ph] {
                reachable[next_ph] = true;
                stack.push(next_ph);
            }
        }
    }
    (1..=k).all(|ph| reachable[ph])
}

fn detect_at_most_one_hot_primes(dense: &DenseProgram) -> Vec<usize> {
    let cands: Vec<usize> = (0..dense.primes.len())
        .filter(|&v| {
            matches!(dense.init[v], ExpBound::Exact(0 | 1))
                && (0..dense.num.len()).all(|fi| dense.den[fi][v] <= 1 && dense.num[fi][v] <= 1)
                && (0..dense.num.len()).any(|fi| dense.den[fi][v] == 1)
                && (0..dense.num.len()).any(|fi| dense.num[fi][v] == 1)
        })
        .collect();
    fn search(
        dense: &DenseProgram,
        cands: &[usize],
        start: usize,
        k: usize,
        cur: &mut Vec<usize>,
    ) -> bool {
        if cur.len() == k {
            return is_valid_state_prime_subset(dense, cur);
        }
        let rem = k - cur.len();
        if start + rem > cands.len() {
            return false;
        }
        for i in start..=(cands.len() - rem) {
            cur.push(cands[i]);
            if search(dense, cands, i + 1, k, cur) {
                return true;
            }
            cur.pop();
        }
        false
    }
    for k in (1..=cands.len().min(4)).rev() {
        let mut cur = Vec::with_capacity(k);
        if search(dense, &cands, 0, k, &mut cur) {
            return cur;
        }
    }
    Vec::new()
}

// =========================================================================
// Translation: FRACTRAN -> MultiLocIts & Unified Analyzer
// =========================================================================

fn conj_from_ineqs(ineqs: Vec<ItsLinIneq>) -> ItsConjunction {
    ItsConjunction {
        ineqs,
        mods: Vec::new(),
    }
}

/// Lower a FRACTRAN program and initial constraint set to a [`MultiLocSpec`]
/// plus exact lowering metadata.
pub fn fractran_to_multiloc_its(
    prog: &FractranProgram,
    init: &FractranInit,
    split_state_primes: bool,
    termination_mode: bool,
) -> (MultiLocSpec, FractranLowering) {
    let dense = build_dense(prog, init);
    let n = dense.primes.len();
    let state_primes = if split_state_primes {
        detect_at_most_one_hot_primes(&dense)
    } else {
        Vec::new()
    };
    let k = state_primes.len();
    let mut in_state = vec![false; n];
    for &v in &state_primes {
        in_state[v] = true;
    }

    let init_phase = if k == 0 {
        0
    } else {
        let vals: Vec<i64> = state_primes
            .iter()
            .map(|&v| match dense.init[v] {
                ExpBound::Exact(x) => x,
                ExpBound::AtLeast(_) => 0,
            })
            .collect();
        phase_of_state_vals(&vals).unwrap_or(0)
    };

    let num_phases = k + 1;
    let mut phase_frac_lists = Vec::with_capacity(num_phases);
    let mut next_loc = 0usize;
    let mut phase_entries = vec![0usize; num_phases];
    for (ph, entry) in phase_entries.iter_mut().enumerate().take(num_phases) {
        let (fracs, ends_uncond) =
            compute_phase_fracs(&dense, &state_primes, &in_state, ph).expect("valid phase");
        if !fracs.is_empty() {
            *entry = next_loc;
            next_loc += fracs.len();
        }
        phase_frac_lists.push((fracs, ends_uncond));
    }
    let halt_loc = next_loc;
    for (ph, (fracs, _)) in phase_frac_lists.iter().enumerate() {
        if fracs.is_empty() {
            phase_entries[ph] = halt_loc;
        }
    }

    let id_upd: Vec<ItsLinExpr> = (0..n).map(|i| ItsLinExpr::var(n, i)).collect();
    let mut rules = Vec::new();
    let mut phases = Vec::with_capacity(num_phases);
    let mut cur_loc = 0usize;

    for (ph, (fracs, ends_uncond)) in phase_frac_lists.into_iter().enumerate() {
        let entry_loc = phase_entries[ph];
        let len = fracs.len();
        let mut nodes = Vec::with_capacity(len);
        for (pos, (fi, target_ph)) in fracs.into_iter().enumerate() {
            let loc = cur_loc;
            cur_loc += 1;
            let guard = conj_from_ineqs(
                dense.den[fi]
                    .iter()
                    .enumerate()
                    .filter(|&(_, &d)| d > 0)
                    .map(|(v, &d)| {
                        let mut c = vec![0i64; n];
                        c[v] = -1;
                        ItsLinIneq::new(c, -d)
                    })
                    .collect(),
            );
            let update: Vec<ItsLinExpr> = (0..n)
                .map(|i| {
                    let mut c = vec![0i64; n];
                    c[i] = 1;
                    ItsLinExpr::new(c, dense.num[fi][i] - dense.den[fi][i])
                })
                .collect();
            let fire_rule_idx = rules.len();
            rules.push(MultiLocRule {
                name: format!("p{ph}_f{fi}_fire"),
                from_loc: loc,
                to_loc: phase_entries[target_ph],
                guard,
                mod_guards: Vec::new(),
                div_witnesses: Vec::new(),
                update,
            });
            let mut fall_rules = Vec::new();
            let fall_target = if pos + 1 < len { loc + 1 } else { halt_loc };
            for v in 0..n {
                if !in_state[v] && dense.den[fi][v] > 0 {
                    let mut c = vec![0i64; n];
                    c[v] = 1;
                    let rj = rules.len();
                    rules.push(MultiLocRule {
                        name: format!("p{ph}_f{fi}_fall_x{v}"),
                        from_loc: loc,
                        to_loc: fall_target,
                        guard: conj_from_ineqs(vec![ItsLinIneq::new(c, dense.den[fi][v] - 1)]),
                        mod_guards: Vec::new(),
                        div_witnesses: Vec::new(),
                        update: id_upd.clone(),
                    });
                    fall_rules.push((v, dense.den[fi][v], rj));
                }
            }
            nodes.push(PhaseNode {
                loc,
                frac_idx: fi,
                fire_rule_idx,
                fire_target_phase: target_ph,
                fall_rules,
            });
        }
        phases.push(PhaseLayout {
            entry_loc,
            nodes,
            ends_unconditional: ends_uncond,
        });
    }

    let mut init_ineqs = Vec::with_capacity(n * 2);
    for (v, &b) in dense.init.iter().enumerate() {
        let mut neg = vec![0i64; n];
        neg[v] = -1;
        match b {
            ExpBound::Exact(val) => {
                init_ineqs.push(ItsLinIneq::new(neg, -val));
                let mut pos = vec![0i64; n];
                pos[v] = 1;
                init_ineqs.push(ItsLinIneq::new(pos, val));
            }
            ExpBound::AtLeast(lb) => init_ineqs.push(ItsLinIneq::new(neg, -lb)),
        }
    }
    let its = MultiLocIts {
        num_locs: halt_loc + 1,
        num_vars: n,
        init_loc: phase_entries[init_phase],
        init_constraints: conj_from_ineqs(init_ineqs),
        rules,
    };
    let mode = if termination_mode {
        MultiLocMode::Termination
    } else {
        MultiLocMode::Safety(MultiLocSafetyQuery {
            bad_loc: halt_loc,
            bad_guard: ItsConjunction::truth(),
            bad_mod_guards: Vec::new(),
        })
    };
    let lowering = FractranLowering {
        primes: dense.primes,
        state_prime_indices: state_primes,
        init_phase,
        halt_loc,
        phases,
    };
    (MultiLocSpec { its, mode }, lowering)
}

fn finish_analysis(
    prog: &FractranProgram,
    verdict: FractranVerdict,
    spec: MultiLocSpec,
    lowering: FractranLowering,
    cert: MultiLocCert,
    emit_lean4: bool,
) -> FractranAnalysis {
    let smt2 = export_multiloc_smt2(&spec, &cert);
    let lean4 = if emit_lean4 {
        export_fractran_lean4(prog, &spec, &lowering, &cert)
    } else {
        None
    };
    FractranAnalysis {
        verdict,
        spec,
        lowering,
        cert: Some(cert),
        smt2,
        lean4,
    }
}

/// Analyze a FRACTRAN program for non-halting (`NeverHalts`) or universal
/// termination (`Terminates`), returning the `MultiLocCert` and optional
/// pure-`LIA` SMT2 and zero-axiom Lean 4.37.0 proof artifacts.
pub fn analyze_fractran(
    prog: &FractranProgram,
    init: &FractranInit,
    emit_lean4: bool,
) -> FractranAnalysis {
    let (spec_safe, lower_safe) = fractran_to_multiloc_its(prog, init, false, false);
    if let MultiLocVerdict::Safe(cert) = verify_multiloc_its(&spec_safe, false, false).verdict {
        return finish_analysis(
            prog,
            FractranVerdict::NeverHalts,
            spec_safe,
            lower_safe,
            cert,
            emit_lean4,
        );
    }
    let (spec_safe_sp, lower_safe_sp) = fractran_to_multiloc_its(prog, init, true, false);
    if !lower_safe_sp.state_prime_indices.is_empty() {
        if let MultiLocVerdict::Safe(cert) =
            verify_multiloc_its(&spec_safe_sp, false, false).verdict
        {
            return finish_analysis(
                prog,
                FractranVerdict::NeverHalts,
                spec_safe_sp,
                lower_safe_sp,
                cert,
                emit_lean4,
            );
        }
    }
    let (spec_term, lower_term) = fractran_to_multiloc_its(prog, init, true, true);
    if let MultiLocVerdict::Terminating(cert) =
        verify_multiloc_its(&spec_term, false, false).verdict
    {
        return finish_analysis(
            prog,
            FractranVerdict::Terminates,
            spec_term,
            lower_term,
            cert,
            emit_lean4,
        );
    }
    if !lower_term.state_prime_indices.is_empty() {
        let (spec_term0, lower_term0) = fractran_to_multiloc_its(prog, init, false, true);
        if let MultiLocVerdict::Terminating(cert) =
            verify_multiloc_its(&spec_term0, false, false).verdict
        {
            return finish_analysis(
                prog,
                FractranVerdict::Terminates,
                spec_term0,
                lower_term0,
                cert,
                emit_lean4,
            );
        }
    }
    FractranAnalysis {
        verdict: FractranVerdict::Unknown,
        spec: spec_safe,
        lowering: lower_safe,
        cert: None,
        smt2: None,
        lean4: None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn try_from_exps_rejects_u32_overflow() {
        assert!(FractranFraction::try_from_exps(vec![(2, u32::MAX), (2, 1)], vec![]).is_none());
        assert!(FractranProgram::try_from_exps(vec![(vec![], vec![(3, u32::MAX), (3, 1)])])
            .is_none());
    }

    #[test]
    #[should_panic(expected = "overflow")]
    fn from_exps_panics_on_u32_overflow_instead_of_saturating() {
        let _ = FractranFraction::from_exps(vec![(2, u32::MAX), (2, 1)], vec![]);
    }

    #[test]
    fn unreduced_fraction_4_over_2_differs_from_reduced_2_over_1() {
        let prog = FractranProgram::from_pairs(&[(4, 2)]).expect("positive fraction");
        assert_eq!(prog.fractions[0].num_exps, vec![(2, 2)]);
        assert_eq!(prog.fractions[0].den_exps, vec![(2, 1)]);
        // Halts immediately on x_2 = 0 (n = 1), whereas reduced 2/1 never halts.
        let halts = analyze_fractran(&prog, &FractranInit::from_exact(&[(2, 0)]), false);
        assert_eq!(halts.verdict, FractranVerdict::Terminates);
        // Never halts on x_2 = 1 (n = 2): 2^1 -> 2^2 -> 2^3 -> ...
        let loops = analyze_fractran(&prog, &FractranInit::from_exact(&[(2, 1)]), false);
        assert_eq!(loops.verdict, FractranVerdict::NeverHalts);
    }
}
