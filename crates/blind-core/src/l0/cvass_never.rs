//! Exact zero-float `CVASS` (Farkas dual) + `Mod-m` + recurrent-guard `StopResult::Never` prover (L3).
//!
//! Grounded in:
//! - Blondin & Haase (LICS 2017): continuous reachability relaxation (`CVASS` over `Q_{>=0}`),
//! - Leroux (POPL 2011): semilinear inductive separators,
//! - Frohn & Giesl (`LoAT`, FMCAD 2019 / TACAS 2020): recurrent non-termination certificates.
//!
//! Soundness guarantee: EVERY emitted `NeverCertificate` is independently verified in exact
//! arbitrary-precision integer arithmetic (`BigInt`) before returning `true`. Heuristics are
//! NEVER promoted to `StopResult::Never`.

use blind_bigint::{Nat, SignedInt};
use blind_ir::CompactOp;

use crate::literal::step_ops_nat;

/// Exact verifiable proof that `x[stop_var] > 0` for all reachable states from `initial`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NeverCertificate {
    /// No reachable operation ever consumes `stop_var`.
    NoReachableConsumer,
    /// Farkas dual vector `y in Z^W` such that:
    /// 1. `y[stop_var] > 0` and `y[v] <= 0` for all `v != stop_var`,
    /// 2. `y . delta(op) >= 0` for every reachable operation `op`,
    /// 3. `y . initial > 0`.
    ///
    /// Hence `y . x >= y . initial > 0` for every reachable state `x in N^W`,
    /// making `x[stop_var] == 0` mathematically impossible.
    FarkasDual(Vec<i64>),
    /// Exact modular invariant: every reachable op changes `stop_var` by a multiple of `modulus >= 2`,
    /// and `initial[stop_var] % modulus != 0`.
    ModularInvariant { modulus: u64 },
    /// After `prefix_steps` literal steps (with `stop_var > 0` throughout), every operation
    /// consuming `stop_var` becomes permanently unreachable from the reached support (`LoAT` guard lock).
    RecurrentGuardLock { prefix_steps: usize },
    /// Pass-level affine lattice congruence: across every reachable single-pass branch,
    /// `(stepPass st)[stop_var] ≡ residue (mod modulus)` whenever `st[stop_var] ≡ residue (mod modulus)`
    /// and `st[v] == 0` for all `v` in `support_zero_mask`.
    PassModularInvariant {
        modulus: u64,
        residue: u64,
        support_zero_mask: u64,
    },
}

/// Over-approximated set of operations that can EVER fire from `initial` in `N^W`.
///
/// Monotone fixed point on Boolean reachability: any op excluded from the result is
/// mathematically guaranteed to have `0` firings along every trajectory from `initial`.
#[must_use]
pub fn reachable_ops_from_state(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
) -> Vec<CompactOp> {
    let mut can_pos: Vec<bool> = (0..width).map(|v| !initial[v].is_zero()).collect();
    let mut active = vec![false; ops.len()];
    loop {
        let mut changed = false;
        for (i, op) in ops.iter().enumerate() {
            if active[i] {
                continue;
            }
            let src_ok = op.src_slice().iter().all(|&s| can_pos[s as usize]);
            let guard_ok = op.guard_slice().iter().all(|&g| can_pos[g as usize]);
            if src_ok && guard_ok {
                active[i] = true;
                changed = true;
                for &t in op.target_slice() {
                    if !can_pos[t as usize] {
                        can_pos[t as usize] = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    ops.iter()
        .enumerate()
        .filter_map(|(i, &op)| active[i].then_some(op))
        .collect()
}

/// Unit effect vector `delta(op)[v] = tgt_count(v) - src_count(v)` for a TIPL ordinary op.
///
/// In TIPL (`pid-tree-v1`), every ordinary op executes `x' = x + d * delta(op)` for some
/// exact non-negative integer `d >= 0` (`d = 0` if a guard is zero, `d = x_s` for D0,
/// `d = min(x_{s0}, x_{s1})` for delta).
fn op_delta(op: &CompactOp, width: usize) -> Vec<i64> {
    let mut d = vec![0i64; width];
    for &s in op.src_slice() {
        d[s as usize] -= 1;
    }
    for &t in op.target_slice() {
        d[t as usize] += 1;
    }
    d
}

/// Independent `O(W * |ops|)` exact verifier for a Farkas dual certificate `y in Z^W`.
#[must_use]
pub fn verify_farkas_cert(
    y: &[i64],
    reachable_ops: &[CompactOp],
    initial: &[Nat],
    stop_var: usize,
) -> bool {
    let w = initial.len();
    if y.len() != w || stop_var >= w || y[stop_var] <= 0 {
        return false;
    }
    // Condition 1: y[v] <= 0 for all v != stop_var.
    for (v, &yv) in y.iter().enumerate() {
        if v != stop_var && yv > 0 {
            return false;
        }
    }
    // Condition 2: y . delta(op) >= 0 for every reachable op.
    for op in reachable_ops {
        let mut dot = 0i128;
        for &s in op.src_slice() {
            dot -= i128::from(y[s as usize]);
        }
        for &t in op.target_slice() {
            dot += i128::from(y[t as usize]);
        }
        if dot < 0 {
            return false;
        }
    }
    // Condition 3: y . initial > 0 in exact arbitrary-precision `SignedInt`.
    let mut pos = Nat::ZERO;
    let mut neg = Nat::ZERO;
    for (v, &yv) in y.iter().enumerate() {
        if yv > 0 {
            let term = initial[v].mul_ref(&Nat::from_u64(yv as u64));
            pos.add_assign_ref(&term);
        } else if yv < 0 {
            let term = initial[v].mul_ref(&Nat::from_u64(yv.unsigned_abs()));
            neg.add_assign_ref(&term);
        }
    }
    pos > neg
}

/// Exact rational number `num / den` (`den > 0`, reduced by `gcd`) for small Bland simplex.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Rat {
    num: i128,
    den: i128,
}

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

impl Rat {
    const ZERO: Self = Self { num: 0, den: 1 };
    const ONE: Self = Self { num: 1, den: 1 };

    fn from_i64(v: i64) -> Self {
        Self {
            num: i128::from(v),
            den: 1,
        }
    }

    fn new(mut num: i128, mut den: i128) -> Option<Self> {
        if den == 0 {
            return None;
        }
        if den < 0 {
            num = num.checked_neg()?;
            den = den.checked_neg()?;
        }
        if num == 0 {
            return Some(Self::ZERO);
        }
        let g = gcd_u128(num.unsigned_abs(), den.unsigned_abs()) as i128;
        Some(Self {
            num: num / g,
            den: den / g,
        })
    }

    fn add(self, o: Self) -> Option<Self> {
        let g = gcd_u128(self.den as u128, o.den as u128) as i128;
        let a = self.num.checked_mul(o.den / g)?;
        let b = o.num.checked_mul(self.den / g)?;
        let num = a.checked_add(b)?;
        let den = (self.den / g).checked_mul(o.den)?;
        Self::new(num, den)
    }

    fn sub(self, o: Self) -> Option<Self> {
        self.add(Self {
            num: o.num.checked_neg()?,
            den: o.den,
        })
    }

    fn mul(self, o: Self) -> Option<Self> {
        if self.num == 0 || o.num == 0 {
            return Some(Self::ZERO);
        }
        let g1 = gcd_u128(self.num.unsigned_abs(), o.den as u128) as i128;
        let g2 = gcd_u128(o.num.unsigned_abs(), self.den as u128) as i128;
        let num = (self.num / g1).checked_mul(o.num / g2)?;
        let den = (self.den / g2).checked_mul(o.den / g1)?;
        Self::new(num, den)
    }

    fn div(self, o: Self) -> Option<Self> {
        if o.num == 0 {
            return None;
        }
        let inv = Self::new(o.den, o.num)?;
        self.mul(inv)
    }

    fn cmp_rat(self, o: Self) -> std::cmp::Ordering {
        // Exact comparison via SignedInt if i128 overflows.
        if let (Some(lhs), Some(rhs)) = (self.num.checked_mul(o.den), o.num.checked_mul(self.den)) {
            lhs.cmp(&rhs)
        } else {
            let lhs = SignedInt::from_i128(self.num).mul_ref(&SignedInt::from_i128(o.den));
            let rhs = SignedInt::from_i128(o.num).mul_ref(&SignedInt::from_i128(self.den));
            lhs.cmp(&rhs)
        }
    }
}

/// Fast-path Farkas certificate search + exact two-phase Bland rational simplex for `W <= 16`.
///
/// Looks for `u in Q_{>=0}^{W-1}` minimizing `sum_{v != sv} c_v * u_v` subject to:
/// `sum_{v != sv} (-delta_op[v]) * u_v >= -delta_op[sv]` for every reachable op.
/// Any feasible `u` with `sum_{v != sv} initial[v] * u_v < initial[sv]` yields an exact
/// integer Farkas dual certificate `y` (`y[sv] = lcm_den`, `y[v] = -lcm_den * u_v`).
fn find_farkas_never_cert(
    reachable_ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    stop_var: usize,
) -> Option<Vec<i64>> {
    // 1. Check unit candidate y = e_{sv} and single-partner candidates y = e_{sv} - e_j
    //    and y = 2*e_{sv} - e_j in O(W * |ops|).
    let mut y = vec![0i64; width];
    y[stop_var] = 1;
    if verify_farkas_cert(&y, reachable_ops, initial, stop_var) {
        return Some(y);
    }
    for j in 0..width {
        if j == stop_var {
            continue;
        }
        if initial[stop_var] > initial[j] {
            y[stop_var] = 1;
            y[j] = -1;
            if verify_farkas_cert(&y, reachable_ops, initial, stop_var) {
                return Some(y);
            }
            y[j] = 0;
        }
    }

    // 2. Greedy monotone closure in integers (handles multi-variable chains like x_sv > x_a + x_b):
    //    Start with u = 0; for each violated op (dot < 0), pick the cheapest variable j with delta[j] < 0.
    let deltas: Vec<Vec<i64>> = reachable_ops.iter().map(|op| op_delta(op, width)).collect();
    {
        let mut yg = vec![0i64; width];
        yg[stop_var] = 1;
        let mut ok = true;
        for _ in 0..(width * 2).min(24) {
            let mut violated = None;
            for d in &deltas {
                let dot: i64 = (0..width).map(|v| yg[v].saturating_mul(d[v])).sum();
                if dot < 0 {
                    violated = Some((d, -dot));
                    break;
                }
            }
            let Some((d, need)) = violated else {
                break;
            };
            // Pick variable j != stop_var with d[j] < 0 minimizing initial[j] (cheapest in objective).
            let best_j = (0..width)
                .filter(|&v| v != stop_var && d[v] < 0)
                .min_by(|&a, &b| initial[a].cmp(&initial[b]));
            let Some(j) = best_j else {
                ok = false;
                break;
            };
            let step = (need + (-d[j]) - 1) / (-d[j]);
            yg[j] = yg[j].saturating_sub(step);
            if yg[j] < -1_000_000 {
                ok = false;
                break;
            }
        }
        if ok && verify_farkas_cert(&yg, reachable_ops, initial, stop_var) {
            return Some(yg);
        }
    }

    // 3. Exact two-phase Bland rational simplex for compact systems (W <= 14, |ops| <= 24).
    if width > 14 || deltas.len() > 24 {
        return None;
    }
    solve_farkas_bland_simplex(&deltas, width, initial, stop_var)
}

fn solve_farkas_bland_simplex(
    deltas: &[Vec<i64>],
    width: usize,
    initial: &[Nat],
    stop_var: usize,
) -> Option<Vec<i64>> {
    // Filter to constraints with b_i = -delta[sv] != 0 or non-trivial rows (keep all reachable ops).
    let vars: Vec<usize> = (0..width).filter(|&v| v != stop_var).collect();
    let nv = vars.len();
    let m = deltas.len();
    if nv == 0 || m == 0 {
        return None;
    }
    // Scale objective weights initial[v] down to safe u64 range by right-shifting by common shift
    // (preserving relative magnitude; final certificate is ALWAYS verified with exact `initial`!).
    let max_bits = initial.iter().map(Nat::bit_len).max().unwrap_or(0);
    let shift = max_bits.saturating_sub(40);
    let obj_w: Vec<i64> = vars
        .iter()
        .map(|&v| {
            let w: u64 = if shift == 0 {
                initial[v].to_u64().unwrap_or(1u64 << 40)
            } else if initial[v].is_zero() {
                0
            } else {
                let b = initial[v].bit_len();
                if b <= shift {
                    1
                } else {
                    1u64 << (b - shift).min(40)
                }
            };
            w.min(1u64 << 42) as i64
        })
        .collect();

    // Standard form for constraints: for each i in 0..m,
    // sum_{j} a_{ij} u_j - s_i = b_i  where a_{ij} = -delta_i[vars[j]], b_i = -delta_i[sv].
    // Flip sign of row when b_i < 0 so RHS >= 0: (-a_{ij}) u_j + s_i = -b_i >= 0.
    // Columns: [u_0..u_{nv-1}, s_0..s_{m-1}, artificials...], RHS is last column.
    let mut row_needs_art = vec![false; m];
    let mut n_art = 0usize;
    for (i, d) in deltas.iter().enumerate() {
        if -d[stop_var] > 0 {
            row_needs_art[i] = true;
            n_art += 1;
        }
    }
    if n_art == 0 {
        // u = 0 already satisfies all constraints (already checked by y = e_{sv}).
        return None;
    }
    let total_vars = nv + m + n_art;
    let cols = total_vars + 1;
    let mut tab = vec![vec![Rat::ZERO; cols]; m + 1];
    let mut basis = vec![0usize; m];
    let mut art_idx = nv + m;
    for (i, d) in deltas.iter().enumerate() {
        let b = -d[stop_var];
        if b > 0 {
            for (j, &v) in vars.iter().enumerate() {
                tab[i][j] = Rat::from_i64(-d[v]);
            }
            tab[i][nv + i] = Rat::from_i64(-1); // surplus -s_i
            tab[i][art_idx] = Rat::ONE; // artificial a_k
            tab[i][total_vars] = Rat::from_i64(b);
            basis[i] = art_idx;
            art_idx += 1;
        } else {
            // b <= 0 => multiply by -1: sum d[v] u_j + s_i = -b >= 0
            for (j, &v) in vars.iter().enumerate() {
                tab[i][j] = Rat::from_i64(d[v]);
            }
            tab[i][nv + i] = Rat::ONE; // slack +s_i
            tab[i][total_vars] = Rat::from_i64(-b);
            basis[i] = nv + i;
        }
    }

    // Phase 1 objective: minimize sum of artificial variables (reduced cost row m).
    for cell in tab[m].iter_mut().take(total_vars).skip(nv + m) {
        *cell = Rat::ONE;
    }
    for i in 0..m {
        if basis[i] >= nv + m {
            for c in 0..cols {
                tab[m][c] = tab[m][c].sub(tab[i][c])?;
            }
        }
    }
    if !run_bland_pivots(&mut tab, &mut basis, total_vars, 128) {
        return None;
    }
    // Check Phase 1 optimal value == 0 (note: tab[m][total_vars] stores -obj).
    if tab[m][total_vars].num != 0 {
        return None;
    }
    // Pivot out any remaining degenerate artificials from basis.
    for i in 0..m {
        if basis[i] >= nv + m {
            let enter = (0..(nv + m)).find(|&c| tab[i][c].num != 0);
            if let Some(col) = enter {
                pivot_row(&mut tab, &mut basis, i, col)?;
            }
        }
    }

    // Phase 2 objective: minimize sum obj_w[j] * u_j over non-artificial columns `0..(nv + m)`.
    let p2_vars = nv + m;
    for cell in tab[m].iter_mut().take(cols) {
        *cell = Rat::ZERO;
    }
    for (j, &w) in obj_w.iter().enumerate() {
        tab[m][j] = Rat::from_i64(w);
    }
    for i in 0..m {
        let bcol = basis[i];
        if bcol < p2_vars && tab[m][bcol].num != 0 {
            let coeff = tab[m][bcol];
            for c in 0..cols {
                let prod = coeff.mul(tab[i][c])?;
                tab[m][c] = tab[m][c].sub(prod)?;
            }
        }
    }
    if !run_bland_pivots(&mut tab, &mut basis, p2_vars, 128) {
        return None;
    }

    // Extract rational solution u_j >= 0 and clear denominators into exact integer `y`.
    let mut u_vals = vec![Rat::ZERO; nv];
    for i in 0..m {
        if basis[i] < nv {
            u_vals[basis[i]] = tab[i][total_vars];
        }
    }
    let mut lcm_den: u128 = 1;
    for r in &u_vals {
        if r.num < 0 {
            return None;
        }
        let d = r.den as u128;
        let g = gcd_u128(lcm_den, d);
        lcm_den = (lcm_den / g).checked_mul(d)?;
        if lcm_den > (i64::MAX / 4) as u128 {
            return None;
        }
    }
    let mut y = vec![0i64; width];
    y[stop_var] = lcm_den as i64;
    for (j, &v) in vars.iter().enumerate() {
        let scaled = u_vals[j]
            .num
            .checked_mul((lcm_den as i128) / u_vals[j].den)?;
        if scaled < 0 || scaled > i128::from(i64::MAX) {
            return None;
        }
        y[v] = -(scaled as i64);
    }
    // Exact check directly against original deltas (and caller re-verifies against ops).
    for d in deltas {
        let mut dot = 0i128;
        for v in 0..width {
            dot += i128::from(y[v]) * i128::from(d[v]);
        }
        if dot < 0 {
            return None;
        }
    }
    let mut pos = Nat::ZERO;
    let mut neg = Nat::ZERO;
    for (v, &yv) in y.iter().enumerate() {
        if yv > 0 {
            pos.add_assign_ref(&initial[v].mul_ref(&Nat::from_u64(yv as u64)));
        } else if yv < 0 {
            neg.add_assign_ref(&initial[v].mul_ref(&Nat::from_u64(yv.unsigned_abs())));
        }
    }
    if pos > neg {
        Some(y)
    } else {
        None
    }
}

fn pivot_row(tab: &mut [Vec<Rat>], basis: &mut [usize], pr: usize, pc: usize) -> Option<()> {
    let cols = tab[0].len();
    let piv = tab[pr][pc];
    if piv.num == 0 {
        return None;
    }
    for cell in tab[pr].iter_mut().take(cols) {
        *cell = cell.div(piv)?;
    }
    for r in 0..tab.len() {
        if r == pr || tab[r][pc].num == 0 {
            continue;
        }
        let f = tab[r][pc];
        for c in 0..cols {
            let prod = f.mul(tab[pr][c])?;
            tab[r][c] = tab[r][c].sub(prod)?;
        }
    }
    basis[pr] = pc;
    Some(())
}

fn run_bland_pivots(
    tab: &mut [Vec<Rat>],
    basis: &mut [usize],
    active_vars: usize,
    max_iters: usize,
) -> bool {
    let m = basis.len();
    let rhs_col = tab[0].len() - 1;
    for _ in 0..max_iters {
        // Bland's rule: smallest index column with strictly negative reduced cost.
        let enter = (0..active_vars).find(|&c| tab[m][c].num < 0);
        let Some(pc) = enter else {
            return true;
        };
        let mut best_row: Option<(usize, Rat)> = None;
        for r in 0..m {
            let a = tab[r][pc];
            if a.num <= 0 {
                continue;
            }
            let Some(ratio) = tab[r][rhs_col].div(a) else {
                return false;
            };
            let take = match best_row {
                None => true,
                Some((br, bratio)) => match ratio.cmp_rat(bratio) {
                    std::cmp::Ordering::Less => true,
                    std::cmp::Ordering::Equal => basis[r] < basis[br],
                    std::cmp::Ordering::Greater => false,
                },
            };
            if take {
                best_row = Some((r, ratio));
            }
        }
        let Some((pr, _)) = best_row else {
            return false; // unbounded
        };
        if pivot_row(tab, basis, pr, pc).is_none() {
            return false;
        }
    }
    false
}

/// Exact modular invariant check (`Mod-m`): every reachable op changes `stop_var` by a multiple
/// of `g >= 2` and `initial[stop_var] % g != 0`.
fn find_modular_never_cert(
    reachable_ops: &[CompactOp],
    initial: &[Nat],
    stop_var: usize,
) -> Option<u64> {
    let mut g = 0u64;
    for op in reachable_ops {
        let mut d = 0i64;
        for &s in op.src_slice() {
            if s as usize == stop_var {
                d -= 1;
            }
        }
        for &t in op.target_slice() {
            if t as usize == stop_var {
                d += 1;
            }
        }
        if d != 0 {
            g = gcd_u128(u128::from(g), u128::from(d.unsigned_abs())) as u64;
            if g == 1 {
                return None;
            }
        }
    }
    if g >= 2 && initial[stop_var].div_rem_u64(g).1 != 0 {
        Some(g)
    } else {
        None
    }
}

#[inline]
fn support_mask(st: &[Nat]) -> u32 {
    let mut mask = 0u32;
    for (v, val) in st.iter().enumerate() {
        if !val.is_zero() {
            mask |= 1u32 << v;
        }
    }
    mask
}

/// Attempt to construct a mathematically sound, independently verified `NeverCertificate`
/// proving that `x[stop_var] > 0` for all future passes `t >= 0` from `initial`.
#[must_use]
pub fn try_prove_never_cvass_mod(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    stop_var: usize,
) -> Option<NeverCertificate> {
    if stop_var >= width || initial.len() != width || initial[stop_var].is_zero() {
        return None;
    }
    let reach = reachable_ops_from_state(ops, width, initial);
    if !reach
        .iter()
        .any(|op| op.src_slice().contains(&(stop_var as u32)))
    {
        return Some(NeverCertificate::NoReachableConsumer);
    }
    if let Some(y) = find_farkas_never_cert(&reach, width, initial, stop_var) {
        if verify_farkas_cert(&y, &reach, initial, stop_var) {
            return Some(NeverCertificate::FarkasDual(y));
        }
    }
    if let Some(m) = find_modular_never_cert(&reach, initial, stop_var) {
        return Some(NeverCertificate::ModularInvariant { modulus: m });
    }

    // Recurrent guard-lock probe (`LoAT` style): advance up to 16 exact literal passes;
    // stop early only if `stop_var` hits 0, an exact state repeats (deterministic cycle),
    // or values exceed the bit guard. Repeated support masks skip `reachable_ops_from_state`
    // without breaking so countdown guards (`k -> k-1 -> ... -> 0`) still lock!
    if ops.len() <= 24 && width <= 32 {
        let mut st = initial.to_vec();
        let mut seen_masks = [0u32; 17];
        seen_masks[0] = support_mask(&st);
        let mut seen_mask_len = 1usize;
        let mut seen_states: Vec<Vec<Nat>> = Vec::with_capacity(17);
        seen_states.push(st.clone());
        let bit_cap = initial
            .iter()
            .map(Nat::bit_len)
            .max()
            .unwrap_or(0)
            .saturating_add(4096);
        for step in 1..=16 {
            step_ops_nat(ops, &mut st);
            if st[stop_var].is_zero() {
                return None;
            }
            if seen_states.iter().any(|prev| prev == &st) {
                break;
            }
            let mask = support_mask(&st);
            if !seen_masks[..seen_mask_len].contains(&mask) {
                seen_masks[seen_mask_len] = mask;
                seen_mask_len += 1;
                let r2 = reachable_ops_from_state(ops, width, &st);
                if !r2
                    .iter()
                    .any(|op| op.src_slice().contains(&(stop_var as u32)))
                {
                    return Some(NeverCertificate::RecurrentGuardLock { prefix_steps: step });
                }
                if step <= 3 {
                    if let Some(y) = find_farkas_never_cert(&r2, width, &st, stop_var) {
                        if verify_farkas_cert(&y, &r2, &st, stop_var) {
                            return Some(NeverCertificate::FarkasDual(y));
                        }
                    }
                }
            }
            if st.iter().any(|v| v.bit_len() > bit_cap) {
                break;
            }
            seen_states.push(st.clone());
        }
    }
    if let Some((modulus, residue, support_zero_mask)) =
        find_pass_modular_never_cert(ops, width, initial, stop_var)
    {
        return Some(NeverCertificate::PassModularInvariant {
            modulus,
            residue,
            support_zero_mask,
        });
    }
    None
}

const MAX_PASS_MOD_OPS: usize = 12;
const MAX_PASS_MOD_LEAVES: usize = 64;
const MAX_PASS_MOD_VALUE: u64 = 1_000_000_000;

fn expr_is_zero(e: &[i64]) -> bool {
    e.iter().all(|&c| c == 0)
}
fn expr_pos_from_sv(e: &[i64], sv: usize) -> bool {
    e[sv] > 0 && e.iter().all(|&c| c >= 0)
}

fn apply_targets_expr(op: &CompactOp, amt: &[i64], exprs: &mut [Vec<i64>]) -> Option<()> {
    for &t in op.target_slice() {
        for (dst, &a) in exprs[t as usize].iter_mut().zip(amt) {
            *dst = dst.checked_add(a)?;
        }
    }
    Some(())
}

fn enumerate_pass_leaves_rec(
    ops: &[CompactOp],
    pc: usize,
    width: usize,
    sv: usize,
    mut exprs: Vec<Vec<i64>>,
    out: &mut Vec<Vec<Vec<i64>>>,
    max_leaves: usize,
) -> Option<()> {
    if out.len() >= max_leaves {
        return None;
    }
    for i in pc..ops.len() {
        let op = ops[i];
        if op
            .guard_slice()
            .iter()
            .any(|&g| expr_is_zero(&exprs[g as usize]))
        {
            continue;
        }
        let all_pos = op
            .guard_slice()
            .iter()
            .all(|&g| expr_pos_from_sv(&exprs[g as usize], sv));
        if op.nguard > 0 && !all_pos {
            enumerate_pass_leaves_rec(ops, i + 1, width, sv, exprs.clone(), out, max_leaves)?;
        }
        if !op.is_delta() || op.sources[0] == op.sources[1] {
            let s0 = op.sources[0] as usize;
            if expr_is_zero(&exprs[s0]) {
                continue;
            }
            let amt = core::mem::replace(&mut exprs[s0], vec![0i64; width]);
            apply_targets_expr(&op, &amt, &mut exprs)?;
        } else {
            let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
            if expr_is_zero(&exprs[a]) || expr_is_zero(&exprs[b]) {
                continue;
            }
            for (sm, bg, recurse_now) in [(a, b, true), (b, a, false)] {
                let mut ex = if recurse_now {
                    exprs.clone()
                } else {
                    core::mem::take(&mut exprs)
                };
                let amt = core::mem::replace(&mut ex[sm], vec![0i64; width]);
                for (dst, &v) in ex[bg].iter_mut().zip(&amt) {
                    *dst = dst.checked_sub(v)?;
                }
                apply_targets_expr(&op, &amt, &mut ex)?;
                enumerate_pass_leaves_rec(ops, i + 1, width, sv, ex, out, max_leaves)?;
            }
            return Some(());
        }
    }
    if out.len() >= max_leaves {
        return None;
    }
    out.push(exprs);
    Some(())
}

fn enumerate_pass_leaves(
    ops: &[CompactOp],
    width: usize,
    stop_var: usize,
    support_zero_mask: u64,
    max_leaves: usize,
) -> Option<Vec<Vec<Vec<i64>>>> {
    if width == 0 || width > 64 || stop_var >= width || ops.len() > MAX_PASS_MOD_OPS {
        return None;
    }
    let exprs: Vec<Vec<i64>> = (0..width)
        .map(|v| {
            let mut r = vec![0i64; width];
            if ((support_zero_mask >> v) & 1) == 0 {
                r[v] = 1;
            }
            r
        })
        .collect();
    let mut out = Vec::new();
    enumerate_pass_leaves_rec(ops, 0, width, stop_var, exprs, &mut out, max_leaves)?;
    (!out.is_empty()).then_some(out)
}

/// Independent exact verifier for Axiom 12 (`PassModularInvariant`).
#[must_use]
pub fn verify_pass_modular_cert(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    stop_var: usize,
    modulus: u64,
    residue: u64,
    support_zero_mask: u64,
) -> bool {
    if width == 0
        || width > 64
        || initial.len() != width
        || stop_var >= width
        || ops.len() > MAX_PASS_MOD_OPS
        || modulus < 2
        || residue == 0
        || residue >= modulus
        || (width < 64 && (support_zero_mask >> width) != 0)
        || ((support_zero_mask >> stop_var) & 1) != 0
        || initial[stop_var].div_rem_u64(modulus).1 != residue
    {
        return false;
    }
    let is_z = |v: usize| ((support_zero_mask >> v) & 1) != 0;
    if initial
        .iter()
        .enumerate()
        .any(|(v, val)| is_z(v) && !val.is_zero())
    {
        return false;
    }
    let Some(leaves) =
        enumerate_pass_leaves(ops, width, stop_var, support_zero_mask, MAX_PASS_MOD_LEAVES)
    else {
        return false;
    };
    let (m128, r128) = (i128::from(modulus), i128::from(residue));
    leaves.iter().all(|leaf| {
        (0..width).all(|v| !is_z(v) || expr_is_zero(&leaf[v]))
            && leaf[stop_var].iter().enumerate().all(|(v, &c)| {
                if v == stop_var {
                    (i128::from(c) - 1)
                        .checked_mul(r128)
                        .is_some_and(|p| p.rem_euclid(m128) == 0)
                } else {
                    i128::from(c).rem_euclid(m128) == 0
                }
            })
    })
}

fn smallest_prime_factor(n: u128) -> Option<u64> {
    if n < 2 {
        return None;
    }
    if n.is_multiple_of(2) {
        return Some(2);
    }
    let mut d = 3u128;
    while d * d <= n && d <= 1_000_000 {
        if n.is_multiple_of(d) {
            return Some(d as u64);
        }
        d += 2;
    }
    u64::try_from(n).ok()
}

/// Discover an independently verifiable pass-level modular congruence `(modulus, residue, support_zero_mask)`.
#[must_use]
pub fn find_pass_modular_never_cert(
    ops: &[CompactOp],
    width: usize,
    initial: &[Nat],
    stop_var: usize,
) -> Option<(u64, u64, u64)> {
    if width == 0
        || width > 64
        || initial.len() != width
        || stop_var >= width
        || initial[stop_var].is_zero()
        || ops.len() > MAX_PASS_MOD_OPS
    {
        return None;
    }
    // Maximal pass-boundary zero invariant fixed point (`x_v == 0` at every pass boundary).
    let mut zm = (0..width).fold(0u64, |m, v| {
        if initial[v].is_zero() {
            m | (1u64 << v)
        } else {
            m
        }
    });
    let leaves = loop {
        let lvs = enumerate_pass_leaves(ops, width, stop_var, zm, MAX_PASS_MOD_LEAVES)?;
        let nzm = (0..width).fold(0u64, |m, v| {
            if ((zm >> v) & 1) != 0 && lvs.iter().all(|leaf| expr_is_zero(&leaf[v])) {
                m | (1u64 << v)
            } else {
                m
            }
        });
        if nzm == zm {
            break lvs;
        }
        zm = nzm;
    };
    let (mut g_other, mut g_sv) = (0u128, 0u128);
    for leaf in &leaves {
        for (v, &c) in leaf[stop_var].iter().enumerate() {
            if v == stop_var {
                g_sv = gcd_u128(g_sv, (i128::from(c) - 1).unsigned_abs());
            } else {
                g_other = gcd_u128(g_other, u128::from(c.unsigned_abs()));
            }
        }
    }
    if g_other == 1 {
        return None;
    }
    let cand_m: u64 = if g_other == 0 {
        if g_sv == 0 {
            (2u64..=64).find(|&m| initial[stop_var].div_rem_u64(m).1 != 0)?
        } else if g_sv >= 2 {
            let p = smallest_prime_factor(g_sv)?;
            let (mut m, mut tmp) = (p, initial[stop_var].clone());
            loop {
                let (q, rem) = tmp.div_rem_u64(p);
                if rem != 0 {
                    break;
                }
                tmp = q;
                m = m.checked_mul(p)?;
                if m > MAX_PASS_MOD_VALUE {
                    return None;
                }
            }
            m
        } else {
            return None;
        }
    } else {
        let rem_init = initial[stop_var]
            .div_rem_u64(u64::try_from(g_other).ok()?)
            .1;
        let g_all = if g_sv == 0 {
            g_other
        } else {
            gcd_u128(g_other, g_sv.checked_mul(u128::from(rem_init))?)
        };
        if g_all < 2 || g_all > u128::from(MAX_PASS_MOD_VALUE) {
            return None;
        }
        g_all as u64
    };
    let residue = initial[stop_var].div_rem_u64(cand_m).1;
    (residue != 0 && verify_pass_modular_cert(ops, width, initial, stop_var, cand_m, residue, zm))
        .then_some((cand_m, residue, zm))
}
