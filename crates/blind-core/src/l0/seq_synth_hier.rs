//! Hierarchical `depth=1` `CALL` loop synthesis for non-C-finite sequences:
//! 1. Super-exponential P-recursive multiplicative recurrences `a_{t+1} = (c * t + d) * a_t`
//!    (`A000142` Factorials, double/rising factorials) -> zero-delta `Limits::d0()` `CALL`.
//! 2. General order-1 rational P-recursive recurrences `(q1 * n + q0) * a_{n+1} = (p1 * n + p0) * a_n`
//!    (`A000108` Catalan, `A000984` Central Binomials) -> canonical `depth=1` `CALL` mul+divmod.
//! 3. 2-regular Stern diatomic sequence `s(2k) = s(k), s(2k+1) = s(k) + s(k+1)` (`A002487`)
//!    -> canonical `depth=1` `CALL` Dijkstra binary algorithm (`T(n) == n` exact iterations).
//!
//! All inference is 100% zero-float (`Nat`/`SignedInt`), and every synthesized program is
//! strictly verified bit-for-bit against `eval_region_literal` on every observed term of `seq`.

use blind_bigint::{BitBudget, Nat, SignedInt};
use blind_codec::{decode, encode, Limits, Node, Row};
use blind_ir::{lower_tree, RegionIr};
use smallvec::smallvec;
use std::sync::{Arc, OnceLock};

use crate::l0::seq_synth::{SeqSynthMethod, SynthesizedSequenceProgram};
use crate::literal::eval_region_literal;

struct CachedHierTemplate<const W: usize> {
    pid: String,
    ir: Arc<RegionIr>,
    ops_count: usize,
    var_slots: [usize; W],
}

static PREC_CALL_TEMPLATE: OnceLock<Option<CachedHierTemplate<6>>> = OnceLock::new();
static PREC_RAT_CALL_TEMPLATE: OnceLock<Option<CachedHierTemplate<12>>> = OnceLock::new();
static STERN_CALL_TEMPLATE: OnceLock<Option<CachedHierTemplate<13>>> = OnceLock::new();

#[inline]
fn ord(s: &[u32], g: &[u32], t: &[u32]) -> Node {
    Node::Ordinary(Row::new(s, g, t))
}

fn count_ast_instructions(nodes: &[Node]) -> usize {
    nodes
        .iter()
        .map(|n| match n {
            Node::Ordinary(_) => 1,
            Node::Call { body, .. } => 1 + count_ast_instructions(body),
        })
        .sum()
}

fn build_cached_template<const W: usize>(
    nodes: Vec<Node>,
    limits: &Limits,
    expect_deltas: bool,
) -> Option<CachedHierTemplate<W>> {
    let ops_count = count_ast_instructions(&nodes);
    let (pid, order) = encode(&nodes, limits).ok()?;
    let decoded = decode(&pid, limits, None).ok()?;
    let ir = lower_tree(&decoded).ok()?;
    if ir.width != W || ir.depth != 1 || ir.has_deltas != expect_deltas || !ir.has_calls {
        return None;
    }
    let mut var_slots = [0usize; W];
    for (orig, slot) in var_slots.iter_mut().enumerate() {
        *slot = order.iter().position(|&o| o == orig as u32)?;
    }
    Some(CachedHierTemplate {
        pid: pid.to_decimal_string(),
        ir,
        ops_count,
        var_slots,
    })
}

fn verify_hier_prefix(
    ir: &RegionIr,
    init_encoded: &[Nat],
    out_enc: usize,
    seq: &[Nat],
) -> bool {
    if init_encoded[out_enc] != seq[0] {
        return false;
    }
    let bgt = BitBudget::default();
    let mut cur = init_encoded.to_vec();
    for expected in seq.iter().skip(1) {
        let Ok(step_res) = eval_region_literal(ir, &cur, &Nat::ONE, None, &bgt) else {
            return false;
        };
        cur = step_res.values;
        if &cur[out_enc] != expected {
            return false;
        }
    }
    true
}

// ============================================================================
// 1. Linear-Ratio Multiplicative P-Recursive (`a_{t+1} = (c*t + d) * a_t`)
// ============================================================================

/// Canonical zero-delta `depth=1` `CALL` multiplication-loop AST:
/// `[acc=0, mult=1, step=2, prod=3, tmp=4, tmp2=5]`.
/// One pass: `(acc, mult, step, 0, 0, 0) -> (mult * acc, mult + step, step, 0, 0, 0)`.
fn build_prec_call_nodes() -> Vec<Node> {
    vec![
        Node::Call {
            header: Row::new(smallvec![1], smallvec![], smallvec![4]),
            body: vec![ord(&[0], &[], &[3, 5]), ord(&[5], &[], &[0])],
        },
        ord(&[0], &[], &[]),
        ord(&[3], &[], &[0]),
        ord(&[4], &[], &[1]),
        ord(&[2], &[], &[1, 4]),
        ord(&[4], &[], &[2]),
    ]
}

fn get_prec_template() -> Option<&'static CachedHierTemplate<6>> {
    PREC_CALL_TEMPLATE
        .get_or_init(|| build_cached_template(build_prec_call_nodes(), &Limits::d0(), false))
        .as_ref()
}

/// Infer an exact multiplicative linear recurrence `a_{t+1} = (c * t + d) * a_t`
/// with `c >= 1`, `d >= 0`, returning `(c, d)` if every term of `seq` satisfies it exactly.
///
/// Requires `seq.len() >= 4` so the constant first-difference `c = r_{t+1} - r_t` is verified
/// on at least two consecutive ratio steps (zero floats).
#[must_use]
pub fn infer_linear_multiplicative_recurrence(seq: &[Nat]) -> Option<(Nat, Nat)> {
    if seq.len() < 4 || seq[0].is_zero() {
        return None;
    }
    let mut ratios = Vec::with_capacity(seq.len() - 1);
    for w in seq.windows(2) {
        if w[0].is_zero() {
            return None;
        }
        let (q, rem) = w[1].div_rem(&w[0]);
        if !rem.is_zero() {
            return None;
        }
        ratios.push(q);
    }
    let d = ratios[0].clone();
    let c = ratios[1].sub_checked(&ratios[0])?;
    if c.is_zero() {
        return None;
    }
    for w in ratios.windows(2).skip(1) {
        if w[1].sub_checked(&w[0])? != c {
            return None;
        }
    }
    Some((c, d))
}

/// Synthesize a verified `depth=1` zero-delta `CALL` multiplication-loop PID reproducing
/// a P-recursive linear-ratio sequence `a_{t+1} = (c * t + d) * a_t`.
#[must_use]
pub fn try_synthesize_prec_call_loop(
    seq: &[Nat],
    max_ops: Option<usize>,
) -> Option<SynthesizedSequenceProgram> {
    let (c, d) = infer_linear_multiplicative_recurrence(seq)?;
    let last_mult = d.add_ref(&c.mul_ref(&Nat::from_u64((seq.len() - 1) as u64)));
    if last_mult.to_u64().is_none_or(|m| m > 100_000) {
        return None;
    }
    let tpl = get_prec_template()?;
    if max_ops.is_some_and(|cap| tpl.ops_count > cap) {
        return None;
    }
    let mut init_encoded = vec![Nat::ZERO; tpl.ir.width];
    init_encoded[tpl.var_slots[0]] = seq[0].clone();
    init_encoded[tpl.var_slots[1]] = d;
    init_encoded[tpl.var_slots[2]] = c;
    let out_enc = tpl.var_slots[0];
    if !verify_hier_prefix(&tpl.ir, &init_encoded, out_enc, seq) {
        return None;
    }
    Some(SynthesizedSequenceProgram {
        pid: tpl.pid.clone(),
        width: tpl.ir.width,
        ops_count: tpl.ops_count,
        output_var: out_enc,
        initial_state: init_encoded.iter().map(Nat::to_decimal_string).collect(),
        recurrence_coeffs: None,
        method: SeqSynthMethod::PRecursiveCallLoop,
        verified_prefix_len: seq.len(),
        limits_mode: "d0".to_string(),
        depth: 1,
    })
}

// ============================================================================
// 2. General Rational-Factor Order-1 P-Recursive (`q(n) * a_{n+1} = p(n) * a_n`)
// ============================================================================

fn gcd_nat(mut a: Nat, mut b: Nat) -> Nat {
    while !b.is_zero() {
        let r = a.div_rem(&b).1;
        a = b;
        b = r;
    }
    a
}

#[inline]
fn abs_nat(x: &SignedInt) -> Nat {
    if x.is_negative() {
        x.neg_ref().to_nat().unwrap_or(Nat::ZERO)
    } else {
        x.to_nat().unwrap_or(Nat::ZERO)
    }
}

#[inline]
fn signed_from_parts(neg: bool, mag: Nat) -> SignedInt {
    let s = SignedInt::from_nat(&mag);
    if neg {
        s.neg_ref()
    } else {
        s
    }
}

fn normalize_signed_row(row: &mut [SignedInt]) {
    let mut g = Nat::ZERO;
    for x in row.iter() {
        if !x.is_zero() {
            let ax = abs_nat(x);
            g = if g.is_zero() { ax } else { gcd_nat(g, ax) };
            if g.is_one() {
                break;
            }
        }
    }
    if g > Nat::ONE {
        for x in row.iter_mut() {
            if !x.is_zero() {
                let q = abs_nat(x).div_rem(&g).0;
                *x = signed_from_parts(x.is_negative(), q);
            }
        }
    }
    if let Some(first) = row.iter().find(|x| !x.is_zero()) {
        if first.is_negative() {
            for x in row.iter_mut() {
                *x = x.neg_ref();
            }
        }
    }
}

/// Infer an exact order-1 rational P-recurrence `(q1 * n + q0) * a_{n+1} = (p1 * n + p0) * a_n`
/// with `p1, p0, q1, q0 in Nat`, `q1 >= 1`, `q0 >= 1`, `gcd(p1, p0, q1, q0) == 1`, and a
/// strictly 1-dimensional nullspace (rank 3) over `seq.len() >= 6` terms (zero floats).
///
/// Captures `A000108` Catalan `(4, 2, 1, 2)` and `A000984` Central Binomials `(4, 2, 1, 1)`.
#[must_use]
pub fn infer_rational_p_recurrence(seq: &[Nat]) -> Option<(Nat, Nat, Nat, Nat)> {
    if seq.len() < 6 || seq.iter().any(Nat::is_zero) {
        return None;
    }
    // Homogeneous system in 4 unknowns `u = [p1, p0, q1, q0]`:
    //   (n * a_n) * p1 + a_n * p0 - (n * a_{n+1}) * q1 - a_{n+1} * q0 = 0.
    let mut basis: Vec<(usize, [SignedInt; 4])> = Vec::with_capacity(4);
    for (n, w) in seq.windows(2).enumerate() {
        let n_nat = Nat::from_u64(n as u64);
        let mut row = [
            SignedInt::from_nat(&n_nat.mul_ref(&w[0])),
            SignedInt::from_nat(&w[0]),
            SignedInt::from_nat(&n_nat.mul_ref(&w[1])).neg_ref(),
            SignedInt::from_nat(&w[1]).neg_ref(),
        ];
        for (pcol, prow) in &basis {
            if row[*pcol].is_zero() {
                continue;
            }
            let a = prow[*pcol].clone();
            let b = row[*pcol].clone();
            let g = gcd_nat(abs_nat(&a), abs_nat(&b));
            let a_s = if g > Nat::ONE {
                signed_from_parts(a.is_negative(), abs_nat(&a).div_rem(&g).0)
            } else {
                a
            };
            let b_s = if g > Nat::ONE {
                signed_from_parts(b.is_negative(), abs_nat(&b).div_rem(&g).0)
            } else {
                b
            };
            for c in 0..4 {
                row[c] = a_s.mul_ref(&row[c]).sub_ref(&b_s.mul_ref(&prow[c]));
            }
        }
        if let Some(pcol) = row.iter().position(|x| !x.is_zero()) {
            normalize_signed_row(&mut row);
            basis.push((pcol, row));
            if basis.len() == 4 {
                return None;
            }
        }
    }
    // Require exact rank 3 (1D nullspace) to reject degenerate/constant-ratio sequences.
    if basis.len() != 3 {
        return None;
    }
    basis.sort_by_key(|(pc, _)| *pc);
    let free_col = (0..4).find(|c| basis.iter().all(|(pc, _)| pc != c))?;
    let mut sol = [
        SignedInt::ZERO,
        SignedInt::ZERO,
        SignedInt::ZERO,
        SignedInt::ZERO,
    ];
    sol[free_col] = SignedInt::ONE;
    for (pcol, row) in basis.iter().rev() {
        let mut acc = SignedInt::ZERO;
        for j in (*pcol + 1)..4 {
            if !row[j].is_zero() && !sol[j].is_zero() {
                acc = acc.add_ref(&row[j].mul_ref(&sol[j]));
            }
        }
        let piv = &row[*pcol];
        let piv_abs = abs_nat(piv);
        if !piv_abs.is_one() {
            let ps = SignedInt::from_nat(&piv_abs);
            for slot in &mut sol {
                if !slot.is_zero() {
                    *slot = slot.mul_ref(&ps);
                }
            }
        }
        sol[*pcol] = if piv.is_negative() {
            acc
        } else {
            acc.neg_ref()
        };
    }
    normalize_signed_row(&mut sol);
    if sol.iter().any(SignedInt::is_negative) {
        return None;
    }
    let p1 = sol[0].to_nat()?;
    let p0 = sol[1].to_nat()?;
    let q1 = sol[2].to_nat()?;
    let q0 = sol[3].to_nat()?;
    if q0.is_zero() || q1.is_zero() || (p1.is_zero() && p0.is_zero()) {
        return None;
    }
    if p1.mul_ref(&q0) == p0.mul_ref(&q1) {
        return None;
    }
    // Strictly verify `q(n) * seq[n+1] == p(n) * seq[n]` across ALL consecutive pairs.
    for (n, w) in seq.windows(2).enumerate() {
        let n_nat = Nat::from_u64(n as u64);
        let lhs = q1.mul_ref(&n_nat).add_ref(&q0).mul_ref(&w[1]);
        let rhs = p1.mul_ref(&n_nat).add_ref(&p0).mul_ref(&w[0]);
        if lhs != rhs {
            return None;
        }
    }
    Some((p1, p0, q1, q0))
}

/// Canonical `depth=1` `CALL` AST for rational order-1 P-recurrences (`Limits::default()`):
/// Registers `0..12`:
/// - `0`: `acc` (`a_n`, `output_var`)
/// - `1`: `p_val` (`p1 * n + p0`)
/// - `2`: `q_val` (`q1 * n + q0 >= 1`)
/// - `3`: `p_step` (`p1`, constant)
/// - `4`: `q_step` (`q1`, constant)
/// - `5`: `one` (`1`, constant)
/// - `6..11`: scratch `[rem=6, t=7, go=8, u=9, ok=10, ob=11]` (all `0` between passes).
///
/// One pass maps `(acc, p_val, q_val, ...) -> ((acc * p_val) / q_val, p_val + p_step, q_val + q_step, ...)`.
fn build_prec_rat_call_nodes() -> Vec<Node> {
    const ACC: u32 = 0;
    const P_VAL: u32 = 1;
    const Q_VAL: u32 = 2;
    const P_STEP: u32 = 3;
    const Q_STEP: u32 = 4;
    const ONE: u32 = 5;
    const REM: u32 = 6;
    const T: u32 = 7;
    const GO: u32 = 8;
    const U: u32 = 9;
    const OK: u32 = 10;
    const OB: u32 = 11;

    vec![
        // Phase 1: Multiply `rem = acc * p_val` via CALL(timer=p_val, counter=u).
        Node::Call {
            header: Row::new(smallvec![P_VAL], smallvec![], smallvec![U]),
            body: vec![ord(&[ACC], &[], &[REM, GO]), ord(&[GO], &[], &[ACC])],
        },
        ord(&[ACC], &[], &[]),
        ord(&[U], &[], &[P_VAL]),
        // Duplicate `rem` into `t` (timer for exact division) and set guard `go = 1`.
        ord(&[REM], &[], &[T, U]),
        ord(&[U], &[], &[REM]),
        ord(&[ONE], &[], &[GO, OB]),
        ord(&[OB], &[], &[ONE]),
        // Phase 2: Exact repeated-subtraction divmod `acc = rem / q_val` preserving `q_val`, `one`.
        Node::Call {
            header: Row::new(smallvec![T], smallvec![GO], smallvec![]),
            body: vec![
                ord(&[Q_VAL, REM], &[], &[U]),
                ord(&[ONE], &[], &[OK, OB]),
                ord(&[OB], &[], &[ONE]),
                ord(&[OK], &[Q_VAL], &[]),
                ord(&[U], &[Q_VAL], &[REM, OB]),
                ord(&[U], &[], &[Q_VAL]),
                ord(&[OB], &[], &[Q_VAL]),
                ord(&[GO], &[], &[]),
                ord(&[OK], &[], &[ACC, GO]),
            ],
        },
        ord(&[T], &[], &[]),
        ord(&[REM], &[], &[]),
        ord(&[GO], &[], &[]),
        // Phase 3: Advance `p_val += p_step` and `q_val += q_step`.
        ord(&[P_STEP], &[], &[P_VAL, U]),
        ord(&[U], &[], &[P_STEP]),
        ord(&[Q_STEP], &[], &[Q_VAL, U]),
        ord(&[U], &[], &[Q_STEP]),
    ]
}

fn get_prec_rat_template() -> Option<&'static CachedHierTemplate<12>> {
    PREC_RAT_CALL_TEMPLATE
        .get_or_init(|| {
            build_cached_template(build_prec_rat_call_nodes(), &Limits::default(), true)
        })
        .as_ref()
}

/// Synthesize a verified canonical `depth=1` `CALL` PID reproducing a rational-factor order-1
/// P-recursive sequence `(q1 * n + q0) * a_{n+1} = (p1 * n + p0) * a_n`.
#[must_use]
pub fn try_synthesize_prec_rational_call(
    seq: &[Nat],
    max_ops: Option<usize>,
) -> Option<SynthesizedSequenceProgram> {
    let (p1, p0, q1, q0) = infer_rational_p_recurrence(seq)?;
    let (p1_u64, p0_u64, q1_u64, q0_u64) = (p1.to_u64()?, p0.to_u64()?, q1.to_u64()?, q0.to_u64()?);
    // Bound literal verification loop work against astronomical inputs.
    let last_p = p0.add_ref(&p1.mul_ref(&Nat::from_u64((seq.len() - 1) as u64)));
    if last_p.to_u64().is_none_or(|v| v > 200_000)
        || seq.iter().any(|v| v.to_u64().is_none_or(|x| x > 500_000))
    {
        return None;
    }
    let tpl = get_prec_rat_template()?;
    if max_ops.is_some_and(|cap| tpl.ops_count > cap) {
        return None;
    }
    let mut init_encoded = vec![Nat::ZERO; tpl.ir.width];
    init_encoded[tpl.var_slots[0]] = seq[0].clone();
    init_encoded[tpl.var_slots[1]] = p0;
    init_encoded[tpl.var_slots[2]] = q0;
    init_encoded[tpl.var_slots[3]] = p1;
    init_encoded[tpl.var_slots[4]] = q1;
    init_encoded[tpl.var_slots[5]] = Nat::ONE;
    let out_enc = tpl.var_slots[0];
    if !verify_hier_prefix(&tpl.ir, &init_encoded, out_enc, seq) {
        return None;
    }
    Some(SynthesizedSequenceProgram {
        pid: tpl.pid.clone(),
        width: tpl.ir.width,
        ops_count: tpl.ops_count,
        output_var: out_enc,
        initial_state: init_encoded.iter().map(Nat::to_decimal_string).collect(),
        recurrence_coeffs: None,
        method: SeqSynthMethod::PRecursiveRationalCall {
            p1: p1_u64,
            p0: p0_u64,
            q1: q1_u64,
            q0: q0_u64,
        },
        verified_prefix_len: seq.len(),
        limits_mode: "canonical".to_string(),
        depth: 1,
    })
}

// ============================================================================
// 3. 2-Regular / Stern Diatomic Sequence (`A002487`)
// ============================================================================

/// Detect Stern's 2-regular diatomic recurrence `s(2k) = s(k)`, `s(2k+1) = s(k) + s(k+1)`
/// (up to positive constant scale `c = s(1) >= 1`), supporting both 0-indexed (`s(0)=0, s(1)=c`)
/// and 1-indexed (`s(1)=c, s(2)=c`) prefixes of length `>= 8`.
///
/// Returns `Some((start_index, scale))` iff EVERY observed term satisfies the exact recurrence.
#[must_use]
pub fn infer_stern_diatomic(seq: &[Nat]) -> Option<(usize, Nat)> {
    if seq.len() < 8 {
        return None;
    }
    // 0-indexed: seq[i] = c * s(i) with seq[0] == 0, seq[1] == c >= 1.
    if seq[0].is_zero() && !seq[1].is_zero() {
        let mut ok = true;
        for i in 2..seq.len() {
            let expected = if i.is_multiple_of(2) {
                seq[i / 2].clone()
            } else {
                seq[i / 2].add_ref(&seq[i / 2 + 1])
            };
            if seq[i] != expected {
                ok = false;
                break;
            }
        }
        if ok {
            return Some((0, seq[1].clone()));
        }
    }
    // 1-indexed: seq[n - 1] = c * s(n) for n = 1..=seq.len(), with seq[0] == c >= 1.
    if !seq[0].is_zero() {
        let mut ok = true;
        for n in 2..=seq.len() {
            let expected = if n.is_multiple_of(2) {
                seq[n / 2 - 1].clone()
            } else {
                seq[n / 2 - 1].add_ref(&seq[n / 2])
            };
            if seq[n - 1] != expected {
                ok = false;
                break;
            }
        }
        if ok {
            return Some((1, seq[0].clone()));
        }
    }
    None
}

/// Canonical `depth=1` `CALL` AST implementing Dijkstra's iterative binary Stern algorithm:
/// Registers `0..13`:
/// - `0`: `b` (`scale * s(n)`, `output_var`)
/// - `1`: `n` (current index)
/// - `2`: `scale` (`c >= 1`, constant)
/// - `3`: `one` (`1`, constant)
/// - `4`: `two` (`2`, constant)
/// - `5..12`: scratch `[a=5, m=6, t=7, q=8, u=9, f_even=10, f_odd=11, tmp=12]` (`0` between passes).
///
/// Exact iteration count theorem: subtracting 2 from `m` (updating `q += 1`) and folding `a += b`
/// on `m == 2` or `b += a` on `m == 1` before setting `m <- q` satisfies `T(2k) = k + T(k) = 2k`
/// and `T(2k+1) = k + 1 + T(k) = 2k+1`, so `CALL(timer = n)` runs EXACTLY `n` iterations!
fn build_stern_call_nodes() -> Vec<Node> {
    const B: u32 = 0;
    const N: u32 = 1;
    const SCALE: u32 = 2;
    const ONE: u32 = 3;
    const TWO: u32 = 4;
    const A: u32 = 5;
    const M: u32 = 6;
    const T: u32 = 7;
    const Q: u32 = 8;
    const U: u32 = 9;
    const F_EVEN: u32 = 10;
    const F_ODD: u32 = 11;
    const TMP: u32 = 12;

    vec![
        // Advance `n += 1`, clear old `b`, initialize `a = scale`, `m = n`, `t = n`.
        ord(&[ONE], &[], &[N, TMP]),
        ord(&[TMP], &[], &[ONE]),
        ord(&[B], &[], &[]),
        ord(&[SCALE], &[], &[A, TMP]),
        ord(&[TMP], &[], &[SCALE]),
        ord(&[N], &[], &[M, TMP]),
        ord(&[TMP], &[], &[N, T]),
        // Single `depth=1` CALL(timer = t) running EXACTLY `n` steps!
        Node::Call {
            header: Row::new(smallvec![T], smallvec![], smallvec![]),
            body: vec![
                ord(&[TWO, M], &[], &[U]),
                ord(&[ONE], &[], &[F_EVEN, TMP]),
                ord(&[TMP], &[], &[ONE]),
                ord(&[F_EVEN], &[TWO], &[F_ODD]),
                ord(&[F_EVEN], &[], &[Q, TMP]),
                ord(&[TMP], &[], &[F_EVEN]),
                ord(&[F_EVEN], &[M], &[]),
                ord(&[U], &[], &[TWO]),
                // Even bit (`m == 2`): `a += b`, `m <- q`, clear `f_even`.
                ord(&[B], &[F_EVEN], &[A, TMP]),
                ord(&[TMP], &[], &[B]),
                ord(&[Q], &[F_EVEN], &[M]),
                ord(&[F_EVEN], &[], &[]),
                // Odd bit (`m == 1`): `b += a`, `m <- q`, clear `f_odd`.
                ord(&[A], &[F_ODD], &[B, TMP]),
                ord(&[TMP], &[], &[A]),
                ord(&[Q], &[F_ODD], &[M]),
                ord(&[F_ODD], &[], &[]),
            ],
        },
        ord(&[A], &[], &[]),
    ]
}

fn get_stern_template() -> Option<&'static CachedHierTemplate<13>> {
    STERN_CALL_TEMPLATE
        .get_or_init(|| build_cached_template(build_stern_call_nodes(), &Limits::default(), true))
        .as_ref()
}

/// Synthesize a verified canonical `depth=1` `CALL` PID reproducing Stern's 2-regular diatomic
/// sequence (`A002487`, 0-indexed or 1-indexed, optionally scaled by `c >= 1`).
#[must_use]
pub fn try_synthesize_stern_diatomic_call(
    seq: &[Nat],
    max_ops: Option<usize>,
) -> Option<SynthesizedSequenceProgram> {
    let (start_index, scale) = infer_stern_diatomic(seq)?;
    if seq.len() > 2_000 {
        return None;
    }
    let tpl = get_stern_template()?;
    if max_ops.is_some_and(|cap| tpl.ops_count > cap) {
        return None;
    }
    let mut init_encoded = vec![Nat::ZERO; tpl.ir.width];
    init_encoded[tpl.var_slots[0]] = seq[0].clone();
    init_encoded[tpl.var_slots[1]] = Nat::from_u64(start_index as u64);
    init_encoded[tpl.var_slots[2]] = scale;
    init_encoded[tpl.var_slots[3]] = Nat::ONE;
    init_encoded[tpl.var_slots[4]] = Nat::from_u64(2);
    let out_enc = tpl.var_slots[0];
    if !verify_hier_prefix(&tpl.ir, &init_encoded, out_enc, seq) {
        return None;
    }
    Some(SynthesizedSequenceProgram {
        pid: tpl.pid.clone(),
        width: tpl.ir.width,
        ops_count: tpl.ops_count,
        output_var: out_enc,
        initial_state: init_encoded.iter().map(Nat::to_decimal_string).collect(),
        recurrence_coeffs: None,
        method: SeqSynthMethod::BinaryDiatomicCall,
        verified_prefix_len: seq.len(),
        limits_mode: "canonical".to_string(),
        depth: 1,
    })
}
