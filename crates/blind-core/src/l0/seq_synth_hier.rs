//! Hierarchical `depth=1` `CALL` loop synthesis for super-exponential P-recursive sequences.
//!
//! Detects exact multiplicative linear recurrences of the form:
//! `a_{t+1} = (c * t + d) * a_t` (`c >= 1`, `d >= 0`, zero floats)
//! such as `A000142` Factorials (`c=1, d=1`), odd/even double factorials (`c=2, d=1|2`),
//! and rising factorials (`c=1, d=k`).
//!
//! Compiles into a single universal zero-delta `depth=1` `CALL` multiplication loop encoded
//! under `Limits::d0()` (`max_deltas=0`, `max_depth=None`) and strictly verified bit-for-bit
//! against `eval_region_literal` on every observed term of `seq`.

use blind_bigint::{BitBudget, Nat};
use blind_codec::{decode, encode, Limits, Node, Row};
use blind_ir::{lower_tree, RegionIr};
use smallvec::smallvec;
use std::sync::{Arc, OnceLock};

use crate::l0::seq_synth::{SeqSynthMethod, SynthesizedSequenceProgram};
use crate::literal::eval_region_literal;

struct CachedPRecTemplate {
    pid: String,
    ir: Arc<RegionIr>,
    ops_count: usize,
    /// Encoded register slot for original variables `[acc=0, mult=1, step=2, prod=3, tmp=4, tmp2=5]`.
    var_slots: [usize; 6],
}

static PREC_CALL_TEMPLATE: OnceLock<Option<CachedPRecTemplate>> = OnceLock::new();

/// Build the canonical zero-delta `depth=1` `CALL` multiplication-loop AST:
/// - `0`: `acc` (`a_t`, `output_var`)
/// - `1`: `mult` (`c * t + d`)
/// - `2`: `step` (`c`, constant)
/// - `3`: `prod` (scratch accumulator, 0 between passes)
/// - `4`: `tmp` (`CALL` counter + `step` copy scratch, 0 between passes)
/// - `5`: `tmp2` (inner `CALL` copy scratch for `acc`, 0 between passes)
///
/// One root pass maps `(acc, mult, step, 0, 0, 0) -> (mult * acc, mult + step, step, 0, 0, 0)`.
fn build_prec_call_nodes() -> Vec<Node> {
    vec![
        Node::Call {
            header: Row::new(smallvec![1], smallvec![], smallvec![4]),
            body: vec![
                Node::Ordinary(Row::new(smallvec![0], smallvec![], smallvec![3, 5])),
                Node::Ordinary(Row::new(smallvec![5], smallvec![], smallvec![0])),
            ],
        },
        Node::Ordinary(Row::new(smallvec![0], smallvec![], smallvec![])),
        Node::Ordinary(Row::new(smallvec![3], smallvec![], smallvec![0])),
        Node::Ordinary(Row::new(smallvec![4], smallvec![], smallvec![1])),
        Node::Ordinary(Row::new(smallvec![2], smallvec![], smallvec![1, 4])),
        Node::Ordinary(Row::new(smallvec![4], smallvec![], smallvec![2])),
    ]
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

fn get_prec_template() -> Option<&'static CachedPRecTemplate> {
    PREC_CALL_TEMPLATE
        .get_or_init(|| {
            let nodes = build_prec_call_nodes();
            let ops_count = count_ast_instructions(&nodes);
            let lim = Limits::d0();
            let (pid, order) = encode(&nodes, &lim).ok()?;
            let decoded = decode(&pid, &lim, None).ok()?;
            let ir = lower_tree(&decoded).ok()?;
            if ir.width != 6 || ir.depth != 1 || ir.has_deltas || !ir.has_calls {
                return None;
            }
            let mut var_slots = [0usize; 6];
            for (orig, slot) in var_slots.iter_mut().enumerate() {
                *slot = order.iter().position(|&o| o == orig as u32)?;
            }
            Some(CachedPRecTemplate {
                pid: pid.to_decimal_string(),
                ir,
                ops_count,
                var_slots,
            })
        })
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
    // Guard literal verification cost against astronomical multiplier timers.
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
    if init_encoded[out_enc] != seq[0] {
        return None;
    }

    // Strictly verify EVERY term `seq[1..]` via exact literal hierarchical evaluation!
    let bgt = BitBudget::default();
    let mut cur = init_encoded.clone();
    for expected in seq.iter().skip(1) {
        let step_res = eval_region_literal(&tpl.ir, &cur, &Nat::ONE, None, &bgt).ok()?;
        cur = step_res.values;
        if &cur[out_enc] != expected {
            return None;
        }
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
    })
}
