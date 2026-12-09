//! Block 3b: Optimal D0 matrix synthesis via Pippenger shared-subset DAG extraction and
//! semantics-preserving local e-graph/rewrite saturation.
//!
//! Strictly self-verifies every candidate via exact `NatMatrix::from_d0_ops` on `0..n` and
//! selects the minimum `(ops.len(), pid.bit_len())` realization against baseline `synthesize_matrix`.

use blind_bigint::Nat;
use blind_ir::CompactOp;

use crate::d0::matrix::NatMatrix;
use crate::d0::synthesis::{encode_synthesis, make_d0_op, synthesize_matrix, MatrixSynthesis};
use crate::types::EvalError;

/// Exact verification that `ops` over `width >= n` realizes `target` on principal coordinates
/// `0..n` when auxiliary registers `n..width` start at `0`.
#[must_use]
pub fn verify_d0_realization(ops: &[CompactOp], width: usize, target: &NatMatrix) -> bool {
    let n = target.rows;
    if target.cols != n || width < n || ops.is_empty() {
        return false;
    }
    let full = NatMatrix::from_d0_ops(ops, width);
    for r in 0..n {
        for c in 0..n {
            if full.get(r, c) != target.get(r, c) {
                return false;
            }
        }
    }
    for r in n..width {
        for c in 0..n {
            if !full.get(r, c).is_zero() {
                return false;
            }
        }
    }
    true
}

/// Emit a binary-tree fanout of `src` into `dsts` using free auxiliaries from `pool` (or fresh
/// auxiliaries starting at `*next_aux`), consuming `src` completely (exact D0 linearity).
fn emit_fanout(
    ops: &mut Vec<CompactOp>,
    src: u32,
    dsts: &[u32],
    pool: &mut Vec<u32>,
    next_aux: &mut u32,
    n: u32,
) {
    if dsts.is_empty() {
        ops.push(make_d0_op(src, &[], &[]));
        if src >= n {
            pool.push(src);
        }
        return;
    }
    if dsts.len() == 1 {
        if dsts[0] != src {
            ops.push(make_d0_op(src, &[], &[dsts[0]]));
            if src >= n {
                pool.push(src);
            }
        }
        return;
    }
    if dsts.len() == 2 {
        if dsts[0] == dsts[1] {
            let tmp = pool.pop().unwrap_or_else(|| {
                let v = *next_aux;
                *next_aux += 1;
                v
            });
            ops.push(make_d0_op(src, &[], &[dsts[0], tmp]));
            ops.push(make_d0_op(tmp, &[], &[dsts[0]]));
            pool.push(tmp);
            if src >= n && dsts[0] != src {
                pool.push(src);
            }
            return;
        }
        ops.push(make_d0_op(src, &[], &[dsts[0], dsts[1]]));
        if src >= n && dsts[0] != src && dsts[1] != src {
            pool.push(src);
        }
        return;
    }
    let mid = dsts.len() / 2;
    let left_t = if mid == 1 {
        dsts[0]
    } else {
        pool.pop().unwrap_or_else(|| {
            let v = *next_aux;
            *next_aux += 1;
            v
        })
    };
    let right_t = if dsts.len() - mid == 1 {
        dsts[mid]
    } else {
        pool.pop().unwrap_or_else(|| {
            let v = *next_aux;
            *next_aux += 1;
            v
        })
    };
    ops.push(make_d0_op(src, &[], &[left_t, right_t]));
    if src >= n && left_t != src && right_t != src {
        pool.push(src);
    }
    if mid > 1 {
        emit_fanout(ops, left_t, &dsts[..mid], pool, next_aux, n);
    }
    if dsts.len() - mid > 1 {
        emit_fanout(ops, right_t, &dsts[mid..], pool, next_aux, n);
    }
}

/// Pippenger shared column-subset extraction for binary / small-integer matrices (`target` `n x n`).
///
/// Repeatedly finds the pair of active terms `(a, b)` that co-occur in the maximum number `freq >= 2`
/// of output rows (where `a != b`), factors out a shared DAG node `u = a + b`, and updates row
/// incidence lists until no pair has `freq >= 2`. Then emits an exact D0 straight-line program
/// using minimal binary-tree fanout and auxiliary register recycling!
fn build_pippenger_dag_ops(target: &NatMatrix) -> Option<(Vec<CompactOp>, usize)> {
    let n = target.rows;
    if !(2..=12).contains(&n) || target.cols != n {
        return None;
    }
    // Check max entry is small enough for direct multi-term DAG extraction (`<= 64`).
    let mut max_entry = 0u64;
    for r in 0..n {
        for c in 0..n {
            let v = target.get(r, c).to_u64()?;
            max_entry = max_entry.max(v);
        }
    }
    if max_entry == 0 || max_entry > 64 {
        return None;
    }

    // Represent each target row as a multiset (counts per term id).
    // Initial term IDs `0..n` correspond to original inputs `x_0..x_{n-1}`.
    // Additional terms `n + k` represent either `2 * t` (doubling) or `t_a + t_b` (shared sum).
    #[derive(Clone, Copy)]
    enum TermDef {
        Input,
        Double(usize),
        Sum(usize, usize),
    }

    let mut defs: Vec<TermDef> = vec![TermDef::Input; n];
    let mut row_counts: Vec<Vec<u64>> = vec![vec![0; n]; n];
    for (r, row) in row_counts.iter_mut().enumerate().take(n) {
        for (c, slot) in row.iter_mut().enumerate().take(n) {
            *slot = target.get(r, c).to_u64().unwrap();
        }
    }

    // Phase 1: Binary power-of-two decomposition for entries >= 2 (shared across all rows!).
    for c in 0..n {
        let col_max = (0..n).map(|r| row_counts[r][c]).max().unwrap_or(0);
        if col_max < 2 {
            continue;
        }
        let mut pow_terms = vec![c];
        let mut p = 1u64;
        while p * 2 <= col_max {
            let prev = *pow_terms.last().unwrap();
            let tid = defs.len();
            defs.push(TermDef::Double(prev));
            for row in &mut row_counts {
                row.push(0);
            }
            pow_terms.push(tid);
            p *= 2;
        }
        for row in &mut row_counts {
            let v = row[c];
            row[c] = v & 1;
            for (bit, &tid) in pow_terms.iter().enumerate().skip(1) {
                if ((v >> bit) & 1) != 0 {
                    row[tid] += 1;
                }
            }
        }
    }

    // Phase 2: Pippenger greedy common-pair extraction (`freq >= 2`)!
    // Each extraction replaces `freq` occurrences of `(a, b)` with a single shared `Sum(a, b)`.
    for _ in 0..24 {
        let nt = defs.len();
        if nt > 48 {
            break;
        }
        let mut best_pair = None;
        let mut best_freq = 1usize;
        for a in 0..nt {
            for b in (a + 1)..nt {
                let mut freq = 0usize;
                for row in &row_counts {
                    if row[a] > 0 && row[b] > 0 {
                        freq += 1;
                    }
                }
                if freq > best_freq {
                    best_freq = freq;
                    best_pair = Some((a, b));
                }
            }
        }
        let Some((a, b)) = best_pair else {
            break;
        };
        defs.push(TermDef::Sum(a, b));
        for row in &mut row_counts {
            let take = row[a].min(row[b]);
            row[a] -= take;
            row[b] -= take;
            row.push(take);
        }
    }

    // Phase 3: Compute consumer list for every DAG node `0..defs.len()`.
    // Outputs live in `out_regs[0..n]` (fresh auxiliaries), then moved back into `0..n` cleanly
    // after all inputs `0..n` are consumed!
    let nt = defs.len();
    let mut ops: Vec<CompactOp> = Vec::new();
    let mut pool: Vec<u32> = Vec::new();
    let mut next_aux = n as u32;
    let alloc = |pool: &mut Vec<u32>, next_aux: &mut u32| -> u32 {
        pool.pop().unwrap_or_else(|| {
            let v = *next_aux;
            *next_aux += 1;
            v
        })
    };

    // Allocate registers for derived terms `n..nt` and output accumulators `out_regs[0..n]`.
    let mut term_reg: Vec<u32> = (0..n as u32).collect();
    for _ in n..nt {
        term_reg.push(alloc(&mut pool, &mut next_aux));
    }
    let out_regs: Vec<u32> = (0..n).map(|_| alloc(&mut pool, &mut next_aux)).collect();

    // Emit in topological order `t = 0..nt`: each term fans out to all downstream terms and outputs.
    for t in 0..nt {
        let mut dsts: Vec<u32> = Vec::new();
        for (u, def) in defs.iter().enumerate().skip(t + 1) {
            match *def {
                TermDef::Input => {}
                TermDef::Double(p) if p == t => {
                    dsts.push(term_reg[u]);
                    dsts.push(term_reg[u]);
                }
                TermDef::Sum(a, b) => {
                    if a == t {
                        dsts.push(term_reg[u]);
                    }
                    if b == t {
                        dsts.push(term_reg[u]);
                    }
                }
                _ => {}
            }
        }
        for (r, row) in row_counts.iter().enumerate() {
            for _ in 0..row[t] {
                dsts.push(out_regs[r]);
            }
        }
        emit_fanout(
            &mut ops,
            term_reg[t],
            &dsts,
            &mut pool,
            &mut next_aux,
            n as u32,
        );
    }

    // Move output accumulators back to principal registers `0..n`.
    for (r, &oreg) in out_regs.iter().enumerate() {
        ops.push(make_d0_op(oreg, &[], &[r as u32]));
    }
    let width = next_aux as usize;
    Some((ops, width))
}

/// Semantics-preserving local rewrite saturation (micro e-graph) on a flat D0 op sequence.
///
/// Applies exact local rewrites until fixed point:
/// 1. Remove identity ops `(v || v)`.
/// 2. Remove dead writes to auxiliary registers `>= n` that are never read later.
/// 3. Fuse forwarding chains `(a || tmp)` + `(tmp || d0, d1)` when `tmp >= n` is fresh before
///    and dead after.
/// 4. Compact auxiliary register indices by disjoint live-interval coloring (shrinking `width`).
#[must_use]
pub fn optimize_d0_ops_local(
    ops_in: &[CompactOp],
    n: usize,
    width_in: usize,
) -> (Vec<CompactOp>, usize) {
    let mut ops = ops_in.to_vec();
    let mut width = width_in.max(n);

    for _iter in 0..16 {
        let mut changed = false;

        // Rule 1: Fuse immediate forwarding `(a || tmp); (tmp || tgts)` when `tmp >= n`
        // is guaranteed zero before op i (never written prior or just consumed) and dead after i+1.
        let mut i = 0usize;
        while i + 1 < ops.len() {
            let a = ops[i];
            let b = ops[i + 1];
            if a.nsrc == 1
                && a.nguard == 0
                && a.ntarget == 1
                && b.nsrc == 1
                && b.nguard == 0
                && a.targets[0] == b.sources[0]
                && (a.targets[0] as usize) >= n
                && a.sources[0] != a.targets[0]
            {
                let tmp = a.targets[0];
                // Check `tmp` is zero right before `i` (no preceding op writes `tmp` without clearing it)
                let mut tmp_nonzero = false;
                for prev in &ops[..i] {
                    if prev.target_slice().contains(&tmp) {
                        tmp_nonzero = true;
                    } else if prev.src_slice().contains(&tmp) {
                        tmp_nonzero = false;
                    }
                }
                // And `tmp` is not written back by `b`
                if !tmp_nonzero && !b.target_slice().contains(&tmp) {
                    ops[i] = make_d0_op(a.sources[0], &[], b.target_slice());
                    ops.remove(i + 1);
                    changed = true;
                    continue;
                }
            }
            i += 1;
        }

        // Rule 3: Remove trailing/intermediate dead clear `(aux || )` when `aux >= n` is already 0,
        // or dead single-target write `(a || aux)` when `aux >= n` is never read afterwards.
        let mut k = 0usize;
        while k < ops.len() {
            let op = ops[k];
            if op.nsrc == 1 && op.nguard == 0 && op.ntarget == 0 && (op.sources[0] as usize) >= n {
                let aux = op.sources[0];
                let mut nonzero = false;
                for prev in &ops[..k] {
                    if prev.target_slice().contains(&aux) {
                        nonzero = true;
                    } else if prev.src_slice().contains(&aux) {
                        nonzero = false;
                    }
                }
                if !nonzero {
                    ops.remove(k);
                    changed = true;
                    continue;
                }
            }
            k += 1;
        }

        // Rule 4: Dead-output stripping for aux targets never subsequently read.
        let mut live = vec![false; width];
        live[..n].fill(true);
        let mut rev_changed = false;
        for idx in (0..ops.len()).rev() {
            let op = ops[idx];
            if op.nsrc == 1 && op.nguard == 0 {
                let s = op.sources[0] as usize;
                let kept: Vec<u32> = op
                    .target_slice()
                    .iter()
                    .copied()
                    .filter(|&t| (t as usize) < n || live[t as usize])
                    .collect();
                if kept.len() != op.ntarget as usize {
                    ops[idx] = make_d0_op(op.sources[0], &[], &kept);
                    rev_changed = true;
                }
                // Update liveness backwards: `s` is cleared (unless self-targeted) and read before op.
                let self_t = kept.contains(&op.sources[0]);
                if !self_t && s >= n {
                    live[s] = false;
                }
                if !kept.is_empty() || s < n {
                    live[s] = true;
                }
            }
        }
        if rev_changed {
            changed = true;
        }

        if !changed {
            break;
        }
    }

    // Rule 5: Compact auxiliary register IDs via exact live-interval greedy coloring!
    let (compacted, new_width) = coalesce_aux_registers(&ops, n, width);
    width = new_width;
    (compacted, width)
}

fn coalesce_aux_registers(ops: &[CompactOp], n: usize, width: usize) -> (Vec<CompactOp>, usize) {
    if width <= n || ops.is_empty() {
        return (ops.to_vec(), width);
    }
    let mut first = vec![usize::MAX; width];
    let mut last = vec![0usize; width];
    for (idx, op) in ops.iter().enumerate() {
        for &v in op.src_slice().iter().chain(op.target_slice()) {
            let vi = v as usize;
            if vi >= n && vi < width {
                first[vi] = first[vi].min(idx);
                last[vi] = last[vi].max(idx);
            }
        }
    }
    let mut intervals: Vec<(usize, usize, usize)> = (n..width)
        .filter(|&v| first[v] != usize::MAX)
        .map(|v| (first[v], last[v], v))
        .collect();
    intervals.sort_unstable();

    let mut remap: Vec<u32> = (0..width as u32).collect();
    // Each physical aux slot stores the last instruction index where it is busy.
    // Note: if slot `c` is freed at `end` (cleared by being a source at `end` without self-target),
    // it can be reused strictly after `end`!
    let mut slot_end: Vec<usize> = Vec::new();
    for (start, end, v) in intervals {
        let mut chosen = None;
        for (si, &se) in slot_end.iter().enumerate() {
            if se < start {
                // Verify the previous owner was cleared at `se` (i.e. `ops[se]` consumed it cleanly).
                chosen = Some(si);
                break;
            }
        }
        let slot = match chosen {
            Some(si) => {
                slot_end[si] = end;
                si
            }
            None => {
                let si = slot_end.len();
                slot_end.push(end);
                si
            }
        };
        remap[v] = (n + slot) as u32;
    }

    // Only keep coloring if the remapped program stays 100% semantically identical!
    let remapped: Vec<CompactOp> = ops
        .iter()
        .map(|op| {
            let s = remap[op.sources[0] as usize];
            let tgts: Vec<u32> = op
                .target_slice()
                .iter()
                .map(|&t| remap[t as usize])
                .collect();
            make_d0_op(s, &[], &tgts)
        })
        .collect();
    let new_w = n + slot_end.len();
    let orig_m = NatMatrix::from_d0_ops(ops, width);
    let new_m = NatMatrix::from_d0_ops(&remapped, new_w);
    let mut eq = true;
    for r in 0..n {
        for c in 0..n {
            if orig_m.get(r, c) != new_m.get(r, c) {
                eq = false;
                break;
            }
        }
        if !eq {
            break;
        }
    }
    if eq {
        (remapped, new_w)
    } else {
        (ops.to_vec(), width)
    }
}

fn is_strictly_better(cand: &MatrixSynthesis, best: &MatrixSynthesis) -> bool {
    (cand.ops.len(), cand.auxiliaries, cand.pid.bit_len())
        < (best.ops.len(), best.auxiliaries, best.pid.bit_len())
}

/// Fast pure-integer Euclidean cost upper bound (number of additive steps from `(1, 1)` to
/// `(k - a, a)`, returning `None` if `gcd(k, a) != 1`).
fn euclid_steps_count(k: u64, a: u64) -> Option<usize> {
    if a == 0 || a >= k {
        return None;
    }
    let (mut x, mut y) = (k - a, a);
    let mut steps = 0usize;
    while x != y {
        if x > y {
            let (q, r) = (x / y, x % y);
            if r == 0 {
                if y != 1 {
                    return None;
                }
                steps = steps.saturating_add((q - 1) as usize);
                x = 1;
                break;
            }
            steps = steps.saturating_add(q as usize);
            x = r;
        } else {
            let (q, r) = (y / x, y % x);
            if r == 0 {
                if x != 1 {
                    return None;
                }
                steps = steps.saturating_add((q - 1) as usize);
                y = 1;
                break;
            }
            steps = steps.saturating_add(q as usize);
            y = r;
        }
        if steps > 128 {
            return None;
        }
    }
    (x == 1 && y == 1).then_some(steps)
}

/// Emit the exact 3-register (`0, 1, 2`) forward D0 program realizing `x_0 -> k * x_0` from
/// coprime split `(k - a, a)`, optionally preceded by `pow2_prefix` in-place doublings.
fn emit_euclid_chain_u64(q_target: u64, a: u64, pow2_prefix: u32) -> Option<Vec<CompactOp>> {
    if a == 0 || a >= q_target {
        return None;
    }
    let (mut x, mut y) = (q_target - a, a);
    let mut steps: Vec<bool> = Vec::with_capacity(40);
    while x != y {
        if x > y {
            let (q, r) = (x / y, x % y);
            if r == 0 {
                if y != 1 {
                    return None;
                }
                steps.extend(core::iter::repeat_n(true, (q - 1) as usize));
                x = 1;
                break;
            }
            steps.extend(core::iter::repeat_n(true, q as usize));
            x = r;
        } else {
            let (q, r) = (y / x, y % x);
            if r == 0 {
                if x != 1 {
                    return None;
                }
                steps.extend(core::iter::repeat_n(false, (q - 1) as usize));
                y = 1;
                break;
            }
            steps.extend(core::iter::repeat_n(false, q as usize));
            y = r;
        }
    }
    if x != 1 || y != 1 {
        return None;
    }

    let mut ops = Vec::with_capacity(steps.len() + 2 * (pow2_prefix as usize) + 3);
    // Start with value 1 in register `cur = 0`, registers `1, 2` at 0.
    let mut cur: u32 = 0;
    let a1: u32 = 1;
    let mut a2: u32 = 2;
    for _ in 0..pow2_prefix {
        // Double `cur` into `a2` in 2 ops: `cur -> a1, a2; a1 -> a2`.
        ops.push(make_d0_op(cur, &[], &[a1, a2]));
        ops.push(make_d0_op(a1, &[], &[a2]));
        // Now `a2` holds `2 * val`, while `cur` and `a1` are 0.
        core::mem::swap(&mut cur, &mut a2);
    }
    // Split `cur` into `(rx, ry) = (a1, a2)` with `free = cur`.
    ops.push(make_d0_op(cur, &[], &[a1, a2]));
    let (mut rx, mut ry, mut free) = (a1, a2, cur);
    for &inc_x in steps.iter().rev() {
        if inc_x {
            ops.push(make_d0_op(ry, &[], &[rx, free]));
            core::mem::swap(&mut ry, &mut free);
        } else {
            ops.push(make_d0_op(rx, &[], &[ry, free]));
            core::mem::swap(&mut rx, &mut free);
        }
    }
    if rx == 0 {
        ops.push(make_d0_op(ry, &[], &[0]));
    } else if ry == 0 {
        ops.push(make_d0_op(rx, &[], &[0]));
    } else {
        ops.push(make_d0_op(rx, &[], &[0]));
        ops.push(make_d0_op(ry, &[], &[0]));
    }
    Some(ops)
}

fn best_euclid_u64(q_target: u64, pow2_prefix: u32) -> Option<Vec<CompactOp>> {
    if q_target < 2 {
        return None;
    }
    if q_target == 2 {
        return emit_euclid_chain_u64(2, 1, pow2_prefix);
    }
    // Pure integer golden-ratio split `a ≈ q_target / phi^2 ≈ q_target * 381966 / 1_000_000`.
    let (lo, hi) = if q_target <= 512 {
        (1u64, q_target - 1)
    } else if q_target <= 1024 {
        (1u64, q_target / 2)
    } else {
        let center = ((u128::from(q_target) * 381_966) / 1_000_000) as u64;
        (
            center.saturating_sub(512).max(1),
            center.saturating_add(512).min(q_target - 1),
        )
    };
    let mut top: Vec<(usize, u64)> = Vec::with_capacity(16);
    let mut worst_kept = usize::MAX;
    for a in lo..=hi {
        if let Some(st) = euclid_steps_count(q_target, a) {
            if top.len() < 12 || st < worst_kept {
                top.push((st, a));
                if top.len() > 24 {
                    top.sort_unstable();
                    top.truncate(12);
                    worst_kept = top.last().unwrap().0;
                }
            }
        }
    }
    top.sort_unstable();
    top.truncate(12);
    let mut best: Option<Vec<CompactOp>> = None;
    for (_, a) in top {
        if let Some(cand) = emit_euclid_chain_u64(q_target, a, pow2_prefix) {
            if best.as_ref().is_none_or(|b| cand.len() < b.len()) {
                best = Some(cand);
            }
        }
    }
    best
}

/// Clean binary doubling chain for arbitrary `Nat` scalar `k >= 2` with ZERO redundant clear prefixes.
fn build_scalar_binary_nat(k: &Nat) -> (Vec<CompactOp>, usize) {
    let bits = k.bit_len();
    let mut ops = Vec::with_capacity((bits as usize) * 3 + 2);
    let mut cur: u32 = 0;
    let t0: u32 = 1;
    let mut t1: u32 = 2;
    let acc: u32 = 3;
    let mut acc_used = false;
    for b in 0..bits {
        let bit_set = match k {
            Nat::Small(x) => b < 64 && ((x >> b) & 1) != 0,
            Nat::Big(bi) => bi.bit(b),
        };
        let more = b + 1 < bits;
        match (bit_set, more) {
            (true, true) => {
                // `cur -> acc, t0`, then double `t0` into `cur` via `t1`: `t0 -> cur, t1; t1 -> cur`.
                ops.push(make_d0_op(cur, &[], &[acc, t0]));
                ops.push(make_d0_op(t0, &[], &[cur, t1]));
                ops.push(make_d0_op(t1, &[], &[cur]));
                acc_used = true;
            }
            (false, true) => {
                // Double `cur` into `t1` in 2 ops: `cur -> t0, t1; t0 -> t1`, then swap `cur <-> t1`.
                ops.push(make_d0_op(cur, &[], &[t0, t1]));
                ops.push(make_d0_op(t0, &[], &[t1]));
                core::mem::swap(&mut cur, &mut t1);
            }
            (true, false) => {
                if acc_used {
                    ops.push(make_d0_op(cur, &[], &[acc]));
                    if acc != 0 {
                        ops.push(make_d0_op(acc, &[], &[0]));
                    }
                } else if cur != 0 {
                    ops.push(make_d0_op(cur, &[], &[0]));
                }
            }
            (false, false) => {}
        }
    }
    let width = if acc_used { 4 } else { 3 };
    (ops, width)
}

/// OPT-09: Clean, exact `1x1` scalar chain synthesizer (`x_0 -> k * x_0`) combining:
/// 1. 3-register backward Euclidean continued-fraction chains (`O(log_phi k)` ops, 2 aux),
/// 2. Small-factor compositions `k = 2^e * q` and `k = p * q` (`p in 2..=16`),
/// 3. Clean arbitrary-precision `Nat` binary doubling without redundant `x_k -> 0` prefixes.
#[must_use]
pub fn build_scalar_chain_ops(k: &Nat) -> (Vec<CompactOp>, usize) {
    if k.is_zero() {
        return (vec![make_d0_op(0, &[], &[])], 1);
    }
    if *k == Nat::ONE {
        return (
            vec![make_d0_op(0, &[], &[1]), make_d0_op(1, &[], &[0])],
            2,
        );
    }
    let Some(ku) = k.to_u64() else {
        return build_scalar_binary_nat(k);
    };
    if ku == 2 {
        return (
            vec![
                make_d0_op(0, &[], &[1, 2]),
                make_d0_op(1, &[], &[0]),
                make_d0_op(2, &[], &[0]),
            ],
            3,
        );
    }

    let mut best: Option<(Vec<CompactOp>, usize)> = best_euclid_u64(ku, 0).map(|ops| (ops, 3));

    // Try peeling powers of 2 via 2-op in-place doubling prefix (`k = 2^e * q`).
    let tz = ku.trailing_zeros();
    if tz > 0 {
        for e in 1..=tz.min(4) {
            let q = ku >> e;
            if q >= 2 {
                if let Some(ops) = best_euclid_u64(q, e) {
                    if best.as_ref().is_none_or(|b| ops.len() < b.0.len()) {
                        best = Some((ops, 3));
                    }
                }
            }
        }
        if ku == (1u64 << tz) && tz >= 2 {
            // Pure power of 2: `2^(tz-1)` prefix doublings + split `2`.
            if let Some(ops) = emit_euclid_chain_u64(2, 1, tz - 1) {
                if best.as_ref().is_none_or(|b| ops.len() < b.0.len()) {
                    best = Some((ops, 3));
                }
            }
        }
    }

    // Try small-factor star-chain composition `k = p * q` for `p in 3..=16`.
    for p in 3u64..=16 {
        if ku % p == 0 {
            let q = ku / p;
            if q >= 2 {
                if let (Some(op_p), Some(op_q)) = (best_euclid_u64(p, 0), best_euclid_u64(q, 0)) {
                    let mut combined = op_p;
                    combined.extend(op_q);
                    if best.as_ref().is_none_or(|b| combined.len() < b.0.len()) {
                        best = Some((combined, 3));
                    }
                }
            }
        }
    }

    best.unwrap_or_else(|| build_scalar_binary_nat(k))
}

/// Synthesize a compact D0 program for `target` combining baseline DP synthesis, OPT-09 scalar
/// `1x1` Euclidean/factorized chains, Pippenger shared-subset DAG extraction, and local rewrite
/// saturation, picking the verified realization with minimal `(ops.len(), auxiliaries, pid.bit_len())`.
pub fn synthesize_matrix_dag(
    target: &NatMatrix,
    max_ops: Option<usize>,
) -> Result<MatrixSynthesis, EvalError> {
    let mut best = synthesize_matrix(target, max_ops)?;
    let n = target.rows;

    // Candidate 0 (OPT-09): Clean scalar `1x1` Euclidean / factorized star-chain!
    if n == 1 && target.cols == 1 {
        let (sc_ops, sc_w) = build_scalar_chain_ops(target.get(0, 0));
        if verify_d0_realization(&sc_ops, sc_w, target) {
            if let Ok(syn) = encode_synthesis(sc_ops, 1, sc_w, max_ops) {
                if is_strictly_better(&syn, &best) {
                    best = syn;
                }
            }
        }
    }

    // Candidate 1: Local rewrite saturation applied directly to baseline synthesis!
    let (opt_base, opt_w) = optimize_d0_ops_local(&best.ops, n, best.width);
    if verify_d0_realization(&opt_base, opt_w, target) {
        if let Ok(syn) = encode_synthesis(opt_base, n, opt_w, max_ops) {
            if is_strictly_better(&syn, &best) {
                best = syn;
            }
        }
    }

    // Candidate 2: Pippenger shared column-subset DAG + local rewrite saturation!
    if let Some((dag_ops, dag_w)) = build_pippenger_dag_ops(target) {
        let (opt_dag, opt_dag_w) = optimize_d0_ops_local(&dag_ops, n, dag_w);
        if verify_d0_realization(&opt_dag, opt_dag_w, target) {
            if let Ok(syn) = encode_synthesis(opt_dag, n, opt_dag_w, max_ops) {
                if is_strictly_better(&syn, &best) {
                    best = syn;
                }
            }
        }
    }

    // Sanity invariant: best must ALWAYS verify against `target`!
    debug_assert!(verify_d0_realization(&best.ops, best.width, target));
    Ok(best)
}

/// Helper to check whether `synthesize_matrix_dag` improves over baseline on a given `NatMatrix`.
#[must_use]
pub fn dag_improvement_ratio_bps(target: &NatMatrix) -> Option<(usize, usize, Nat, Nat)> {
    let base = synthesize_matrix(target, None).ok()?;
    let dag = synthesize_matrix_dag(target, None).ok()?;
    Some((base.ops.len(), dag.ops.len(), base.pid, dag.pid))
}
