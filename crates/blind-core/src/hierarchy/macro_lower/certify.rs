use blind_ir::{prune_dead_at_cut, CompactOp};
use smallvec::SmallVec;

use super::emit::{mask_of, mask_opt, BitsIter};
use super::{MacroBound, MAX_CLAUSES, MAX_MACRO_PASSES};
use crate::hierarchy::call_split::certify_wcc_or_state_idempotent;

fn insert_clause(clauses: &mut SmallVec<[u128; 32]>, c: u128) {
    if c == 0 || clauses.iter().any(|&old| (old & c) == old) {
        return;
    }
    clauses.retain(|old| (c & *old) != c);
    if clauses.len() < MAX_CLAUSES {
        clauses.push(c);
    } else if let Some((idx, _)) = clauses
        .iter()
        .enumerate()
        .max_by_key(|&(_, &old)| old.count_ones())
    {
        if c.count_ones() < clauses[idx].count_ones() {
            clauses[idx] = c;
        }
    }
}

/// Project `rows` onto `active` variables (sources, guards, and `call_guard`), dropping
/// pure write-only sink targets while preserving exact firing & values on `active`.
fn project_active(
    rows: &[CompactOp],
    call_guard: Option<u32>,
) -> (Vec<u32>, Vec<CompactOp>, Vec<bool>) {
    let mut amask = mask_opt(call_guard);
    rows.iter()
        .for_each(|op| amask |= mask_of(op.src_slice()) | mask_of(op.guard_slice()));
    let active: Vec<u32> = BitsIter(amask).map(|v| v as u32).collect();
    let max_v = active.last().copied().unwrap_or(0) as usize + 1;
    let mut p2a_s = [u32::MAX; 64];
    let mut p2a_v;
    let p2a: &mut [u32] = if max_v <= 64 {
        &mut p2a_s[..max_v]
    } else {
        p2a_v = vec![u32::MAX; max_v];
        &mut p2a_v
    };
    active
        .iter()
        .enumerate()
        .for_each(|(i, &pv)| p2a[pv as usize] = i as u32);
    let (mut ws, mut proj) = (
        Vec::with_capacity(rows.len()),
        Vec::with_capacity(rows.len()),
    );
    for op in rows {
        let s: SmallVec<[u32; 2]> = op.src_slice().iter().map(|&v| p2a[v as usize]).collect();
        let g: SmallVec<[u32; 2]> = op.guard_slice().iter().map(|&v| p2a[v as usize]).collect();
        let (mut t, mut sink) = (SmallVec::<[u32; 2]>::new(), false);
        for &tv in op.target_slice() {
            if (tv as usize) < max_v && p2a[tv as usize] != u32::MAX {
                t.push(p2a[tv as usize]);
            } else {
                sink = true;
            }
        }
        ws.push(sink);
        proj.push(CompactOp::from_slices(&s, &g, &t));
    }
    (active, proj, ws)
}

/// Exact clause-based multi-pass zero-flow certifier (deltas, guards, dead-sink projection).
fn clause_zero_flow_bound(
    ops: &[CompactOp],
    width: usize,
    guard_local: Option<usize>,
    mut full: bool,
) -> Option<MacroBound> {
    if width > 128 {
        return None;
    }
    let g_bit = guard_local.map(|g| 1u128 << g);
    let mut clauses: SmallVec<[u128; 32]> = SmallVec::new();
    for pass in 1..=(MAX_MACRO_PASSES + 1) {
        let mut live = 0usize;
        for op in ops {
            let req = mask_of(op.src_slice()) | mask_of(op.guard_slice());
            if clauses.iter().any(|&c| (c & req) == c) {
                continue;
            }
            live += 1;
            insert_clause(&mut clauses, req);
            let tgt = mask_of(op.target_slice());
            if tgt != 0 {
                clauses.retain(|c| (*c & tgt) == 0);
            }
        }
        if live == 0 {
            return Some(MacroBound {
                passes: pass - 1,
                full,
            });
        }
        if let Some(gb) = g_bit {
            if pass <= MAX_MACRO_PASSES && clauses.contains(&gb) {
                return Some(MacroBound {
                    passes: pass,
                    full: false,
                });
            }
            // Any execution continuing to pass+1 has `call_guard > 0`, resolving `gb` out of clauses.
            let mut refined: SmallVec<[u128; 32]> = SmallVec::new();
            let mut stripped_any = false;
            for &c in &clauses {
                if (c & gb) != 0 {
                    stripped_any = true;
                    insert_clause(&mut refined, c & !gb);
                } else {
                    insert_clause(&mut refined, c);
                }
            }
            if stripped_any {
                full = false;
                clauses = refined;
            }
        }
    }
    None
}

/// Exact face-symbolic fixed-point certifier on projected active vars (non-delta ops),
/// verifying every write-only sink target also receives zero flow after `bound` passes.
fn symbolic_active_bound(
    ops: &[CompactOp],
    w: usize,
    writes_sink: &[bool],
    guard_local: Option<usize>,
) -> Option<MacroBound> {
    if ops.len() > 32 || ops.iter().any(CompactOp::is_delta) {
        return None;
    }
    let cond = ops.iter().any(|op| op.nguard > 0);
    if w > if cond { 6 } else { 12 } {
        return None;
    }
    if w == 0 {
        return Some(MacroBound {
            passes: 0,
            full: true,
        });
    }
    let all = (1usize << w) - 1;
    let (mut bound, mut full) = (0usize, true);
    // Test all-positive mask first so unbounded guarded callees abort on iteration #1.
    for mask in (if cond { 0..=all } else { all..=all }).rev() {
        if guard_local.is_some_and(|obs| (mask >> obs) & 1 == 0) {
            continue;
        }
        let mut st = [[0u128; 12]; 12];
        for (i, row) in st.iter_mut().enumerate().take(w) {
            row[i] = u128::from((mask >> i) & 1 != 0);
        }
        let mut ok = false;
        for elapsed in 1..=(MAX_MACRO_PASSES + 1) {
            let before = st;
            let mut sink_fired = false;
            for (op, &ws) in ops.iter().zip(writes_sink) {
                let s = op.sources[0] as usize;
                let zero = |v: usize| st[v][..w].iter().all(|&x| x == 0);
                if zero(s) || op.guard_slice().iter().any(|&g| zero(g as usize)) {
                    continue;
                }
                sink_fired |= ws;
                let amt = core::mem::take(&mut st[s]);
                for &t in op.target_slice() {
                    for (dst, &src) in st[t as usize][..w].iter_mut().zip(&amt[..w]) {
                        *dst = dst.checked_add(src)?;
                    }
                }
            }
            if guard_local.is_some_and(|o| st[o][..w].iter().all(|&x| x == 0)) {
                if elapsed > MAX_MACRO_PASSES {
                    return None;
                }
                (bound, full, ok) = (bound.max(elapsed), false, true);
                break;
            }
            if !sink_fired && before[..w] == st[..w] {
                bound = bound.max(elapsed - 1);
                if !cond && guard_local.is_some_and(|o| st[o][o] == 0) {
                    full = false;
                }
                ok = true;
                break;
            }
        }
        if !ok {
            return None;
        }
    }
    if !cond && full {
        if let Some(obs) = guard_local {
            let mut st = [0u128; 12];
            st[obs] = 1;
            for _ in 0..bound {
                for op in ops {
                    let amt = core::mem::take(&mut st[op.sources[0] as usize]);
                    for &t in op.target_slice() {
                        st[t as usize] = st[t as usize].checked_add(amt)?;
                    }
                }
                if st[obs] == 0 {
                    full = false;
                    break;
                }
            }
        }
    }
    Some(MacroBound {
        passes: bound,
        full,
    })
}

pub(super) fn certify_single_pruned(
    pruned: &[CompactOp],
    call_guard: Option<u32>,
    priv_base: usize,
) -> Option<MacroBound> {
    if pruned.is_empty() {
        return Some(MacroBound {
            passes: 0,
            full: true,
        });
    }
    let full = call_guard.is_none_or(|g| !pruned.iter().any(|op| op.src_slice().contains(&g)));
    if pruned.len() == 1 {
        return Some(MacroBound { passes: 1, full });
    }
    if let Some(g) = call_guard {
        if !pruned.iter().any(|op| op.target_slice().contains(&g))
            && pruned
                .iter()
                .any(|op| !op.is_delta() && op.sources[0] == g && op.nguard == 0)
        {
            return Some(MacroBound {
                passes: 1,
                full: false,
            });
        }
    }
    let (active_vars, active_ops, writes_sink) = project_active(pruned, call_guard);
    let gl = call_guard.and_then(|g| active_vars.binary_search(&g).ok());
    if let Some(b) = clause_zero_flow_bound(&active_ops, active_vars.len(), gl, full) {
        return Some(b);
    }
    if let Some(b) = symbolic_active_bound(
        &active_ops,
        active_vars.len(),
        &writes_sink,
        if full { None } else { gl },
    ) {
        return Some(b);
    }
    crate::hierarchy::call_split::certify_state_idempotent_bound(
        &active_ops,
        &active_vars,
        &writes_sink,
        gl,
        priv_base,
    )
}

pub(super) fn certify_flat_callee_bound_priv(
    ops: &[CompactOp],
    width: usize,
    call_guard: Option<u32>,
    priv_base: usize,
) -> Option<(Vec<CompactOp>, MacroBound)> {
    let pruned = prune_dead_at_cut(ops, width);
    if pruned.is_empty() {
        return Some((
            pruned,
            MacroBound {
                passes: 0,
                full: true,
            },
        ));
    }
    let full = call_guard.is_none_or(|g| !pruned.iter().any(|op| op.src_slice().contains(&g)));
    if pruned.len() == 1 {
        return Some((pruned, MacroBound { passes: 1, full }));
    }
    if let Some(g) = call_guard {
        if !pruned.iter().any(|op| op.target_slice().contains(&g))
            && pruned
                .iter()
                .any(|op| !op.is_delta() && op.sources[0] == g && op.nguard == 0)
        {
            return Some((
                pruned,
                MacroBound {
                    passes: 1,
                    full: false,
                },
            ));
        }
    }
    let (active_vars, active_ops, writes_sink) = project_active(&pruned, call_guard);
    let gl = call_guard.and_then(|g| active_vars.binary_search(&g).ok());
    if let Some(b) = clause_zero_flow_bound(&active_ops, active_vars.len(), gl, full) {
        return Some((pruned, b));
    }
    if let Some(b) = symbolic_active_bound(
        &active_ops,
        active_vars.len(),
        &writes_sink,
        if full { None } else { gl },
    ) {
        return Some((pruned, b));
    }
    certify_wcc_or_state_idempotent(
        &pruned,
        width,
        call_guard,
        priv_base,
        &active_vars,
        &active_ops,
        &writes_sink,
        gl,
        |wcc, wg| certify_single_pruned(wcc, wg, priv_base),
    )
    .map(|b| (pruned, b))
}

pub(crate) fn certify_flat_callee_bound_priv_pub(
    ops: &[CompactOp],
    width: usize,
    call_guard: Option<u32>,
    priv_base: usize,
) -> Option<(Vec<CompactOp>, MacroBound)> {
    certify_flat_callee_bound_priv(ops, width, call_guard, priv_base)
}

/// Pre-prune dead ops and certify an exact `MacroBound` (`passes <= 6`) for a flat callee body.
#[must_use]
pub fn certify_flat_callee_bound(
    ops: &[CompactOp],
    width: usize,
    call_guard: Option<u32>,
) -> Option<(Vec<CompactOp>, MacroBound)> {
    certify_flat_callee_bound_priv(ops, width, call_guard, usize::MAX)
}
