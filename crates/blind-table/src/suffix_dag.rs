//! Vertical Suffix-DAG over `pid-tree-v1` programs.
//!
//! Exploits the structural sharing of `pid-tree-v1` (where consecutive PIDs share trailing
//! instruction suffixes `ops[1..]`) to group rows into a vertical DAG, filter optional
//! irreducible primes via `blind_ir::prime_factorize_l0`, and memoize `(suffix_id, mid_state)`
//! across the window for exact, high-throughput evaluation.

use blind_bigint::Nat;
use blind_codec::{decode, Limits};
use blind_core::l0::decode_l0_u64_to_compact;
use blind_core::literal::{step_ops_nat, try_step_ops_u128, try_step_ops_u64};
use blind_ir::{
    classify_prime_sieve_region, irreducible_prime_hash_l0, lower_tree, prime_factorize_l0,
    prime_factorize_region, CompactOp, PrimeSieveClass, RegionIr,
};
use core::hash::BuildHasherDefault;
use std::sync::Arc;

use crate::classify::{
    classify_transition_nat, classify_transition_u128, classify_transition_u64, CellCode,
    FastHashMap,
};
use crate::godel::{GodelSieveWindow, OpNoOpFilter};

const MAX_STACK_OPS: usize = 32;

/// One decoded row in a table window `[p0, p0 + rows)`.
#[derive(Clone, Debug)]
pub struct DecodedRow {
    pub pid: Nat,
    pub pid_str: String,
    pub width: usize,
    pub is_prime: bool,
    pub prime_factors: usize,
    pub ops: Option<Vec<CompactOp>>,
    pub region: Option<Arc<RegionIr>>,
    pub suffix_id: Option<usize>,
}

/// A shared trailing suffix `ops[1..]` across one or more flat L0 rows.
#[derive(Clone, Debug)]
pub struct SuffixGroup {
    pub suffix_id: usize,
    pub width: usize,
    pub suffix_ops: Vec<CompactOp>,
    pub row_indices: Vec<usize>,
    pub filter: OpNoOpFilter,
    pub write_vars: Vec<u32>,
}

/// Decoded vertical Suffix-DAG covering the rendered rows of a window.
#[derive(Clone, Debug)]
pub struct SuffixDag {
    pub rows: Vec<DecodedRow>,
    pub groups: Vec<SuffixGroup>,
    pub hierarchical_rows: Vec<usize>,
    pub max_width: usize,
    pub primes_rendered: u64,
    pub suffix_sharing_x100: u32,
}

#[derive(Clone, Copy, Debug)]
struct CachedCell {
    code_other_nz: u8,
    mag_other_nz: u8,
    code_other_zero: u8,
    mag_other_zero: u8,
}

/// Exact zero-allocation necessary condition for `prime_factorize_l0(ops, width).is_irreducible_prime`.
///
/// Any program failing this check is guaranteed to have either `strict.is_strictly_reduced()`,
/// a passive sink, a constant guard, or `factors.len() != 1` (zero false negatives).
#[inline]
fn can_be_irreducible_prime(ops: &[CompactOp], width: usize) -> bool {
    if ops.is_empty() || width == 0 {
        return false;
    }
    if width > 64 {
        return ops.iter().all(|o| o.nsrc > 0);
    }
    let mut read_mask = 0u64;
    let mut write_mask = 0u64;
    let mut op_masks = [0u64; MAX_STACK_OPS];
    let track_cc = ops.len() <= MAX_STACK_OPS;
    for (i, op) in ops.iter().enumerate() {
        if op.nsrc == 0 {
            return false;
        }
        let mut om = 0u64;
        for &v in op.src_slice() {
            let b = 1u64 << v;
            read_mask |= b;
            write_mask |= b;
            om |= b;
        }
        for &v in op.guard_slice() {
            let b = 1u64 << v;
            read_mask |= b;
            om |= b;
        }
        for &v in op.target_slice() {
            let b = 1u64 << v;
            write_mask |= b;
            om |= b;
        }
        if track_cc {
            op_masks[i] = om;
        }
    }
    if read_mask == 0 || read_mask != write_mask {
        return false;
    }
    if track_cc && ops.len() > 1 {
        let mut comp = op_masks[0];
        loop {
            let mut changed = false;
            for &om in &op_masks[1..ops.len()] {
                if (comp & om) != 0 && (comp | om) != comp {
                    comp |= om;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        if comp != read_mask {
            return false;
        }
    }
    true
}

impl SuffixDag {
    /// Decode programs starting at `p0` under `limits`, grouping flat rows sharing identical
    /// trailing ops `ops[1..]` and `width`.
    ///
    /// When `prime_only == true`, acts as a real prime seeker: scans forward from `p0` up to
    /// `max_scan = (row_count * 512).max(4096)` PIDs until collecting `row_count` irreducible
    /// prime PIDs (or hitting `max_scan`).
    pub fn build(
        p0: &Nat,
        row_count: usize,
        limits: Limits,
        prime_only: bool,
    ) -> Result<Self, String> {
        let is_l0_fast = limits == Limits::l0();
        let mut stack_buf = [CompactOp {
            sources: [0; 2],
            guards: [0; 2],
            targets: [0; 2],
            nsrc: 0,
            nguard: 0,
            ntarget: 0,
        }; MAX_STACK_OPS];

        let mut rows = Vec::with_capacity(row_count);
        let mut groups: Vec<SuffixGroup> = Vec::new();
        let mut suffix_map: FastHashMap<(usize, Vec<CompactOp>), usize> =
            FastHashMap::with_capacity_and_hasher(row_count / 2 + 1, BuildHasherDefault::default());
        let mut hierarchical_rows = Vec::new();
        let mut max_width = 0usize;
        let mut primes_rendered = 0u64;
        let mut flat_row_count = 0u64;

        let p0_u64 = p0.to_u64();
        let max_scan: usize = if row_count == 0 {
            0
        } else if prime_only {
            row_count.saturating_mul(512).max(4096)
        } else {
            row_count
        };

        for offset in 0..max_scan {
            if rows.len() >= row_count {
                break;
            }
            let pid_u64_opt = p0_u64.and_then(|base| base.checked_add(offset as u64));

            // Ultra-fast zero-allocation prime-seeker filter for flat L0 u64 PIDs.
            if prime_only && is_l0_fast {
                if let Some(pid_u) = pid_u64_opt {
                    if let Some((len, w)) = decode_l0_u64_to_compact(pid_u, &mut stack_buf) {
                        if !can_be_irreducible_prime(&stack_buf[..len], w) {
                            continue;
                        }
                        if irreducible_prime_hash_l0(&stack_buf[..len], w).is_none() {
                            continue;
                        }
                        let pid = Nat::from_u64(pid_u);
                        let flat_ops = Some(stack_buf[..len].to_vec());
                        primes_rendered += 1;
                        if w > max_width {
                            max_width = w;
                        }
                        let row_idx = rows.len();
                        let ops_ref = flat_ops.as_deref().unwrap();
                        flat_row_count += 1;
                        let suffix_id = Some(register_suffix_group(
                            ops_ref,
                            w,
                            row_idx,
                            &mut groups,
                            &mut suffix_map,
                        ));
                        let pid_str = pid.to_decimal_string();
                        rows.push(DecodedRow {
                            pid,
                            pid_str,
                            width: w,
                            is_prime: true,
                            prime_factors: 1,
                            ops: flat_ops,
                            region: None,
                            suffix_id,
                        });
                        continue;
                    }
                }
            }

            let pid = match pid_u64_opt {
                Some(v) => Nat::from_u64(v),
                None => p0.add_u64(offset as u64),
            };

            let (flat_ops, region, width) = if is_l0_fast {
                if let Some(pid_u) = pid_u64_opt {
                    if let Some((len, w)) = decode_l0_u64_to_compact(pid_u, &mut stack_buf) {
                        (Some(stack_buf[..len].to_vec()), None, w)
                    } else {
                        let nodes = decode(&pid, &limits, None).map_err(|e| e.to_string())?;
                        let ir = lower_tree(&nodes).map_err(|e| e.to_string())?;
                        let w = ir.width;
                        let ops = ir.flat_ops().map(|s| s.to_vec());
                        (ops, Some(ir), w)
                    }
                } else {
                    let nodes = decode(&pid, &limits, None).map_err(|e| e.to_string())?;
                    let ir = lower_tree(&nodes).map_err(|e| e.to_string())?;
                    let w = ir.width;
                    let ops = ir.flat_ops().map(|s| s.to_vec());
                    (ops, Some(ir), w)
                }
            } else {
                let nodes = decode(&pid, &limits, None).map_err(|e| e.to_string())?;
                let ir = lower_tree(&nodes).map_err(|e| e.to_string())?;
                let w = ir.width;
                let ops = ir.flat_ops().map(|s| s.to_vec());
                (ops, Some(ir), w)
            };

            let (is_prime, prime_factors) = if let Some(ops) = &flat_ops {
                if ops.is_empty() {
                    (false, 0)
                } else if prime_only && !can_be_irreducible_prime(ops, width) {
                    continue;
                } else {
                    let fact = prime_factorize_l0(ops, width);
                    (fact.is_irreducible_prime, fact.factors.len())
                }
            } else if let Some(ir) = &region {
                if prime_only {
                    let (cls, _) = classify_prime_sieve_region(ir);
                    if cls != PrimeSieveClass::IrreduciblePrime {
                        continue;
                    }
                    (true, 1)
                } else {
                    let fact = prime_factorize_region(ir);
                    (fact.is_irreducible_prime, fact.factors.len())
                }
            } else {
                (false, 0)
            };

            if prime_only && !is_prime {
                continue;
            }
            if is_prime {
                primes_rendered += 1;
            }
            if width > max_width {
                max_width = width;
            }

            let row_idx = rows.len();
            let suffix_id = if let Some(ops) = &flat_ops {
                flat_row_count += 1;
                Some(register_suffix_group(
                    ops,
                    width,
                    row_idx,
                    &mut groups,
                    &mut suffix_map,
                ))
            } else {
                hierarchical_rows.push(row_idx);
                None
            };

            let pid_str = pid.to_decimal_string();
            rows.push(DecodedRow {
                pid,
                pid_str,
                width,
                is_prime,
                prime_factors,
                ops: flat_ops,
                region,
                suffix_id,
            });
        }

        let suffix_sharing_x100 = if !groups.is_empty() && flat_row_count > 0 {
            ((flat_row_count as u128 * 100) / groups.len() as u128).min(u32::MAX as u128) as u32
        } else {
            100
        };

        Ok(Self {
            rows,
            groups,
            hierarchical_rows,
            max_width,
            primes_rendered,
            suffix_sharing_x100,
        })
    }
}

fn register_suffix_group(
    ops: &[CompactOp],
    width: usize,
    row_idx: usize,
    groups: &mut Vec<SuffixGroup>,
    suffix_map: &mut FastHashMap<(usize, Vec<CompactOp>), usize>,
) -> usize {
    let suffix_slice = if ops.len() > 1 { &ops[1..] } else { &[] };
    let key = (width, suffix_slice.to_vec());
    if let Some(&existing) = suffix_map.get(&key) {
        groups[existing].row_indices.push(row_idx);
        existing
    } else {
        let sid = groups.len();
        let filter = OpNoOpFilter::from_flat_ops(suffix_slice, width);
        let mut write_vars = Vec::new();
        if filter.enabled {
            let mut wm = filter.writes_mask;
            while wm != 0 {
                write_vars.push(wm.trailing_zeros());
                wm &= wm - 1;
            }
        } else {
            write_vars.extend(0..width as u32);
        }
        groups.push(SuffixGroup {
            suffix_id: sid,
            width,
            suffix_ops: suffix_slice.to_vec(),
            row_indices: vec![row_idx],
            filter,
            write_vars,
        });
        suffix_map.insert(key, sid);
        sid
    }
}

/// Pack up to 8 small `u64` values (all `<= 255`) selected by `vars` into a single `u64` key.
#[inline]
fn try_pack_u8_key(state: &[u64], vars: &[u32]) -> Option<u64> {
    if vars.len() > 8 {
        return None;
    }
    let mut key = 0u64;
    for (idx, &v) in vars.iter().enumerate() {
        let val = state[v as usize];
        if val > 255 {
            return None;
        }
        key |= val << (idx * 8);
    }
    Some(key)
}

/// Apply one single `CompactOp` on a `u64` state slice; returns `false` on addition overflow.
#[inline]
fn try_exec_single_op_u64(op: &CompactOp, state: &mut [u64]) -> bool {
    for &g in op.guard_slice() {
        if state[g as usize] == 0 {
            return true;
        }
    }
    if op.nsrc == 1 {
        let s = op.sources[0] as usize;
        let amt = state[s];
        if amt == 0 {
            return true;
        }
        state[s] = 0;
        for &d in op.target_slice() {
            let Some(sum) = state[d as usize].checked_add(amt) else {
                return false;
            };
            state[d as usize] = sum;
        }
    } else if op.nsrc == 2 {
        let s0 = op.sources[0] as usize;
        let s1 = op.sources[1] as usize;
        let amt = state[s0].min(state[s1]);
        if amt == 0 {
            return true;
        }
        if s0 == s1 {
            state[s0] = 0;
        } else {
            state[s0] -= amt;
            state[s1] -= amt;
        }
        for &d in op.target_slice() {
            let Some(sum) = state[d as usize].checked_add(amt) else {
                return false;
            };
            state[d as usize] = sum;
        }
    }
    true
}

/// Statistics returned by Gödel Suffix-DAG evaluation.
#[derive(Clone, Copy, Debug, Default)]
pub struct GodelDagEvalStats {
    pub total_eval_slots: u64,
    pub unique_evals: u64,
    pub noop_cells: u64,
    pub suffix_memo_hits: u64,
    pub suffix_memo_misses: u64,
}

/// Evaluate all flat rows in `dag` for `OneStep` in Gödel mode using:
/// 1. O(1) bitmask no-op filter,
/// 2. Horizontal collapse per row's read-variable projection,
/// 3. Vertical Suffix-DAG memoization of `(suffix_id, mid_state_on_suffix_reads)`.
pub fn eval_godel_suffix_dag_onestep(
    dag: &SuffixDag,
    sieve: &GodelSieveWindow,
    codes: &mut [u8],
    mags: &mut [u8],
) -> GodelDagEvalStats {
    let cols = sieve.cols;
    let mut stats = GodelDagEvalStats::default();
    if cols == 0 {
        return stats;
    }

    for group in &dag.groups {
        let width = group.width;
        let suffix_ops = &group.suffix_ops;
        let has_suffix = !suffix_ops.is_empty();
        let suf_reads = &group.filter.read_vars;
        let suf_writes = &group.write_vars;

        // Per-group suffix memo: maps mid_state[suf_reads] -> delta on suf_writes (i128).
        // `None` value indicates rare u64 overflow in suffix; falls back to direct exact eval.
        let mut suf_memo_fast: FastHashMap<u64, Vec<i128>> = FastHashMap::default();
        let mut suf_memo_slow: FastHashMap<Vec<u64>, Vec<i128>> = FastHashMap::default();
        let mut suf_in_buf = vec![0u64; width];
        let mut suf_out_buf = vec![0u64; width];

        for &row_idx in &group.row_indices {
            let row = &dag.rows[row_idx];
            let ops = row.ops.as_deref().unwrap_or(&[]);
            let row_offset = row_idx * cols;
            let row_codes = &mut codes[row_offset..row_offset + cols];
            let row_mags = &mut mags[row_offset..row_offset + cols];

            if width == 0 || ops.is_empty() {
                row_codes.fill(CellCode::Identity.as_u8());
                row_mags.fill(0);
                stats.noop_cells += cols as u64;
                continue;
            }

            let row_filter = OpNoOpFilter::from_flat_ops(ops, width);
            let read_vars = &row_filter.read_vars;
            let other_mask = row_filter.width_mask & !row_filter.reads_mask;

            let mut row_memo_fast: FastHashMap<u64, CachedCell> = FastHashMap::default();
            let mut row_memo_slow: FastHashMap<Vec<u64>, CachedCell> = FastHashMap::default();
            let mut x_proj = vec![0u64; width];
            let mut mid_buf = vec![0u64; width];
            let mut y_proj = vec![0u64; width];
            let mut key_vec = Vec::with_capacity(read_vars.len());
            let mut suf_key_vec = Vec::with_capacity(suf_reads.len());

            for j in 0..cols {
                let nz_col = sieve.nz_masks[j];
                if row_filter.is_guaranteed_noop(nz_col) {
                    row_codes[j] = CellCode::Identity.as_u8();
                    row_mags[j] = 0;
                    stats.noop_cells += 1;
                    continue;
                }

                stats.total_eval_slots += 1;
                let col_vals = sieve.col_slice(j);

                if !row_filter.enabled {
                    // Very wide program (>128 vars): evaluate directly without bitmask projection.
                    let (c, m) = eval_flat_slice_exact(ops, &col_vals[..width]);
                    row_codes[j] = c;
                    row_mags[j] = m;
                    stats.unique_evals += 1;
                    if c == CellCode::Identity.as_u8() {
                        stats.noop_cells += 1;
                    }
                    continue;
                }

                let other_is_zero = (nz_col & other_mask) == 0;

                // Horizontal collapse lookup on `read_vars`.
                let fast_key = try_pack_u8_key(col_vals, read_vars);
                let cached = if let Some(fk) = fast_key {
                    row_memo_fast.get(&fk).copied()
                } else {
                    key_vec.clear();
                    for &v in read_vars {
                        key_vec.push(col_vals[v as usize]);
                    }
                    row_memo_slow.get(&key_vec).copied()
                };

                let cell = if let Some(hit) = cached {
                    hit
                } else {
                    stats.unique_evals += 1;
                    // Build projected input `x_proj` (zero outside `read_vars`).
                    x_proj.fill(0);
                    for &v in read_vars {
                        x_proj[v as usize] = col_vals[v as usize];
                    }

                    // Step 1: Execute op[0] on `mid_buf`.
                    mid_buf.copy_from_slice(&x_proj);
                    let mut exact_ok = try_exec_single_op_u64(&ops[0], &mut mid_buf);

                    // Step 2: Apply suffix `ops[1..]` via vertical Suffix-DAG memoization.
                    if exact_ok {
                        y_proj.copy_from_slice(&mid_buf);
                        if has_suffix {
                            // Build support mask of `mid_buf` for suffix no-op check.
                            let mut mid_nz = 0u128;
                            for &v in suf_reads {
                                if mid_buf[v as usize] != 0 {
                                    mid_nz |= 1u128 << v;
                                }
                            }
                            if !group.filter.is_guaranteed_noop(mid_nz) {
                                let suf_fast_key = try_pack_u8_key(&mid_buf, suf_reads);
                                let delta_opt = if let Some(sfk) = suf_fast_key {
                                    suf_memo_fast.get(&sfk)
                                } else {
                                    suf_key_vec.clear();
                                    for &v in suf_reads {
                                        suf_key_vec.push(mid_buf[v as usize]);
                                    }
                                    suf_memo_slow.get(&suf_key_vec)
                                };

                                if let Some(deltas) = delta_opt {
                                    stats.suffix_memo_hits += 1;
                                    for (&v, &d) in suf_writes.iter().zip(deltas.iter()) {
                                        let next = (y_proj[v as usize] as i128) + d;
                                        if let Ok(u) = u64::try_from(next) {
                                            y_proj[v as usize] = u;
                                        } else {
                                            exact_ok = false;
                                            break;
                                        }
                                    }
                                } else {
                                    stats.suffix_memo_misses += 1;
                                    suf_in_buf.fill(0);
                                    for &v in suf_reads {
                                        suf_in_buf[v as usize] = mid_buf[v as usize];
                                    }
                                    suf_out_buf.copy_from_slice(&suf_in_buf);
                                    if try_step_ops_u64(suffix_ops, &mut suf_out_buf) {
                                        let mut deltas = Vec::with_capacity(suf_writes.len());
                                        for &v in suf_writes {
                                            let d = (suf_out_buf[v as usize] as i128)
                                                - (suf_in_buf[v as usize] as i128);
                                            deltas.push(d);
                                            let next = (y_proj[v as usize] as i128) + d;
                                            if let Ok(u) = u64::try_from(next) {
                                                y_proj[v as usize] = u;
                                            } else {
                                                exact_ok = false;
                                            }
                                        }
                                        if let Some(sfk) = suf_fast_key {
                                            suf_memo_fast.insert(sfk, deltas);
                                        } else {
                                            suf_memo_slow.insert(suf_key_vec.clone(), deltas);
                                        }
                                    } else {
                                        exact_ok = false;
                                    }
                                }
                            }
                        }
                    }

                    let computed = if exact_ok {
                        let (c_zero, m_zero) = classify_transition_u64(&x_proj, &y_proj);
                        let (c_nz, m_nz) = if c_zero == CellCode::HaltOrZero.as_u8() {
                            // If variables outside R are nonzero, y cannot be all-zero:
                            // since y_proj == 0 and x_proj != 0, net delta = -sum(x_proj) < 0 -> Shrink!
                            (CellCode::Shrink.as_u8(), m_zero)
                        } else {
                            (c_zero, m_zero)
                        };
                        CachedCell {
                            code_other_nz: c_nz,
                            mag_other_nz: m_nz,
                            code_other_zero: c_zero,
                            mag_other_zero: m_zero,
                        }
                    } else {
                        // Overflowed u64: compute both variants exactly via u128/Nat.
                        let (c_zero, m_zero) = eval_flat_slice_exact(ops, &x_proj);
                        let (c_nz, m_nz) = if c_zero == CellCode::HaltOrZero.as_u8() {
                            (CellCode::Shrink.as_u8(), m_zero)
                        } else {
                            (c_zero, m_zero)
                        };
                        CachedCell {
                            code_other_nz: c_nz,
                            mag_other_nz: m_nz,
                            code_other_zero: c_zero,
                            mag_other_zero: m_zero,
                        }
                    };

                    if let Some(fk) = fast_key {
                        row_memo_fast.insert(fk, computed);
                    } else {
                        row_memo_slow.insert(key_vec.clone(), computed);
                    }
                    computed
                };

                let (c, m) = if other_is_zero {
                    (cell.code_other_zero, cell.mag_other_zero)
                } else {
                    (cell.code_other_nz, cell.mag_other_nz)
                };
                row_codes[j] = c;
                row_mags[j] = m;
                if c == CellCode::Identity.as_u8() {
                    stats.noop_cells += 1;
                }
            }
        }
    }

    stats
}

#[inline]
fn eval_flat_slice_exact(ops: &[CompactOp], x: &[u64]) -> (u8, u8) {
    let mut y64 = x.to_vec();
    if try_step_ops_u64(ops, &mut y64) {
        return classify_transition_u64(x, &y64);
    }
    let x128: Vec<u128> = x.iter().copied().map(u128::from).collect();
    let mut y128 = x128.clone();
    if try_step_ops_u128(ops, &mut y128) {
        return classify_transition_u128(&x128, &y128);
    }
    let xn: Vec<Nat> = x.iter().copied().map(Nat::from_u64).collect();
    let mut yn = xn.clone();
    step_ops_nat(ops, &mut yn);
    classify_transition_nat(&xn, &yn)
}
