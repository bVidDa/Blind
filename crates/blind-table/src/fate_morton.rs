//! Morton hypercube fate collapse & parametric cone tiled evaluation for `fate.rs`.

use blind_bigint::Nat;
use blind_core::d0::MaskKey;
use blind_core::literal::{step_ops_nat, try_step_ops_u64};
use blind_core::{Pool, StopResult};
use blind_ir::CompactOp;

use crate::fate::{FateKind, FateOutcome, RowFateCtx};
use crate::fate_tile::{
    has_reachable_consumer_u64, hypercube_disjoint_from_basin, hypercube_satisfies_farkas,
};
use crate::morton::{
    sym_exec_ops, try_compile_morton_affine, AffineChunkPlan, CompiledAffineBranch, MortonChunk,
    MortonWidthPlan, SymExecResult, SymExpr,
};

const MAX_SYM_HYPERCUBE_STEPS: usize = 12;

/// Uniform chunk support mask when EVERY variable `v` has fixed zero/pos polarity across the chunk.
fn chunk_uniform_support_mask(chunk: &MortonChunk) -> Option<u64> {
    if chunk.width > 64 {
        return None;
    }
    let mut mask = 0u64;
    for v in 0..chunk.width {
        if !chunk.base[v].is_zero() {
            mask |= 1u64 << v;
        } else if chunk.r[v] > 0 {
            return None;
        }
    }
    Some(mask)
}

#[inline]
fn fill_chunk_outcome(
    codes: &mut [u8],
    mags: &mut [u8],
    fate_counts: &mut [u64; 6],
    code: u8,
    mag: u8,
) {
    codes.fill(code);
    mags.fill(mag);
    fate_counts[code as usize] += codes.len() as u64;
}

/// Fill a chunk whose columns are ALL proved to never halt (with `base[0] > 0`),
/// classifying any 1-step fixed points as `Fixed(0)` and all others as `ProvedNever`.
fn fill_chunk_never_with_branch(
    chunk: &MortonChunk,
    branch: Option<&CompiledAffineBranch>,
    codes: &mut [u8],
    mags: &mut [u8],
    fate_counts: &mut [u64; 6],
) -> bool {
    let Some(b) = branch else {
        return false;
    };
    if b.is_constant_identity {
        fill_chunk_outcome(codes, mags, fate_counts, FateKind::Fixed.code(), 0);
        return true;
    }
    if b.never_identity {
        fill_chunk_outcome(
            codes,
            mags,
            fate_counts,
            FateKind::ProvedNever(String::new()).code(),
            1,
        );
        return true;
    }
    let w = chunk.width;
    let fixed_c = FateKind::Fixed.code();
    let never_c = FateKind::ProvedNever(String::new()).code();
    for local in 0..chunk.len {
        let dx = &chunk.dx[local * w..(local + 1) * w];
        if b.is_identity_at(dx) {
            codes[local] = fixed_c;
            mags[local] = 0;
            fate_counts[fixed_c as usize] += 1;
        } else {
            codes[local] = never_c;
            mags[local] = 1;
            fate_counts[never_c as usize] += 1;
        }
    }
    true
}

/// Attempt exact symbolic hypercube collapse of `chunk` over 1..=12 steps (no branch split).
fn try_symbolic_hypercube_collapse(
    ops: &[CompactOp],
    chunk: &MortonChunk,
    max_steps: u32,
) -> Option<(u8, u8)> {
    let width = chunk.width;
    if width == 0 || width > 32 {
        return None;
    }
    let base0_pos = !chunk.base[0].is_zero();
    let base0_always_zero = chunk.base[0].is_zero() && chunk.r[0] == 0;
    let sym_cap = (max_steps as usize).min(MAX_SYM_HYPERCUBE_STEPS);

    let init = SymExpr::identity_vars(&chunk.base);
    let mut history: Vec<Vec<SymExpr>> = Vec::with_capacity(sym_cap + 1);
    history.push(init);
    let mut x0_always_pos = base0_pos;

    for step in 1..=sym_cap {
        let cur = history.last().unwrap().clone();
        let SymExecResult::Single(next) = sym_exec_ops(ops, cur, &chunk.r, false)? else {
            return None;
        };
        let (lo0, hi0) = next[0].interval(&chunk.r)?;
        if base0_pos && lo0.is_zero() && hi0.is_zero() {
            if x0_always_pos {
                return Some((FateKind::Halts(0).code(), (step as u32).min(255) as u8));
            }
            return None;
        }
        x0_always_pos &= lo0.is_positive();
        let safe_non_halt = x0_always_pos || base0_always_zero;
        if safe_non_halt {
            if next == history[step - 1] {
                return Some((FateKind::Fixed.code(), ((step - 1) as u32).min(255) as u8));
            }
            if step >= 2 {
                if let Some(p) = history[..step - 1].iter().position(|h| h == &next) {
                    let period = (step - p) as u32;
                    return Some((FateKind::Periodic(0).code(), period.min(255) as u8));
                }
            }
        }
        history.push(next);
    }
    None
}

/// Evaluate fate for an entire Morton row using Hypercube Collapse + Parametric Cone Tiling.
pub fn eval_morton_row_fate(
    ctx: &mut RowFateCtx<'_>,
    plan: &MortonWidthPlan,
    max_steps: Option<u32>,
    pool: &mut Pool,
    codes_out: &mut [u8],
    mags_out: &mut [u8],
    fate_counts: &mut [u64; 6],
) {
    let width = ctx.width;
    if width == 0 {
        fill_chunk_outcome(codes_out, mags_out, fate_counts, FateKind::Fixed.code(), 0);
        return;
    }
    let limit = max_steps.unwrap_or(256).max(1);

    for chunk in &plan.chunks {
        let c_start = chunk.col_start;
        let c_end = c_start + chunk.len;
        let row_codes = &mut codes_out[c_start..c_end];
        let row_mags = &mut mags_out[c_start..c_end];

        if let Some(ops) = ctx.ops {
            if ops.is_empty() {
                fill_chunk_outcome(row_codes, row_mags, fate_counts, FateKind::Fixed.code(), 0);
                continue;
            }
            let base0_pos = !chunk.base[0].is_zero();

            // 1. Exact 1-step affine hypercube compilation (fast O(|ops| * W)).
            let affine = try_compile_morton_affine(ops, chunk);
            let single_branch = match &affine {
                Some(AffineChunkPlan::Single(b)) => Some(b),
                _ => None,
            };

            if let Some(b) = single_branch {
                if b.is_constant_identity {
                    fill_chunk_outcome(row_codes, row_mags, fate_counts, FateKind::Fixed.code(), 0);
                    continue;
                }
                if base0_pos && b.y0_always_zero {
                    fill_chunk_outcome(
                        row_codes,
                        row_mags,
                        fate_counts,
                        FateKind::Halts(1).code(),
                        1,
                    );
                    continue;
                }
                if base0_pos
                    && !ctx.var0_consumed
                    && fill_chunk_never_with_branch(
                        chunk,
                        Some(b),
                        row_codes,
                        row_mags,
                        fate_counts,
                    )
                {
                    continue;
                }
            } else if let Some(AffineChunkPlan::TwoBranch {
                pred,
                on_true,
                on_false,
            }) = &affine
            {
                let classify_branch = |b: &CompiledAffineBranch| -> Option<(u8, u8)> {
                    if b.is_constant_identity {
                        Some((FateKind::Fixed.code(), 0))
                    } else if base0_pos && b.y0_always_zero {
                        Some((FateKind::Halts(1).code(), 1))
                    } else if base0_pos && !ctx.var0_consumed && b.never_identity {
                        Some((FateKind::ProvedNever(String::new()).code(), 1))
                    } else {
                        None
                    }
                };
                if let (Some((ct, mt)), Some((cf, mf))) =
                    (classify_branch(on_true), classify_branch(on_false))
                {
                    for local in 0..chunk.len {
                        let dx = &chunk.dx[local * width..(local + 1) * width];
                        let (c, m) = if pred.eval(dx) { (ct, mt) } else { (cf, mf) };
                        row_codes[local] = c;
                        row_mags[local] = m;
                        fate_counts[c as usize] += 1;
                    }
                    continue;
                }
            }

            // 2. Uniform support mask short-circuits (NoReachableConsumer & Pure-D0 SupportGraph).
            if base0_pos {
                if let Some(mask) = chunk_uniform_support_mask(chunk) {
                    if !has_reachable_consumer_u64(ops, mask, 0)
                        && fill_chunk_never_with_branch(
                            chunk,
                            single_branch,
                            row_codes,
                            row_mags,
                            fate_counts,
                        )
                    {
                        continue;
                    }
                    if let Some(sg) = &mut ctx.d0_support {
                        match sg.first_zero(&MaskKey::from_u64(mask), 0) {
                            StopResult::Found(k) => {
                                let steps = k.to_u64().unwrap_or(255).min(255) as u8;
                                fill_chunk_outcome(
                                    row_codes,
                                    row_mags,
                                    fate_counts,
                                    FateKind::Halts(0).code(),
                                    steps,
                                );
                                continue;
                            }
                            StopResult::Never => {
                                if fill_chunk_never_with_branch(
                                    chunk,
                                    single_branch,
                                    row_codes,
                                    row_mags,
                                    fate_counts,
                                ) {
                                    continue;
                                }
                            }
                            StopResult::UpTo(_) => {}
                        }
                    }
                }
            }

            // 3. Multi-step symbolic hypercube collapse (catches Halts(2..=12), Fixed(k), Periodic(L)).
            if single_branch.is_some() {
                if let Some((c, m)) = try_symbolic_hypercube_collapse(ops, chunk, limit) {
                    fill_chunk_outcome(row_codes, row_mags, fate_counts, c, m);
                    continue;
                }
            }

            // 4. Parametric Backward Basin / Farkas hypercube collapse when `base0_pos`.
            if base0_pos && single_branch.is_some() {
                if let Some(cones) = ctx.cache.ensure_backward_basin(ops, width) {
                    if hypercube_disjoint_from_basin(cones, chunk)
                        && fill_chunk_never_with_branch(
                            chunk,
                            single_branch,
                            row_codes,
                            row_mags,
                            fate_counts,
                        )
                    {
                        continue;
                    }
                }
                if ctx
                    .cache
                    .cached_farkas
                    .iter()
                    .any(|y| hypercube_satisfies_farkas(y, chunk))
                    && fill_chunk_never_with_branch(
                        chunk,
                        single_branch,
                        row_codes,
                        row_mags,
                        fate_counts,
                    )
                {
                    continue;
                }
            }

            // 5. Probe column 0 first to populate row-level parametric cache, then fast-tile remaining columns!
            eval_morton_chunk_tiled_per_col(
                ctx,
                ops,
                chunk,
                single_branch,
                max_steps,
                pool,
                row_codes,
                row_mags,
                fate_counts,
            );
            continue;
        }

        // Hierarchical `RegionIr` fallback.
        let mut x_nat = vec![Nat::ZERO; width];
        for local in 0..chunk.len {
            let dx = &chunk.dx[local * width..(local + 1) * width];
            for v in 0..width {
                x_nat[v] = chunk.base[v].add_u64(dx[v]);
            }
            let out = ctx.classify_nat(&x_nat, max_steps, pool);
            let c = out.kind.code();
            row_codes[local] = c;
            row_mags[local] = out.magnitude;
            fate_counts[c as usize] += 1;
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn eval_morton_chunk_tiled_per_col(
    ctx: &mut RowFateCtx<'_>,
    ops: &[CompactOp],
    chunk: &MortonChunk,
    single_branch: Option<&CompiledAffineBranch>,
    max_steps: Option<u32>,
    pool: &mut Pool,
    row_codes: &mut [u8],
    row_mags: &mut [u8],
    fate_counts: &mut [u64; 6],
) {
    let width = chunk.width;
    let base0_pos = !chunk.base[0].is_zero();

    if let Some(base64) = &chunk.base_u64 {
        if base64
            .iter()
            .zip(chunk.r.iter())
            .all(|(&b, &rk)| b.checked_add(rk).is_some())
        {
            let mut x_buf = vec![0u64; width];
            for local in 0..chunk.len {
                let dx = &chunk.dx[local * width..(local + 1) * width];
                for v in 0..width {
                    x_buf[v] = base64[v] + dx[v];
                }
                // After column 0 has warmed the parametric cache, check hypercube Farkas collapse!
                if local == 1 && base0_pos {
                    if let Some(b) = single_branch {
                        if ctx
                            .cache
                            .cached_farkas
                            .iter()
                            .any(|y| hypercube_satisfies_farkas(y, chunk))
                        {
                            let fixed_c = FateKind::Fixed.code();
                            let never_c = FateKind::ProvedNever(String::new()).code();
                            for rem in 1..chunk.len {
                                let rdx = &chunk.dx[rem * width..(rem + 1) * width];
                                if b.is_identity_at(rdx) {
                                    row_codes[rem] = fixed_c;
                                    row_mags[rem] = 0;
                                    fate_counts[fixed_c as usize] += 1;
                                } else {
                                    row_codes[rem] = never_c;
                                    row_mags[rem] = 1;
                                    fate_counts[never_c as usize] += 1;
                                }
                            }
                            return;
                        }
                    }
                }
                // Fast O(1) parametric cache hit (after quick 1-step identity check)!
                if local > 0 && x_buf[0] > 0 {
                    if let Some(axiom) = ctx.cache.check_u64(ops, width, &x_buf) {
                        let is_id = single_branch.map_or_else(
                            || {
                                let mut y1 = x_buf.clone();
                                try_step_ops_u64(ops, &mut y1) && y1 == x_buf
                            },
                            |b| b.is_identity_at(dx),
                        );
                        let out = if is_id {
                            FateOutcome::fixed(0)
                        } else {
                            FateOutcome::proved_never(axiom.to_string())
                        };
                        let c = out.kind.code();
                        row_codes[local] = c;
                        row_mags[local] = out.magnitude;
                        fate_counts[c as usize] += 1;
                        continue;
                    }
                }
                let out = ctx.classify_u64(&x_buf, max_steps, pool);
                let c = out.kind.code();
                row_codes[local] = c;
                row_mags[local] = out.magnitude;
                fate_counts[c as usize] += 1;
            }
            return;
        }
    }

    let mut x_nat = vec![Nat::ZERO; width];
    for local in 0..chunk.len {
        let dx = &chunk.dx[local * width..(local + 1) * width];
        for v in 0..width {
            x_nat[v] = chunk.base[v].add_u64(dx[v]);
        }
        if local > 0 && !x_nat[0].is_zero() {
            if let Some(axiom) = ctx.cache.check_nat(ops, width, &x_nat) {
                let is_id = single_branch.map_or_else(
                    || {
                        let mut y1 = x_nat.clone();
                        step_ops_nat(ops, &mut y1);
                        y1 == x_nat
                    },
                    |b| b.is_identity_at(dx),
                );
                let out = if is_id {
                    FateOutcome::fixed(0)
                } else {
                    FateOutcome::proved_never(axiom.to_string())
                };
                let c = out.kind.code();
                row_codes[local] = c;
                row_mags[local] = out.magnitude;
                fate_counts[c as usize] += 1;
                continue;
            }
        }
        let out = ctx.classify_nat(&x_nat, max_steps, pool);
        let c = out.kind.code();
        row_codes[local] = c;
        row_mags[local] = out.magnitude;
        fate_counts[c as usize] += 1;
    }
}
