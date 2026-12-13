//! Bit-exact Morton Z-order de-interleave/re-interleave over `Nat` limbs and
//! carry-free hypercube chunk decomposition (`MortonWidthPlan`).

use blind_bigint::Nat;

/// Bit-exact Morton Z-order de-interleave: `s -> (x_0, ..., x_{width-1})`.
///
/// Bit `k` (LSB = 0) of `s` is placed at bit `k / width` of coordinate `k % width`.
#[must_use]
pub fn morton_deinterleave(s: &Nat, width: usize) -> Vec<Nat> {
    if width == 0 {
        return Vec::new();
    }
    if width == 1 {
        return vec![s.clone()];
    }
    if s.is_zero() {
        return vec![Nat::ZERO; width];
    }
    if let Some(v) = s.to_u64() {
        let mut out = vec![0u64; width];
        morton_deinterleave_u64(v, width, &mut out);
        return out.into_iter().map(Nat::from_u64).collect();
    }
    let bytes = s.to_le_bytes();
    let max_coord_bytes = (bytes.len() * 8).div_ceil(width).div_ceil(8).max(1);
    let mut coord_bytes: Vec<Vec<u8>> = (0..width).map(|_| vec![0u8; max_coord_bytes]).collect();
    for (byte_idx, &b) in bytes.iter().enumerate() {
        let mut mask = b;
        while mask != 0 {
            let tz = mask.trailing_zeros() as usize;
            mask &= mask - 1;
            let bit_idx = byte_idx * 8 + tz;
            let coord = bit_idx % width;
            let dst_bit = bit_idx / width;
            coord_bytes[coord][dst_bit >> 3] |= 1u8 << (dst_bit & 7);
        }
    }
    coord_bytes
        .iter()
        .map(|cb| Nat::from_le_bytes(cb))
        .collect()
}

/// Fast `u64` Morton Z-order de-interleave into pre-zeroed `out[..width]`.
#[inline]
pub fn morton_deinterleave_u64(mut s: u64, width: usize, out: &mut [u64]) {
    debug_assert_eq!(out.len(), width);
    while s != 0 {
        let bit_idx = s.trailing_zeros() as usize;
        s &= s - 1;
        let coord = bit_idx % width;
        let dst_bit = bit_idx / width;
        out[coord] |= 1u64 << dst_bit;
    }
}

/// Bit-exact Morton Z-order re-interleave: `(x_0, ..., x_{W-1}) -> s`.
///
/// Exact inverse of [`morton_deinterleave`]: `morton_reinterleave(&morton_deinterleave(s, W)) == s`.
#[must_use]
pub fn morton_reinterleave(coords: &[Nat]) -> Nat {
    let width = coords.len();
    if width == 0 {
        return Nat::ZERO;
    }
    if width == 1 {
        return coords[0].clone();
    }
    let max_bits = coords.iter().map(Nat::bit_len).max().unwrap_or(0) as usize;
    if max_bits == 0 {
        return Nat::ZERO;
    }
    let total_bits = max_bits.saturating_mul(width);
    let mut out_bytes = vec![0u8; total_bits.div_ceil(8)];
    for (coord_idx, val) in coords.iter().enumerate() {
        if val.is_zero() {
            continue;
        }
        for (byte_idx, &b) in val.to_le_bytes().iter().enumerate() {
            let mut mask = b;
            while mask != 0 {
                let tz = mask.trailing_zeros() as usize;
                mask &= mask - 1;
                let src_bit = byte_idx * 8 + tz;
                let dst_bit = src_bit * width + coord_idx;
                out_bytes[dst_bit >> 3] |= 1u8 << (dst_bit & 7);
            }
        }
    }
    Nat::from_le_bytes(&out_bytes)
}

/// Carry-free contiguous chunk of `[s0, s0 + cols)` for a fixed width `W`.
///
/// Every column `c` in `col_start..col_start + len` has exact state
/// `x[v] = base[v] + dx[c_local * width + v]` with `0 <= dx <= r[v]`.
#[derive(Clone, Debug)]
pub struct MortonChunk {
    pub col_start: usize,
    pub len: usize,
    pub width: usize,
    pub base: Vec<Nat>,
    pub base_u64: Option<Vec<u64>>,
    pub r: Vec<u64>,
    /// Row-major `dx[local_col * width + var]`.
    pub dx: Vec<u64>,
}

/// Precomputed Morton window decomposition for a single width `W` (1 or 2 carry-free chunks).
#[derive(Clone, Debug)]
pub struct MortonWidthPlan {
    pub width: usize,
    pub cols: usize,
    pub chunks: Vec<MortonChunk>,
}

impl MortonWidthPlan {
    /// Decompose `[s0, s0 + cols)` into at most 2 carry-free hypercube chunks for `width`.
    #[must_use]
    pub fn build(s0: &Nat, cols: usize, width: usize) -> Self {
        if cols == 0 || width == 0 {
            return Self {
                width,
                cols,
                chunks: Vec::new(),
            };
        }
        let k_bits = (64 - (cols as u64).saturating_sub(1).leading_zeros()).clamp(1, 30);
        let block_size = 1u64 << k_bits;
        let (_, low0) = s0.div_rem_u64(block_size);
        let prefix0 = s0.sub_u64_checked(low0).unwrap();

        let first_len = ((block_size - low0) as usize).min(cols);
        let mut chunks = Vec::with_capacity(2);
        chunks.push(Self::build_chunk(&prefix0, low0, 0, first_len, width));
        if first_len < cols {
            let prefix1 = prefix0.add_u64(block_size);
            chunks.push(Self::build_chunk(
                &prefix1,
                0,
                first_len,
                cols - first_len,
                width,
            ));
        }

        Self {
            width,
            cols,
            chunks,
        }
    }

    fn build_chunk(
        prefix: &Nat,
        low_start: u64,
        col_start: usize,
        len: usize,
        width: usize,
    ) -> MortonChunk {
        let mut base = morton_deinterleave(prefix, width);
        let mut dx = vec![0u64; len * width];
        let mut min_dx = vec![u64::MAX; width];
        let mut max_dx = vec![0u64; width];

        for local in 0..len {
            let low = low_start + local as u64;
            let row = &mut dx[local * width..(local + 1) * width];
            morton_deinterleave_u64(low, width, row);
            for v in 0..width {
                let d = row[v];
                if d < min_dx[v] {
                    min_dx[v] = d;
                }
                if d > max_dx[v] {
                    max_dx[v] = d;
                }
            }
        }

        let mut r = vec![0u64; width];
        for v in 0..width {
            let lo = min_dx[v];
            if lo > 0 {
                base[v] = base[v].add_u64(lo);
                for local in 0..len {
                    dx[local * width + v] -= lo;
                }
            }
            r[v] = max_dx[v] - lo;
        }

        let base_u64 = base.iter().map(Nat::to_u64).collect::<Option<Vec<u64>>>();
        MortonChunk {
            col_start,
            len,
            width,
            base,
            base_u64,
            r,
            dx,
        }
    }
}
