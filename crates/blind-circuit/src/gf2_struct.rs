//! Algebraic Structural Seed Portfolio (`GF(2^8)` Horner/xtime, `W*T*W`, Hadamard-Karatsuba).

use rustc_hash::FxHashMap;

use super::gf2_lns_par::{is_better_wide, par_eval_indexed};
use super::gf2_opt::{synthesize_gf2_xor_opt, Gf2SynthOptions};
use super::gf2_rewrite_v3::{optimize_gf2_circuit_v3, Gf2RewriteV3Options};
use super::gf2_wide::{
    compact_gf2_circuit_wide, synthesize_gf2_wide, transpose_gf2_circuit_wide,
    verify_gf2_circuit_wide, Gf2CircuitWide, Gf2OutputWide, Gf2XorOpWide,
};
use super::gf2_xor::synthesize_gf2_xor;
use super::Gf2Circuit;

const GF256_POLYS: [u16; 7] = [0x11B, 0x11D, 0x165, 0x171, 0x1C3, 0x12B, 0x1F5];
const ZERO: usize = usize::MAX;

#[inline]
fn gf256_mul(mut a: u8, mut b: u8, poly: u16) -> u8 {
    let (mut acc, red) = (0u8, (poly & 0xff) as u8);
    for _ in 0..8 {
        if (b & 1) != 0 {
            acc ^= a;
        }
        a = (a << 1) ^ if (a & 0x80) != 0 { red } else { 0 };
        b >>= 1;
    }
    acc
}

fn orient_bytes(bytes: &[Vec<u8>], use_t: bool) -> (Vec<Vec<u8>>, usize) {
    let (k, mut md) = (bytes.len(), 0usize);
    let mut w = vec![vec![0u8; k]; k];
    for (i, row) in bytes.iter().enumerate() {
        for (j, &v) in row.iter().enumerate() {
            w[if use_t { j } else { i }][if use_t { i } else { j }] = v;
            if v != 0 {
                md = md.max(7 - v.leading_zeros() as usize);
            }
        }
    }
    (w, md)
}

/// Detects `GF(2^8)`-linearity on an `8k x 8k` matrix (`k in {2, 4, 8, 16}`).
pub fn detect_gf256_matrix(matrix: &[Vec<u8>]) -> Option<(u16, Vec<Vec<u8>>)> {
    let (rows, cols) = (matrix.len(), matrix.first().map_or(0, Vec::len));
    if rows != cols || !cols.is_multiple_of(8) || !matches!(cols / 8, 2 | 4 | 8 | 16) {
        return None;
    }
    let k = cols / 8;
    for &poly in &GF256_POLYS {
        let (mut bytes, mut ok) = (vec![vec![0u8; k]; k], true);
        'blk: for bi in 0..k {
            for bj in 0..k {
                let cf = (0..8).fold(0u8, |c, r| c | ((matrix[bi * 8 + r][bj * 8] & 1) << r));
                for c in 1..8 {
                    let p = gf256_mul(cf, 1u8 << c, poly);
                    if (0..8).any(|r| matrix[bi * 8 + r][bj * 8 + c] != ((p >> r) & 1)) {
                        ok = false;
                        break 'blk;
                    }
                }
                bytes[bi][bj] = cf;
            }
        }
        if ok {
            return Some((poly, bytes));
        }
    }
    None
}

struct WideBuilder {
    cols: usize,
    regs: Vec<u128>,
    m2r: FxHashMap<u128, usize>,
    ops: Vec<Gf2XorOpWide>,
}

impl WideBuilder {
    fn new(cols: usize) -> Self {
        let regs: Vec<u128> = (0..cols).map(|j| 1u128 << j).collect();
        let m2r = regs.iter().enumerate().map(|(j, &m)| (m, j)).collect();
        Self {
            cols,
            regs,
            m2r,
            ops: Vec::with_capacity(256),
        }
    }

    fn xor(&mut self, a: usize, b: usize) -> usize {
        if a == ZERO || b == ZERO {
            return a.min(b);
        }
        let mask = self.regs[a] ^ self.regs[b];
        if mask == 0 {
            return ZERO;
        }
        if let Some(&ex) = self.m2r.get(&mask) {
            return ex;
        }
        let (lhs, rhs, dst) = (a.min(b), a.max(b), self.regs.len());
        self.ops.push(Gf2XorOpWide {
            dst,
            lhs,
            rhs,
            mask,
        });
        self.regs.push(mask);
        self.m2r.insert(mask, dst);
        dst
    }

    fn xtime(&mut self, byte: [usize; 8], red: u8, trans: bool) -> [usize; 8] {
        let mut out = [ZERO; 8];
        if trans {
            out[..7].copy_from_slice(&byte[1..8]);
            for (r, &w) in byte.iter().enumerate() {
                if ((red >> r) & 1) != 0 {
                    out[7] = self.xor(out[7], w);
                }
            }
        } else {
            let hi = byte[7];
            out[0] = if (red & 1) != 0 { hi } else { ZERO };
            for r in 1..8 {
                let p = byte[r - 1];
                out[r] = if ((red >> r) & 1) != 0 {
                    self.xor(p, hi)
                } else {
                    p
                };
            }
        }
        out
    }

    fn apply(&mut self, sub: &Gf2CircuitWide, ins: &[usize]) -> Vec<usize> {
        let mut map = Vec::with_capacity(sub.cols + sub.ops.len());
        map.extend_from_slice(&ins[..sub.cols]);
        for op in &sub.ops {
            map.push(self.xor(map[op.lhs], map[op.rhs]));
        }
        let f = |o: &Gf2OutputWide| o.reg.map_or(ZERO, |r| map[r]);
        sub.output_map.iter().map(f).collect()
    }

    fn finish(self, wires: &[usize], trans: bool) -> Gf2CircuitWide {
        let mut output_map = Vec::with_capacity(wires.len());
        for &w in wires {
            let target_mask = if w == ZERO { 0 } else { self.regs[w] };
            let reg = (target_mask != 0).then_some(w);
            output_map.push(Gf2OutputWide { target_mask, reg });
        }
        let (rows, cols, xor_count) = (wires.len(), self.cols, self.ops.len());
        let c = compact_gf2_circuit_wide(&Gf2CircuitWide {
            rows,
            cols,
            ops: self.ops,
            output_map,
            xor_count,
            proved_optimal: false,
        });
        if trans {
            transpose_gf2_circuit_wide(&c)
        } else {
            c
        }
    }
}

fn sub_opts(seed: u64, tr: usize, md: Option<usize>, trans: bool, par: bool) -> Gf2SynthOptions {
    let mut o = Gf2SynthOptions::default();
    (o.max_depth, o.try_transpose, o.local_opt) = (md, trans, md.is_none());
    (o.seed, o.num_trials, o.parallel) = (seed, tr, par);
    o
}

fn synth_plane_u64(mat: &[Vec<u8>], seed: u64, tr: usize) -> Gf2CircuitWide {
    let (rows, cols) = (mat.len(), mat.first().map_or(0, Vec::len));
    if cols > rows {
        let t: Vec<Vec<u8>> = (0..cols)
            .map(|c| (0..rows).map(|r| mat[r][c]).collect())
            .collect();
        return transpose_gf2_circuit_wide(&synth_plane_u64(&t, seed, tr));
    }
    let base = synthesize_gf2_xor_opt(mat, sub_opts(seed, tr, None, false, false));
    let opt = if rows != cols && base.xor_count > 6 {
        let mut ro = Gf2RewriteV3Options::default();
        (ro.seed, ro.parallel, ro.max_rounds, ro.ripup_probes) = (seed ^ 0x91E1_0DA5, false, 3, 24);
        optimize_gf2_circuit_v3(&base, ro)
    } else {
        base
    };
    Gf2CircuitWide::from_gf2_circuit(&opt)
}

/// Seed B: Horner & Fused-Horner `[I|C_p|...]` over `GF(2^8)`.
fn build_horner(
    bytes: &[Vec<u8>],
    poly: u16,
    use_t: bool,
    fused: bool,
    seed: u64,
    tr: usize,
) -> Option<Gf2CircuitWide> {
    let (k, n, red) = (bytes.len(), bytes.len() * 8, (poly & 0xff) as u8);
    let (work, max_d) = orient_bytes(bytes, use_t);
    let (mut urows, mut r2u) = (Vec::new(), FxHashMap::default());
    let mut puid = vec![vec![ZERO; k]; max_d + 1];
    for (d, slot) in puid.iter_mut().enumerate() {
        for (i, wrow) in work.iter().enumerate() {
            let brow: Vec<u8> = wrow.iter().map(|&v| (v >> d) & 1).collect();
            if brow.contains(&1) {
                slot[i] = *r2u.entry(brow.clone()).or_insert_with(|| {
                    urows.push(brow);
                    urows.len() - 1
                });
            }
        }
    }
    if urows.is_empty() {
        return None;
    }
    let sub = synth_plane_u64(&urows, seed, tr);
    let (mut b, mut ubytes) = (WideBuilder::new(n), vec![[ZERO; 8]; urows.len()]);
    for bit in 0..8 {
        let inp: Vec<usize> = (0..k).map(|j| j * 8 + bit).collect();
        for (slot, w) in ubytes.iter_mut().zip(b.apply(&sub, &inp)) {
            slot[bit] = w;
        }
    }
    let gb = |u: usize| if u == ZERO { [ZERO; 8] } else { ubytes[u] };
    let mut out_w = Vec::with_capacity(n);
    if fused && !use_t && (1..=3).contains(&max_d) {
        let mut fmat = vec![vec![0u8; 8 * (max_d + 1)]; 8];
        for deg in 0..=max_d {
            for c in 0..8 {
                let p = gf256_mul(1u8 << deg, 1u8 << c, poly);
                for (r, row) in fmat.iter_mut().enumerate() {
                    row[deg * 8 + c] = (p >> r) & 1;
                }
            }
        }
        let f_sub = synth_plane_u64(&fmat, seed ^ 0xF05E_D001, tr);
        for i in 0..k {
            let fin: Vec<_> = puid.iter().flat_map(|s| gb(s[i])).collect();
            out_w.extend_from_slice(&b.apply(&f_sub, &fin));
        }
    } else {
        let mut acc: Vec<_> = (0..k).map(|i| gb(puid[max_d][i])).collect();
        for d in (0..max_d).rev() {
            let mut xtc = FxHashMap::default();
            for (i, slot) in acc.iter_mut().enumerate() {
                let sh = if *slot == [ZERO; 8] {
                    [ZERO; 8]
                } else {
                    *xtc.entry(*slot)
                        .or_insert_with(|| b.xtime(*slot, red, use_t))
                };
                let pb = gb(puid[d][i]);
                for r in 0..8 {
                    slot[r] = b.xor(sh[r], pb[r]);
                }
            }
        }
        out_w.extend(acc.into_iter().flatten());
    }
    Some(b.finish(&out_w, use_t))
}

/// Seed C: Input-side `xtime` over `GF(2^8)`.
fn build_input_xtime(
    bytes: &[Vec<u8>],
    poly: u16,
    use_t: bool,
    seed: u64,
    tr: usize,
) -> Option<Gf2CircuitWide> {
    let (k, n, red) = (bytes.len(), bytes.len() * 8, (poly & 0xff) as u8);
    let (work, max_d) = orient_bytes(bytes, use_t);
    let mut cmap = Vec::new();
    for d in 0..=max_d {
        for j in 0..k {
            if work.iter().any(|row| ((row[j] >> d) & 1) == 1) {
                cmap.push((d, j));
            }
        }
    }
    if cmap.is_empty() || cmap.len() > 48 {
        return None;
    }
    let rf = |row: &Vec<u8>| cmap.iter().map(|&(d, j)| (row[j] >> d) & 1).collect();
    let sub = synth_plane_u64(&work.iter().map(rf).collect::<Vec<_>>(), seed, tr);
    let (mut b, mut sc) = (WideBuilder::new(n), vec![vec![[ZERO; 8]; k]; max_d + 1]);
    for j in 0..k {
        sc[0][j] = std::array::from_fn(|bit| j * 8 + bit);
        for d in 1..=max_d {
            sc[d][j] = b.xtime(sc[d - 1][j], red, use_t);
        }
    }
    let mut out_w = vec![ZERO; n];
    for bit in 0..8 {
        let inp: Vec<_> = cmap.iter().map(|&(d, j)| sc[d][j][bit]).collect();
        for (i, &w) in b.apply(&sub, &inp).iter().enumerate() {
            out_w[i * 8 + bit] = w;
        }
    }
    Some(b.finish(&out_w, use_t))
}

/// Seed D1: Involutory Walsh-Hadamard Butterfly Conjugation `M = W * T * W` (`W^2 = I`).
fn build_wtw_seed(matrix: &[Vec<u8>], opts: Gf2SynthOptions) -> Option<Gf2CircuitWide> {
    let n = matrix.len();
    if n != matrix.first().map_or(0, Vec::len) || !(32..=64).contains(&n) || !n.is_power_of_two() {
        return None;
    }
    let orig: usize = matrix.iter().flatten().map(|&x| usize::from(x)).sum();
    let (mut t, mut ops) = (matrix.to_vec(), Vec::new());
    let steps: &[usize] = if n == 64 { &[8, 16, 32] } else { &[8, 16] };
    for &st in steps {
        for base in (0..n).step_by(st * 2) {
            for off in 0..st {
                let (dst, src) = (base + st + off, base + off);
                for c in 0..n {
                    t[dst][c] ^= t[src][c];
                }
                for row in &mut t {
                    row[src] ^= row[dst];
                }
                ops.push((dst, src));
            }
        }
    }
    if t.iter().flatten().map(|&x| usize::from(x)).sum::<usize>() * 10 > orig * 6 {
        return None;
    }
    let mw = t.iter().map(|r| r.iter().sum::<u8>()).max().unwrap_or(0);
    let tr = opts.num_trials.clamp(8, 20);
    let co = sub_opts(opts.seed ^ 0x5754_5700, tr, None, mw > 7, opts.parallel);
    let core = if mw <= 7 && n <= 48 {
        Gf2CircuitWide::from_gf2_circuit(&synthesize_gf2_xor_opt(&t, co))
    } else {
        synthesize_gf2_wide(&t, co)
    };
    let (mut b, mut wires) = (WideBuilder::new(n), (0..n).collect::<Vec<_>>());
    for &(dst, src) in ops.iter().rev() {
        wires[dst] = b.xor(wires[dst], wires[src]);
    }
    let mut out = b.apply(&core, &wires);
    for &(dst, src) in ops.iter().rev() {
        out[dst] = b.xor(out[dst], out[src]);
    }
    Some(b.finish(&out, false))
}

/// Seed D2: Recursive Hadamard-Karatsuba on block-symmetric `[[A, B], [B, A]]` (`2m x 2m`).
fn build_karatsuba_seed(
    mat: &[Vec<u8>],
    opts: Gf2SynthOptions,
    rec: usize,
) -> Option<Gf2CircuitWide> {
    let n = mat.len();
    let bad_n = n != mat.first().map_or(0, Vec::len) || n < 16 || !n.is_multiple_of(2) || n > 96;
    if bad_n || opts.max_depth.is_some_and(|d| d < 2) {
        return None;
    }
    let (m, mut wa, mut wb) = (n / 2, 0usize, 0usize);
    for i in 0..m {
        for j in 0..m {
            let (ll, lr) = (mat[i][j], mat[i][m + j]);
            if ll != mat[m + i][m + j] || lr != mat[m + i][j] {
                return None;
            }
            (wa, wb) = (wa + usize::from(ll), wb + usize::from(lr));
        }
    }
    let (use_a, rng) = (wa <= wb, if wa <= wb { 0..m } else { m..n });
    let (mut main_m, mut diff_m) = (vec![vec![0u8; m]; m], vec![vec![0u8; m]; m]);
    for i in 0..m {
        main_m[i].copy_from_slice(&mat[i][rng.clone()]);
        for j in 0..m {
            diff_m[i][j] = mat[i][j] ^ mat[i][m + j];
        }
    }
    let synth = |blk: &[Vec<u8>], md: Option<usize>, s: u64| -> Option<Gf2CircuitWide> {
        let mut best = Gf2CircuitWide::from_gf2_circuit(&synthesize_gf2_xor(blk, md));
        if md.is_some_and(|lim| best.max_depth() > lim) {
            return None;
        }
        if rec < 1 && blk.len() >= 16 && md.is_none_or(|lim| lim >= 2) {
            if let Some(c) = build_karatsuba_seed(blk, sub_opts(s, 4, md, true, false), rec + 1) {
                if md.is_none_or(|lim| c.max_depth() <= lim) && is_better_wide(&c, &best) {
                    best = c;
                }
            }
        }
        Some(best)
    };
    let c_d = synth(&diff_m, opts.max_depth.map(|x| x - 1), opts.seed ^ 0xD1FF)?;
    let c_m = synth(&main_m, opts.max_depth.map(|x| x - 2), opts.seed ^ 0xA1A1)?;
    let (mut wb, xl, xr): (_, Vec<_>, Vec<_>) =
        (WideBuilder::new(n), (0..m).collect(), (m..n).collect());
    let s: Vec<_> = (0..m).map(|i| wb.xor(i, m + i)).collect();
    let (p, ql, qr) = (wb.apply(&c_m, &s), wb.apply(&c_d, &xl), wb.apply(&c_d, &xr));
    let mut out_w = vec![ZERO; n];
    for i in 0..m {
        out_w[i] = wb.xor(p[i], if use_a { qr[i] } else { ql[i] });
        out_w[m + i] = wb.xor(p[i], if use_a { ql[i] } else { qr[i] });
    }
    Some(wb.finish(&out_w, false))
}

/// Generates a verified algebraic structural seed portfolio for `matrix` (`cols <= 128`).
pub fn seed_structured_gf2(matrix: &[Vec<u8>], opts: Gf2SynthOptions) -> Vec<Gf2CircuitWide> {
    let (rows, cols) = (matrix.len(), matrix.first().map_or(0, Vec::len));
    if rows == 0 || cols == 0 || cols > 128 || rows != cols {
        return Vec::new();
    }
    let mut raw = Vec::new();
    if let Some((poly, bytes)) = detect_gf256_matrix(matrix) {
        let (s0, tr) = (opts.seed.wrapping_add(249), opts.num_trials.clamp(6, 12));
        let seeds = par_eval_indexed(6, opts.parallel, |ki| {
            let ks = opts
                .seed
                .wrapping_add(((ki + 1) as u64).wrapping_mul(0xD1B5_4A32_D192_ED03));
            match ki {
                0 => build_horner(&bytes, poly, false, true, s0, tr),
                1 => build_horner(&bytes, poly, false, true, ks, tr),
                2 => build_horner(&bytes, poly, false, false, ks, tr),
                3 => build_horner(&bytes, poly, true, false, ks, tr),
                4 => build_input_xtime(&bytes, poly, false, ks, tr),
                _ => build_input_xtime(&bytes, poly, true, ks, tr),
            }
        });
        raw.extend(seeds.into_iter().flatten());
    }
    if opts.max_depth.is_none() {
        raw.extend(build_wtw_seed(matrix, opts));
    }
    raw.extend(build_karatsuba_seed(matrix, opts, 0));
    let keep = |c: &Gf2CircuitWide| {
        opts.max_depth.is_none_or(|md| c.max_depth() <= md)
            && verify_gf2_circuit_wide(matrix, c).is_ok()
    };
    let mut ok: Vec<_> = raw.into_iter().filter(keep).collect();
    ok.sort_by_key(|c| (c.xor_count, c.max_depth(), c.ops.len()));
    ok.dedup_by(|a, b| a.xor_count == b.xor_count && a.ops == b.ops);
    ok
}

/// Non-reentrant narrow `u64` structural seed probe for dense `GF(2^8)` matrices (`cols <= 48`).
pub(crate) fn seed_gf256_narrow_u64(c: &Gf2Circuit, md: Option<usize>) -> Vec<Gf2Circuit> {
    let (rows, cols) = (c.rows, c.cols);
    let ones: u32 = c
        .output_map
        .iter()
        .map(|o| o.target_mask.count_ones())
        .sum();
    let ok_sz = rows == cols && (16..=48).contains(&cols) && cols.is_multiple_of(8);
    if !ok_sz || (ones as usize) < cols * 8 {
        return Vec::new();
    }
    let mut mat = vec![vec![0u8; cols]; rows];
    for (r, o) in c.output_map.iter().enumerate() {
        for (j, slot) in mat[r].iter_mut().enumerate() {
            *slot = ((o.target_mask >> j) & 1) as u8;
        }
    }
    let seeds = seed_structured_gf2(&mat, sub_opts(0x2900_6F28_0000_0001, 12, md, true, false));
    seeds
        .into_iter()
        .filter_map(|x| x.to_gf2_circuit())
        .take(2)
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{compute_gf2_metrics_wide, export_gf2_wide_circuit_lean4, synthesize_gf2_v3};

    fn blk256(row0: &[u8], had: bool, poly: u16) -> Vec<Vec<u8>> {
        let k = row0.len();
        let mut mat = vec![vec![0u8; k * 8]; k * 8];
        for i in 0..k {
            for j in 0..k {
                let v = row0[if had { i ^ j } else { (j + k - i) % k }];
                for c in 0..8 {
                    let p = gf256_mul(v, 1u8 << c, poly);
                    for r in 0..8 {
                        mat[i * 8 + r][j * 8 + c] = (p >> r) & 1;
                    }
                }
            }
        }
        mat
    }

    fn verify_lean_batch(cases: &[(&str, &[Vec<u8>], &Gf2CircuitWide)]) {
        use std::fmt::Write as _;
        use std::io::Write as _;
        use std::process::{Command, Stdio};

        let mut combined = String::new();
        for (i, &(tag, mat, circ)) in cases.iter().enumerate() {
            let src = export_gf2_wide_circuit_lean4(mat, circ);
            assert!(
                ["sorry", "axiom", "native_decide", "Mathlib"]
                    .iter()
                    .all(|b| !src.contains(b)),
                "{tag} contains forbidden token"
            );
            let _ = writeln!(combined, "namespace Case_{i}");
            combined.push_str(&src);
            let _ = writeln!(combined, "\n#print axioms BlindCircuit.circuit_equiv");
            let _ = writeln!(combined, "end Case_{i}\n");
        }
        let h =
            std::env::var(if cfg!(windows) { "USERPROFILE" } else { "HOME" }).unwrap_or_default();
        let bin = if cfg!(windows) {
            "bin/lean.exe"
        } else {
            "bin/lean"
        };
        let exe = std::fs::read_dir(std::path::PathBuf::from(h).join(".elan/toolchains"))
            .ok()
            .and_then(|rd| {
                rd.flatten()
                    .map(|e| e.path())
                    .filter(|dir| dir.join("lib").join("lean").join("Init.olean").is_file())
                    .map(|dir| dir.join(bin))
                    .find(|p| p.is_file())
            })
            .unwrap_or_else(|| std::path::PathBuf::from("lean"));
        let Ok(mut child) = Command::new(exe)
            .arg("--stdin")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
        else {
            return;
        };
        child
            .stdin
            .take()
            .unwrap()
            .write_all(combined.as_bytes())
            .unwrap();
        let out = child.wait_with_output().unwrap();
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "gf2_struct batch failed:\n{stdout}\n{stderr}"
        );
        assert!(
            !stdout.contains("sorryAx") && !stdout.contains("ofReduceBool"),
            "gf2_struct unexpected axiom:\n{stdout}"
        );
        for (i, &(tag, _, _)) in cases.iter().enumerate() {
            let needle = format!("Case_{i}.BlindCircuit.circuit_equiv");
            assert!(stdout.contains(&needle), "{tag} missing `{needle}`");
        }
    }

    #[test]
    fn seeds_metrics_and_live_lean4_v290() {
        let wp = blk256(&[1, 1, 4, 1, 8, 5, 2, 9], false, 0x11D);
        let kh = blk256(&[1, 3, 4, 5, 6, 8, 11, 7], true, 0x11D);
        let inv = blk256(&[14, 11, 13, 9], false, 0x11B);
        assert_eq!(detect_gf256_matrix(&wp).unwrap().0, 0x11D);
        assert_eq!(detect_gf256_matrix(&inv).unwrap().0, 0x11B);
        let op = sub_opts(0x1234_5678_9ABC_DEF0, 4, None, true, true);
        let sp = seed_structured_gf2(&wp, op);
        let ss = seed_structured_gf2(&wp, sub_opts(op.seed, 4, None, true, false));
        assert!(sp == ss && sp[0].xor_count <= 424);
        let (c_wp, c_kh) = (synthesize_gf2_v3(&wp, op), synthesize_gf2_v3(&kh, op));
        let c_inv = synthesize_gf2_v3(&inv, sub_opts(op.seed, 8, None, true, true));
        verify_gf2_circuit_wide(&wp, &c_wp).unwrap();
        verify_gf2_circuit_wide(&kh, &c_kh).unwrap();
        verify_gf2_circuit_wide(&inv, &c_inv).unwrap();
        let (x, y, z) = (c_wp.xor_count, c_kh.xor_count, c_inv.xor_count);
        assert!(x <= 424 && y <= 428 && z <= 100, "wp={x} kh={y} inv={z}");
        assert!(compute_gf2_metrics_wide(&c_wp).sxor_count >= x);
        verify_lean_batch(&[
            ("whirlpool", &wp, &c_wp),
            ("khazad", &kh, &c_kh),
            ("aes_invmc", &inv, &c_inv),
        ]);
    }

    #[test]
    #[ignore = "SOTA KPI sweep; run with --ignored"]
    fn seeds_sota_kpi_v290() {
        let wp = blk256(&[1, 1, 4, 1, 8, 5, 2, 9], false, 0x11D);
        let kh = blk256(&[1, 3, 4, 5, 6, 8, 11, 7], true, 0x11D);
        let inv = blk256(&[14, 11, 13, 9], false, 0x11B);
        let op = sub_opts(0x1234_5678_9ABC_DEF0, 8, None, true, true);
        let (c_wp, c_kh) = (synthesize_gf2_v3(&wp, op), synthesize_gf2_v3(&kh, op));
        let c_inv = synthesize_gf2_v3(&inv, sub_opts(op.seed, 24, None, true, true));
        let (x, y, z) = (c_wp.xor_count, c_kh.xor_count, c_inv.xor_count);
        assert!(x <= 415 && y <= 420 && z <= 95, "wp={x} kh={y} inv={z}");
    }
}
