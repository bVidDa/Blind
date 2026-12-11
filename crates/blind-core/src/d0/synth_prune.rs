use blind_bigint::{BitBudget, Nat, SignedInt};
use blind_ir::CompactOp;
use rustc_hash::FxHashMap;
use smallvec::SmallVec;

use crate::d0::synth_search::MatrixSpec;
use crate::literal::{step_ops_nat, try_step_ops_u64};

pub(crate) const MAX_TT_ENTRIES: usize = 65_536;
pub(crate) const MAX_TRACK_W: usize = 8;
const INF_OPS: usize = 1024;

#[inline]
const fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}
#[inline]
fn nat_is_odd(v: &Nat) -> bool {
    match v {
        Nat::Small(x) => (x & 1) != 0,
        Nat::Big(b) => b.bit(0),
    }
}
pub(crate) fn nat_pow2(exp: usize) -> Nat {
    if exp < 64 {
        Nat::from_u64(1u64 << exp)
    } else if exp < 128 {
        Nat::from_u128(1u128 << exp)
    } else {
        Nat::from_u64(2)
            .pow_u64_budget(exp as u64, &BitBudget::default())
            .unwrap()
    }
}
pub(crate) fn probe_matches(
    ops: &[CompactOp],
    w: usize,
    slots: &[u32],
    inp: &[Nat],
    exp: &[Nat],
) -> bool {
    let (mut st, mut want) = (vec![Nat::ZERO; w], vec![Nat::ZERO; w]);
    for (i, &s) in slots.iter().enumerate() {
        (st[s as usize], want[s as usize]) = (inp[i].clone(), exp[i].clone());
    }
    step_ops_nat(ops, &mut st);
    st == want
}
pub(crate) fn vec_op(a: &[SignedInt], b: &[SignedInt], sub: bool) -> Vec<SignedInt> {
    a.iter()
        .zip(b)
        .map(|(x, y)| if sub { x.sub_ref(y) } else { x.add_ref(y) })
        .collect()
}
pub(crate) fn fib_pair(k: usize) -> (Nat, Nat) {
    if k == 0 {
        return (Nat::ZERO, Nat::ONE);
    }
    let (a, b) = fib_pair(k / 2);
    let c = a.mul_ref(&b.add_ref(&b).sub_checked(&a).unwrap_or(Nat::ZERO));
    let d = a.mul_ref(&a).add_ref(&b.mul_ref(&b));
    if k % 2 == 1 {
        (d.clone(), c.add_ref(&d))
    } else {
        (c, d)
    }
}

#[derive(Clone, Copy)]
pub(crate) struct ColTarget {
    pub sum: u64,
    pub max: u64,
    pub diag: u64,
    pub gcd: u64,
    pub nnz: u8,
    pub fresh_lb: usize,
}

#[derive(Default)]
pub(crate) struct PruneSpec {
    pub n: usize,
    pub track_d0: bool,
    pub cols: Vec<ColTarget>,
    pub target_mat: Vec<u64>,
    pub col_distinct: Vec<bool>,
    pub min_deltas: usize,
    pub has_mixed_row: bool,
    pub needs_odd_sum: bool,
    pub pure_delta_pairs: usize,
    pub pure_delta_tgts: usize,
    pub dep_mask: [u16; 16],
    pub dep_cnt: [u32; 16],
    pub multi_dep_rows: usize,
    pub totals_u64: Option<Vec<u64>>,
    pub basis_u64: Option<Vec<Vec<u64>>>,
    pub probes_u64: Option<Vec<(Vec<u64>, Vec<u64>)>>,
}

impl PruneSpec {
    pub(crate) fn build(
        spec: &MatrixSpec<'_>,
        allow_delta: bool,
        allow_guards: bool,
        totals: &[Nat],
        basis: &[Vec<Nat>],
        probes: &[(Vec<Nat>, Vec<Nat>)],
    ) -> Self {
        let n = spec.n();
        let (mut has_mixed_row, mut min_deltas, mut pure_delta_pairs, mut pure_delta_tgts) =
            (false, 0, 0, 0);
        let (mut dep_mask, mut dep_cnt, mut multi_dep_rows) = ([0u16; 16], [0u32; 16], 0usize);
        match spec {
            MatrixSpec::Signed { data, .. } => {
                for r in 0..n {
                    let row = &data[r * n..(r + 1) * n];
                    let has_pos = row.iter().any(SignedInt::is_positive);
                    has_mixed_row |= has_pos && row.iter().any(SignedInt::is_negative);
                    if has_pos && n <= 16 {
                        for (c, v) in row.iter().enumerate() {
                            if !v.is_zero() {
                                dep_mask[r] |= 1u16 << c;
                            }
                        }
                    }
                }
                if !allow_guards && has_mixed_row && n <= 8 {
                    min_deltas = compute_min_deltas(n, data);
                    let (mut x, mut tmask) = (vec![Nat::ZERO; n], 0u64);
                    for a in 0..n {
                        for b in (a + 1)..n {
                            (x[a], x[b]) = (Nat::ONE, Nat::ONE);
                            let y = spec.apply(&x);
                            (x[a], x[b]) = (Nat::ZERO, Nat::ZERO);
                            let ones = y.iter().filter(|v| *v == &Nat::ONE).count();
                            let zeros = y.iter().filter(|v| v.is_zero()).count();
                            if ones == 1 && zeros + 1 == n && (y[a] == Nat::ONE || y[b] == Nat::ONE)
                            {
                                pure_delta_pairs += 1;
                                tmask |= 1u64 << if y[a] == Nat::ONE { a } else { b };
                            }
                        }
                    }
                    pure_delta_tgts = tmask.count_ones() as usize;
                }
            }
            MatrixSpec::Natural(m) if n <= 16 => {
                for r in 0..n {
                    for c in 0..n {
                        if !m.data[r * n + c].is_zero() {
                            dep_mask[r] |= 1u16 << c;
                        }
                    }
                }
            }
            _ => {}
        }
        for r in 0..n.min(16) {
            dep_cnt[r] = dep_mask[r].count_ones();
            multi_dep_rows += usize::from(dep_cnt[r] >= 2);
        }
        let needs_odd_sum = totals.iter().any(|t| !nat_is_odd(t))
            || probes.iter().any(|(x, y)| {
                x.iter().fold(false, |p, v| p ^ nat_is_odd(v))
                    != y.iter().fold(false, |p, v| p ^ nat_is_odd(v))
            });
        let (mut track_d0, mut cols, mut target_mat, mut col_distinct) =
            (false, Vec::new(), Vec::new(), Vec::new());
        if !allow_delta && !allow_guards && n <= 4 {
            if let MatrixSpec::Natural(m) = spec {
                if let Some(flat) = m.data.iter().map(Nat::to_u64).collect::<Option<Vec<_>>>() {
                    track_d0 = true;
                    let mut eye = [[0u64; MAX_TRACK_W]; MAX_TRACK_W];
                    eye[0][0] = 1;
                    cols = (0..n)
                        .map(|j| {
                            let (mut sum, mut max, mut g, mut nnz) = (0u64, 0u64, 0u64, 0u8);
                            for i in 0..n {
                                let v = flat[i * n + j];
                                (sum, max, g, nnz) = (
                                    sum.saturating_add(v),
                                    max.max(v),
                                    gcd_u64(g, v),
                                    nnz + u8::from(v > 0),
                                );
                            }
                            let mut ct = ColTarget {
                                sum,
                                max,
                                diag: flat[j * n + j],
                                gcd: g,
                                nnz,
                                fresh_lb: 0,
                            };
                            ct.fresh_lb = col_lb_existing(&eye, 1, 0, &ct);
                            ct
                        })
                        .collect();
                    col_distinct = (0..n * n)
                        .map(|k| (0..n).any(|r| flat[r * n + (k / n)] != flat[r * n + (k % n)]))
                        .collect();
                    target_mat = flat;
                }
            }
        }
        Self {
            n,
            track_d0,
            cols,
            target_mat,
            col_distinct,
            min_deltas,
            has_mixed_row,
            needs_odd_sum,
            pure_delta_pairs,
            pure_delta_tgts,
            dep_mask,
            dep_cnt,
            multi_dep_rows,
            totals_u64: totals.iter().map(Nat::to_u64).collect(),
            basis_u64: basis
                .iter()
                .map(|r| r.iter().map(Nat::to_u64).collect())
                .collect(),
            probes_u64: probes
                .iter()
                .map(|(x, y)| {
                    Some((
                        x.iter().map(Nat::to_u64).collect::<Option<Vec<_>>>()?,
                        y.iter().map(Nat::to_u64).collect::<Option<Vec<_>>>()?,
                    ))
                })
                .collect(),
        }
    }
}

fn compute_min_deltas(n: usize, data: &[SignedInt]) -> usize {
    let Some(mat) = data
        .iter()
        .map(|v| match *v {
            SignedInt::Small(s) => i64::try_from(s).ok(),
            SignedInt::Big(_) => None,
        })
        .collect::<Option<Vec<_>>>()
    else {
        return 1;
    };
    let active: SmallVec<[usize; 8]> = (0..n)
        .filter(|&r| (0..n).any(|c| mat[r * n + c] != 0))
        .collect();
    if active.is_empty() {
        return 0;
    }
    let mut masks: SmallVec<[u64; 32]> = SmallVec::new();
    let mut probe = |x: &[i64]| {
        let mut mask = 0u64;
        for &r in &active {
            let acc: i128 = (0..n)
                .map(|c| (mat[r * n + c] as i128) * (x[c] as i128))
                .sum();
            if acc == 0 {
                return;
            }
            if acc > 0 {
                mask |= 1u64 << r;
            }
        }
        if !masks.contains(&mask) {
            masks.push(mask);
        }
    };
    let mut x = [1i64; 8];
    if n <= 4 {
        let base = if n <= 3 { 4usize } else { 3usize };
        for mut code in 0..base.pow(n as u32) {
            for slot in x.iter_mut().take(n) {
                (*slot, code) = ((code % base + 1) as i64, code / base);
            }
            probe(&x[..n]);
        }
    } else {
        for (i, slot) in x.iter_mut().enumerate().take(n) {
            *slot = (i + 1) as i64;
        }
        probe(&x[..n]);
        for (i, slot) in x.iter_mut().enumerate().take(n) {
            *slot = (n - i) as i64;
        }
        probe(&x[..n]);
    }
    for i in 0..n {
        x[..n].fill(1);
        x[i] = 9;
        probe(&x[..n]);
        for j in (i + 1)..n {
            x[..n].fill(1);
            (x[i], x[j]) = (5, 7);
            probe(&x[..n]);
            (x[i], x[j]) = (7, 5);
            probe(&x[..n]);
        }
    }
    if masks.len() <= 1 {
        0
    } else {
        (masks.len() - 1).ilog2() as usize + 1
    }
}

#[derive(Clone, Copy, Default)]
pub(crate) struct L0Meta {
    pub deltas: u16,
    pub gains: u16,
    pub non_deltas: u16,
    pub n202: u16,
    pub n201: u16,
    pub loss: bool,
    pub odd: bool,
    pub zpairs: ZeroPairs,
    pub reach: u64,
}
impl L0Meta {
    #[inline]
    pub(crate) fn optimistic(mut self, s: u8, a: u8) -> Self {
        self.deltas += u16::from(s == 2);
        self.non_deltas += u16::from(s == 1);
        self.gains += u16::from(s == 1 && a == 2);
        self.n202 += u16::from(s == 2 && a == 2);
        self.n201 += u16::from(s == 2 && a == 1);
        self.loss |= a < s;
        self.odd |= ((s ^ a) & 1) != 0;
        self
    }
    #[inline]
    pub(crate) fn rem(
        self,
        ps: &PruneSpec,
        min_gains: usize,
        need_loss: bool,
    ) -> (usize, usize, usize) {
        let (rd, rg) = (
            ps.min_deltas.saturating_sub(self.deltas as usize),
            min_gains.saturating_sub(self.gains as usize),
        );
        let mut tot = (rg + rd.max(usize::from(need_loss && !self.loss)))
            .max(usize::from(ps.needs_odd_sum && !self.odd));
        if self.non_deltas == 0 && ps.pure_delta_pairs > 0 {
            let pure = ps.pure_delta_pairs.saturating_sub(self.n202 as usize)
                + ps.pure_delta_tgts.saturating_sub(self.n201 as usize);
            tot = tot.max(pure.min(1 + rd));
        }
        (rd, rg, tot)
    }
    #[inline]
    pub(crate) fn step_reach(
        mut reach: u64,
        orig_w: usize,
        new_w: usize,
        srcs: &[u32],
        guards: &[u32],
        targets: &[u32],
        dis: bool,
    ) -> u64 {
        if new_w > MAX_TRACK_W {
            return u64::MAX;
        }
        for v in orig_w..new_w {
            reach |= (1u64 << v) << (v * 8);
        }
        if dis {
            return reach;
        }
        let mut d = 0u8;
        for &r in srcs.iter().chain(guards) {
            d |= ((reach >> (r * 8)) & 0xFF) as u8;
        }
        if srcs.len() == 1 && guards.is_empty() {
            reach &= !(0xFFu64 << (srcs[0] * 8));
        } else {
            for &s in srcs {
                reach |= (d as u64) << (s * 8);
            }
        }
        for &t in targets {
            reach |= (d as u64) << (t * 8);
        }
        reach
    }
    #[inline]
    pub(crate) fn reach_ok(reach: u64, w: usize, ps: &PruneSpec) -> bool {
        if w > MAX_TRACK_W || ps.multi_dep_rows == 0 {
            return true;
        }
        let mut r = [0u16; MAX_TRACK_W];
        let mut multi = 0usize;
        for (v, slot) in r.iter_mut().enumerate().take(w) {
            *slot = ((reach >> (v * 8)) & 0xFF) as u16;
            multi += usize::from(slot.count_ones() >= 2);
        }
        if multi < ps.multi_dep_rows {
            return false;
        }
        let ok_row = |i: usize, s: usize| {
            r[s].count_ones() >= ps.dep_cnt[i]
                && ((ps.dep_mask[i] & (1u16 << i)) == 0 || (r[s] & (1u16 << s)) != 0)
        };
        if ps.n == 3 {
            let edge = |a: usize, b: usize, sa: usize, sb: usize| {
                (ps.dep_mask[a] & (1u16 << b)) == 0 || (r[sa] & (1u16 << sb)) != 0
            };
            for s0 in 0..w {
                if !ok_row(0, s0) {
                    continue;
                }
                for s1 in 0..w {
                    if s1 == s0 || !ok_row(1, s1) || !edge(0, 1, s0, s1) || !edge(1, 0, s1, s0) {
                        continue;
                    }
                    for s2 in 0..w {
                        if s2 != s0
                            && s2 != s1
                            && ok_row(2, s2)
                            && edge(0, 2, s0, s2)
                            && edge(2, 0, s2, s0)
                            && edge(1, 2, s1, s2)
                            && edge(2, 1, s2, s1)
                        {
                            return true;
                        }
                    }
                }
            }
            return false;
        }
        (0..ps.n).all(|i| (0..w).any(|s| ok_row(i, s)))
    }
}

#[inline]
fn grow_steps_pair(s0: u64, m0: u64, sec0: u64, t_sum: u64, t_max: u64) -> (usize, usize) {
    let (mut s, mut m, mut steps, mut s_hit) = (s0, m0, 0usize, (s0 >= t_sum).then_some(0usize));
    if s < t_sum || m < t_max {
        (s, m, steps) = (s.saturating_add(m), m.saturating_add(sec0), 1);
        if s_hit.is_none() && s >= t_sum {
            s_hit = Some(1);
        }
        while (s < t_sum || m < t_max) && steps < 64 {
            (s, m, steps) = (s.saturating_add(m), s, steps + 1);
            if s_hit.is_none() && s >= t_sum {
                s_hit = Some(steps);
            }
        }
    }
    (s_hit.unwrap_or(steps), steps)
}

fn col_lb_existing(
    mat: &[[u64; MAX_TRACK_W]; MAX_TRACK_W],
    w: usize,
    j: usize,
    t: &ColTarget,
) -> usize {
    let (mut sum, mut u_sum, mut u_max, mut u_sec, mut g, mut nnz, mut k_over) =
        (0u64, 0u64, 0u64, 0u64, 0u64, 0usize, 0usize);
    for row in mat.iter().take(w) {
        let v = row[j];
        if v == 0 {
            continue;
        }
        (nnz, sum) = (nnz + 1, sum.saturating_add(v));
        if g != 1 {
            g = gcd_u64(g, v);
        }
        if v > t.max {
            k_over += 1;
        } else {
            u_sum = u_sum.saturating_add(v);
            if v >= u_max {
                (u_sec, u_max) = (u_max, v);
            } else if v > u_sec {
                u_sec = v;
            }
        }
    }
    if t.sum == 0 {
        return nnz;
    }
    if u_sum == 0 || (g > 1 && !t.gcd.is_multiple_of(g)) {
        return INF_OPS;
    }
    let diag_cur = mat[j][j];
    let (grow_sum, mut u_lb) = grow_steps_pair(u_sum, u_max, u_sec, t.sum, t.max);
    if t.nnz == 1 && u_sum < t.sum {
        u_lb = u_lb.max(grow_sum + 1);
        if grow_sum == 1 && k_over == 0 && diag_cur == u_sum && t.diag == t.sum {
            u_lb = u_lb.max(3);
        }
    }
    let mut lb = k_over
        .saturating_add(u_lb)
        .max(nnz.abs_diff(t.nnz as usize));
    if t.diag == t.sum {
        lb = lb.max((nnz - usize::from(diag_cur > 0)) + usize::from(diag_cur > t.diag));
    } else if sum > t.sum || (sum == t.sum && diag_cur != t.diag) {
        lb = lb.max(1);
    }
    lb
}

#[derive(Clone, Copy)]
pub(crate) struct D0Undo {
    orig_w: usize,
    new_w: usize,
    src: usize,
    saved_row: [u64; MAX_TRACK_W],
    prev_ov: bool,
    ntgt: u8,
    targets: [u32; 2],
}
#[derive(Clone, Default)]
pub(crate) struct D0State {
    pub mat: [[u64; MAX_TRACK_W]; MAX_TRACK_W],
    pub overflow: bool,
}

impl D0State {
    pub(crate) fn apply(
        &mut self,
        orig_w: usize,
        new_w: usize,
        src: usize,
        targets: &[u32],
    ) -> D0Undo {
        let mut u = D0Undo {
            orig_w,
            new_w,
            src,
            saved_row: [0; MAX_TRACK_W],
            prev_ov: self.overflow,
            ntgt: targets.len() as u8,
            targets: [
                targets.first().copied().unwrap_or(0),
                targets.get(1).copied().unwrap_or(0),
            ],
        };
        if self.overflow || new_w > MAX_TRACK_W {
            self.overflow = true;
            return u;
        }
        for (v, row) in self.mat.iter_mut().enumerate().take(new_w).skip(orig_w) {
            row[v] = 1;
        }
        u.saved_row[..new_w].copy_from_slice(&self.mat[src][..new_w]);
        for &t in targets {
            if (0..new_w).any(|c| {
                self.mat[t as usize][c]
                    .checked_add(u.saved_row[c])
                    .is_none()
            }) {
                for (v, row) in self.mat.iter_mut().enumerate().take(new_w).skip(orig_w) {
                    row[v] = 0;
                }
                self.overflow = true;
                return u;
            }
        }
        for &t in targets {
            for c in 0..new_w {
                self.mat[t as usize][c] += u.saved_row[c];
            }
        }
        self.mat[src][..new_w].fill(0);
        u
    }
    pub(crate) fn undo(&mut self, u: &D0Undo) {
        if u.prev_ov {
            return;
        }
        if self.overflow {
            self.overflow = false;
            return;
        }
        let w = u.new_w;
        self.mat[u.src][..w].copy_from_slice(&u.saved_row[..w]);
        for idx in 0..(u.ntgt as usize) {
            for c in 0..w {
                self.mat[u.targets[idx] as usize][c] -= u.saved_row[c];
            }
        }
        for (v, row) in self.mat.iter_mut().enumerate().take(w).skip(u.orig_w) {
            row[v] = 0;
        }
    }
    #[inline]
    pub(crate) fn fingerprint(&self, w: usize) -> (u8, u64, u64) {
        let (mut h1, mut h2) = (
            0x9e37_79b9_7f4a_7c15u64 ^ w as u64,
            0xbf58_476d_1ce4_e5b9u64 ^ (w as u64).wrapping_mul(0x94d0_49bb_1331_11eb),
        );
        for row in self.mat.iter().take(w) {
            for &v in row.iter().take(w) {
                h1 = h1
                    .rotate_left(5)
                    .wrapping_add(v)
                    .wrapping_mul(0x517c_c1b7_2722_0a95);
                h2 = (h2 ^ v.wrapping_add(0x9e37_79b9_7f4a_7c15))
                    .wrapping_mul(0x94d0_49bb_1331_11eb);
                h2 ^= h2 >> 31;
            }
        }
        (w as u8, h1, h2)
    }
    #[inline]
    fn cols_equal(&self, w: usize, a: usize, b: usize) -> bool {
        (0..w).all(|r| self.mat[r][a] == self.mat[r][b])
    }
}

pub(crate) fn remaining_ops_lower_bound_d0(
    st: &D0State,
    w: usize,
    spec: &PruneSpec,
    cap_rem: usize,
) -> usize {
    if st.overflow || !spec.track_d0 {
        return 0;
    }
    let (n, mut tab, mut quick) = (spec.n, [[INF_OPS; MAX_TRACK_W + 1]; 4], 0usize);
    for i in 0..n {
        let mut rmin = spec.cols[i].fresh_lb;
        tab[i][w] = rmin;
        for (j, cell) in tab[i].iter_mut().enumerate().take(w) {
            let v = col_lb_existing(&st.mat, w, j, &spec.cols[i]);
            *cell = v;
            rmin = rmin.min(v);
        }
        quick = quick.max(rmin);
        if quick > cap_rem {
            return quick;
        }
    }
    if n == 1 || n > 3 {
        return quick;
    }
    let (mut best, mut sl) = (cap_rem.saturating_add(1).min(INF_OPS), [0usize; 4]);
    #[allow(clippy::too_many_arguments)]
    fn go(
        i: usize,
        n: usize,
        w: usize,
        cur: usize,
        st: &D0State,
        sp: &PruneSpec,
        tab: &[[usize; MAX_TRACK_W + 1]; 4],
        sl: &mut [usize; 4],
        used: u16,
        best: &mut usize,
    ) {
        if cur >= *best {
            return;
        }
        if i == n {
            let (mut clear, mut write, mut role_of) = (0usize, 0usize, [u8::MAX; MAX_TRACK_W]);
            for (a, &sa) in sl.iter().enumerate().take(n) {
                if sa < w {
                    role_of[sa] = a as u8;
                }
            }
            for (r, &role) in role_of.iter().enumerate().take(w) {
                let (mut nc, mut nw) = (false, false);
                for (b, &sb) in sl.iter().enumerate().take(n) {
                    let (cv, wv) = (
                        if sb < w { st.mat[r][sb] } else { 0 },
                        if role == u8::MAX {
                            0
                        } else {
                            sp.target_mat[role as usize * n + b]
                        },
                    );
                    (nc, nw) = (nc | (cv > wv), nw | (cv < wv));
                }
                (clear, write) = (clear + usize::from(nc), write + usize::from(nw));
            }
            for (a, &sa) in sl.iter().enumerate().take(n) {
                if sa == w {
                    let (mut nc, mut nw) = (false, false);
                    for b in 0..n {
                        let (cv, wv) = (u64::from(a == b), sp.target_mat[a * n + b]);
                        (nc, nw) = (nc | (cv > wv), nw | (cv < wv));
                    }
                    (clear, write) = (clear + usize::from(nc), write + usize::from(nw));
                }
            }
            *best = (*best).min(cur.max(clear).max(write.div_ceil(2)));
            return;
        }
        for j in 0..=w {
            let lb = tab[i][j];
            if lb >= *best
                || (j < w
                    && ((used & (1u16 << j)) != 0
                        || (0..i).any(|p| {
                            sl[p] < w && sp.col_distinct[p * n + i] && st.cols_equal(w, sl[p], j)
                        })))
            {
                continue;
            }
            sl[i] = j;
            go(
                i + 1,
                n,
                w,
                cur.max(lb),
                st,
                sp,
                tab,
                sl,
                used | (u16::from(j < w) << j),
                best,
            );
            if *best == 0 {
                return;
            }
        }
    }
    go(0, n, w, 0, st, spec, &tab, &mut sl, 0, &mut best);
    best
}

#[derive(Clone, Copy, Default)]
pub(crate) struct ZeroPairs(u32);
impl ZeroPairs {
    #[inline]
    fn bit(a: usize, b: usize) -> u32 {
        if a >= MAX_TRACK_W || b >= MAX_TRACK_W || a == b {
            return 0;
        }
        let (lo, hi) = if a < b { (a, b) } else { (b, a) };
        1u32 << (lo * (15 - lo) / 2 + (hi - lo - 1))
    }
    #[inline]
    pub(crate) fn is_disjoint(self, a: usize, b: usize) -> bool {
        let bm = Self::bit(a, b);
        bm != 0 && (self.0 & bm) != 0
    }
    #[inline]
    pub(crate) fn after_op(self, srcs: &[u32], targets: &[u32], guarded: bool, dis: bool) -> Self {
        if dis {
            return self;
        }
        let mut m = self.0;
        for &t in targets {
            let ti = t as usize;
            if ti < MAX_TRACK_W {
                for o in 0..MAX_TRACK_W {
                    m &= !Self::bit(ti, o);
                }
            }
        }
        if !guarded && srcs.len() == 2 {
            m |= Self::bit(srcs[0] as usize, srcs[1] as usize);
        }
        Self(m)
    }
}

type TtKey = (u8, u64, u64);
type TtBucket = SmallVec<[(u128, u128, u16); 2]>;

#[derive(Default)]
pub(crate) struct TranspositionTable {
    map: FxHashMap<TtKey, TtBucket>,
}
impl TranspositionTable {
    pub(crate) fn clear(&mut self) {
        self.map.clear();
    }
    pub(crate) fn check_and_insert(
        &mut self,
        key: (u8, u64, u64),
        base: &Nat,
        place: &Nat,
        depth: usize,
        check_depth: bool,
    ) -> bool {
        let (Some(b), Some(p)) = (base.to_u128(), place.to_u128()) else {
            return false;
        };
        let d = depth.min(u16::MAX as usize) as u16;
        if let Some(es) = self.map.get_mut(&key) {
            if es
                .iter()
                .any(|&(b0, p0, d0)| b0 <= b && p0 <= p && (!check_depth || d0 <= d))
            {
                return true;
            }
            es.retain(|&mut (b0, p0, d0)| !(b <= b0 && p <= p0 && (!check_depth || d <= d0)));
            if es.len() < 2 {
                es.push((b, p, d));
            }
            return false;
        }
        if self.map.len() < MAX_TT_ENTRIES {
            let mut v = SmallVec::new();
            v.push((b, p, d));
            self.map.insert(key, v);
        }
        false
    }
}

#[inline]
pub(crate) fn can_finish_fast(
    val: &Nat,
    w: &Nat,
    ceiling: &Nat,
    radix: u64,
    min_w: usize,
    rem: usize,
    d1: u64,
) -> bool {
    if rem == 0 {
        return val < ceiling;
    }
    let first = d1.max(1);
    if let Some(c) = ceiling.to_u128() {
        let (Some(v), Some(wt)) = (val.to_u128(), w.to_u128()) else {
            return false;
        };
        if v >= c {
            return false;
        }
        if rem == 1 {
            return wt
                .checked_mul(first as u128)
                .and_then(|x| v.checked_add(x))
                .is_some_and(|s| s < c);
        }
        let (base, mut acc, mut p) = (
            (radix as u128).saturating_mul((1 + min_w) as u128),
            first as u128,
            1u128,
        );
        for _ in 1..rem {
            let Some(np) = p.checked_mul(base) else {
                return false;
            };
            let Some(na) = acc.checked_add(np) else {
                return false;
            };
            (p, acc) = (np, na);
            if wt
                .checked_mul(acc)
                .and_then(|x| v.checked_add(x))
                .is_none_or(|s| s >= c)
            {
                return false;
            }
        }
        return true;
    }
    if rem == 1 {
        return val.add_ref(&w.mul_ref(&Nat::from_u64(first))) < *ceiling;
    }
    let base = (radix as usize) * (1 + min_w);
    if (rem - 1) * (base.ilog2() as usize) >= ceiling.bit_len() as usize {
        return false;
    }
    let (rn, mut acc, mut p) = (Nat::from_u64(base as u64), Nat::from_u64(first), Nat::ONE);
    for _ in 1..rem {
        p = p.mul_ref(&rn);
        acc = acc.add_ref(&p);
    }
    val.add_ref(&w.mul_ref(&acc)) < *ceiling
}

#[inline]
pub(crate) fn max_rem_for_budget(
    val: &Nat,
    w: &Nat,
    ceiling: &Nat,
    radix: u64,
    min_w: usize,
) -> usize {
    let (Some(c), Some(v), Some(wt)) = (ceiling.to_u128(), val.to_u128(), w.to_u128()) else {
        return INF_OPS;
    };
    if v >= c {
        return 0;
    }
    let (base, mut acc, mut p, mut rem) = (
        (radix as u128).saturating_mul((1 + min_w) as u128),
        0u128,
        1u128,
        0usize,
    );
    while rem < 32 {
        let Some(na) = acc.checked_add(p) else { break };
        if wt
            .checked_mul(na)
            .and_then(|x| v.checked_add(x))
            .is_none_or(|s| s >= c)
        {
            break;
        }
        (acc, rem) = (na, rem + 1);
        let Some(np) = p.checked_mul(base) else { break };
        p = np;
    }
    rem
}

mod slots;
pub(crate) use slots::{find_slots_u64, ordered_shape_indices};
