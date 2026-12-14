//! Unified 5-basis symbolic engine and flat `L1` inner-call primitive classifiers
//! (`MulAdd`, `CeilDiv`, `FloorDivMod`) for `L2` algebraic loop recognition.

use blind_ir::{CompactOp, RegionIr};
use smallvec::SmallVec;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Mode {
    InGt,
    InEq,
    InLt,
    InZero,
    DivExact,
    DivRem,
    DivZero,
    MulPos,
    MulZero,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct Sym {
    pub(super) init: Option<u8>,
    pub(super) pos: bool,
    pub(super) k: [i64; 5],
}

impl Sym {
    pub(super) const Z: Self = Self::lin([0; 5]);
    pub(super) const ONE: Self = Self::lin([0, 0, 0, 0, 1]);
    pub(super) const D: Self = Self::lin([0, 0, 0, 1, 0]);
    pub(super) const POS: Self = Self {
        init: None,
        pos: true,
        k: [0; 5],
    };

    pub(super) const fn lin(k: [i64; 5]) -> Self {
        Self {
            init: None,
            pos: false,
            k,
        }
    }

    pub(super) const fn acc(v: usize) -> Self {
        Self {
            init: Some(v as u8),
            pos: false,
            k: [0; 5],
        }
    }

    pub(super) fn is_zero(self, m: Mode) -> bool {
        if self.init.is_some() || self.pos {
            return false;
        }
        let [a, b, r, d, c] = self.k;
        match m {
            Mode::InGt | Mode::InLt => r == 0 && d == 0 && c == 0,
            Mode::InEq => r + d == 0 && c == 0,
            Mode::InZero | Mode::DivZero | Mode::MulZero => d == 0 && c == 0,
            Mode::DivExact => a == 0 && b == 0 && d == 0 && c == 0,
            Mode::DivRem | Mode::MulPos => self.k == [0; 5],
        }
    }

    pub(super) fn ge(self, m: Mode, lb: i64) -> bool {
        if self.init.is_some() {
            return false;
        }
        if self.pos {
            return lb <= 1;
        }
        let [a, b, r, d, c] = self.k;
        match m {
            Mode::InGt => r >= 0 && r + d >= 0 && 2 * r + d + c >= lb,
            Mode::InEq => r + d >= 0 && r + d + c >= lb,
            Mode::InLt => r + d >= 0 && d >= 0 && r + 2 * d + c >= lb,
            Mode::InZero => d >= 0 && d + c >= lb,
            Mode::DivExact => a >= 0 && 2 * a + b >= 0 && a + d >= 0 && 2 * a + b + 2 * d + c >= lb,
            Mode::DivRem => a >= 0 && 2 * a + b >= 0 && r + d >= 0 && d >= 0 && r + 2 * d + c >= lb,
            Mode::DivZero => d >= 0 && 2 * d + c >= lb,
            Mode::MulPos => self.k.iter().all(|&v| v >= 0) && self.k.iter().sum::<i64>() >= lb,
            Mode::MulZero => d >= 0 && c >= 0 && d + c >= lb,
        }
    }

    pub(super) fn add(self, o: Self) -> Option<Self> {
        if self.pos || o.pos || (self.init.is_some() && o.init.is_some()) {
            return None;
        }
        let mut k = [0i64; 5];
        for i in 0..5 {
            k[i] = self.k[i].checked_add(o.k[i])?;
        }
        Some(Self {
            init: self.init.or(o.init),
            pos: false,
            k,
        })
    }

    pub(super) fn sub(self, o: Self) -> Option<Self> {
        if self.init.is_some() || o.init.is_some() || self.pos || o.pos {
            return None;
        }
        let mut k = [0i64; 5];
        for i in 0..5 {
            k[i] = self.k[i].checked_sub(o.k[i])?;
        }
        Some(Self::lin(k))
    }

    pub(super) fn scale(self, s: u64) -> Option<Self> {
        let si = i64::try_from(s).ok()?;
        if self.init.is_some() || self.pos {
            return (s == 0).then_some(Self::Z);
        }
        let mut k = [0i64; 5];
        for i in 0..5 {
            k[i] = self.k[i].checked_mul(si)?;
        }
        Some(Self::lin(k))
    }

    pub(super) fn mul_poly(self, o: Self, coeff: u64) -> Option<Self> {
        let bad = |v: Self| v.init.is_some() || v.pos || v.k[2] != 0 || v.k.iter().any(|&x| x < 0);
        if bad(self) || bad(o) {
            return None;
        }
        let ([ax, a, _, ad, ac], [bx, b, _, bd, bc]) = (self.k, o.k);
        if (ax > 0 && (bx > 0 || b > 0 || bd > 0))
            || (bx > 0 && (a > 0 || ad > 0))
            || (a > 0 && b > 0)
            || (ad > 0 && bd > 0)
        {
            return None;
        }
        let xd = ax
            .checked_mul(bc)?
            .checked_add(ac.checked_mul(bx)?)?
            .checked_add(a.checked_mul(bd)?)?
            .checked_add(ad.checked_mul(b)?)?;
        let x = a.checked_mul(bc)?.checked_add(ac.checked_mul(b)?)?;
        let d = ad.checked_mul(bc)?.checked_add(ac.checked_mul(bd)?)?;
        Self::lin([xd, x, 0, d, ac.checked_mul(bc)?]).scale(coeff)
    }

    pub(super) fn eq_in(self, t: Self, m: Mode) -> bool {
        self.init == t.init
            && self.pos == t.pos
            && (self.pos
                || Self::lin(self.k)
                    .sub(Self::lin(t.k))
                    .is_some_and(|d| d.is_zero(m)))
    }
}

pub(super) fn step_flat(ops: &[CompactOp], st: &mut [Sym], m: Mode) -> Option<()> {
    for op in ops {
        let mut active = true;
        for &g in op.guard_slice() {
            if st[g as usize].is_zero(m) {
                active = false;
                break;
            }
            if !st[g as usize].ge(m, 1) {
                return None;
            }
        }
        if !active {
            continue;
        }
        let amt = if op.nsrc == 1 || op.sources[0] == op.sources[1] {
            let s = op.sources[0] as usize;
            if st[s].pos || st[s].init.is_some() {
                return None;
            }
            core::mem::replace(&mut st[s], Sym::Z)
        } else {
            let (s0, s1) = (op.sources[0] as usize, op.sources[1] as usize);
            let (v0, v1) = (st[s0], st[s1]);
            let d01 = v0.sub(v1)?;
            if d01.ge(m, 0) {
                (st[s0], st[s1]) = (d01, Sym::Z);
                v1
            } else {
                let d10 = v1.sub(v0)?;
                if !d10.ge(m, 0) {
                    return None;
                }
                (st[s1], st[s0]) = (d10, Sym::Z);
                v0
            }
        };
        if !amt.is_zero(m) {
            for &t in op.target_slice() {
                st[t as usize] = st[t as usize].add(amt)?;
            }
        }
    }
    Some(())
}

// ---- Inner L1 primitive classifiers ----

pub(super) struct L1MulAdd {
    pub(super) base_l: usize,
    pub(super) accs: SmallVec<[(usize, u64); 4]>,
    pub(super) scratch: SmallVec<[usize; 8]>,
    pub(super) pos_guards: SmallVec<[usize; 4]>,
}

#[derive(Clone, Copy)]
pub(super) enum DmMode {
    Ceil {
        rc: Option<usize>,
        rd: Option<usize>,
    },
    Floor {
        go_l: usize,
    },
}

pub(super) struct L1DivMod {
    pub(super) div_l: usize,
    pub(super) d_l: usize,
    pub(super) mode: DmMode,
    pub(super) ones: SmallVec<[usize; 4]>,
    pub(super) pos_guards: SmallVec<[usize; 4]>,
    pub(super) scratch: SmallVec<[usize; 8]>,
    pub(super) accs: SmallVec<[(usize, u64, u64, u64); 4]>,
}

pub(super) fn classify_l1_mul(child: &RegionIr, gl: Option<usize>) -> Option<L1MulAdd> {
    if child.has_deltas || gl.is_some() || child.width == 0 || child.width > 32 {
        return None;
    }
    let (ops, w) = (child.flat_ops()?, child.width);
    let (mut wr, mut tch) = (vec![false; w], vec![false; w]);
    for op in ops {
        op.src_slice()
            .iter()
            .chain(op.target_slice())
            .for_each(|&v| {
                wr[v as usize] = true;
                tch[v as usize] = true;
            });
        op.guard_slice()
            .iter()
            .for_each(|&g| tch[g as usize] = true);
    }
    let mut pgs = SmallVec::new();
    for op in ops {
        for &g in op.guard_slice() {
            if wr[g as usize] {
                return None;
            }
            if !pgs.contains(&(g as usize)) {
                pgs.push(g as usize);
            }
        }
    }
    let mut mat = vec![0u64; w * w];
    (0..w).for_each(|i| mat[i * w + i] = 1);
    for op in ops {
        let s = op.sources[0] as usize;
        let row: SmallVec<[u64; 32]> = mat[s * w..(s + 1) * w].iter().copied().collect();
        mat[s * w..(s + 1) * w].fill(0);
        for &t in op.target_slice() {
            for (d, &v) in mat[t as usize * w..(t as usize + 1) * w]
                .iter_mut()
                .zip(&row)
            {
                *d = d.checked_add(v)?;
            }
        }
    }
    let (mut scratch, mut live) = (SmallVec::new(), SmallVec::<[usize; 32]>::new());
    for v in (0..w).filter(|v| !pgs.contains(v)) {
        if tch[v] && mat[v * w..(v + 1) * w].iter().all(|&c| c == 0) {
            scratch.push(v);
        } else {
            live.push(v);
        }
    }
    let mut base_l = None;
    for &b in &live {
        if mat[b * w + b] == 1
            && live.iter().all(|&j| j == b || mat[b * w + j] == 0)
            && live.iter().any(|&a| a != b && mat[a * w + b] > 0)
        {
            if base_l.is_some() {
                return None;
            }
            base_l = Some(b);
        }
    }
    let bl = base_l?;
    let mut accs = SmallVec::new();
    for &v in live.iter().filter(|&&v| v != bl) {
        if mat[v * w + v] != 1
            || !live
                .iter()
                .all(|&j| j == v || j == bl || mat[v * w + j] == 0)
        {
            return None;
        }
        if mat[v * w + bl] > 0 {
            accs.push((v, mat[v * w + bl]));
        }
    }
    (!accs.is_empty()).then_some(L1MulAdd {
        base_l: bl,
        accs,
        scratch,
        pos_guards: pgs,
    })
}

pub(super) fn flat_roles(ops: &[CompactOp], w: usize) -> (Vec<bool>, Vec<bool>, Vec<bool>) {
    let (mut s, mut g, mut t, mut rbw, mut seen) = (
        vec![false; w],
        vec![false; w],
        vec![false; w],
        vec![false; w],
        vec![false; w],
    );
    for op in ops {
        let pd = op.nsrc == 1 && op.nguard == 0 && op.ntarget == 0;
        for &v in op.guard_slice() {
            g[v as usize] = true;
            if !core::mem::replace(&mut seen[v as usize], true) {
                rbw[v as usize] = true;
            }
        }
        for &v in op.src_slice() {
            s[v as usize] = true;
            if !core::mem::replace(&mut seen[v as usize], true) && !pd {
                rbw[v as usize] = true;
            }
        }
        op.target_slice().iter().for_each(|&v| {
            t[v as usize] = true;
            seen[v as usize] = true;
        });
    }
    (
        (0..w).map(|v| t[v] && !s[v] && !g[v]).collect(),
        (0..w).map(|v| g[v] && !s[v] && !t[v]).collect(),
        rbw,
    )
}

pub(super) fn classify_l1_divmod(child: &RegionIr, gl: Option<usize>) -> Option<L1DivMod> {
    let gl = gl?;
    if !child.has_deltas || child.width == 0 || child.width > 32 {
        return None;
    }
    let (ops, w) = (child.flat_ops()?, child.width);
    let (wo, ro, rbw) = flat_roles(ops, w);
    if ro[gl] || wo[gl] {
        return None;
    }
    let pgs: SmallVec<[usize; 4]> = (0..w).filter(|&v| ro[v]).collect();
    let rbw_v: SmallVec<[usize; 12]> = (0..w).filter(|&v| rbw[v] && !ro[v] && !wo[v]).collect();
    let run = |div_l: usize, d_l: usize, go: Option<usize>, ones: &[usize], ms: &[Mode]| {
        let mut base = vec![Sym::Z; w];
        (base[div_l], base[d_l]) = (Sym::lin([0, 0, 1, 0, 0]), Sym::D);
        if let Some(g) = go {
            base[g] = Sym::ONE;
        }
        ones.iter().for_each(|&c| base[c] = Sym::ONE);
        pgs.iter().for_each(|&p| base[p] = Sym::POS);
        (0..w)
            .filter(|&v| wo[v])
            .for_each(|v| base[v] = Sym::acc(v));
        let mut out = SmallVec::<[(Mode, Vec<Sym>); 4]>::new();
        for &m in ms {
            let mut st = base.clone();
            step_flat(ops, &mut st, m)?;
            out.push((m, st));
        }
        Some(out)
    };
    let pc = |s: Sym, v: usize, m: Mode| -> Option<u64> {
        let t = Sym {
            init: Some(v as u8),
            pos: false,
            k: [0, 0, 0, 0, s.k[4]],
        };
        (s.init == Some(v as u8) && s.k[4] >= 0 && s.eq_in(t, m)).then_some(s.k[4] as u64)
    };

    // 1. Ceil mode (`div_l == gl`).
    for &d_l in rbw_v.iter().filter(|&&v| v != gl) {
        let ones: SmallVec<[usize; 4]> = rbw_v
            .iter()
            .copied()
            .filter(|&v| v != gl && v != d_l)
            .collect();
        let Some(outs) = run(gl, d_l, None, &ones, &[Mode::InGt, Mode::InEq, Mode::InLt]) else {
            continue;
        };
        let [(mg, sg), (me, se), (ml, sl)] = outs.as_slice() else {
            unreachable!()
        };
        if !sg[gl].eq_in(Sym::lin([0, 0, 1, -1, 0]), *mg)
            || !se[gl].eq_in(Sym::Z, *me)
            || !sl[gl].eq_in(Sym::Z, *ml)
            || !outs.iter().all(|(m, s)| {
                s[d_l].eq_in(Sym::D, *m) && ones.iter().all(|&c| s[c].eq_in(Sym::ONE, *m))
            })
        {
            continue;
        }
        let (mut rc, mut rd, mut scr, mut accs, mut ok) =
            (None, None, SmallVec::new(), SmallVec::new(), true);
        for v in (0..w).filter(|&v| v != gl && v != d_l && !ones.contains(&v) && !pgs.contains(&v))
        {
            if wo[v] {
                let (Some(a), Some(b), Some(c)) =
                    (pc(sg[v], v, *mg), pc(se[v], v, *me), pc(sl[v], v, *ml))
                else {
                    ok = false;
                    break;
                };
                accs.push((v, a, b, c));
            } else if sg[v].eq_in(Sym::Z, *mg) && se[v].eq_in(Sym::Z, *me) {
                scr.push(v);
                if sl[v].eq_in(Sym::Z, *ml) {
                } else if sl[v].eq_in(Sym::lin([0, 0, -1, 1, 0]), *ml) && rc.is_none() {
                    rc = Some(v);
                } else if sl[v].eq_in(Sym::lin([0, 0, 1, 0, 0]), *ml) && rd.is_none() {
                    rd = Some(v);
                } else {
                    ok = false;
                    break;
                }
            } else {
                ok = false;
                break;
            }
        }
        if ok {
            return Some(L1DivMod {
                div_l: gl,
                d_l,
                mode: DmMode::Ceil { rc, rd },
                ones,
                pos_guards: pgs,
                scratch: scr,
                accs,
            });
        }
    }

    // 2. Floor mode (`go_l == gl`).
    for &div_l in rbw_v.iter().filter(|&&v| v != gl) {
        for &d_l in rbw_v.iter().filter(|&&v| v != gl && v != div_l) {
            let ones: SmallVec<[usize; 4]> = rbw_v
                .iter()
                .copied()
                .filter(|&v| v != div_l && v != d_l && v != gl)
                .collect();
            let Some(outs) = run(
                div_l,
                d_l,
                Some(gl),
                &ones,
                &[Mode::InGt, Mode::InEq, Mode::InLt, Mode::InZero],
            ) else {
                continue;
            };
            let [(mg, sg), (me, se), (ml, sl), (mz, sz)] = outs.as_slice() else {
                unreachable!()
            };
            if !sg[div_l].eq_in(Sym::lin([0, 0, 1, -1, 0]), *mg)
                || !se[div_l].eq_in(Sym::Z, *me)
                || !sl[div_l].eq_in(Sym::lin([0, 0, 1, 0, 0]), *ml)
                || !sz[div_l].eq_in(Sym::Z, *mz)
                || !sg[gl].eq_in(Sym::ONE, *mg)
                || !se[gl].eq_in(Sym::ONE, *me)
                || !sl[gl].eq_in(Sym::Z, *ml)
                || !sz[gl].eq_in(Sym::Z, *mz)
                || !outs.iter().all(|(m, s)| {
                    s[d_l].eq_in(Sym::D, *m) && ones.iter().all(|&c| s[c].eq_in(Sym::ONE, *m))
                })
            {
                continue;
            }
            let (mut scr, mut accs, mut ok) = (SmallVec::new(), SmallVec::new(), true);
            for v in (0..w).filter(|&v| {
                v != div_l && v != d_l && v != gl && !ones.contains(&v) && !pgs.contains(&v)
            }) {
                if wo[v] {
                    let (Some(a), Some(b), Some(c), Some(d)) = (
                        pc(sg[v], v, *mg),
                        pc(se[v], v, *me),
                        pc(sl[v], v, *ml),
                        pc(sz[v], v, *mz),
                    ) else {
                        ok = false;
                        break;
                    };
                    if a != b || c != d {
                        ok = false;
                        break;
                    }
                    accs.push((v, a, b, c));
                } else if outs.iter().all(|(m, s)| s[v].eq_in(Sym::Z, *m)) {
                    scr.push(v);
                } else {
                    ok = false;
                    break;
                }
            }
            if ok {
                return Some(L1DivMod {
                    div_l,
                    d_l,
                    mode: DmMode::Floor { go_l: gl },
                    ones,
                    pos_guards: pgs,
                    scratch: scr,
                    accs,
                });
            }
        }
    }
    None
}
