use super::*;

pub(super) fn left_nullspace(rows: &[Vec<SignedInt>], dim: usize) -> Vec<Vec<i64>> {
    if dim == 0 {
        return Vec::new();
    }
    let mut mat: Vec<Vec<Rat>> = rows.iter().map(|r| r.iter().map(rat_s).collect()).collect();
    let (m, mut pivs, mut row) = (mat.len(), Vec::new(), 0usize);
    for col in 0..dim {
        let Some(p) = (row..m).find(|&r| !mat[r][col].is_zero()) else {
            continue;
        };
        mat.swap(row, p);
        let pv = mat[row][col].clone();
        for cell in &mut mat[row][col..dim] {
            *cell = cell.div(&pv);
        }
        for r in 0..m {
            if r == row || mat[r][col].is_zero() {
                continue;
            }
            let f = mat[r][col].clone();
            for c in col..dim {
                let s = f.mul(&mat[row][c]);
                mat[r][c] = mat[r][c].sub(&s);
            }
        }
        pivs.push((row, col));
        row += 1;
        if row == m {
            break;
        }
    }
    let mut basis = Vec::new();
    for free in 0..dim {
        if pivs.iter().any(|&(_, pc)| pc == free) {
            continue;
        }
        let mut vr = vec![Rat::zero(); dim];
        vr[free] = Rat::one();
        for &(pr, pc) in &pivs {
            vr[pc] = mat[pr][free].neg();
        }
        let lcm_d = vr.iter().fold(Nat::ONE, |a, r| lcm_nat(&a, &r.den));
        let ints: Vec<SignedInt> = vr
            .iter()
            .map(|r| {
                r.num
                    .mul_ref(&SignedInt::from_nat(&lcm_d.div_rem(&r.den).0))
            })
            .collect();
        let g = vec_gcd_nat(&ints);
        let out: Option<Vec<i64>> = ints
            .iter()
            .map(|x| {
                let s = if g > Nat::ONE {
                    x.div_floor(&SignedInt::from_nat(&g))
                } else {
                    x.clone()
                };
                match s {
                    SignedInt::Small(v) => i64::try_from(v).ok(),
                    _ => None,
                }
            })
            .collect();
        if let Some(v) = out {
            if v.iter().any(|&x| x != 0) {
                basis.push(v);
            }
        }
    }
    basis
}

#[allow(clippy::too_many_arguments)]
fn build_witness_from_rats(
    rats: &[Rat],
    inv_len: usize,
    reg_len: usize,
    width: usize,
    denom_rat: Option<&Rat>,
    target_w: &[SignedInt],
    target_c: &SignedInt,
    premises: &[LinRow],
) -> Option<BranchFarkasWitness> {
    if rats.iter().any(Rat::is_neg) {
        return None;
    }
    let mut lcm_d = rats.iter().fold(Nat::ONE, |a, r| lcm_nat(&a, &r.den));
    if let Some(dr) = denom_rat {
        lcm_d = lcm_nat(&lcm_d, &dr.den);
    }
    let scale = |r: &Rat| abs_nat(&r.num).mul_ref(&lcm_d.div_rem(&r.den).0);
    let (mut vals, mut denom) = (
        rats.iter().map(scale).collect::<Vec<_>>(),
        denom_rat.map_or(Nat::ZERO, scale),
    );
    let g = vals.iter().fold(denom.clone(), |a, v| {
        if v.is_zero() {
            a
        } else {
            gcd_nat(a, v.clone())
        }
    });
    if g > Nat::ONE {
        denom = denom.div_rem(&g).0;
        for v in &mut vals {
            *v = v.div_rem(&g).0;
        }
    }
    let b_const = premises
        .iter()
        .enumerate()
        .fold(SignedInt::ZERO, |a, (i, (_, bi))| {
            if vals[i].is_zero() || bi.is_zero() {
                a
            } else {
                a.add_ref(&SignedInt::from_nat(&vals[i]).mul_ref(bi))
            }
        });
    let slack_s = if denom.is_zero() {
        if !b_const.is_positive() {
            return None;
        }
        b_const
    } else {
        let d_i = SignedInt::from_nat(&denom);
        let lhs_lin: Vec<SignedInt> = target_w.iter().map(|c| d_i.mul_ref(c)).collect();
        let diff = cg_ceil_bound(&b_const, &vec_gcd_nat(&lhs_lin)).sub_ref(&d_i.mul_ref(target_c));
        if diff.is_negative() {
            return None;
        }
        diff
    };
    let (slack, n_p) = (slack_s.to_nat()?, inv_len + reg_len);
    Some(BranchFarkasWitness {
        denom: denom.to_decimal_string(),
        inv_mults: vals[..inv_len].iter().map(Nat::to_decimal_string).collect(),
        region_mults: vals[inv_len..n_p]
            .iter()
            .map(Nat::to_decimal_string)
            .collect(),
        nonneg_mults: vals[n_p..n_p + width]
            .iter()
            .map(Nat::to_decimal_string)
            .collect(),
        slack: slack.to_decimal_string(),
    })
}

enum SimplexRes {
    Optimal(Vec<Rat>, Rat),
    Unbounded(Vec<Rat>),
    Failed,
}

fn simplex_pivot(tab: &mut [Vec<Rat>], basis: &mut [usize], pr: usize, pc: usize) {
    let (cols, pv) = (tab[0].len(), tab[pr][pc].clone());
    for cell in &mut tab[pr][..cols] {
        *cell = cell.div(&pv);
    }
    for r in 0..tab.len() {
        if r == pr || tab[r][pc].is_zero() {
            continue;
        }
        let f = tab[r][pc].clone();
        for c in 0..cols {
            let s = f.mul(&tab[pr][c]);
            tab[r][c] = tab[r][c].sub(&s);
        }
    }
    basis[pr] = pc;
}

fn run_bland_simplex(
    tab: &mut [Vec<Rat>],
    basis: &mut [usize],
    obj: &[Rat],
    stop_at: Option<(&SignedInt, &Nat)>,
) -> SimplexRes {
    let (m, n_vars) = (tab.len(), obj.len());
    let read_x = |t: &[Vec<Rat>], b: &[usize]| {
        let mut x = vec![Rat::zero(); n_vars];
        for r in 0..m {
            x[b[r]] = t[r][n_vars].clone();
        }
        x
    };
    for _ in 0..MAX_SIMPLEX_ITERS {
        let obj_val = (0..m).fold(Rat::zero(), |a, r| {
            a.add(&obj[basis[r]].mul(&tab[r][n_vars]))
        });
        if let Some((need, g)) = stop_at {
            if rat_ceil_mult(&obj_val, g) >= *need {
                return SimplexRes::Optimal(read_x(tab, basis), obj_val);
            }
        }
        let enter = (0..n_vars).find(|&c| {
            let cb_a = (0..m).fold(Rat::zero(), |a, r| {
                if obj[basis[r]].is_zero() || tab[r][c].is_zero() {
                    a
                } else {
                    a.add(&obj[basis[r]].mul(&tab[r][c]))
                }
            });
            obj[c].sub(&cb_a).is_pos()
        });
        let Some(pc) = enter else {
            return SimplexRes::Optimal(read_x(tab, basis), obj_val);
        };
        let mut leave: Option<(usize, Rat)> = None;
        for r in 0..m {
            if !tab[r][pc].is_pos() {
                continue;
            }
            let ratio = tab[r][n_vars].div(&tab[r][pc]);
            let better = leave.as_ref().is_none_or(|(lr, best)| {
                matches!(rat_cmp(&ratio, best), Ordering::Less)
                    || (matches!(rat_cmp(&ratio, best), Ordering::Equal) && basis[r] < basis[*lr])
            });
            if better {
                leave = Some((r, ratio));
            }
        }
        let Some((pr, _)) = leave else {
            let mut ray = vec![Rat::zero(); n_vars];
            ray[pc] = Rat::one();
            for r in 0..m {
                if tab[r][pc].is_neg() {
                    ray[basis[r]] = tab[r][pc].neg();
                }
            }
            return SimplexRes::Unbounded(ray);
        };
        simplex_pivot(tab, basis, pr, pc);
    }
    SimplexRes::Failed
}

fn solve_infeas_lp(
    premises: &[LinRow],
    width: usize,
    inv_len: usize,
    reg_len: usize,
) -> Option<BranchFarkasWitness> {
    let (n_p, n_vars) = (premises.len(), premises.len() + width + 1);
    let (mut tab, mut basis) = (
        vec![vec![Rat::zero(); n_vars + 1]; width + 1],
        Vec::with_capacity(width + 1),
    );
    for v in 0..width {
        for (i, (pi, _)) in premises.iter().enumerate() {
            tab[v][i] = rat_s(&pi[v]);
        }
        tab[v][n_p + v] = Rat::one();
        basis.push(n_p + v);
    }
    for cell in &mut tab[width][..n_p] {
        *cell = Rat::one();
    }
    tab[width][n_p + width] = Rat::one();
    tab[width][n_vars] = Rat::one();
    basis.push(n_p + width);
    let mut obj = vec![Rat::zero(); n_vars];
    for (i, (_, bi)) in premises.iter().enumerate() {
        obj[i] = rat_s(bi);
    }
    match run_bland_simplex(&mut tab, &mut basis, &obj, None) {
        SimplexRes::Optimal(x, val) if val.is_pos() => build_witness_from_rats(
            &x[..n_p + width],
            inv_len,
            reg_len,
            width,
            None,
            &[],
            &SignedInt::ZERO,
            premises,
        ),
        _ => None,
    }
}

fn try_fast_farkas(
    premises: &[LinRow],
    target_w: &[SignedInt],
    target_c: &SignedInt,
    width: usize,
    inv_len: usize,
    reg_len: usize,
) -> Option<BranchFarkasWitness> {
    let g = vec_gcd_nat(target_w);
    let make = |chosen: &[usize]| -> Option<BranchFarkasWitness> {
        let mut nonneg = Vec::with_capacity(width);
        for v in 0..width {
            let sum = chosen
                .iter()
                .fold(SignedInt::ZERO, |a, &i| a.add_ref(&premises[i].0[v]));
            nonneg.push(target_w[v].sub_ref(&sum).to_nat()?.to_decimal_string());
        }
        let b_c = chosen
            .iter()
            .fold(SignedInt::ZERO, |a, &i| a.add_ref(&premises[i].1));
        let slack = cg_ceil_bound(&b_c, &g).sub_ref(target_c).to_nat()?;
        let (mut inv_m, mut reg_m) = (vec![0u64; inv_len], vec![0u64; reg_len]);
        for &i in chosen {
            if i < inv_len {
                inv_m[i] += 1;
            } else {
                reg_m[i - inv_len] += 1;
            }
        }
        Some(BranchFarkasWitness {
            denom: "1".into(),
            inv_mults: inv_m.iter().map(u64::to_string).collect(),
            region_mults: reg_m.iter().map(u64::to_string).collect(),
            nonneg_mults: nonneg,
            slack: slack.to_decimal_string(),
        })
    };
    if let Some(w) = make(&[]) {
        return Some(w);
    }
    for i in 0..premises.len() {
        if let Some(w) = make(&[i]) {
            return Some(w);
        }
    }
    for i in 0..premises.len() {
        for j in i..premises.len() {
            if let Some(w) = make(&[i, j]) {
                return Some(w);
            }
        }
    }
    None
}

pub(super) fn solve_dual_farkas(
    premises: &[LinRow],
    target_w: &[SignedInt],
    target_c: &SignedInt,
    width: usize,
    inv_len: usize,
    reg_len: usize,
    allow_infeasible: bool,
) -> Option<BranchFarkasWitness> {
    if let Some(w) = try_fast_farkas(premises, target_w, target_c, width, inv_len, reg_len) {
        return Some(w);
    }
    let (n_p, n_orig) = (premises.len(), premises.len() + width);
    let n_art = target_w.iter().filter(|tv| tv.is_negative()).count();
    let n_tot = n_orig + n_art;
    let (mut tab, mut basis, mut art_idx) = (
        vec![vec![Rat::zero(); n_tot + 1]; width],
        vec![0usize; width],
        0usize,
    );
    for v in 0..width {
        let neg = target_w[v].is_negative();
        for (i, (pi, _)) in premises.iter().enumerate() {
            tab[v][i] = rat_s(&if neg { pi[v].neg_ref() } else { pi[v].clone() });
        }
        tab[v][n_p + v] = Rat::from_i64(if neg { -1 } else { 1 });
        tab[v][n_tot] = rat_s(&if neg {
            target_w[v].neg_ref()
        } else {
            target_w[v].clone()
        });
        if neg {
            tab[v][n_orig + art_idx] = Rat::one();
            basis[v] = n_orig + art_idx;
            art_idx += 1;
        } else {
            basis[v] = n_p + v;
        }
    }
    if n_art > 0 {
        let mut obj1 = vec![Rat::zero(); n_tot];
        for cell in &mut obj1[n_orig..n_tot] {
            *cell = Rat::from_i64(-1);
        }
        if !matches!(run_bland_simplex(&mut tab, &mut basis, &obj1, None), SimplexRes::Optimal(_, v) if v.is_zero())
        {
            return if allow_infeasible {
                solve_infeas_lp(premises, width, inv_len, reg_len)
            } else {
                None
            };
        }
        let (mut nt, mut nb) = (Vec::with_capacity(tab.len()), Vec::with_capacity(tab.len()));
        for r in 0..tab.len() {
            if basis[r] >= n_orig {
                let Some(pc) = (0..n_orig).find(|&c| !tab[r][c].is_zero()) else {
                    continue;
                };
                simplex_pivot(&mut tab, &mut basis, r, pc);
            }
            let mut nr = tab[r][..n_orig].to_vec();
            nr.push(tab[r][n_tot].clone());
            nt.push(nr);
            nb.push(basis[r]);
        }
        tab = nt;
        basis = nb;
    }
    let mut obj2 = vec![Rat::zero(); n_orig];
    for (i, (_, bi)) in premises.iter().enumerate() {
        obj2[i] = rat_s(bi);
    }
    let g = vec_gcd_nat(target_w);
    match run_bland_simplex(&mut tab, &mut basis, &obj2, Some((target_c, &g))) {
        SimplexRes::Optimal(x, val) if rat_ceil_mult(&val, &g) >= *target_c => {
            build_witness_from_rats(
                &x,
                inv_len,
                reg_len,
                width,
                Some(&Rat::one()),
                target_w,
                target_c,
                premises,
            )
        }
        SimplexRes::Unbounded(ray) if allow_infeasible => build_witness_from_rats(
            &ray,
            inv_len,
            reg_len,
            width,
            None,
            &[],
            &SignedInt::ZERO,
            premises,
        ),
        _ => None,
    }
}

// --- Axiom 16 Polyhedral Invariant Discovery ---
