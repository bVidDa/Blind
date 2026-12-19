use blind_bigint::{BitBudget, Nat};

use crate::d0::matrix::{u128_bit_len, NatMatrix};
use crate::types::EvalError;

/// Attempt SCC / connected-component / sparse-CSR binary matrix powering for `n >= 2`, `steps >= 8`.
/// For `n <= 4`, only `x`-reachability, nilpotence, and disconnected WCC splitting are applied
/// (keeping `TriMat` and sparse CSR for `n > 4`).
/// Returns `Ok(None)` when the matrix is a single connected component handled by CH or dense power.
pub fn try_apply_scc_power(
    m: &NatMatrix,
    x: &[Nat],
    steps: &Nat,
    budget: &BitBudget,
) -> Result<Option<Vec<Nat>>, EvalError> {
    let n = m.rows;
    debug_assert_eq!(n, m.cols);
    debug_assert_eq!(n, x.len());
    if n < 2 || *steps < Nat::from_u64(8) {
        return Ok(None);
    }

    // Build directed dependency graph: c -> r iff M[r, c] != 0.
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut undir: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut nnz = 0usize;
    for r in 0..n {
        let row_start = r * n;
        for c in 0..n {
            if !m.data[row_start + c].is_zero() {
                nnz += 1;
                adj[c].push(r);
                if c != r {
                    undir[c].push(r);
                    undir[r].push(c);
                }
            }
        }
    }

    // Restrict to variables reachable from nonzero coordinates of `x`.
    let mut active = vec![false; n];
    let mut queue = Vec::new();
    for (i, xi) in x.iter().enumerate() {
        if !xi.is_zero() {
            active[i] = true;
            queue.push(i);
        }
    }
    let mut head = 0usize;
    while head < queue.len() {
        let u = queue[head];
        head += 1;
        for &v in &adj[u] {
            if !active[v] {
                active[v] = true;
                queue.push(v);
            }
        }
    }
    if queue.is_empty() {
        return Ok(Some(vec![Nat::ZERO; n]));
    }
    if queue.len() < n {
        let mut active_idx = queue;
        active_idx.sort_unstable();
        let sub_m = m.submatrix(&active_idx);
        let sub_x: Vec<Nat> = active_idx.iter().map(|&i| x[i].clone()).collect();
        let sub_res = sub_m.apply_power(&sub_x, steps, budget)?;
        let mut out = vec![Nat::ZERO; n];
        for (orig_idx, val) in active_idx.into_iter().zip(sub_res) {
            out[orig_idx] = val;
        }
        return Ok(Some(out));
    }

    // Compute Tarjan SCCs on directed graph `c -> r`.
    let sccs = tarjan_scc(&adj);
    // If every SCC is a singleton without a self-loop, M is strictly nilpotent in <= n steps.
    if sccs.len() == n && (0..n).all(|v| !adj[v].contains(&v)) {
        if let Some(t) = steps.to_u64() {
            if t >= n as u64 {
                return Ok(Some(vec![Nat::ZERO; n]));
            }
        } else {
            return Ok(Some(vec![Nat::ZERO; n]));
        }
    }

    // Case A: Partition independent weakly-connected components and solve each subblock via
    // `sub_m.apply_power` (hitting n <= 4 Cayley-Hamilton or functional graph engines).
    let wccs = connected_components(&undir);
    if wccs.len() > 1 {
        let mut out = vec![Nat::ZERO; n];
        for mut comp in wccs {
            comp.sort_unstable();
            if comp.iter().all(|&i| x[i].is_zero()) {
                continue;
            }
            let sub_m = m.submatrix(&comp);
            let sub_x: Vec<Nat> = comp.iter().map(|&i| x[i].clone()).collect();
            let sub_res = sub_m.apply_power(&sub_x, steps, budget)?;
            for (orig_idx, val) in comp.into_iter().zip(sub_res) {
                out[orig_idx] = val;
            }
        }
        return Ok(Some(out));
    }

    // Case A2: Connected block-triangular condensation DAG (`n > 4 && sccs.len() >= 2`).
    // Exploit Tarjan topological SCC ordering & DAG reachability so diagonal blocks stay
    // small and upper-triangular / unreachable blocks are never computed.
    if n > 4 && sccs.len() >= 2 {
        let max_scc = sccs.iter().map(Vec::len).max().unwrap_or(0);
        if !(n >= 12 && max_scc >= 8 && nnz * 4 < n * n) {
            let res = apply_block_triangular_power(m, x, steps, &adj, sccs, budget)?;
            return Ok(Some(res));
        }
    }

    // Case B: Sparse CSR binary power for wide sparse matrices (rows >= 8, nonzero density < 25%).
    if n >= 8 && nnz * 4 < n * n {
        let csr = CsrMatrix::from_nat_matrix(m, nnz);
        let res = apply_sparse_binary_power(csr, x, steps, budget)?;
        return Ok(Some(res));
    }

    Ok(None)
}

#[derive(Clone)]
enum TriBlock {
    Zero,
    Identity(usize),
    Scalar(Nat),
    Dense(NatMatrix),
}

impl TriBlock {
    fn from_sub(m: &NatMatrix, rows: &[usize], cols: &[usize]) -> Self {
        let (nr, nc) = (rows.len(), cols.len());
        if nr == 1 && nc == 1 {
            let v = m.get(rows[0], cols[0]);
            return if v.is_zero() {
                Self::Zero
            } else {
                Self::Scalar(v.clone())
            };
        }
        let mut data = Vec::with_capacity(nr * nc);
        let (mut any_nz, mut is_id) = (false, nr == nc);
        for (ri, &r) in rows.iter().enumerate() {
            for (ci, &c) in cols.iter().enumerate() {
                let v = m.get(r, c);
                if !v.is_zero() {
                    any_nz = true;
                }
                if is_id && ((ri == ci && !v.is_one()) || (ri != ci && !v.is_zero())) {
                    is_id = false;
                }
                data.push(v.clone());
            }
        }
        if !any_nz {
            Self::Zero
        } else if is_id {
            Self::Identity(nr)
        } else {
            Self::Dense(NatMatrix::from_dense(nr, nc, data))
        }
    }

    fn to_dense(&self, nr: usize, nc: usize) -> NatMatrix {
        match self {
            Self::Zero => NatMatrix::zeros(nr, nc),
            Self::Identity(d) => NatMatrix::identity(*d),
            Self::Scalar(v) => NatMatrix::from_dense(1, 1, vec![v.clone()]),
            Self::Dense(m) => m.clone(),
        }
    }

    fn total_bits(&self) -> u64 {
        match self {
            Self::Zero => 0,
            Self::Identity(d) => *d as u64,
            Self::Scalar(v) => v.bit_len(),
            Self::Dense(m) => m
                .data
                .iter()
                .map(Nat::bit_len)
                .fold(0u64, u64::saturating_add),
        }
    }

    fn mul_vec(&self, v: &[Nat], budget: &BitBudget) -> Result<Vec<Nat>, EvalError> {
        match self {
            Self::Zero => Ok(Vec::new()),
            Self::Identity(_) => Ok(v.to_vec()),
            Self::Scalar(s) => {
                let val = if v[0].is_zero() {
                    Nat::ZERO
                } else if s.is_one() {
                    v[0].clone()
                } else {
                    s.checked_mul_budget(&v[0], budget)?
                };
                budget.check_value_bits(val.bit_len())?;
                Ok(vec![val])
            }
            Self::Dense(m) => m.mul_vec(v, budget),
        }
    }
}

fn scale_dense(m: &NatMatrix, s: &Nat, budget: &BitBudget) -> Result<TriBlock, EvalError> {
    if s.is_zero() {
        return Ok(TriBlock::Zero);
    }
    if s.is_one() {
        return Ok(TriBlock::Dense(m.clone()));
    }
    let mut data = Vec::with_capacity(m.data.len());
    for v in &m.data {
        let p = if v.is_zero() {
            Nat::ZERO
        } else {
            v.checked_mul_budget(s, budget)?
        };
        budget.check_value_bits(p.bit_len())?;
        data.push(p);
    }
    Ok(TriBlock::Dense(NatMatrix::from_dense(m.rows, m.cols, data)))
}

fn mul_tri_block(a: &TriBlock, b: &TriBlock, budget: &BitBudget) -> Result<TriBlock, EvalError> {
    match (a, b) {
        (TriBlock::Zero, _) | (_, TriBlock::Zero) => Ok(TriBlock::Zero),
        (TriBlock::Identity(_), x) | (x, TriBlock::Identity(_)) => Ok(x.clone()),
        (TriBlock::Scalar(x), TriBlock::Scalar(y)) => {
            let p = if x.is_one() {
                y.clone()
            } else if y.is_one() {
                x.clone()
            } else {
                x.checked_mul_budget(y, budget)?
            };
            budget.check_value_bits(p.bit_len())?;
            Ok(TriBlock::Scalar(p))
        }
        (TriBlock::Scalar(s), TriBlock::Dense(m)) | (TriBlock::Dense(m), TriBlock::Scalar(s)) => {
            scale_dense(m, s, budget)
        }
        (TriBlock::Dense(ma), TriBlock::Dense(mb)) => {
            let prod = ma.mul_mat(mb, budget)?;
            if prod.rows == 1 && prod.cols == 1 {
                Ok(if prod.data[0].is_zero() {
                    TriBlock::Zero
                } else {
                    TriBlock::Scalar(prod.data[0].clone())
                })
            } else if prod.is_zero() {
                Ok(TriBlock::Zero)
            } else if prod.is_identity() {
                Ok(TriBlock::Identity(prod.rows))
            } else {
                Ok(TriBlock::Dense(prod))
            }
        }
    }
}

fn add_tri_block(
    acc: &mut TriBlock,
    term: TriBlock,
    nr: usize,
    nc: usize,
    budget: &BitBudget,
) -> Result<(), EvalError> {
    if matches!(term, TriBlock::Zero) {
        return Ok(());
    }
    if matches!(acc, TriBlock::Zero) {
        *acc = term;
        return Ok(());
    }
    if let (TriBlock::Scalar(a), TriBlock::Scalar(b)) = (acc as &mut TriBlock, &term) {
        a.add_assign_owned(b);
        budget.check_value_bits(a.bit_len())?;
        return Ok(());
    }
    let mut lhs = acc.to_dense(nr, nc);
    let rhs = term.to_dense(nr, nc);
    for (d, s) in lhs.data.iter_mut().zip(&rhs.data) {
        if !s.is_zero() {
            d.add_assign_owned(s);
            budget.check_value_bits(d.bit_len())?;
        }
    }
    *acc = TriBlock::Dense(NatMatrix::from_dense(nr, nc, lhs.data));
    Ok(())
}

struct TriMat {
    dims: Vec<usize>,
    reaches: Vec<Vec<bool>>,
    blocks: Vec<Vec<TriBlock>>,
}

impl TriMat {
    fn mul_vec(
        &self,
        x_blocks: &[Vec<Nat>],
        budget: &BitBudget,
    ) -> Result<Vec<Vec<Nat>>, EvalError> {
        let k = self.dims.len();
        let mut out = Vec::with_capacity(k);
        for r in 0..k {
            let mut acc = vec![Nat::ZERO; self.dims[r]];
            for (c, xb) in x_blocks.iter().enumerate().take(r + 1) {
                if !self.reaches[c][r]
                    || matches!(self.blocks[r][c], TriBlock::Zero)
                    || xb.iter().all(Nat::is_zero)
                {
                    continue;
                }
                let contrib = self.blocks[r][c].mul_vec(xb, budget)?;
                for (dst, src) in acc.iter_mut().zip(contrib) {
                    if !src.is_zero() {
                        dst.add_assign_owned(&src);
                        budget.check_value_bits(dst.bit_len())?;
                    }
                }
            }
            out.push(acc);
        }
        Ok(out)
    }

    fn square(&self, budget: &BitBudget) -> Result<Self, EvalError> {
        let k = self.dims.len();
        let mut next = Vec::with_capacity(k);
        let mut total_bits = 0u64;
        for r in 0..k {
            let mut row = Vec::with_capacity(r + 1);
            for c in 0..=r {
                if !self.reaches[c][r] {
                    row.push(TriBlock::Zero);
                    continue;
                }
                let blk = if r == c {
                    mul_tri_block(&self.blocks[r][r], &self.blocks[r][r], budget)?
                } else {
                    let mut acc = TriBlock::Zero;
                    for mid in c..=r {
                        if self.reaches[c][mid] && self.reaches[mid][r] {
                            let prod =
                                mul_tri_block(&self.blocks[r][mid], &self.blocks[mid][c], budget)?;
                            add_tri_block(&mut acc, prod, self.dims[r], self.dims[c], budget)?;
                        }
                    }
                    acc
                };
                total_bits = total_bits.saturating_add(blk.total_bits());
                row.push(blk);
            }
            next.push(row);
        }
        budget.check_matrix_bits(total_bits)?;
        Ok(Self {
            dims: self.dims.clone(),
            reaches: self.reaches.clone(),
            blocks: next,
        })
    }
}

fn apply_block_triangular_power(
    m: &NatMatrix,
    x: &[Nat],
    steps: &Nat,
    adj: &[Vec<usize>],
    sccs_rev: Vec<Vec<usize>>,
    budget: &BitBudget,
) -> Result<Vec<Nat>, EvalError> {
    let n = m.rows;
    let mut topo_sccs: Vec<Vec<usize>> = sccs_rev.into_iter().rev().collect();
    for scc in &mut topo_sccs {
        scc.sort_unstable();
    }
    let k = topo_sccs.len();
    let mut node_to_scc = vec![0usize; n];
    for (sid, scc) in topo_sccs.iter().enumerate() {
        for &v in scc {
            node_to_scc[v] = sid;
        }
    }
    let mut reaches = vec![vec![false; k]; k];
    for (sid, row) in reaches.iter_mut().enumerate() {
        row[sid] = true;
    }
    for (u, nbrs) in adj.iter().enumerate() {
        let su = node_to_scc[u];
        for &v in nbrs {
            let sv = node_to_scc[v];
            debug_assert!(su <= sv);
            reaches[su][sv] = true;
        }
    }
    for i in (0..k).rev() {
        for j in (i + 1)..k {
            if reaches[i][j] {
                for dst in (j + 1)..k {
                    if reaches[j][dst] {
                        reaches[i][dst] = true;
                    }
                }
            }
        }
    }

    let dims: Vec<usize> = topo_sccs.iter().map(Vec::len).collect();
    let mut blocks = Vec::with_capacity(k);
    for r in 0..k {
        let mut row = Vec::with_capacity(r + 1);
        for c in 0..=r {
            if reaches[c][r] {
                row.push(TriBlock::from_sub(m, &topo_sccs[r], &topo_sccs[c]));
            } else {
                row.push(TriBlock::Zero);
            }
        }
        blocks.push(row);
    }

    let mut base = TriMat {
        dims,
        reaches,
        blocks,
    };
    let mut cur: Vec<Vec<Nat>> = topo_sccs
        .iter()
        .map(|scc| scc.iter().map(|&v| x[v].clone()).collect())
        .collect();
    let bytes = steps.to_le_bytes();
    let total_bits = steps.bit_len();
    for bit_idx in 0..total_bits {
        let byte = bytes[(bit_idx / 8) as usize];
        if ((byte >> (bit_idx % 8)) & 1) == 1 {
            cur = base.mul_vec(&cur, budget)?;
        }
        if bit_idx + 1 < total_bits {
            base = base.square(budget)?;
        }
    }
    let mut out = vec![Nat::ZERO; n];
    for (scc, vals) in topo_sccs.into_iter().zip(cur) {
        for (orig_v, val) in scc.into_iter().zip(vals) {
            out[orig_v] = val;
        }
    }
    Ok(out)
}

fn connected_components(undir: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let n = undir.len();
    let mut seen = vec![false; n];
    let mut comps = Vec::new();
    for start in 0..n {
        if seen[start] {
            continue;
        }
        seen[start] = true;
        let mut comp = vec![start];
        let mut head = 0usize;
        while head < comp.len() {
            let u = comp[head];
            head += 1;
            for &v in &undir[u] {
                if !seen[v] {
                    seen[v] = true;
                    comp.push(v);
                }
            }
        }
        comps.push(comp);
    }
    comps
}

pub(crate) fn tarjan_scc(adj: &[Vec<usize>]) -> Vec<Vec<usize>> {
    struct State<'a> {
        adj: &'a [Vec<usize>],
        index: usize,
        indices: Vec<Option<usize>>,
        lowlink: Vec<usize>,
        on_stack: Vec<bool>,
        stack: Vec<usize>,
        sccs: Vec<Vec<usize>>,
    }

    fn strongconnect(v: usize, st: &mut State<'_>) {
        st.indices[v] = Some(st.index);
        st.lowlink[v] = st.index;
        st.index += 1;
        st.stack.push(v);
        st.on_stack[v] = true;

        for &w in &st.adj[v] {
            if st.indices[w].is_none() {
                strongconnect(w, st);
                st.lowlink[v] = st.lowlink[v].min(st.lowlink[w]);
            } else if st.on_stack[w] {
                st.lowlink[v] = st.lowlink[v].min(st.indices[w].unwrap());
            }
        }

        if st.lowlink[v] == st.indices[v].unwrap() {
            let mut scc = Vec::new();
            loop {
                let w = st.stack.pop().unwrap();
                st.on_stack[w] = false;
                scc.push(w);
                if w == v {
                    break;
                }
            }
            st.sccs.push(scc);
        }
    }

    let n = adj.len();
    let mut st = State {
        adj,
        index: 0,
        indices: vec![None; n],
        lowlink: vec![0; n],
        on_stack: vec![false; n],
        stack: Vec::new(),
        sccs: Vec::new(),
    };
    for v in 0..n {
        if st.indices[v].is_none() {
            strongconnect(v, &mut st);
        }
    }
    st.sccs
}

#[derive(Clone)]
struct CsrMatrix {
    rows: usize,
    cols: usize,
    row_ptr: Vec<usize>,
    col_idx: Vec<usize>,
    vals: Vec<Nat>,
}

impl CsrMatrix {
    fn from_nat_matrix(m: &NatMatrix, nnz_hint: usize) -> Self {
        let mut row_ptr = Vec::with_capacity(m.rows + 1);
        let mut col_idx = Vec::with_capacity(nnz_hint);
        let mut vals = Vec::with_capacity(nnz_hint);
        row_ptr.push(0);
        for r in 0..m.rows {
            let row_start = r * m.cols;
            for c in 0..m.cols {
                let v = &m.data[row_start + c];
                if !v.is_zero() {
                    col_idx.push(c);
                    vals.push(v.clone());
                }
            }
            row_ptr.push(col_idx.len());
        }
        Self {
            rows: m.rows,
            cols: m.cols,
            row_ptr,
            col_idx,
            vals,
        }
    }

    fn to_dense(&self) -> NatMatrix {
        let mut data = vec![Nat::ZERO; self.rows * self.cols];
        for r in 0..self.rows {
            let row_start = r * self.cols;
            for idx in self.row_ptr[r]..self.row_ptr[r + 1] {
                data[row_start + self.col_idx[idx]] = self.vals[idx].clone();
            }
        }
        NatMatrix::from_dense(self.rows, self.cols, data)
    }

    fn mul_vec(&self, x: &[Nat], budget: &BitBudget) -> Result<Vec<Nat>, EvalError> {
        let mut out = Vec::with_capacity(self.rows);
        for r in 0..self.rows {
            let mut acc_u128: u128 = 0;
            let mut acc_nat: Option<Nat> = None;
            for idx in self.row_ptr[r]..self.row_ptr[r + 1] {
                let xv = &x[self.col_idx[idx]];
                if xv.is_zero() {
                    continue;
                }
                let av = &self.vals[idx];
                if let Some(ref mut nat_acc) = acc_nat {
                    add_mul_budget(nat_acc, av, xv, budget)?;
                    budget.check_value_bits(nat_acc.bit_len())?;
                } else if let (Some(au), Some(xu)) = (av.to_u64(), xv.to_u64()) {
                    if let Some(next) = acc_u128.checked_add((au as u128) * (xu as u128)) {
                        acc_u128 = next;
                    } else {
                        let mut nat_acc = Nat::from_u128(acc_u128);
                        add_mul_budget(&mut nat_acc, av, xv, budget)?;
                        budget.check_value_bits(nat_acc.bit_len())?;
                        acc_nat = Some(nat_acc);
                    }
                } else {
                    let mut nat_acc = Nat::from_u128(acc_u128);
                    add_mul_budget(&mut nat_acc, av, xv, budget)?;
                    budget.check_value_bits(nat_acc.bit_len())?;
                    acc_nat = Some(nat_acc);
                }
            }
            if let Some(nat_acc) = acc_nat {
                out.push(nat_acc);
            } else {
                budget.check_value_bits(u128_bit_len(acc_u128))?;
                out.push(Nat::from_u128(acc_u128));
            }
        }
        Ok(out)
    }

    fn mul_mat(&self, rhs: &Self, budget: &BitBudget) -> Result<Self, EvalError> {
        budget.check_matrix_dims(self.rows, rhs.cols)?;
        let mut row_ptr = Vec::with_capacity(self.rows + 1);
        let mut col_idx = Vec::new();
        let mut vals = Vec::new();
        row_ptr.push(0);

        let mut marker = vec![usize::MAX; rhs.cols];
        let mut acc_u128 = vec![0u128; rhs.cols];
        let mut is_big = vec![false; rhs.cols];
        let mut acc_nat = vec![Nat::ZERO; rhs.cols];
        let mut row_cols = Vec::new();
        let mut total_bits = 0u64;

        for r in 0..self.rows {
            row_cols.clear();
            for idx_a in self.row_ptr[r]..self.row_ptr[r + 1] {
                let k = self.col_idx[idx_a];
                let aik = &self.vals[idx_a];
                for idx_b in rhs.row_ptr[k]..rhs.row_ptr[k + 1] {
                    let c = rhs.col_idx[idx_b];
                    let bkj = &rhs.vals[idx_b];
                    if marker[c] != r {
                        marker[c] = r;
                        acc_u128[c] = 0;
                        is_big[c] = false;
                        row_cols.push(c);
                    }
                    if is_big[c] {
                        add_mul_budget(&mut acc_nat[c], aik, bkj, budget)?;
                        budget.check_value_bits(acc_nat[c].bit_len())?;
                    } else if let (Some(au), Some(bu)) = (aik.to_u64(), bkj.to_u64()) {
                        if let Some(next) = acc_u128[c].checked_add((au as u128) * (bu as u128)) {
                            acc_u128[c] = next;
                        } else {
                            is_big[c] = true;
                            acc_nat[c] = Nat::from_u128(acc_u128[c]);
                            add_mul_budget(&mut acc_nat[c], aik, bkj, budget)?;
                            budget.check_value_bits(acc_nat[c].bit_len())?;
                        }
                    } else {
                        is_big[c] = true;
                        acc_nat[c] = Nat::from_u128(acc_u128[c]);
                        add_mul_budget(&mut acc_nat[c], aik, bkj, budget)?;
                        budget.check_value_bits(acc_nat[c].bit_len())?;
                    }
                }
            }
            row_cols.sort_unstable();
            for &c in &row_cols {
                let val = if is_big[c] {
                    core::mem::replace(&mut acc_nat[c], Nat::ZERO)
                } else {
                    budget.check_value_bits(u128_bit_len(acc_u128[c]))?;
                    Nat::from_u128(acc_u128[c])
                };
                if !val.is_zero() {
                    total_bits = total_bits.saturating_add(val.bit_len());
                    col_idx.push(c);
                    vals.push(val);
                }
            }
            row_ptr.push(col_idx.len());
        }
        budget.check_matrix_bits(total_bits)?;
        Ok(Self {
            rows: self.rows,
            cols: rhs.cols,
            row_ptr,
            col_idx,
            vals,
        })
    }
}

#[inline]
fn add_mul_budget(acc: &mut Nat, a: &Nat, b: &Nat, budget: &BitBudget) -> Result<(), EvalError> {
    if a.is_one() {
        acc.add_assign_owned(b);
    } else if b.is_one() {
        acc.add_assign_owned(a);
    } else {
        let prod = a.checked_mul_budget(b, budget)?;
        acc.add_assign_owned(&prod);
    }
    Ok(())
}

enum PowerBase {
    Sparse(CsrMatrix),
    Dense(NatMatrix),
}

fn apply_sparse_binary_power(
    csr: CsrMatrix,
    x: &[Nat],
    steps: &Nat,
    budget: &BitBudget,
) -> Result<Vec<Nat>, EvalError> {
    let n = csr.rows;
    let mut cur = x.to_vec();
    let mut base = PowerBase::Sparse(csr);
    let bytes = steps.to_le_bytes();
    let total_bits = steps.bit_len();
    for bit_idx in 0..total_bits {
        let byte = bytes[(bit_idx / 8) as usize];
        if ((byte >> (bit_idx % 8)) & 1) == 1 {
            cur = match &base {
                PowerBase::Sparse(c) => c.mul_vec(&cur, budget)?,
                PowerBase::Dense(d) => d.mul_vec(&cur, budget)?,
            };
        }
        if bit_idx + 1 < total_bits {
            base = match &base {
                PowerBase::Sparse(c) => {
                    let next = c.mul_mat(c, budget)?;
                    if next.vals.len() * 2 >= n * n {
                        PowerBase::Dense(next.to_dense())
                    } else {
                        PowerBase::Sparse(next)
                    }
                }
                PowerBase::Dense(d) => PowerBase::Dense(d.mul_mat(d, budget)?),
            };
        }
    }
    Ok(cur)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::l0::eval_l0_component;
    use crate::literal::eval_region_literal;
    use blind_codec::{decode, Limits};
    use blind_ir::{classify_l0_topology, lower_tree, L0Topology};

    fn nat_vec(vals: &[u64]) -> Vec<Nat> {
        vals.iter().copied().map(Nat::from_u64).collect()
    }

    #[test]
    fn disconnected_three_4x4_fibonacci_blocks_match_binary_power() {
        let budget = BitBudget::default();
        let n = 12;
        let mut d = vec![0u64; n * n];
        // Three independent 4x4 cyclic-Fibonacci blocks on {0..4}, {4..8}, {8..12}.
        for blk in 0..3 {
            let b = blk * 4;
            d[b * n + b] = 1;
            d[b * n + b + 1] = 1;
            d[(b + 1) * n + b] = 1;
            d[(b + 2) * n + b + 1] = 1;
            d[(b + 2) * n + b + 2] = 1;
            d[(b + 3) * n + b + 2] = 1;
            d[(b + 3) * n + b + 3] = blk as u64 + 1;
        }
        let mat = NatMatrix::from_dense(n, n, nat_vec(&d));
        let x0 = nat_vec(&[1, 2, 3, 4, 5, 0, 1, 2, 0, 0, 0, 0]);
        for t in [1u64, 8, 25, 200] {
            let steps = Nat::from_u64(t);
            let got = mat.apply_power(&x0, &steps, &budget).unwrap();
            let exp = mat.apply_binary_power_vec(&x0, &steps, &budget).unwrap();
            assert_eq!(got, exp, "disconnected 12x12 mismatch at t={t}");
        }
    }

    #[test]
    fn wide_block_triangular_sparse_d0_matches_binary_power() {
        let budget = BitBudget::default();
        let n = 16;
        let mut d = vec![0u64; n * n];
        // Four 4x4 diagonal cores coupled in upper-triangular DAG chain (nnz < 25%).
        for blk in 0..4 {
            let b = blk * 4;
            d[b * n + b] = 1;
            d[b * n + b + 1] = 1;
            d[(b + 1) * n + b] = 1;
            d[(b + 2) * n + b + 1] = 1;
            d[(b + 2) * n + b + 2] = 1;
            d[(b + 3) * n + b + 3] = 2;
            if blk + 1 < 4 {
                let next_b = (blk + 1) * 4;
                d[next_b * n + b + 2] = 1;
            }
        }
        let mat = NatMatrix::from_dense(n, n, nat_vec(&d));
        let x0 = nat_vec(&[1, 1, 0, 2, 0, 1, 1, 0, 3, 0, 0, 1, 0, 0, 2, 1]);
        for t in [8u64, 15, 64, 120] {
            let steps = Nat::from_u64(t);
            let got = mat.apply_power(&x0, &steps, &budget).unwrap();
            let exp = mat.apply_binary_power_vec(&x0, &steps, &budget).unwrap();
            assert_eq!(got, exp, "block-triangular 16x16 mismatch at t={t}");
        }
    }

    #[test]
    fn sparse_csr_fill_in_transition_and_big_values() {
        let budget = BitBudget::default();
        let n = 10;
        let mut d = vec![0u64; n * n];
        // 10-cycle with 2 cross-edges -> sparse initially (12/100 = 12%), fills in as it squares.
        for i in 0..n {
            d[((i + 1) % n) * n + i] = 1;
        }
        d[3 * n] = 2;
        d[7 * n + 2] = 3;
        let mat = NatMatrix::from_dense(n, n, nat_vec(&d));
        let x0: Vec<Nat> = (1..=10u64)
            .map(|k| Nat::from_u64(k * 1_000_000_000_000))
            .collect();
        for t in [8u64, 19, 75, 180] {
            let steps = Nat::from_u64(t);
            let got = mat.apply_power(&x0, &steps, &budget).unwrap();
            let exp = mat.apply_binary_power_vec(&x0, &steps, &budget).unwrap();
            assert_eq!(got, exp, "sparse fill-in 10x10 mismatch at t={t}");
        }
    }

    #[test]
    fn multistage_finite_supply_dag_pids_classify_and_match_literal() {
        let budget = BitBudget::default();
        for pid in [2642u64, 1000004, 1000256] {
            let tree = decode(&Nat::from_u64(pid), &Limits::l0(), None).unwrap();
            let ir = lower_tree(&tree).unwrap();
            let ops = ir.flat_ops().unwrap();
            let topo = classify_l0_topology(ops, ir.width);
            assert!(
                matches!(
                    topo,
                    L0Topology::FiniteSupply { .. } | L0Topology::Nonrenewable
                ),
                "expected finite-supply topology for PID {pid}, got {topo:?}"
            );

            let init: Vec<Nat> = (0..ir.width)
                .map(|i| Nat::from_u64((i as u64 + 1) * 7))
                .collect();
            for t in [1u64, 3, 12, 50] {
                for sv in [None, Some(0), Some(ir.width - 1)] {
                    let fast = eval_l0_component(
                        ops,
                        ir.width,
                        &init,
                        &Nat::from_u64(t),
                        sv,
                        &budget,
                        true,
                    )
                    .unwrap();
                    let lit =
                        eval_region_literal(&ir, &init, &Nat::from_u64(t), sv, &budget).unwrap();
                    assert_eq!(fast.values, lit.values, "pid={pid} t={t} sv={sv:?} vals");
                    assert_eq!(fast.steps, lit.steps, "pid={pid} t={t} sv={sv:?} steps");
                    assert_eq!(
                        fast.terminated, lit.terminated,
                        "pid={pid} t={t} sv={sv:?} term"
                    );
                }
            }
        }
    }
}
