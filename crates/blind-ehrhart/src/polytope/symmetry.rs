use super::*;

struct IsoCtx<'a> {
    d: usize,
    rep: usize,
    target: usize,
    vertices: &'a [VertexData],
    pair_inter: &'a [Vec<usize>],
    sigs: &'a [(usize, Vec<usize>)],
    target_polar: &'a BTreeSet<Vec<SignedInt>>,
}

impl IsoCtx<'_> {
    fn search(
        &self,
        mapped_src: &mut Vec<usize>,
        mapped_dst: &mut Vec<usize>,
        basis_src: &mut Vec<Vec<Rat>>,
        basis_dst: &mut Vec<Vec<Rat>>,
        used_dst: &mut [bool],
        nodes_left: &mut usize,
    ) -> Option<Vec<Vec<SignedInt>>> {
        if *nodes_left == 0 {
            return None;
        }
        *nodes_left -= 1;

        if basis_src.len() == self.d {
            let b_src_mat: Vec<Vec<Rat>> = (0..self.d)
                .map(|r| (0..self.d).map(|c| basis_src[c][r].clone()).collect())
                .collect();
            let (b_src_inv, _) = rat_mat_inv_and_det(&b_src_mat)?;
            let mut m_int = vec![vec![SignedInt::ZERO; self.d]; self.d];
            for r in 0..self.d {
                for c in 0..self.d {
                    let mut acc = Rat::ZERO;
                    for k in 0..self.d {
                        acc = acc.add_ref(&basis_dst[k][r].mul_ref(&b_src_inv[k][c]));
                    }
                    m_int[r][c] = acc.to_signed()?;
                }
            }
            let m_inv = int_mat_inv_unimodular(&m_int)?;
            let m_inv_t = transpose_signed(&m_inv);
            let ok = self.vertices[self.rep]
                .polar_rays
                .iter()
                .all(|g| self.target_polar.contains(&mat_vec_signed(&m_inv_t, g)));
            return ok.then_some(m_int);
        }

        let n = self.vertices.len();
        let cur_rank = basis_src.len();
        let mut best_u = None;
        let mut best_cands: Vec<usize> = Vec::new();

        for u in 0..n {
            if mapped_src.contains(&u) {
                continue;
            }
            let diff_u: Vec<Rat> = (0..self.d)
                .map(|c| self.vertices[u].coords[c].sub_ref(&self.vertices[self.rep].coords[c]))
                .collect();
            let mut trial = basis_src.clone();
            trial.push(diff_u);
            if rat_rows_rank(&trial) <= cur_rank {
                continue;
            }
            let cands: Vec<usize> = (0..n)
                .filter(|&u_dst| {
                    !used_dst[u_dst]
                        && self.sigs[u_dst] == self.sigs[u]
                        && mapped_src
                            .iter()
                            .zip(mapped_dst.iter())
                            .all(|(&s, &t)| self.pair_inter[u][s] == self.pair_inter[u_dst][t])
                })
                .collect();
            if cands.is_empty() {
                return None;
            }
            if best_u.is_none() || cands.len() < best_cands.len() {
                best_u = Some(u);
                best_cands = cands;
                if best_cands.len() == 1 {
                    break;
                }
            }
        }

        let u = best_u?;
        let diff_u: Vec<Rat> = (0..self.d)
            .map(|c| self.vertices[u].coords[c].sub_ref(&self.vertices[self.rep].coords[c]))
            .collect();

        for u_dst in best_cands {
            let diff_dst: Vec<Rat> = (0..self.d)
                .map(|c| {
                    self.vertices[u_dst].coords[c].sub_ref(&self.vertices[self.target].coords[c])
                })
                .collect();
            let mut trial_dst = basis_dst.clone();
            trial_dst.push(diff_dst.clone());
            if rat_rows_rank(&trial_dst) <= cur_rank {
                continue;
            }
            mapped_src.push(u);
            mapped_dst.push(u_dst);
            basis_src.push(diff_u.clone());
            basis_dst.push(diff_dst);
            used_dst[u_dst] = true;
            if let Some(ans) = self.search(
                mapped_src, mapped_dst, basis_src, basis_dst, used_dst, nodes_left,
            ) {
                return Some(ans);
            }
            used_dst[u_dst] = false;
            basis_dst.pop();
            basis_src.pop();
            mapped_dst.pop();
            mapped_src.pop();
        }
        None
    }
}

pub(super) fn group_vertex_orbits(
    d: usize,
    vertices: &[VertexData],
    num_facets: usize,
) -> Vec<VertexOrbit> {
    let n = vertices.len();
    if n == 0 {
        return Vec::new();
    }
    let identity: Vec<Vec<SignedInt>> = (0..d)
        .map(|i| {
            let mut row = vec![SignedInt::ZERO; d];
            row[i] = SignedInt::ONE;
            row
        })
        .collect();
    if d == 0 || n == 1 {
        return vec![VertexOrbit {
            rep: 0,
            members: vec![(0, identity)],
        }];
    }

    let zsets: Vec<BitSet> = vertices
        .iter()
        .map(|v| {
            let mut bs = BitSet::new(num_facets);
            for &f in &v.active_facets {
                bs.set(f);
            }
            bs
        })
        .collect();
    let mut pair_inter = vec![vec![0usize; n]; n];
    for i in 0..n {
        pair_inter[i][i] = vertices[i].active_facets.len();
        for j in (i + 1)..n {
            let c = zsets[i].intersect_count(&zsets[j]);
            pair_inter[i][j] = c;
            pair_inter[j][i] = c;
        }
    }
    let sigs: Vec<(usize, Vec<usize>)> = (0..n)
        .map(|i| {
            let mut hist = pair_inter[i].clone();
            hist.sort_unstable();
            (vertices[i].active_facets.len(), hist)
        })
        .collect();
    let polar_sets: Vec<BTreeSet<Vec<SignedInt>>> = vertices
        .iter()
        .map(|v| v.polar_rays.iter().cloned().collect())
        .collect();

    let mut orbits: Vec<VertexOrbit> = Vec::new();
    for v_idx in 0..n {
        let mut matched = false;
        for orbit in &mut orbits {
            if sigs[orbit.rep] != sigs[v_idx] {
                continue;
            }
            let ctx = IsoCtx {
                d,
                rep: orbit.rep,
                target: v_idx,
                vertices,
                pair_inter: &pair_inter,
                sigs: &sigs,
                target_polar: &polar_sets[v_idx],
            };
            let mut used = vec![false; n];
            used[v_idx] = true;
            let mut nodes = 400usize;
            if let Some(m_mat) = ctx.search(
                &mut vec![orbit.rep],
                &mut vec![v_idx],
                &mut Vec::with_capacity(d),
                &mut Vec::with_capacity(d),
                &mut used,
                &mut nodes,
            ) {
                orbit.members.push((v_idx, m_mat));
                matched = true;
                break;
            }
        }
        if !matched {
            orbits.push(VertexOrbit {
                rep: v_idx,
                members: vec![(v_idx, identity.clone())],
            });
        }
    }
    orbits
}

// ============================================================================
// Top-level projection & analysis pipeline
// ============================================================================
