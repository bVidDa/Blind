use super::*;

pub(super) fn mapping_regions(
    ops: &[CompactOp],
    w: usize,
    spec: &MatrixSpec<'_>,
    slots: &[u32],
) -> bool {
    let n = spec.n();
    let zero = vec![SignedInt::ZERO; n];
    let unit = |idx: usize| {
        let mut v = zero.clone();
        v[idx] = SignedInt::ONE;
        v
    };
    let (mut initial, mut label) = (vec![zero.clone(); w], vec![-1isize; w]);
    for (i, &s) in slots.iter().enumerate() {
        (initial[s as usize], label[s as usize]) = (unit(i), i as isize);
    }
    let mut pending = vec![(
        BTreeMap::new(),
        (0..n).map(|i| (unit(i), false)).collect::<Vec<_>>(),
    )];
    while let Some((given, cone)) = pending.pop() {
        let mat: Vec<SignedInt> = match spec {
            MatrixSpec::Natural(m) => m.data.iter().map(SignedInt::from_nat).collect(),
            MatrixSpec::Signed { data, .. } => data.clone(),
            MatrixSpec::Leaf(lm) => {
                let mut cur = lm.root;
                while let LeafNode::Branch {
                    var,
                    if_zero,
                    if_pos,
                } = lm.nodes[cur]
                {
                    if let Some(&b) = given.get(&var) {
                        cur = if b { if_pos } else { if_zero };
                        continue;
                    }
                    for pos in [true, false] {
                        if let Some(nc) = push_cone(&cone, unit(var as usize), !pos, pos) {
                            let mut ng = given.clone();
                            ng.insert(var, pos);
                            pending.push((ng, nc));
                        }
                    }
                    cur = usize::MAX;
                    break;
                }
                if cur == usize::MAX {
                    continue;
                }
                let LeafNode::Leaf { mat, .. } = &lm.nodes[cur] else {
                    unreachable!()
                };
                mat.data.iter().map(SignedInt::from_nat).collect()
            }
        };
        let mut paths = vec![(0usize, initial.clone(), cone)];
        while let Some((pc, state, c)) = paths.pop() {
            let Some(op) = ops.get(pc) else {
                for (s, a) in state.iter().enumerate() {
                    let mut g = zero.clone();
                    if label[s] >= 0 {
                        let r = label[s] as usize;
                        g[..n].clone_from_slice(&mat[r * n..(r + 1) * n]);
                    }
                    let d = vec_op(&g, a, true);
                    if !d.iter().all(SignedInt::is_zero) {
                        let mut c2 = c.clone();
                        c2.extend([
                            (a.clone(), true),
                            (d.iter().map(SignedInt::neg_ref).collect(), true),
                        ]);
                        if push_cone(&c, d, false, true).is_some() || feasible_regions(c2) {
                            return false;
                        }
                    }
                }
                continue;
            };
            let mut live = Some(c);
            for &g in op.guard_slice() {
                let cc = live.take().unwrap();
                if let Some(ac) = push_cone(&cc, state[g as usize].clone(), true, false) {
                    paths.push((pc + 1, state.clone(), ac));
                }
                live = push_cone(&cc, state[g as usize].clone(), false, true);
                if live.is_none() {
                    break;
                }
            }
            let Some(lc) = live else { continue };
            let push_step = |amt: &[SignedInt], reg, out: &mut Vec<_>| {
                let mut nx = state.clone();
                for &s in op.src_slice() {
                    nx[s as usize] = vec_op(&state[s as usize], amt, true);
                }
                for &t in op.target_slice() {
                    nx[t as usize] = vec_op(&state[t as usize], amt, false);
                }
                out.push((pc + 1, nx, reg));
            };
            let a = &state[op.sources[0] as usize];
            if !op.is_delta() {
                push_step(a, lc, &mut paths);
            } else {
                let (b, d) = (
                    &state[op.sources[1] as usize],
                    vec_op(a, &state[op.sources[1] as usize], true),
                );
                if let Some(f) = push_cone(&lc, d.clone(), true, false) {
                    push_step(a, f, &mut paths);
                }
                if let Some(sec) = push_cone(&lc, d, false, true) {
                    push_step(b, sec, &mut paths);
                }
            }
        }
    }
    true
}

#[must_use]
pub fn verify_d0_leaf_by_mask_bank(
    ops: &[CompactOp],
    width: usize,
    slots: &[u32],
    lm: &LeafMatrix,
) -> Option<bool> {
    if lm.width > 8 || ops.iter().any(CompactOp::is_delta) || slots.len() != lm.width {
        return None;
    }
    let spec = MatrixSpec::Leaf(lm);
    let mut sp = SpecState::build(&spec, false, true);
    (sp.small && lm.width <= 8 && ops.len() < 1024)
        .then(|| sp.verify_masks(ops, width, slots, &spec))
}
