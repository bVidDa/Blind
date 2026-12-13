use super::*;

impl LeanCtx<'_> {
    pub(super) fn analyze_component(&self, core_vars: &[usize]) -> CompInfo {
        let mut p: Vec<usize> = (0..self.width).collect();
        fn find(p: &mut [usize], mut x: usize) -> usize {
            while p[x] != x {
                p[x] = p[p[x]];
                x = p[x];
            }
            x
        }
        for op in self.ops {
            let mut first = None;
            for &v in op
                .src_slice()
                .iter()
                .chain(op.guard_slice())
                .chain(op.target_slice())
            {
                if let Some(f) = first {
                    let (rf, rv) = (find(&mut p, f), find(&mut p, v as usize));
                    if rf != rv {
                        p[rv] = rf;
                    }
                } else {
                    first = Some(v as usize);
                }
            }
        }
        let rsv = find(&mut p, self.sv);
        let in_comp_op: Vec<bool> = self
            .ops
            .iter()
            .map(|op| {
                op.src_slice()
                    .iter()
                    .chain(op.guard_slice())
                    .chain(op.target_slice())
                    .any(|&v| find(&mut p, v as usize) == rsv)
            })
            .collect();
        let (mut is_g, mut is_rw, mut is_src) = (
            vec![false; self.width],
            vec![false; self.width],
            vec![false; self.width],
        );
        for (i, op) in self.ops.iter().enumerate() {
            if !in_comp_op[i] {
                continue;
            }
            for &g in op.guard_slice() {
                is_g[g as usize] = true;
            }
            for &v in op.src_slice() {
                is_src[v as usize] = true;
                is_rw[v as usize] = true;
            }
            for &v in op.target_slice() {
                is_rw[v as usize] = true;
            }
        }
        let in_comp_var: Vec<bool> = (0..self.width).map(|v| find(&mut p, v) == rsv).collect();
        let ro_guards = (0..self.width)
            .filter(|&v| in_comp_var[v] && is_g[v] && !is_rw[v])
            .collect();
        let never_src_mask = core_vars
            .iter()
            .enumerate()
            .take(8)
            .fold(
                0u8,
                |m, (ci, &v)| if !is_src[v] { m | (1 << ci) } else { m },
            );
        CompInfo {
            in_comp_op,
            in_comp_var,
            ro_guards,
            never_src_mask,
        }
    }

    pub(super) fn step_seq(&self, start: &[Nat], count: usize) -> Vec<Vec<Nat>> {
        let mut v = vec![start.to_vec()];
        for _ in 0..count {
            let mut n = v.last().unwrap().clone();
            step_ops_nat(self.ops, &mut n);
            v.push(n);
        }
        v
    }

    fn ro_clauses(&self, st: &str, ro: &[usize]) -> Vec<String> {
        ro.iter()
            .map(|&g| {
                if self.initial[g].is_zero() {
                    format!("{st}.x{g} = 0")
                } else {
                    format!("{st}.x{g} > 0")
                }
            })
            .collect()
    }

    pub(super) fn emit_linear_chain(
        &self,
        s: &mut String,
        tracked: &[usize],
        br: &[OpBranch],
        start: &str,
        pfx: &str,
    ) -> String {
        for i in 0..self.ops.len() {
            let prev = if i == 0 {
                start.into()
            } else {
                format!("{pfx}s{i}")
            };
            let _ = writeln!(
                s,
                "  generalize {pfx}h{i} : stepOp{i} {prev} = {pfx}s{}",
                i + 1
            );
        }
        for (i, op) in self.ops.iter().enumerate() {
            let (prev, next, h) = (
                if i == 0 {
                    start.into()
                } else {
                    format!("{pfx}s{i}")
                },
                format!("{pfx}s{}", i + 1),
                format!("{pfx}h{i}"),
            );
            let _ = writeln!(
                s,
                "  have {h}_eq : {} := by\n    unfold stepOp{i} at {h}",
                op_branch_eq_prop(op, self.width, &prev, &next, tracked, br[i])
            );
            emit_op_split_leaves(
                s,
                op,
                Some(&h),
                4,
                &format!("rw [← {h}]; (try dsimp only); {}", and_omega(tracked.len())),
            );
            let _ = writeln!(s, "  clear {h}");
        }
        if self.ops.is_empty() {
            start.into()
        } else {
            format!("{pfx}s{}", self.ops.len())
        }
    }

    fn trace_concrete_pass(
        &self,
        comp: &CompInfo,
        start: &[Nat],
        pt2: Option<&[Nat]>,
    ) -> Vec<OpBranch> {
        let (mut s1, mut s2, mut out) = (
            start.to_vec(),
            pt2.map(<[Nat]>::to_vec),
            Vec::with_capacity(self.ops.len()),
        );
        for (i, op) in self.ops.iter().enumerate() {
            let br = if !comp.in_comp_op[i]
                || !op.guard_slice().iter().all(|&g| !s1[g as usize].is_zero())
            {
                OpBranch::Unchanged
            } else if op.nsrc == 1 || op.sources[0] == op.sources[1] {
                let src = op.sources[0] as usize;
                if s1[src].is_zero() && s2.as_ref().is_none_or(|st| st[src].is_zero()) {
                    OpBranch::Unchanged
                } else {
                    OpBranch::FireOne(src)
                }
            } else {
                let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
                if s1[a] <= s1[b] && s2.as_ref().is_none_or(|st| st[a] <= st[b]) {
                    OpBranch::FireDelta(a, b)
                } else if s1[b] <= s1[a] && s2.as_ref().is_none_or(|st| st[b] <= st[a]) {
                    OpBranch::FireDelta(b, a)
                } else if s1[a] <= s1[b] {
                    OpBranch::FireDelta(a, b)
                } else {
                    OpBranch::FireDelta(b, a)
                }
            };
            out.push(br);
            exec_op_nat(op, &mut s1);
            if let Some(ref mut st2) = s2 {
                exec_op_nat(op, st2);
            }
        }
        out
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn trace_cone_pass(
        &self,
        comp: &CompInfo,
        core: &[usize],
        zm: u8,
        pm: u8,
        ineqs: &[(Vec<i64>, bool)],
        sym: &[Vec<i64>],
    ) -> (Vec<OpBranch>, Vec<Vec<i64>>, Vec<Vec<i64>>) {
        let (k, mut ci) = (core.len(), vec![None; self.width]);
        for (idx, &v) in core.iter().enumerate() {
            ci[v] = Some(idx);
        }
        let (mut cur, mut sa, mut brs) = (
            sym.to_vec(),
            vec![vec![0i64; k]; self.width],
            Vec::with_capacity(self.ops.len()),
        );
        for (i, op) in self.ops.iter().enumerate() {
            let dead = !comp.in_comp_op[i]
                || op.guard_slice().iter().any(|&g| {
                    let gu = g as usize;
                    if comp.ro_guards.contains(&gu) {
                        self.initial[gu].is_zero()
                    } else {
                        ci[gu].is_some_and(|c| cone_zero(k, zm, pm, ineqs, &cur[c]))
                    }
                });
            if dead {
                brs.push(OpBranch::Unchanged);
                continue;
            }
            let mults = target_mults(op, self.width);
            let apply = |d: &[i64], cur: &mut [Vec<i64>], sa: &mut [Vec<i64>]| {
                for (v, &m) in mults.iter().enumerate() {
                    if m > 0 {
                        let row = if let Some(vc) = ci[v] {
                            &mut cur[vc]
                        } else {
                            &mut sa[v]
                        };
                        for j in 0..k {
                            row[j] += (m as i64) * d[j];
                        }
                    }
                }
            };
            if op.nsrc == 1 || op.sources[0] == op.sources[1] {
                let src = op.sources[0] as usize;
                let Some(sc) = ci[src] else {
                    brs.push(OpBranch::Unchanged);
                    continue;
                };
                if cone_zero(k, zm, pm, ineqs, &cur[sc]) {
                    brs.push(OpBranch::Unchanged);
                    continue;
                }
                let d = core::mem::replace(&mut cur[sc], vec![0i64; k]);
                apply(&d, &mut cur, &mut sa);
                brs.push(OpBranch::FireOne(src));
            } else {
                let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
                let (Some(ac), Some(bc)) = (ci[a], ci[b]) else {
                    brs.push(OpBranch::Unchanged);
                    continue;
                };
                let diff_ba: Vec<i64> = (0..k).map(|j| cur[bc][j] - cur[ac][j]).collect();
                let (sm, bg, sc, bc_) = if cone_nonneg(k, zm, pm, ineqs, &diff_ba) {
                    (a, b, ac, bc)
                } else {
                    (b, a, bc, ac)
                };
                let d = core::mem::replace(&mut cur[sc], vec![0i64; k]);
                for j in 0..k {
                    cur[bc_][j] -= d[j];
                }
                apply(&d, &mut cur, &mut sa);
                brs.push(OpBranch::FireDelta(sm, bg));
            }
        }
        (brs, cur, sa)
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_ray_block(
        &self,
        s: &mut String,
        comp: &CompInfo,
        core: &[usize],
        tracked: &[usize],
        name: &str,
        base: &[Nat],
        q: &Nat,
    ) -> (Vec<Nat>, usize) {
        let s1 = self.step_seq(base, 1).pop().unwrap();
        let deltas: Vec<SignedInt> = core
            .iter()
            .map(|&v| SignedInt::from_nat(&s1[v]).sub_ref(&SignedInt::from_nat(&base[v])))
            .collect();
        let lat = lat_mask_for(core, comp.never_src_mask, base);
        let mut cl = self.ro_clauses("st", &comp.ro_guards);
        for (ci, &v) in core.iter().enumerate() {
            if (lat >> ci) & 1 != 0 {
                cl.push(format!("st.x{v} > 0"));
            } else {
                let (b, d) = (base[v].to_decimal_string(), &deltas[ci]);
                if d.is_zero() {
                    cl.push(format!("st.x{v} = {b}"));
                } else if d.is_positive() {
                    cl.push(format!(
                        "st.x{v} = {b} + {} * k",
                        d.to_nat().unwrap().to_decimal_string()
                    ));
                } else {
                    cl.push(format!(
                        "st.x{v} + {} * k = {b}",
                        d.neg_ref().to_nat().unwrap().to_decimal_string()
                    ));
                }
            }
        }
        if !core.contains(&self.sv) {
            cl.push(format!("st.x{} > 0", self.sv));
        }
        let _ = writeln!(s, "def {name}Steps : Nat := {}\ndef {name}State (k : Nat) (st : State) : Prop :=\n  {}\n\ntheorem {name}_step (k : Nat) (hk : k < {name}Steps) (st : State) (h : {name}State k st) :\n    {name}State (k + 1) (stepPass st) := by\n  simp only [{name}State, {name}Steps] at h hk", q.to_decimal_string(), cl.join(" ∧ "));
        let s_exit = compute_ray_at(base, core, &deltas, q);
        if q.is_zero() {
            let _ = writeln!(s, "  omega\n");
        } else {
            let s_last = compute_ray_at(base, core, &deltas, &q.sub_u64_checked(1).unwrap());
            let br = self.trace_concrete_pass(comp, base, Some(&s_last));
            let _ = writeln!(s, "  unfold stepPass");
            let _ = self.emit_linear_chain(s, tracked, &br, "st", "");
            let _ = writeln!(s, "  simp only [{name}State]\n  {}\n", and_omega(cl.len()));
        }
        let _ = writeln!(s, "theorem {name}_runSteps (k : Nat) (hk : k <= {name}Steps) (st : State) (h : {name}State 0 st) :\n    {name}State k (runSteps k st) := by\n  induction k with\n  | zero => exact h\n  | succ m ih =>\n    rw [runSteps_succ]\n    exact {name}_step m (by omega) _ (ih (by omega))\n");
        let _ = writeln!(s, "theorem {name}_pos (k : Nat) (hk : k <= {name}Steps) (st : State) (h : {name}State k st) : st.x{} > 0 := by\n  simp only [{name}State, {name}Steps] at h hk\n  omega\n", self.sv);
        (s_exit, cl.len())
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_profile_chain(
        &self,
        s: &mut String,
        comp: &CompInfo,
        core: &[usize],
        tracked: &[usize],
        pfx: &str,
        sts: &[Vec<Nat>],
        lat: u8,
        end: Option<(&str, &str, usize)>,
    ) -> Vec<usize> {
        let ns: Vec<usize> = sts
            .iter()
            .enumerate()
            .map(|(j, st)| {
                let mut cl = self.ro_clauses("st", &comp.ro_guards);
                for (ci, &v) in core.iter().enumerate() {
                    cl.push(if (lat >> ci) & 1 != 0 {
                        format!("st.x{v} > 0")
                    } else {
                        format!("st.x{v} = {}", st[v].to_decimal_string())
                    });
                }
                if !core.contains(&self.sv) {
                    cl.push(format!("st.x{} > 0", self.sv));
                }
                let _ = writeln!(
                    s,
                    "def {pfx}State{j} (st : State) : Prop :=\n  {}\n",
                    cl.join(" ∧ ")
                );
                cl.len()
            })
            .collect();
        for j in 0..sts.len() {
            let (pt, pi, nn) = if j + 1 == sts.len() {
                end.map_or_else(
                    || (format!("{pfx}State0"), format!("{pfx}State0"), ns[0]),
                    |(t, i, n)| (t.into(), i.into(), n),
                )
            } else {
                (
                    format!("{pfx}State{}", j + 1),
                    format!("{pfx}State{}", j + 1),
                    ns[j + 1],
                )
            };
            let br = self.trace_concrete_pass(comp, &sts[j], None);
            let _ = writeln!(s, "theorem {pfx}_step_{j} (st : State) (h : {pfx}State{j} st) : {pt} (stepPass st) := by\n  simp only [{pfx}State{j}] at h\n  unfold stepPass");
            let _ = self.emit_linear_chain(s, tracked, &br, "st", "");
            let _ = writeln!(s, "  simp only [{pi}]\n  {}\n", and_omega(nn));
        }
        ns
    }

    fn emit_sawtooth_lap(&self, s: &mut String, ray: &str, exit_fn: &str, post: &str, p: usize) {
        let c = (0..p).fold("hp0".to_string(), |acc, j| {
            format!("{post}_step_{j} _ ({acc})")
        });
        let _ = writeln!(s, "def {ray}Lap : Nat := {ray}Steps + {p}\n\ntheorem {ray}_lap_loop (st : State) (h : {ray}State 0 st) : {ray}State 0 (runSteps {ray}Lap st) := by\n  unfold {ray}Lap; rw [runSteps_add]\n  have hp0 := {exit_fn} _ ({ray}_runSteps {ray}Steps (by omega) st h)\n  generalize runSteps {ray}Steps st = sbase at hp0 ⊢\n  try simp only [runSteps]\n  exact {c}\n");
        emit_period_iter(
            s,
            &format!("{ray}_lap_iter"),
            &format!("{ray}State 0"),
            &format!("{ray}Lap"),
            &format!("{ray}_lap_loop"),
        );
        let _ = writeln!(s, "theorem {ray}_rem_pos (r : Nat) (hr : r < {ray}Lap) (st : State) (h : {ray}State 0 st) : (runSteps r st).x{} > 0 := by\n  by_cases hle : r <= {ray}Steps\n  · exact {ray}_pos r hle _ ({ray}_runSteps r hle st h)\n  · have hr2 : r = {ray}Steps + (r - {ray}Steps) := by omega\n    rw [hr2, runSteps_add]\n    have hp0 := {exit_fn} _ ({ray}_runSteps {ray}Steps (by omega) st h)\n    generalize runSteps {ray}Steps st = sbase at hp0 ⊢\n    have hd : r - {ray}Steps < {p} := by unfold {ray}Lap at hr; omega\n    revert hd; generalize r - {ray}Steps = rem; intro hd", self.sv);
        emit_finite_cases(
            s,
            "rem",
            "hd",
            p,
            &format!("{post}_step"),
            &format!("{post}State"),
            "hp0",
            "sbase",
            4,
        );
        let _ = writeln!(s, "\ntheorem {ray}_cycle_pos (d : Nat) (st : State) (h : {ray}State 0 st) : (runSteps d st).x{} > 0 := by\n  have hpos : 0 < {ray}Lap := by unfold {ray}Lap; omega\n  have hdiv : d = {ray}Lap * (d / {ray}Lap) + d % {ray}Lap := (Nat.div_add_mod d {ray}Lap).symm\n  rw [hdiv, runSteps_add]\n  exact {ray}_rem_pos _ (Nat.mod_lt d hpos) _ ({ray}_lap_iter (d / {ray}Lap) st h)\n", self.sv);
    }

    fn emit_euc_never_zero(&self, s: &mut String, tr: usize, exit_fn: &str, tail_fn: &str) {
        let mk = |rem: &str, base: &str, ind: &str| {
            format!("by_cases hle : {rem} <= ray1Steps\n{ind}· exact ray1_pos _ hle _ (ray1_runSteps _ hle {base} ray1_init)\n{ind}· have ht2 : {rem} = ray1Steps + ({rem} - ray1Steps) := by omega\n{ind}  rw [ht2, runSteps_add]\n{ind}  exact {tail_fn} _ _ ({exit_fn} _ (ray1_runSteps ray1Steps (by omega) {base} ray1_init))")
        };
        self.emit_never_zero_prefixed(
            s,
            "transientSteps",
            tr,
            &mk("t", "initState", "  "),
            &mk("t - transientSteps", "_", "    "),
        );
    }

    pub(super) fn emit_euclidean_divisibility(&self, s: &mut String, euc: &EuclideanNeverCert) {
        let (tr, core) = (euc.transient_steps as usize, &euc.descent.core_vars);
        let comp = self.analyze_component(core);
        let mut tracked = comp.ro_guards.clone();
        for &v in core.iter().chain(core::iter::once(&self.sv)) {
            if !tracked.contains(&v) {
                tracked.push(v);
            }
        }
        let _ = writeln!(s, "def transientSteps : Nat := {tr}\n");
        if tr > 0 {
            self.emit_prefix_pos(s, "transientSteps");
        }
        let s0 = self.step_seq(self.initial, tr).pop().unwrap();
        let q1 = Nat::from_decimal_str(&euc.descent_steps).unwrap_or(Nat::ZERO);
        let (s_exit, n1) = self.emit_ray_block(s, &comp, core, &tracked, "ray1", &s0, &q1);
        let _ = writeln!(s, "theorem ray1_init : ray1State 0 (runSteps transientSteps initState) := by\n  unfold ray1State\n  decide\n");
        match euc.terminal {
            EuclideanTerminalKind::Periodic { post_steps, period } => {
                let (ps, per) = (post_steps as usize, period as usize);
                let post_st = self.step_seq(&s_exit, ps);
                let anchor = post_st.last().unwrap();
                let lat = lat_mask_for(core, comp.never_src_mask, anchor);
                let per_st = self.step_seq(anchor, per);
                let per_n = self.emit_profile_chain(
                    s,
                    &comp,
                    core,
                    &tracked,
                    "per",
                    &per_st[..per],
                    lat,
                    None,
                );
                let post_n = self.emit_profile_chain(
                    s,
                    &comp,
                    core,
                    &tracked,
                    "post",
                    &post_st[..ps],
                    lat,
                    Some(("perState0", "perState0", per_n[0])),
                );
                let (t0, t0_n) = if ps == 0 {
                    ("perState0", per_n[0])
                } else {
                    ("postState0", post_n[0])
                };
                let _ = writeln!(s, "theorem exit_to_tail (st : State) (h : ray1State ray1Steps st) : {t0} st := by\n  simp only [ray1State, ray1Steps, {t0}] at *\n  {}\n", and_omega(t0_n));
                let ch = (0..per).fold("h".to_string(), |a, r| format!("per_step_{r} _ ({a})"));
                let _ = writeln!(s, "theorem period_loop (st : State) (h : perState0 st) : perState0 (runSteps {per} st) := by\n  (try simp only [runSteps]); exact {ch}\n");
                emit_period_iter(
                    s,
                    "period_iter",
                    "perState0",
                    &per.to_string(),
                    "period_loop",
                );
                let _ = writeln!(s, "theorem period_rem_pos (r : Nat) (hr : r < {per}) (st : State) (h : perState0 st) : (runSteps r st).x{} > 0 := by", self.sv);
                emit_finite_cases(s, "r", "hr", per, "per_step", "perState", "h", "st", 2);
                let _ = writeln!(s, "\ntheorem tail_pos (d : Nat) (st : State) (h : {t0} st) : (runSteps d st).x{} > 0 := by", self.sv);
                if ps > 0 {
                    let _ = writeln!(s, "  by_cases hp : d < {ps}\n  ·");
                    emit_finite_cases(s, "d", "hp", ps, "post_step", "postState", "h", "st", 4);
                    let cp = (0..ps).fold("h".to_string(), |a, j| format!("post_step_{j} _ ({a})"));
                    let _ = writeln!(s, "  · have hd : d = {ps} + (d - {ps}) := by omega\n    rw [hd, runSteps_add]\n    have ha : perState0 (runSteps {ps} st) := by (try simp only [runSteps]); exact {cp}\n    have hdiv : d - {ps} = {per} * ((d - {ps}) / {per}) + (d - {ps}) % {per} := (Nat.div_add_mod (d - {ps}) {per}).symm\n    rw [hdiv, runSteps_add]\n    exact period_rem_pos _ (Nat.mod_lt (d - {ps}) (by omega)) _ (period_iter ((d - {ps}) / {per}) _ ha)\n");
                } else {
                    let _ = writeln!(s, "  have hdiv : d = {per} * (d / {per}) + d % {per} := (Nat.div_add_mod d {per}).symm\n  rw [hdiv, runSteps_add]\n  exact period_rem_pos _ (Nat.mod_lt d (by omega)) _ (period_iter (d / {per}) st h)\n");
                }
                self.emit_euc_never_zero(s, tr, "exit_to_tail", "tail_pos");
            }
            EuclideanTerminalKind::SawtoothCycle {
                post_steps_1,
                post_steps_2,
            } => {
                let p1 = post_steps_1 as usize;
                let post1 = self.step_seq(&s_exit, p1);
                let anchor1 = post1.last().unwrap();
                let lat = lat_mask_for(core, comp.never_src_mask, anchor1);
                if let Some(p2_u8) = post_steps_2 {
                    let p2 = p2_u8 as usize;
                    let a1_nxt = self.step_seq(anchor1, 1).pop().unwrap();
                    let d2: Vec<SignedInt> = core
                        .iter()
                        .map(|&v| {
                            SignedInt::from_nat(&a1_nxt[v])
                                .sub_ref(&SignedInt::from_nat(&anchor1[v]))
                        })
                        .collect();
                    let q2 = compute_exit_steps(
                        core,
                        euc.descent.pos_mask,
                        &euc.descent.ineqs,
                        anchor1,
                        &d2,
                    );
                    let (s_exit2, n2) =
                        self.emit_ray_block(s, &comp, core, &tracked, "ray2", anchor1, &q2);
                    let p1_n = self.emit_profile_chain(
                        s,
                        &comp,
                        core,
                        &tracked,
                        "post1",
                        &post1[..p1],
                        lat,
                        Some(("ray2State 0", "ray2State", n2)),
                    );
                    let _ = writeln!(s, "theorem exit1_to_post1 (st : State) (h : ray1State ray1Steps st) : post1State0 st := by\n  simp only [ray1State, ray1Steps, post1State0] at *\n  {}\n", and_omega(p1_n[0]));
                    let post2 = self.step_seq(&s_exit2, p2);
                    let p2_n = self.emit_profile_chain(
                        s,
                        &comp,
                        core,
                        &tracked,
                        "post2",
                        &post2[..p2],
                        lat,
                        Some(("ray2State 0", "ray2State", n2)),
                    );
                    let _ = writeln!(s, "theorem exit2_to_post2 (st : State) (h : ray2State ray2Steps st) : post2State0 st := by\n  simp only [ray2State, ray2Steps, post2State0] at *\n  {}\n", and_omega(p2_n[0]));
                    self.emit_sawtooth_lap(s, "ray2", "exit2_to_post2", "post2", p2);
                    let cp =
                        (0..p1).fold("h".to_string(), |a, j| format!("post1_step_{j} _ ({a})"));
                    let _ = writeln!(s, "theorem tail_pos (d : Nat) (st : State) (h : post1State0 st) : (runSteps d st).x{} > 0 := by\n  by_cases hp : d < {p1}\n  ·", self.sv);
                    emit_finite_cases(s, "d", "hp", p1, "post1_step", "post1State", "h", "st", 4);
                    let _ = writeln!(s, "  · have hd : d = {p1} + (d - {p1}) := by omega\n    rw [hd, runSteps_add]\n    have ha : ray2State 0 (runSteps {p1} st) := by (try simp only [runSteps]); exact {cp}\n    exact ray2_cycle_pos (d - {p1}) _ ha\n");
                    self.emit_euc_never_zero(s, tr, "exit1_to_post1", "tail_pos");
                } else {
                    let p1_n = self.emit_profile_chain(
                        s,
                        &comp,
                        core,
                        &tracked,
                        "post1",
                        &post1[..p1],
                        lat,
                        Some(("ray1State 0", "ray1State", n1)),
                    );
                    let _ = writeln!(s, "theorem exit1_to_post1 (st : State) (h : ray1State ray1Steps st) : post1State0 st := by\n  simp only [ray1State, ray1Steps, post1State0] at *\n  {}\n", and_omega(p1_n[0]));
                    self.emit_sawtooth_lap(s, "ray1", "exit1_to_post1", "post1", p1);
                    self.emit_never_zero_prefixed(s, "transientSteps", tr, "exact ray1_cycle_pos t initState ray1_init", "exact ray1_cycle_pos (t - transientSteps) (runSteps transientSteps initState) ray1_init");
                }
            }
        }
    }

    pub(super) fn cone_clauses(
        &self,
        st: &str,
        core: &[usize],
        ro: &[usize],
        zm: u8,
        pm: u8,
        ineqs: &[(Vec<i64>, bool)],
    ) -> Vec<String> {
        let mut cl = self.ro_clauses(st, ro);
        for (ci, &v) in core.iter().enumerate() {
            if (zm >> ci) & 1 != 0 {
                cl.push(format!("{st}.x{v} = 0"));
            }
            if (pm >> ci) & 1 != 0 {
                cl.push(format!("{st}.x{v} > 0"));
            }
        }
        for (coeffs, strict) in ineqs {
            let terms: Vec<(usize, i64)> = core.iter().zip(coeffs).map(|(&v, &c)| (v, c)).collect();
            cl.push(format!(
                "{} {} (0 : Int)",
                fmt_int_linexpr(st, &terms),
                if *strict { ">" } else { ">=" }
            ));
        }
        cl
    }

    pub(super) fn emit_geometric_saturation(&self, s: &mut String, geo: &GeometricNeverCert) {
        let sat_steps = geo.saturation_steps as usize;
        let s_sat = self.step_seq(self.initial, sat_steps).pop().unwrap();
        match &geo.terminal {
            SaturatedTerminalCert::AffineDrift {
                core_vars,
                zero_mask,
                pos_mask,
                ineqs,
                period,
            } => {
                let (per, k, comp) = (
                    *period as usize,
                    core_vars.len(),
                    self.analyze_component(core_vars),
                );
                let mut tracked = comp.ro_guards.clone();
                for &v in core_vars.iter().chain(core::iter::once(&self.sv)) {
                    if !tracked.contains(&v) {
                        tracked.push(v);
                    }
                }
                let _ = writeln!(s, "def satSteps : Nat := {sat_steps}\n");
                if sat_steps > 0 {
                    self.emit_prefix_pos(s, "satSteps");
                }
                let id_sym: Vec<Vec<i64>> = (0..k)
                    .map(|i| {
                        let mut v = vec![0i64; k];
                        v[i] = 1;
                        v
                    })
                    .collect();
                let (br1, l1_c, _) =
                    self.trace_cone_pass(&comp, core_vars, *zero_mask, *pos_mask, ineqs, &id_sym);
                let mut cl = self.cone_clauses(
                    "st",
                    core_vars,
                    &comp.ro_guards,
                    *zero_mask,
                    *pos_mask,
                    ineqs,
                );
                cl.push(format!(
                    "st.x{} >= {}",
                    self.sv,
                    s_sat[self.sv].to_decimal_string()
                ));
                if per == 2 {
                    let s1 = self.step_seq(&s_sat, 1).pop().unwrap();
                    if let Some(sv_ci) = core_vars.iter().position(|&v| v == self.sv) {
                        let terms: Vec<(usize, i64)> = core_vars
                            .iter()
                            .zip(&l1_c[sv_ci])
                            .map(|(&v, &c)| (v, c))
                            .collect();
                        cl.push(format!(
                            "{} >= ({} : Int)",
                            fmt_int_linexpr("st", &terms),
                            s1[self.sv].to_decimal_string()
                        ));
                    }
                }
                let _ = writeln!(s, "def satInv (st : State) : Prop :=\n  {}\n\ntheorem sat_init : satInv (runSteps satSteps initState) := by\n  unfold satInv\n  decide\n", cl.join(" ∧ "));
                if per == 1 {
                    let _ = writeln!(s, "theorem satInv_stepPass (st : State) (h : satInv st) : satInv (stepPass st) := by\n  simp only [satInv] at h\n  unfold stepPass");
                    let _ = self.emit_linear_chain(s, &tracked, &br1, "st", "");
                    let _ = writeln!(s, "  simp only [satInv]\n  {}\n", and_omega(cl.len()));
                    emit_runsteps_ind(s, "satInv", "satInv");
                    let _ = writeln!(s, "theorem satInv_implies_pos (st : State) (h : satInv st) : st.x{} > 0 := by\n  simp only [satInv] at h; omega\n", self.sv);
                    self.emit_never_zero_prefixed(s, "satSteps", sat_steps, "exact satInv_implies_pos _ (satInv_runSteps t initState sat_init)", "exact satInv_implies_pos _ (satInv_runSteps (t - satSteps) (runSteps satSteps initState) sat_init)");
                } else {
                    let (br2, _, _) =
                        self.trace_cone_pass(&comp, core_vars, *zero_mask, *pos_mask, ineqs, &l1_c);
                    let _ = writeln!(s, "theorem satInv_step2 (st : State) (h : satInv st) : satInv (runSteps 2 st) := by\n  simp only [satInv] at h\n  change satInv (stepPass (stepPass st))\n  unfold stepPass");
                    let mid = self.emit_linear_chain(s, &tracked, &br1, "st", "p1_");
                    let _ = self.emit_linear_chain(s, &tracked, &br2, &mid, "p2_");
                    let _ = writeln!(s, "  simp only [satInv]\n  {}\n", and_omega(cl.len()));
                    emit_period_iter(s, "satInv_iter2", "satInv", "2", "satInv_step2");
                    let _ = writeln!(s, "theorem satInv_odd_pos (st : State) (h : satInv st) : (stepPass st).x{} > 0 := by\n  simp only [satInv] at h\n  unfold stepPass", self.sv);
                    let _ = self.emit_linear_chain(s, &tracked, &br1, "st", "");
                    let _ = writeln!(s, "  omega\n\ntheorem satInv_tail_pos (d : Nat) (st : State) (h : satInv st) : (runSteps d st).x{} > 0 := by\n  have hdiv : d = 2 * (d / 2) + d % 2 := (Nat.div_add_mod d 2).symm\n  rw [hdiv, runSteps_add]\n  have he := satInv_iter2 (d / 2) st h\n  have hm : d % 2 < 2 := Nat.mod_lt d (by omega)\n  revert hm; generalize d % 2 = rem; intro hm\n  match rem, hm with\n  | 0, _ => simp only [runSteps, satInv] at *; omega\n  | 1, _ => exact satInv_odd_pos _ he\n  | _ + 2, hm => omega\n", self.sv);
                    self.emit_never_zero_prefixed(s, "satSteps", sat_steps, "exact satInv_tail_pos t initState sat_init", "exact satInv_tail_pos (t - satSteps) (runSteps satSteps initState) sat_init");
                }
            }
            SaturatedTerminalCert::LinearMatrix {
                core_vars,
                zero_mask,
                pos_mask,
                ineqs,
            } => {
                let (k, comp) = (core_vars.len(), self.analyze_component(core_vars));
                let id_sym: Vec<Vec<i64>> = (0..k)
                    .map(|i| {
                        let mut v = vec![0i64; k];
                        v[i] = 1;
                        v
                    })
                    .collect();
                let (br1, l1_c, l1_s) =
                    self.trace_cone_pass(&comp, core_vars, *zero_mask, *pos_mask, ineqs, &id_sym);
                let step_m = |m: u64| {
                    (0..self.width.min(64)).fold(0u64, |acc, v| {
                        if !comp.in_comp_var[v] {
                            return acc;
                        }
                        let pos = if let Some(ci) = core_vars.iter().position(|&c| c == v) {
                            (0..k).any(|j| l1_c[ci][j] > 0 && ((m >> core_vars[j]) & 1) != 0)
                        } else if v == self.sv {
                            ((m >> v) & 1) != 0
                                || (0..k).any(|j| l1_s[v][j] > 0 && ((m >> core_vars[j]) & 1) != 0)
                        } else {
                            false
                        };
                        if pos {
                            acc | (1u64 << v)
                        } else {
                            acc
                        }
                    })
                };
                let mut seen = vec![s_sat.iter().enumerate().take(64).fold(0u64, |a, (v, x)| {
                    if comp.in_comp_var[v]
                        && (core_vars.contains(&v) || v == self.sv)
                        && !x.is_zero()
                    {
                        a | (1u64 << v)
                    } else {
                        a
                    }
                })];
                let (pre, cyc) = loop {
                    let nxt = step_m(*seen.last().unwrap());
                    if let Some(pos) = seen.iter().position(|&x| x == nxt) {
                        break (pos, seen[pos..].to_vec());
                    }
                    seen.push(nxt);
                };
                let (sat_tot, p) = (sat_steps + pre, cyc.len());
                let mut tracked = comp.ro_guards.clone();
                for &v in core_vars.iter().chain(core::iter::once(&self.sv)) {
                    if !tracked.contains(&v) {
                        tracked.push(v);
                    }
                }
                let _ = writeln!(s, "def satSteps : Nat := {sat_tot}\n");
                if sat_tot > 0 {
                    self.emit_prefix_pos(s, "satSteps");
                }
                let c_cl = self.cone_clauses(
                    "st",
                    core_vars,
                    &comp.ro_guards,
                    *zero_mask,
                    *pos_mask,
                    ineqs,
                );
                let _ = writeln!(
                    s,
                    "def coneInv (st : State) : Prop :=\n  {}\n",
                    if c_cl.is_empty() {
                        "True".into()
                    } else {
                        c_cl.join(" ∧ ")
                    }
                );
                let m_lens: Vec<usize> = cyc
                    .iter()
                    .enumerate()
                    .map(|(j, &cm)| {
                        let m_cl: Vec<String> = (0..self.width.min(64))
                            .filter(|&v| ((cm >> v) & 1) != 0)
                            .map(|v| format!("st.x{v} > 0"))
                            .collect();
                        let _ = writeln!(
                            s,
                            "def maskInv{j} (st : State) : Prop :=\n  {}\n",
                            m_cl.join(" ∧ ")
                        );
                        m_cl.len()
                    })
                    .collect();
                let disj = (0..p)
                    .map(|j| format!("maskInv{j} st"))
                    .collect::<Vec<_>>()
                    .join(" ∨ ");
                let _ = writeln!(
                    s,
                    "def satInv (st : State) : Prop :=\n  coneInv st ∧ ({disj})\n"
                );
                if p == 1 {
                    let _ = writeln!(s, "theorem sat_init : satInv (runSteps satSteps initState) := by\n  unfold satInv coneInv maskInv0\n  decide\n");
                } else {
                    let _ = writeln!(s, "theorem sat_init : satInv (runSteps satSteps initState) := by\n  unfold satInv\n  exact ⟨by unfold coneInv; decide, Or.inl (by unfold maskInv0; decide)⟩\n");
                }
                let _ = writeln!(s, "theorem satInv_stepPass (st : State) (h : satInv st) : satInv (stepPass st) := by\n  simp only [satInv] at h\n  have ⟨hc, hm⟩ := h\n  simp only [coneInv] at hc\n  unfold stepPass");
                let end_st = self.emit_linear_chain(s, &tracked, &br1, "st", "");
                let _ = writeln!(s, "  have hc' : coneInv {end_st} := by simp only [coneInv]; {}\n  unfold satInv\n  refine ⟨hc', ?_⟩", and_omega(c_cl.len()));
                if p == 1 {
                    let _ = writeln!(s, "  simp only [maskInv0] at *; {}\n", and_omega(m_lens[0]));
                } else {
                    let wrap = |inner: String, idx: usize| {
                        (0..idx).fold(
                            if idx + 1 == p {
                                inner
                            } else {
                                format!("Or.inl ({inner})")
                            },
                            |a, _| format!("Or.inr ({a})"),
                        )
                    };
                    for j in 0..p {
                        let (nj, ind) = ((j + 1) % p, " ".repeat(2 + 2 * j));
                        let prf = wrap(
                            format!(
                                "by simp only [maskInv{j}, maskInv{nj}] at *; {}",
                                and_omega(m_lens[nj])
                            ),
                            nj,
                        );
                        if j + 1 < p {
                            let _ = writeln!(s, "{ind}cases hm with\n{ind}| inl h{j} => exact {prf}\n{ind}| inr hm =>");
                        } else {
                            let _ = writeln!(s, "{ind}exact {prf}\n");
                        }
                    }
                }
                emit_runsteps_ind(s, "satInv", "satInv");
                let _ = writeln!(s, "theorem satInv_implies_pos (st : State) (h : satInv st) : st.x{} > 0 := by\n  simp only [satInv] at h\n  have hm := h.2", self.sv);
                if p == 1 {
                    let _ = writeln!(s, "  simp only [maskInv0] at hm; omega\n");
                } else {
                    for j in 0..p {
                        let ind = " ".repeat(2 + 2 * j);
                        if j + 1 < p {
                            let _ = writeln!(s, "{ind}cases hm with\n{ind}| inl h{j} => simp only [maskInv{j}] at h{j}; omega\n{ind}| inr hm =>");
                        } else {
                            let _ = writeln!(s, "{ind}simp only [maskInv{j}] at hm; omega\n");
                        }
                    }
                }
                self.emit_never_zero_prefixed(s, "satSteps", sat_tot, "exact satInv_implies_pos _ (satInv_runSteps t initState sat_init)", "exact satInv_implies_pos _ (satInv_runSteps (t - satSteps) (runSteps satSteps initState) sat_init)");
            }
        }
    }

    /// Zero-axiom, zero-sorry Lean 4.36.0 exporter for `ConeRouterLock` (arbitrary-period
    /// cone cycles `p in 1..=8` and branched multi-cone routers).
    pub(super) fn emit_cone_router(&self, s: &mut String, cr: &ConeRouterCert) {
        let tr = cr.transient_steps as usize;
        let k = cr.core_vars.len();
        let n_cones = cr.cones.len();
        let comp = self.analyze_component(&cr.core_vars);
        let mut tracked = comp.ro_guards.clone();
        for &v in cr.core_vars.iter().chain(core::iter::once(&self.sv)) {
            if !tracked.contains(&v) {
                tracked.push(v);
            }
        }
        let id_sym: Vec<Vec<i64>> = (0..k)
            .map(|i| {
                let mut v = vec![0i64; k];
                v[i] = 1;
                v
            })
            .collect();

        let _ = writeln!(s, "def routerPrefix : Nat := {tr}\n");
        if tr > 0 {
            self.emit_prefix_pos(s, "routerPrefix");
        }

        // Emit `def routerCone{q} (st : State) : Prop` for each cone q in 0..n_cones.
        let mut cone_lens: Vec<usize> = Vec::with_capacity(n_cones);
        for (q, node) in cr.cones.iter().enumerate() {
            let mut cl = self.cone_clauses(
                "st",
                &cr.core_vars,
                &comp.ro_guards,
                node.zero_mask,
                node.pos_mask,
                &node.ineqs,
            );
            if !cr.core_vars.contains(&self.sv) {
                cl.push(format!("st.x{} > 0", self.sv));
            }
            if cl.is_empty() {
                cl.push("True".into());
            }
            cone_lens.push(cl.len());
            let _ = writeln!(
                s,
                "def routerCone{q} (st : State) : Prop :=\n  {}\n",
                cl.join(" ∧ ")
            );
        }

        // Disjunctive invariant `routerInv st := routerCone0 st ∨ ... ∨ routerCone{K-1} st`.
        let disj = (0..n_cones)
            .map(|q| format!("routerCone{q} st"))
            .collect::<Vec<_>>()
            .join(" ∨ ");
        let _ = writeln!(s, "def routerInv (st : State) : Prop :=\n  {disj}\n");

        // Helper wrapping a proof of `routerCone{idx} st` into `routerInv st`.
        let wrap_disj = |inner: String, idx: usize| -> String {
            if n_cones == 1 {
                inner
            } else {
                (0..idx).fold(
                    if idx + 1 == n_cones {
                        inner
                    } else {
                        format!("Or.inl ({inner})")
                    },
                    |a, _| format!("Or.inr ({a})"),
                )
            }
        };

        // Base case: `runSteps routerPrefix initState` satisfies `routerCone0`.
        let init_c0 = "by unfold routerCone0; decide".to_string();
        let _ = writeln!(
            s,
            "theorem router_init : routerInv (runSteps routerPrefix initState) := by\n  unfold routerInv\n  exact {}\n",
            wrap_disj(init_c0, 0)
        );

        // Per-cone step lemmas: `routerCone{q} st -> routerInv (stepPass st)`.
        for (q, node) in cr.cones.iter().enumerate() {
            if node.transitions.len() == 1 && node.transitions[0].guard_ineqs.is_empty() {
                let target = node.transitions[0].target_cone;
                let _ = writeln!(
                    s,
                    "theorem routerStep{q} (st : State) (h : routerCone{q} st) : routerInv (stepPass st) := by\n  simp only [routerCone{q}] at h\n  unfold stepPass"
                );
                let (br, _, _) = self.trace_cone_pass(
                    &comp,
                    &cr.core_vars,
                    node.zero_mask,
                    node.pos_mask,
                    &node.ineqs,
                    &id_sym,
                );
                let end_st = self.emit_linear_chain(s, &tracked, &br, "st", "");
                let prf = format!(
                    "by simp only [routerCone{target}]; {}",
                    and_omega(cone_lens[target])
                );
                let _ = writeln!(
                    s,
                    "  unfold routerInv\n  exact {}\n",
                    wrap_disj(prf, target)
                );
                let _ = end_st;
            } else {
                // Multi-branch (or guarded) router cone:
                // 1) Emit one linear-chain helper theorem `routerStep{q}_br{j}` per transition.
                // 2) Deduplicate guard atoms (collapsing complementary pairs `(e, false)` / `(-e, true)`).
                // 3) Emit `routerStep{q}` as a shallow `by_cases` tree over those atoms dispatching to helpers.
                let mut tr_guard_props: Vec<(Vec<String>, String)> =
                    Vec::with_capacity(node.transitions.len());
                let mut atom_specs: Vec<(Vec<i64>, bool, String)> = Vec::new();
                for (j, tr) in node.transitions.iter().enumerate() {
                    let target = tr.target_cone;
                    let g_cl = self.cone_clauses("st", &cr.core_vars, &[], 0, 0, &tr.guard_ineqs);
                    for (coeffs, strict) in &tr.guard_ineqs {
                        let neg_c: Vec<i64> = coeffs.iter().map(|&c| -c).collect();
                        let already = atom_specs.iter().any(|(ac, ast, _)| {
                            (ac == coeffs && *ast == *strict) || (ac == &neg_c && *ast != *strict)
                        });
                        if !already {
                            let mut single = self.cone_clauses(
                                "st",
                                &cr.core_vars,
                                &[],
                                0,
                                0,
                                &[(coeffs.clone(), *strict)],
                            );
                            if let Some(prop) = single.pop() {
                                atom_specs.push((coeffs.clone(), *strict, prop));
                            }
                        }
                    }
                    let g_prop = if g_cl.is_empty() {
                        "True".to_string()
                    } else {
                        g_cl.join(" ∧ ")
                    };
                    let mut ext_ineqs = node.ineqs.clone();
                    ext_ineqs.extend(tr.guard_ineqs.iter().cloned());
                    let (br, _, _) = self.trace_cone_pass(
                        &comp,
                        &cr.core_vars,
                        node.zero_mask,
                        node.pos_mask,
                        &ext_ineqs,
                        &id_sym,
                    );
                    let _ = writeln!(
                        s,
                        "theorem routerStep{q}_br{j} (st : State) (h : routerCone{q} st) (hg : {g_prop}) : routerInv (stepPass st) := by\n  simp only [routerCone{q}] at h\n  unfold stepPass"
                    );
                    let end_st = self.emit_linear_chain(s, &tracked, &br, "st", "");
                    let prf = format!(
                        "by simp only [routerCone{target}]; {}",
                        and_omega(cone_lens[target])
                    );
                    let _ = writeln!(
                        s,
                        "  unfold routerInv\n  exact {}\n",
                        wrap_disj(prf, target)
                    );
                    let _ = end_st;
                    tr_guard_props.push((g_cl, g_prop));
                }

                // Leaf dispatch tactic: either contradictory (`omega`) or matches one `routerStep{q}_br{j}`.
                // IMPORTANT: do NOT wrap `omega` in `try` here, otherwise `first` will not backtrack!
                let mut leaf_arms: Vec<String> =
                    vec![format!("(simp only [routerCone{q}] at h; omega)")];
                for (j, (g_cl, _)) in tr_guard_props.iter().enumerate() {
                    if g_cl.is_empty() {
                        leaf_arms.push(format!("(exact routerStep{q}_br{j} st h trivial)"));
                    } else {
                        let strict_and_omega = match g_cl.len() {
                            0 => "trivial".to_string(),
                            1 => "omega".to_string(),
                            n => format!("exact ⟨{}⟩", vec!["by omega"; n].join(", ")),
                        };
                        leaf_arms.push(format!(
                            "(exact routerStep{q}_br{j} st h (by simp only [routerCone{q}] at h; {strict_and_omega}))"
                        ));
                    }
                }
                let leaf_tac = format!("first | {}", leaf_arms.join(" | "));
                let atom_props: Vec<&str> = atom_specs.iter().map(|(_, _, p)| p.as_str()).collect();

                fn emit_cases_tree(
                    s: &mut String,
                    atoms: &[&str],
                    depth: usize,
                    indent: usize,
                    leaf_tac: &str,
                ) {
                    let ind = " ".repeat(indent);
                    if depth >= atoms.len() {
                        let _ = writeln!(s, "{ind}{leaf_tac}");
                        return;
                    }
                    let _ = writeln!(s, "{ind}by_cases ha{depth} : ({})", atoms[depth]);
                    let _ = writeln!(s, "{ind}·");
                    emit_cases_tree(s, atoms, depth + 1, indent + 2, leaf_tac);
                    let _ = writeln!(s, "{ind}·");
                    emit_cases_tree(s, atoms, depth + 1, indent + 2, leaf_tac);
                }

                let _ = writeln!(
                    s,
                    "theorem routerStep{q} (st : State) (h : routerCone{q} st) : routerInv (stepPass st) := by"
                );
                emit_cases_tree(s, &atom_props, 0, 2, &leaf_tac);
                let _ = writeln!(s);
            }
        }

        // Assemble inductive step `routerInv_stepPass`.
        let _ = writeln!(
            s,
            "theorem routerInv_stepPass (st : State) (h : routerInv st) : routerInv (stepPass st) := by\n  simp only [routerInv] at h"
        );
        if n_cones == 1 {
            let _ = writeln!(s, "  exact routerStep0 st h\n");
        } else {
            for q in 0..n_cones {
                let ind = " ".repeat(2 + 2 * q);
                if q + 1 < n_cones {
                    let _ = writeln!(
                        s,
                        "{ind}cases h with\n{ind}| inl h{q} => exact routerStep{q} st h{q}\n{ind}| inr h =>"
                    );
                } else {
                    let _ = writeln!(s, "{ind}exact routerStep{q} st h\n");
                }
            }
        }

        emit_runsteps_ind(s, "routerInv", "routerInv");

        // Safety: every cone implies `st.x{sv} > 0`.
        let _ = writeln!(
            s,
            "theorem routerInv_implies_pos (st : State) (h : routerInv st) : st.x{} > 0 := by\n  simp only [routerInv] at h",
            self.sv
        );
        if n_cones == 1 {
            let _ = writeln!(s, "  simp only [routerCone0] at h; omega\n");
        } else {
            for q in 0..n_cones {
                let ind = " ".repeat(2 + 2 * q);
                if q + 1 < n_cones {
                    let _ = writeln!(
                        s,
                        "{ind}cases h with\n{ind}| inl h{q} => simp only [routerCone{q}] at h{q}; omega\n{ind}| inr h =>"
                    );
                } else {
                    let _ = writeln!(s, "{ind}simp only [routerCone{q}] at h; omega\n");
                }
            }
        }

        self.emit_never_zero_prefixed(
            s,
            "routerPrefix",
            tr,
            "exact routerInv_implies_pos _ (routerInv_runSteps t initState router_init)",
            "exact routerInv_implies_pos _ (routerInv_runSteps (t - routerPrefix) (runSteps routerPrefix initState) router_init)",
        );
    }
}
