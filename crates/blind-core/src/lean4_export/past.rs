//! Zero-axiom, zero-sorry Lean 4.36.0 exporter for `BackwardBasinSaturation` (Axiom 18).
//!
//! Emits a standalone proof in `namespace BlindCert` with `def inBasin`, `init_not_in_basin`,
//! contrapositive `basin_step_closed` (splitting `stepOp0..stepOpK` + `omega`), and `never_zero`.

use blind_ir::past::{cone_subsumes, PastCone, PastExpr, MAX_PAST_VARS};

use super::*;
use crate::l0::past_basin::{spec_to_past_cone, BackwardBasinCert, BackwardBasinConeSpec};

fn wrap_disj(inner: &str, idx: usize, total: usize) -> String {
    if total <= 1 {
        return inner.to_string();
    }
    (0..idx).fold(
        if idx + 1 == total {
            inner.to_string()
        } else {
            format!("Or.inl ({inner})")
        },
        |acc, _| format!("Or.inr ({acc})"),
    )
}

fn format_basin_cone_clauses(st: &str, width: usize, spec: &BackwardBasinConeSpec) -> Vec<String> {
    let mut cl = Vec::new();
    for v in 0..width {
        if (spec.zero_mask >> v) & 1 != 0 {
            cl.push(format!("{st}.x{v} = 0"));
        }
        if (spec.pos_mask >> v) & 1 != 0 {
            cl.push(format!("{st}.x{v} > 0"));
        }
    }
    for (coeffs, strict) in &spec.ineqs {
        let terms: Vec<(usize, i64)> = coeffs
            .iter()
            .copied()
            .enumerate()
            .filter(|&(_, c)| c != 0)
            .collect();
        cl.push(format!(
            "{} {} (0 : Int)",
            fmt_int_linexpr(st, &terms),
            if *strict { ">" } else { ">=" }
        ));
    }
    if cl.is_empty() {
        cl.push("True".into());
    }
    cl
}

fn identity_past_vals(width: usize) -> [PastExpr; MAX_PAST_VARS] {
    let mut vals = [PastExpr::ZERO; MAX_PAST_VARS];
    for (i, slot) in vals.iter_mut().enumerate().take(width) {
        *slot = PastExpr::unit(i);
    }
    vals
}

fn apply_fire_one_vals(
    vals: &[PastExpr; MAX_PAST_VARS],
    op: &CompactOp,
    s0: usize,
    width: usize,
) -> Option<[PastExpr; MAX_PAST_VARS]> {
    let mut next = *vals;
    let amt = next[s0];
    next[s0] = PastExpr::ZERO;
    for &t in op.target_slice() {
        next[t as usize] = next[t as usize].add(&amt, width)?;
    }
    Some(next)
}

fn apply_fire_delta_vals(
    vals: &[PastExpr; MAX_PAST_VARS],
    op: &CompactOp,
    s_min: usize,
    s_rem: usize,
    width: usize,
) -> Option<[PastExpr; MAX_PAST_VARS]> {
    let mut next = *vals;
    let amt = next[s_min];
    next[s_min] = PastExpr::ZERO;
    next[s_rem] = next[s_rem].sub(&amt, width)?;
    for &t in op.target_slice() {
        next[t as usize] = next[t as usize].add(&amt, width)?;
    }
    Some(next)
}

enum LeafStatus {
    Infeasible,
    Subsumed(usize),
    Fallback,
}

fn classify_leaf_post_cone(
    post_cone: &PastCone,
    pre_cone: &PastCone,
    vals: &[PastExpr; MAX_PAST_VARS],
    basin_cones: &[PastCone],
) -> LeafStatus {
    let k = post_cone.k;
    let mut acc = pre_cone.clone();
    for (v, &expr) in vals.iter().enumerate().take(k) {
        if (post_cone.zero_mask >> v) & 1 != 0 {
            match acc.with_eq_zero(expr) {
                Ok(Some(next)) => acc = next,
                Ok(None) => return LeafStatus::Infeasible,
                Err(_) => return LeafStatus::Fallback,
            }
        }
        if (post_cone.pos_mask >> v) & 1 != 0 {
            match acc.with_ineq(expr, true) {
                Ok(Some(next)) => acc = next,
                Ok(None) => return LeafStatus::Infeasible,
                Err(_) => return LeafStatus::Fallback,
            }
        }
    }
    for &(u, strict) in &post_cone.ineqs {
        let mut pulled = PastExpr::ZERO;
        for (v, &expr) in vals.iter().enumerate().take(k) {
            if u.c[v] != 0 {
                let Some(next) = pulled.add_scaled(&expr, u.c[v], k) else {
                    return LeafStatus::Fallback;
                };
                pulled = next;
            }
        }
        match acc.with_ineq(pulled, strict) {
            Ok(Some(next)) => acc = next,
            Ok(None) => return LeafStatus::Infeasible,
            Err(_) => return LeafStatus::Fallback,
        }
    }
    basin_cones
        .iter()
        .position(|c| cone_subsumes(c, &acc))
        .map_or(LeafStatus::Fallback, LeafStatus::Subsumed)
}

struct BasinEmitCtx<'a> {
    lean: &'a LeanCtx<'a>,
    q: usize,
    basin_cones: &'a [PastCone],
    cone_lens: &'a [usize],
}

impl BasinEmitCtx<'_> {
    fn emit_leaf(
        &self,
        s: &mut String,
        pre_cone: &PastCone,
        vals: &[PastExpr; MAX_PAST_VARS],
        ind_n: usize,
    ) {
        let ind = " ".repeat(ind_n);
        let n_cones = self.basin_cones.len();
        let _ = writeln!(s, "{ind}simp only [basinCone{}] at hpost", self.q);
        match classify_leaf_post_cone(&self.basin_cones[self.q], pre_cone, vals, self.basin_cones) {
            LeafStatus::Infeasible => {
                let _ = writeln!(s, "{ind}omega");
            }
            LeafStatus::Subsumed(target) => {
                let prf = format!(
                    "by simp only [basinCone{target}]; {}",
                    and_omega(self.cone_lens[target])
                );
                let _ = writeln!(
                    s,
                    "{ind}unfold inBasin\n{ind}exact {}",
                    wrap_disj(&prf, target, n_cones)
                );
            }
            LeafStatus::Fallback => {
                let mut arms = vec!["(omega)".to_string()];
                for (target, &len) in self.cone_lens.iter().enumerate() {
                    let prf = format!("by simp only [basinCone{target}]; {}", and_omega(len));
                    arms.push(format!(
                        "(unfold inBasin; exact {})",
                        wrap_disj(&prf, target, n_cones)
                    ));
                }
                let _ = writeln!(s, "{ind}first | {}", arms.join(" | "));
            }
        }
    }

    fn emit_branch(
        &self,
        s: &mut String,
        idx: usize,
        gp: usize,
        pre_cone: &PastCone,
        vals: [PastExpr; MAX_PAST_VARS],
        ind_n: usize,
    ) {
        let (ops, width, ind) = (self.lean.ops, self.lean.width, " ".repeat(ind_n));
        if idx == ops.len() {
            self.emit_leaf(s, pre_cone, &vals, ind_n);
            return;
        }
        let (op, guards, all_v) = (
            &ops[idx],
            dedup_guards(&ops[idx]),
            (0..width).collect::<Vec<_>>(),
        );
        let prev = if idx == 0 {
            "st".into()
        } else {
            format!("s{idx}")
        };
        let next = format!("s{}", idx + 1);
        if gp == 0 {
            let _ = writeln!(s, "{ind}unfold stepOp{idx} at h{idx}");
        }
        let finish = |s: &mut String,
                      pad: &str,
                      br: OpBranch,
                      nc: &PastCone,
                      nv: [PastExpr; MAX_PAST_VARS],
                      ni: usize| {
            let eqs = op_branch_eq_prop(op, width, &prev, &next, &all_v, br);
            let _ = writeln!(
                s,
                "{pad}have h{idx}_eq : {eqs} := by rw [← h{idx}]; (try dsimp only); {}\n{pad}clear h{idx}",
                and_tac(all_v.len(), "rfl", "rfl")
            );
            self.emit_branch(s, idx + 1, 0, nc, nv, ni);
        };

        if gp < guards.len() {
            let g = guards[gp];
            let _ = writeln!(s, "{ind}split at h{idx}\n{ind}·");
            match pre_cone.with_ineq(vals[g], true) {
                Ok(None) => {
                    let _ = writeln!(s, "{ind}  omega");
                }
                Ok(Some(c)) => self.emit_branch(s, idx, gp + 1, &c, vals, ind_n + 2),
                Err(_) => self.emit_branch(s, idx, gp + 1, pre_cone, vals, ind_n + 2),
            }
            let _ = writeln!(s, "{ind}·");
            match pre_cone.with_eq_zero(vals[g]) {
                Ok(None) => {
                    let _ = writeln!(s, "{ind}  omega");
                }
                Ok(Some(c)) => {
                    finish(
                        s,
                        &format!("{ind}  "),
                        OpBranch::Unchanged,
                        &c,
                        vals,
                        ind_n + 2,
                    );
                }
                Err(_) => finish(
                    s,
                    &format!("{ind}  "),
                    OpBranch::Unchanged,
                    pre_cone,
                    vals,
                    ind_n + 2,
                ),
            }
            return;
        }

        if op.nsrc == 1 || op.sources[0] == op.sources[1] {
            let s0 = op.sources[0] as usize;
            let nv = apply_fire_one_vals(&vals, op, s0, width).unwrap_or(vals);
            finish(s, &ind, OpBranch::FireOne(s0), pre_cone, nv, ind_n);
            return;
        }

        let (a, b) = (op.sources[0] as usize, op.sources[1] as usize);
        let diff = vals[b].sub(&vals[a], width);
        let _ = writeln!(s, "{ind}split at h{idx}");
        let arms = [
            (a, b, diff.map(|d| pre_cone.with_ineq(d, false))),
            (
                b,
                a,
                diff.and_then(|d| d.neg(width))
                    .map(|nd| pre_cone.with_ineq(nd, true)),
            ),
        ];
        for (sm, bg, res) in arms {
            let _ = writeln!(s, "{ind}·");
            match res {
                Some(Ok(None)) => {
                    let _ = writeln!(s, "{ind}  omega");
                }
                Some(Ok(Some(c))) => {
                    let nv = apply_fire_delta_vals(&vals, op, sm, bg, width).unwrap_or(vals);
                    finish(
                        s,
                        &format!("{ind}  "),
                        OpBranch::FireDelta(sm, bg),
                        &c,
                        nv,
                        ind_n + 2,
                    );
                }
                _ => {
                    let nv = apply_fire_delta_vals(&vals, op, sm, bg, width).unwrap_or(vals);
                    finish(
                        s,
                        &format!("{ind}  "),
                        OpBranch::FireDelta(sm, bg),
                        pre_cone,
                        nv,
                        ind_n + 2,
                    );
                }
            }
        }
    }
}

fn emit_disj_cases(s: &mut String, hyp: &str, n_cones: usize, arm: impl Fn(usize, &str) -> String) {
    if n_cones == 1 {
        let _ = writeln!(s, "  {}\n", arm(0, hyp));
        return;
    }
    for q in 0..n_cones {
        let ind = " ".repeat(2 + 2 * q);
        if q + 1 < n_cones {
            let _ = writeln!(
                s,
                "{ind}cases {hyp} with\n{ind}| inl h{q} => {}\n{ind}| inr {hyp} =>",
                arm(q, &format!("h{q}"))
            );
        } else {
            let _ = writeln!(s, "{ind}{}\n", arm(q, hyp));
        }
    }
}

impl LeanCtx<'_> {
    /// Zero-axiom, zero-sorry Lean 4.36.0 exporter for `BackwardBasinSaturation` (Axiom 18).
    pub(super) fn emit_backward_basin(&self, s: &mut String, bb: &BackwardBasinCert) {
        let n_cones = bb.cones.len();
        let basin_cones: Vec<PastCone> = bb
            .cones
            .iter()
            .filter_map(|spec| spec_to_past_cone(spec, self.width))
            .collect();
        if n_cones == 0 || basin_cones.len() != n_cones {
            let _ = writeln!(s, "-- Invalid BackwardBasinCert");
            return;
        }

        let mut cone_lens = Vec::with_capacity(n_cones);
        for (q, spec) in bb.cones.iter().enumerate() {
            let cl = format_basin_cone_clauses("st", self.width, spec);
            cone_lens.push(cl.len());
            let _ = writeln!(
                s,
                "def basinCone{q} (st : State) : Prop :=\n  {}\n",
                cl.join(" ∧ ")
            );
        }
        let disj = (0..n_cones)
            .map(|q| format!("basinCone{q} st"))
            .collect::<Vec<_>>()
            .join(" ∨ ");
        let _ = writeln!(s, "def inBasin (st : State) : Prop :=\n  {disj}\n");

        let _ = writeln!(
            s,
            "theorem init_not_in_basin : ¬ inBasin initState := by\n  intro h\n  simp only [inBasin] at h"
        );
        emit_disj_cases(s, "h", n_cones, |q, hvar| {
            format!("simp only [basinCone{q}, initState] at {hvar}; omega")
        });

        let hb = if self.ops.len() >= 4 || n_cones >= 6 {
            "set_option maxHeartbeats 1000000 in\n"
        } else {
            ""
        };
        let (full_cone, id_vals) = (
            PastCone::full_nonneg(self.width),
            identity_past_vals(self.width),
        );
        for q in 0..n_cones {
            let _ = writeln!(
                s,
                "{hb}theorem basin_back_{q} (st : State) (hpost : basinCone{q} (stepPass st)) : inBasin st := by"
            );
            if self.ops.is_empty() {
                let _ = writeln!(
                    s,
                    "  unfold stepPass at hpost\n  unfold inBasin\n  exact {}\n",
                    wrap_disj("hpost", q, n_cones)
                );
            } else {
                let _ = writeln!(s, "  revert hpost\n  unfold stepPass");
                for i in 0..self.ops.len() {
                    let src = if i == 0 { "st".into() } else { format!("s{i}") };
                    let _ = writeln!(s, "  generalize h{i} : stepOp{i} {src} = s{}", i + 1);
                }
                let _ = writeln!(s, "  intro hpost");
                let ctx = BasinEmitCtx {
                    lean: self,
                    q,
                    basin_cones: &basin_cones,
                    cone_lens: &cone_lens,
                };
                ctx.emit_branch(s, 0, 0, &full_cone, id_vals, 2);
                let _ = writeln!(s);
            }
        }

        let _ = writeln!(
            s,
            "theorem basin_step_closed (st : State) (h : ¬ inBasin st) : ¬ inBasin (stepPass st) := by\n  intro hpost\n  apply h\n  simp only [inBasin] at hpost"
        );
        emit_disj_cases(s, "hpost", n_cones, |q, hvar| {
            format!("exact basin_back_{q} st {hvar}")
        });

        let root = PastCone::with_zero_var(self.width, self.sv);
        let r_idx = basin_cones
            .iter()
            .position(|c| cone_subsumes(c, &root))
            .unwrap_or(0);
        let root_prf = format!(
            "by simp only [basinCone{r_idx}]; {}",
            and_omega(cone_lens[r_idx])
        );
        let _ = writeln!(
            s,
            "theorem not_in_basin_runSteps (t : Nat) (st : State) (h : ¬ inBasin st) :\n    ¬ inBasin (runSteps t st) := by\n  induction t generalizing st with\n  | zero => exact h\n  | succ n ih => exact ih (stepPass st) (basin_step_closed st h)\n\ntheorem not_in_basin_implies_pos (st : State) (h : ¬ inBasin st) : st.x{} > 0 := by\n  by_cases hz : st.x{} = 0\n  · exfalso\n    apply h\n    unfold inBasin\n    exact {}\n  · omega\n\ntheorem never_zero (t : Nat) : (runSteps t initState).x{} > 0 :=\n  not_in_basin_implies_pos _ (not_in_basin_runSteps t initState init_not_in_basin)",
            self.sv,
            self.sv,
            wrap_disj(&root_prf, r_idx, n_cones),
            self.sv
        );
    }
}
