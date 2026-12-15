//! Lean 4 core (zero-`axiom`, zero-`sorry`, zero-Mathlib) and pure-`LIA` SMT-LIB2
//! formal proof exporters for Axiom 16 (`PassLinearInvariantCert`).

use blind_bigint::{Nat, SignedInt};
use blind_ir::CompactOp;
use core::fmt::Write;

use crate::l0::pass_polyhedron::{
    compile_pass_branches, parse_signed_dec, CompiledPassBranch, PassLinearInvariantCert,
    PassModularGuard,
};
use crate::l0::pass_polyhedron_pullback::{is_branch_mod_infeasible, signed_rem_euclid};
use crate::lean4_export::common::{
    and_omega_strict, emit_linear_step_branch, emit_prefix_pos_full, fmt_nat_lin_cmp,
};
use crate::smt2_export::common::{fmt_and, fmt_linexpr_const, fmt_or};
use crate::smt2_export::{emit_inductive_smt2_module, SmtInvariantSpec};

fn jv<T>(xs: &[T], sep: &str, mut f: impl FnMut(usize, &T) -> String) -> String {
    xs.iter()
        .enumerate()
        .map(|(i, x)| f(i, x))
        .collect::<Vec<_>>()
        .join(sep)
}
fn fin_a(vs: &[usize], st: &str, m: u64) -> String {
    jv(vs, " ", |_, &v| format!("⟨{st}.x{v} % {m}, by omega⟩"))
}
fn mrow(row: &[SignedInt], tv: &[usize], m: u64, arg: impl Fn(usize) -> String) -> String {
    let mut ts = Vec::new();
    for (p, &u) in tv.iter().enumerate() {
        match signed_rem_euclid(&row[u], m) {
            0 => {}
            1 => ts.push(arg(p)),
            c => ts.push(format!("{c} * {}", arg(p))),
        }
    }
    if ts.is_empty() {
        "0".into()
    } else {
        ts.join(" + ")
    }
}
fn emit_gen(s: &mut String, n: usize, k: usize) {
    for i in 0..(n * k) {
        let p = if i == 0 { "st".into() } else { format!("s{i}") };
        let _ = writeln!(s, "  generalize h{i} : stepOp{} {p} = s{}", i % n, i + 1);
    }
}

struct ModCtx<'a> {
    mg: &'a PassModularGuard,
    feas: Vec<(usize, &'a CompiledPassBranch)>,
}
impl ModCtx<'_> {
    fn emit_defs(&self, s: &mut String) {
        let (m, tv) = (self.mg.modulus, &self.mg.tracked_vars);
        let ix: Vec<usize> = (0..tv.len()).collect();
        let par = jv(&ix, " ", |i, _| format!("(a{i} : Fin {m})"));
        let arg = jv(&ix, " ", |i, _| format!("a{i}"));
        let val = jv(&ix, ", ", |i, _| format!("a{i}.val"));
        let _ = writeln!(s, "def modOk {par} : Bool :=\n  match {val} with");
        for t in &self.mg.allowed_tuples {
            let _ = writeln!(s, "  | {} => true", jv(t, ", ", |_, x| x.to_string()));
        }
        let _ = writeln!(s, "  | {} => false\n", vec!["_"; tv.len()].join(", "));
        for &v in &self.mg.nonzero_vars {
            let p = tv.binary_search(&v).unwrap();
            let h = format!("theorem modOk_nz_{v} : ∀ {par}, modOk {arg} = true → a{p}.val ≠ 0");
            let _ = writeln!(s, "{h} := by decide\n");
        }
        let fa = fin_a(tv, "st", m);
        let md = format!("def ModInv (st : State) : Prop :=\n  modOk {fa} = true\n\n");
        s.push_str(&md);
        for &(bi, br) in &self.feas {
            let nx = jv(tv, " ", |_, &v| {
                let e = mrow(&br.map[v], tv, m, |p| format!("a{p}.val"));
                format!("⟨({e}) % {m}, by omega⟩")
            });
            let h = format!("theorem modOk_br_{bi} : ∀ {par}, modOk {arg} = true");
            let _ = writeln!(s, "{h} → modOk {nx} = true := by decide\n");
        }
    }
    fn emit_leaf(&self, s: &mut String, ind: &str, sn: &str, ni: usize) {
        let (m, tv) = (self.mg.modulus, &self.mg.tracked_vars);
        let pad = format!("{ind}      ");
        let (sta, sna, ao) = (fin_a(tv, "st", m), fin_a(tv, sn, m), and_omega_strict(ni));
        let _ = writeln!(s, "{ind}first\n{ind}  | omega");
        for &(bi, br) in &self.feas {
            let h = format!("{ind}  | (\n{pad}have hmod_step := modOk_br_{bi} {sta} hmod");
            let _ = writeln!(s, "{h}");
            let eqs = jv(tv, ", ", |p, &v| {
                let rhs = mrow(&br.map[v], tv, m, |q| format!("(st.x{} % {m})", tv[q]));
                let l = format!("have hmeq{p} : (⟨{sn}.x{v} % {m}, by omega⟩ : Fin {m})");
                let r = format!("⟨({rhs}) % {m}, by omega⟩ := Fin.ext (by dsimp only; omega)");
                let _ = writeln!(s, "{pad}{l} = {r}");
                format!("hmeq{p}")
            });
            let rw = format!("unfold ModInv; rw [{eqs}]; exact hmod_step");
            let _ = writeln!(s, "{pad}have hmod' : ModInv {sn} := by {rw}");
            for &v in &self.mg.nonzero_vars {
                let l = format!("have hnz_{v} : {sn}.x{v} % {m} ≠ 0 := modOk_nz_{v} {sna} hmod'");
                let _ = writeln!(s, "{pad}{l}");
            }
            let c = format!("{pad}simp only [Inv]\n{pad}exact ⟨by {ao}, hmod'⟩\n{ind}    )");
            let _ = writeln!(s, "{c}");
        }
    }
}

#[must_use]
pub fn emit_lean4_pass_linear_body(
    ops: &[CompactOp],
    w: usize,
    _init: &[Nat],
    sv: usize,
    cert: &PassLinearInvariantCert,
) -> String {
    let mut s = String::with_capacity(4096);
    let (tr, ni) = (cert.prefix_steps, cert.inequalities.len());
    let hm = cert.modular_guard.is_some();
    if tr > 0 {
        let _ = writeln!(s, "def prefixSteps : Nat := {tr}\n");
        emit_prefix_pos_full(&mut s, sv, "prefixSteps");
    }
    let cbrs = hm.then(|| compile_pass_branches(ops, w)).flatten();
    let mut mctx = None;
    if let (Some(brs), Some(mg)) = (&cbrs, &cert.modular_guard) {
        let mut pz = vec![false; w];
        for q in &cert.inequalities {
            if !q.rhs.starts_with('-') && q.coeffs.iter().filter(|&&c| c != 0).count() == 1 {
                if let Some(v) = q.coeffs.iter().position(|&c| c == -1) {
                    pz[v] = true;
                }
            }
        }
        let mut feas = Vec::new();
        for (i, (br, bw)) in brs.iter().zip(&cert.step_witnesses).enumerate() {
            if bw.iter().any(|x| x.denom != "0") && !is_branch_mod_infeasible(mg, br, w, &pz) {
                feas.push((i, br));
            }
        }
        let mc = ModCtx { mg, feas };
        mc.emit_defs(&mut s);
        mctx = Some(mc);
    }
    let lin = match ni {
        0 => "True".into(),
        _ => jv(&cert.inequalities, " ∧ ", |_, i| {
            let r = parse_signed_dec(&i.rhs).unwrap_or(SignedInt::ZERO);
            fmt_nat_lin_cmp("st", &i.coeffs, &r, ">=")
        }),
    };
    let (p0, p1) = [("", ""), ("(", ") ∧ ModInv st")][usize::from(hm)];
    let _ = writeln!(s, "def Inv (st : State) : Prop :=\n  {p0}{lin}{p1}\n");
    if tr == 0 && !hm {
        let ao = and_omega_strict(ni);
        let h = "theorem inv_init : Inv initState := by\n  simp only [Inv, initState]";
        let _ = writeln!(s, "{h}\n  {ao}\n");
    } else {
        let tgt = ["(runSteps prefixSteps initState)", "initState"][usize::from(tr == 0)];
        let uf = ["Inv", "Inv ModInv"][usize::from(hm)];
        let h = format!("theorem inv_init : Inv {tgt} := by\n  unfold {uf}\n  decide\n");
        let _ = writeln!(s, "{h}");
    }
    let mut id_e = vec![vec![SignedInt::ZERO; w]; w];
    for (v, row) in id_e.iter_mut().enumerate() {
        row[v] = SignedInt::ONE;
    }
    if cert.step_period == 2 {
        let _ = writeln!(s, "def MidPos (st : State) : Prop :=\n  st.x{sv} > 0\n");
        s.push_str("theorem inv_mid_pos (st : State) (h : Inv st) : MidPos (stepPass st) := by\n  simp only [Inv] at h\n  unfold stepPass\n");
        emit_gen(&mut s, ops.len(), 1);
        emit_linear_step_branch(&mut s, ops, w, 0, 0, &id_e, "MidPos", 1, true, 2);
        s.push_str("\ntheorem inv_step2 (st : State) (h : Inv st) : Inv (stepPass (stepPass st)) := by\n  simp only [Inv] at h\n  unfold stepPass\n");
        emit_gen(&mut s, ops.len(), 2);
        let ops2: Vec<_> = ops.iter().chain(ops).copied().collect();
        let mut buf = String::new();
        emit_linear_step_branch(&mut buf, &ops2, w, 0, 0, &id_e, "Inv", ni, true, 2);
        for k in 0..ops.len() {
            buf = buf.replace(&format!("stepOp{} ", ops.len() + k), &format!("stepOp{k} "));
        }
        s.push_str(&buf);
        s.push_str("\ntheorem inv_runSteps2 (k : Nat) (st : State) (h : Inv st) : Inv (runSteps (2 * k) st) := by\n  induction k generalizing st with\n  | zero => exact h\n  | succ m ih =>\n    have hs : runSteps (2 * (m + 1)) st = runSteps (2 * m) (stepPass (stepPass st)) := by\n      rw [Nat.mul_succ, Nat.add_comm, runSteps_add]; rfl\n    rw [hs]\n    exact ih (stepPass (stepPass st)) (inv_step2 st h)\n\n");
    } else {
        let hdr = ["simp only [Inv] at h", "obtain ⟨hlin, hmod⟩ := h"][usize::from(hm)];
        let hs = "theorem inv_step (st : State) (h : Inv st) : Inv (stepPass st) := by";
        let _ = writeln!(s, "{hs}\n  {hdr}\n  unfold stepPass");
        emit_gen(&mut s, ops.len(), 1);
        if let Some(mc) = &mctx {
            let (mut buf, sn) = (String::new(), format!("s{}", ops.len()));
            emit_linear_step_branch(&mut buf, ops, w, 0, 0, &id_e, "__MOD__", 1, true, 2);
            let mut ls = buf.lines();
            while let Some(line) = ls.next() {
                if let Some(ind) = line.strip_suffix("simp only [__MOD__]") {
                    let _ = ls.next();
                    mc.emit_leaf(&mut s, ind, &sn, ni);
                } else {
                    let _ = writeln!(s, "{line}");
                }
            }
        } else {
            emit_linear_step_branch(&mut s, ops, w, 0, 0, &id_e, "Inv", ni, true, 2);
        }
        s.push_str("\ntheorem inv_runSteps (t : Nat) (st : State) (h : Inv st) : Inv (runSteps t st) := by\n  induction t generalizing st with\n  | zero => exact h\n  | succ n ih => exact ih (stepPass st) (inv_step st h)\n\n");
    }
    let ip = format!("theorem inv_pos (st : State) (h : Inv st) : st.x{sv} > 0 := by\n  simp only [Inv] at h\n  omega\n\ntheorem never_zero (t : Nat) : (runSteps t initState).x{sv} > 0 := by\n");
    s.push_str(&ip);
    s.push_str(match (cert.step_period, tr == 0) {
        (2, true) => "  have hbase := inv_runSteps2 (t / 2) initState inv_init\n  by_cases hp : t % 2 = 0\n  · have ht : t = 2 * (t / 2) := by omega\n    rw [ht]; exact inv_pos _ hbase\n  · have ht : t = 2 * (t / 2) + 1 := by omega\n    rw [ht, runSteps_succ]; exact inv_mid_pos _ hbase\n",
        (2, false) => "  by_cases h : t < prefixSteps\n  · exact prefix_pos t h\n  · have hbase := inv_runSteps2 ((t - prefixSteps) / 2) (runSteps prefixSteps initState) inv_init\n    by_cases hp : (t - prefixSteps) % 2 = 0\n    · have ht : t = prefixSteps + 2 * ((t - prefixSteps) / 2) := by omega\n      rw [ht, runSteps_add]; exact inv_pos _ hbase\n    · have ht : t = prefixSteps + (2 * ((t - prefixSteps) / 2) + 1) := by omega\n      rw [ht, runSteps_add, runSteps_succ]; exact inv_mid_pos _ hbase\n",
        (_, true) => "  exact inv_pos _ (inv_runSteps t initState inv_init)\n",
        (_, false) => "  by_cases h : t < prefixSteps\n  · exact prefix_pos t h\n  · have ht : t = prefixSteps + (t - prefixSteps) := by omega\n    rw [ht, runSteps_add]\n    exact inv_pos _ (inv_runSteps (t - prefixSteps) (runSteps prefixSteps initState) inv_init)\n",
    });
    s
}

pub(crate) fn build_pass_linear_smt2_spec(cert: &PassLinearInvariantCert) -> SmtInvariantSpec {
    let mut cl = Vec::with_capacity(cert.inequalities.len() + 1);
    for i in &cert.inequalities {
        let r = i
            .rhs
            .strip_prefix('-')
            .map_or_else(|| i.rhs.clone(), |x| format!("(- {x})"));
        cl.push(format!("(>= {} {r})", fmt_linexpr_const(&i.coeffs, 0)));
    }
    if let Some(mg) = &cert.modular_guard {
        let (m, mut alts) = (mg.modulus, Vec::with_capacity(mg.allowed_tuples.len()));
        for t in &mg.allowed_tuples {
            let mut eqs = Vec::with_capacity(t.len());
            for (&v, &r) in mg.tracked_vars.iter().zip(t) {
                eqs.push(format!("(= (mod x{v} {m}) {r})"));
            }
            alts.push(fmt_and(&eqs));
        }
        cl.push(fmt_or(&alts));
    }
    let (p, sp) = (cert.prefix_steps, cert.step_period);
    let (ni, ab) = (cert.inequalities.len(), cert.active_branches);
    let axiom_label =
        format!("PassLinearInvariant(prefix={p}, period={sp}, ineqs={ni}, active_branches={ab})");
    SmtInvariantSpec {
        axiom_label,
        prefix_steps: p,
        stride: usize::from(sp.max(1)),
        inv_body: fmt_and(&cl),
        extra_defs: Vec::new(),
    }
}

#[must_use]
pub fn emit_smt2_pass_linear_spec(
    ops: &[CompactOp],
    w: usize,
    init: &[Nat],
    sv: usize,
    cert: &PassLinearInvariantCert,
) -> String {
    emit_inductive_smt2_module(ops, w, init, sv, None, &build_pass_linear_smt2_spec(cert))
}
