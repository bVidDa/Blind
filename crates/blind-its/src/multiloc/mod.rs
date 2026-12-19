//! Wave 54A: Multi-Location Integer Transition System (`MultiLocIts`) CFG Engine.
//!
//! Strictly zero-float (`i64`/`i128` exact arithmetic) types, CFG graph utilities,
//! independent certificate micro-verification, multi-location invariant/ranking synthesis,
//! pure-`LIA` SMT-LIB2 export, and standalone Lean 4.37.0 proof export.

pub mod accel;
pub mod export;
mod export_lean;
mod export_lean_term;
mod octagon;
mod polyhedron;
mod ranking;
mod ranking_lex;
pub mod solver;
pub mod verify;

use serde::{Deserialize, Serialize};

use super::{
    eval_ext_state, validate_conjunction, validate_div_witnesses, ItsConjunction, ItsDivWitness,
    ItsLinExpr, ItsLinIneq, ItsModGuard,
};

pub use accel::accelerate_self_loops;
pub use export::{export_multiloc_lean4, export_multiloc_smt2};
pub use solver::verify_multiloc_its;
pub use verify::verify_multiloc_cert;

/// One guarded affine transition edge `from_loc --(guard ∧ mod_guards ∧ div_witnesses / x' = update(x, q))--> to_loc`.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct MultiLocRule {
    #[serde(default)]
    pub name: String,
    pub from_loc: usize,
    pub to_loc: usize,
    #[serde(default)]
    pub guard: ItsConjunction,
    #[serde(default)]
    pub mod_guards: Vec<ItsModGuard>,
    pub update: Vec<ItsLinExpr>,
    #[serde(default)]
    pub div_witnesses: Vec<ItsDivWitness>,
}

impl MultiLocRule {
    /// Return all modular guards on this rule (`guard.mods` followed by `mod_guards`).
    #[must_use]
    pub fn all_mods(&self) -> Vec<ItsModGuard> {
        let mut mods = Vec::with_capacity(self.guard.mods.len() + self.mod_guards.len());
        mods.extend(self.guard.mods.iter().cloned());
        mods.extend(self.mod_guards.iter().cloned());
        mods
    }

    /// Return the combined guard conjunction (`guard.ineqs`, `guard.mods ++ mod_guards`).
    #[must_use]
    pub fn full_guard(&self) -> ItsConjunction {
        ItsConjunction {
            ineqs: self.guard.ineqs.clone(),
            mods: self.all_mods(),
        }
    }

    /// Apply this rule's affine (or exact-division-witnessed) update to a concrete integer state.
    #[must_use]
    pub fn apply(&self, state: &[i128]) -> Option<Vec<i128>> {
        let ext = eval_ext_state(state, &self.div_witnesses)?;
        let mut next = Vec::with_capacity(self.update.len());
        for expr in &self.update {
            next.push(expr.eval(&ext)?);
        }
        Some(next)
    }

    /// Display label for traces and diagnostics.
    #[must_use]
    pub fn label(&self, idx: usize) -> String {
        if self.name.is_empty() {
            format!("rule_{idx}")
        } else {
            self.name.clone()
        }
    }
}

/// Multi-Location Integer Transition System (CFG over `0..num_locs` × `Z^num_vars`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct MultiLocIts {
    pub num_locs: usize,
    pub num_vars: usize,
    pub init_loc: usize,
    #[serde(default)]
    pub init_constraints: ItsConjunction,
    pub rules: Vec<MultiLocRule>,
}

impl MultiLocIts {
    /// Validate structural consistency of locations, variable dimensions, and modular guards.
    pub fn validate(&self) -> Result<(), String> {
        if self.num_locs == 0 {
            return Err("MultiLocIts must have at least one location".to_owned());
        }
        if self.num_vars == 0 {
            return Err("MultiLocIts must have at least one variable".to_owned());
        }
        if self.init_loc >= self.num_locs {
            return Err(format!(
                "init_loc {} out of range 0..{}",
                self.init_loc, self.num_locs
            ));
        }
        validate_conjunction(&self.init_constraints, self.num_vars, "init_constraints")?;
        for (idx, rule) in self.rules.iter().enumerate() {
            let label = rule.label(idx);
            if rule.from_loc >= self.num_locs {
                return Err(format!(
                    "{label}.from_loc {} out of range 0..{}",
                    rule.from_loc, self.num_locs
                ));
            }
            if rule.to_loc >= self.num_locs {
                return Err(format!(
                    "{label}.to_loc {} out of range 0..{}",
                    rule.to_loc, self.num_locs
                ));
            }
            validate_conjunction(&rule.guard, self.num_vars, &format!("{label}.guard"))?;
            let mg_conj = ItsConjunction {
                ineqs: Vec::new(),
                mods: rule.mod_guards.clone(),
            };
            validate_conjunction(&mg_conj, self.num_vars, &format!("{label}.mod_guards"))?;
            validate_div_witnesses(&rule.div_witnesses, self.num_vars, &label)?;
            let ext_dim = self.num_vars + rule.div_witnesses.len();
            if rule.update.len() != self.num_vars {
                return Err(format!(
                    "{label}.update length {} != num_vars {}",
                    rule.update.len(),
                    self.num_vars
                ));
            }
            for (v, expr) in rule.update.iter().enumerate() {
                if expr.coeffs.len() != ext_dim {
                    return Err(format!(
                        "{label}.update[{v}].coeffs length {} != ext_dim {ext_dim}",
                        expr.coeffs.len(),
                    ));
                }
            }
        }
        Ok(())
    }

    /// Syntactic graph reachability from `init_loc`.
    #[must_use]
    pub fn reachable_locs(&self) -> Vec<bool> {
        let mut seen = vec![false; self.num_locs];
        if self.init_loc >= self.num_locs {
            return seen;
        }
        let mut stack = vec![self.init_loc];
        seen[self.init_loc] = true;
        while let Some(u) = stack.pop() {
            for r in &self.rules {
                if r.from_loc == u && r.to_loc < self.num_locs && !seen[r.to_loc] {
                    seen[r.to_loc] = true;
                    stack.push(r.to_loc);
                }
            }
        }
        seen
    }
}

/// Safety query: prove that no reachable execution reaches `(bad_loc, x)` satisfying `bad_guard ∧ bad_mod_guards`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct MultiLocSafetyQuery {
    pub bad_loc: usize,
    #[serde(default)]
    pub bad_guard: ItsConjunction,
    #[serde(default)]
    pub bad_mod_guards: Vec<ItsModGuard>,
}

impl MultiLocSafetyQuery {
    /// Return all modular guards in this safety query.
    #[must_use]
    pub fn all_mods(&self) -> Vec<ItsModGuard> {
        let mut mods = Vec::with_capacity(self.bad_guard.mods.len() + self.bad_mod_guards.len());
        mods.extend(self.bad_guard.mods.iter().cloned());
        mods.extend(self.bad_mod_guards.iter().cloned());
        mods
    }

    /// Return the combined bad-state conjunction.
    #[must_use]
    pub fn full_bad_guard(&self) -> ItsConjunction {
        ItsConjunction {
            ineqs: self.bad_guard.ineqs.clone(),
            mods: self.all_mods(),
        }
    }

    /// Validate location and variable dimensions.
    pub fn validate(&self, num_locs: usize, num_vars: usize) -> Result<(), String> {
        if self.bad_loc >= num_locs {
            return Err(format!(
                "bad_loc {} out of range 0..{num_locs}",
                self.bad_loc
            ));
        }
        validate_conjunction(&self.bad_guard, num_vars, "bad_guard")?;
        let mg_conj = ItsConjunction {
            ineqs: Vec::new(),
            mods: self.bad_mod_guards.clone(),
        };
        validate_conjunction(&mg_conj, num_vars, "bad_mod_guards")?;
        Ok(())
    }
}

/// Verification mode for a [`MultiLocSpec`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum MultiLocMode {
    Safety(MultiLocSafetyQuery),
    Termination,
}

/// Complete multi-location verification specification.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct MultiLocSpec {
    pub its: MultiLocIts,
    pub mode: MultiLocMode,
}

impl MultiLocSpec {
    /// Validate both the underlying ITS and the verification mode.
    pub fn validate(&self) -> Result<(), String> {
        self.its.validate()?;
        if let MultiLocMode::Safety(q) = &self.mode {
            q.validate(self.its.num_locs, self.its.num_vars)?;
        }
        Ok(())
    }
}

/// Independently micro-verifiable formal certificate for a [`MultiLocSpec`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "engine", rename_all = "snake_case")]
pub enum MultiLocCert {
    /// Per-location general polyhedral/affine invariant `I_loc(x)`.
    PerLocFarkasPolyhedron { per_loc_inv: Vec<ItsConjunction> },
    /// Per-location octagonal invariant (`±x_i ± x_j <= c`, `±x_i <= c`).
    PerLocOctagon {
        per_loc_bounds: Vec<Vec<ItsLinIneq>>,
    },
    /// Per-location exact modular residue-set invariant `(expr_loc(x)) mod modulus ∈ residues_loc`.
    PerLocModular {
        modulus: i64,
        per_loc_expr: Vec<ItsLinExpr>,
        per_loc_residues: Vec<Vec<i64>>,
    },
    /// Per-location 1-level or 2-level lexicographic linear ranking termination certificate,
    /// optionally supported by a per-location inductive invariant `per_loc_inv`.
    PerLocRanking {
        per_loc_rank: Vec<ItsLinExpr>,
        lower_bound: i64,
        #[serde(default)]
        per_loc_inv: Vec<ItsConjunction>,
        #[serde(default)]
        per_loc_rank2: Vec<ItsLinExpr>,
        #[serde(default)]
        lower_bound2: i64,
    },
    /// Acyclic / bounded-step termination certificate (no feasible path of length `max_steps + 1`).
    FinitePathTermination { max_steps: usize },
}

/// Verification verdict returned by [`verify_multiloc_its`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum MultiLocVerdict {
    Safe(MultiLocCert),
    Terminating(MultiLocCert),
    Counterexample {
        trace: Vec<(usize, Vec<i128>)>,
        rule_names: Vec<String>,
    },
    Unknown,
}

/// Full report returned by [`verify_multiloc_its`], optionally carrying SMT2 and Lean 4 proofs.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct MultiLocReport {
    pub verdict: MultiLocVerdict,
    pub smt2: Option<String>,
    pub lean4: Option<String>,
}

// ============================================================================
// Internal Exact CFG Graph Utilities (Tarjan SCC, DAG Potential, DAG Depth)
// ============================================================================

/// Compute Tarjan SCC ranks `scc_rank[loc]` on an explicit directed edge list in topological
/// order such that `scc_rank[u] == scc_rank[v]` iff `u` and `v` are in the same SCC, and
/// `scc_rank[v] < scc_rank[u]` for every cross-SCC edge `u -> v`.
pub(crate) fn compute_scc_ranks_on_edges(n: usize, edges: &[(usize, usize)]) -> Vec<usize> {
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    for &(u, v) in edges {
        if u < n && v < n && !adj[u].contains(&v) {
            adj[u].push(v);
        }
    }

    struct Tarjan<'a> {
        adj: &'a [Vec<usize>],
        index: usize,
        indices: Vec<Option<usize>>,
        lowlink: Vec<usize>,
        on_stack: Vec<bool>,
        stack: Vec<usize>,
        scc_count: usize,
        scc_rank: Vec<usize>,
    }

    impl Tarjan<'_> {
        fn strongconnect(&mut self, v: usize) {
            self.indices[v] = Some(self.index);
            self.lowlink[v] = self.index;
            self.index += 1;
            self.stack.push(v);
            self.on_stack[v] = true;

            for &w in &self.adj[v] {
                if self.indices[w].is_none() {
                    self.strongconnect(w);
                    if self.lowlink[w] < self.lowlink[v] {
                        self.lowlink[v] = self.lowlink[w];
                    }
                } else if self.on_stack[w] {
                    if let Some(wi) = self.indices[w] {
                        if wi < self.lowlink[v] {
                            self.lowlink[v] = wi;
                        }
                    }
                }
            }

            if Some(self.lowlink[v]) == self.indices[v] {
                let id = self.scc_count;
                self.scc_count += 1;
                while let Some(w) = self.stack.pop() {
                    self.on_stack[w] = false;
                    self.scc_rank[w] = id;
                    if w == v {
                        break;
                    }
                }
            }
        }
    }

    let mut st = Tarjan {
        adj: &adj,
        index: 0,
        indices: vec![None; n],
        lowlink: vec![0; n],
        on_stack: vec![false; n],
        stack: Vec::new(),
        scc_count: 0,
        scc_rank: vec![0; n],
    };
    for v in 0..n {
        if st.indices[v].is_none() {
            st.strongconnect(v);
        }
    }
    st.scc_rank
}

/// Compute Tarjan SCC ranks `scc_rank[loc]` for a [`MultiLocIts`].
pub(crate) fn compute_scc_ranks(its: &MultiLocIts) -> Vec<usize> {
    let edges: Vec<(usize, usize)> = its.rules.iter().map(|r| (r.from_loc, r.to_loc)).collect();
    compute_scc_ranks_on_edges(its.num_locs, &edges)
}

/// Compute a strict decreasing potential `phi[loc] ∈ 0..num_locs` on a directed edge list
/// such that `phi[v] < phi[u]` for every `(u, v) ∈ edges`, or `None` if `edges` has a cycle.
pub(crate) fn dag_potential(num_locs: usize, edges: &[(usize, usize)]) -> Option<Vec<usize>> {
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); num_locs];
    let mut indeg = vec![0usize; num_locs];
    for &(u, v) in edges {
        if u >= num_locs || v >= num_locs || u == v {
            return None;
        }
        if !adj[u].contains(&v) {
            adj[u].push(v);
            indeg[v] += 1;
        }
    }
    let mut queue: Vec<usize> = (0..num_locs).filter(|&v| indeg[v] == 0).collect();
    let mut order = Vec::with_capacity(num_locs);
    while let Some(u) = queue.pop() {
        order.push(u);
        for &v in &adj[u] {
            indeg[v] -= 1;
            if indeg[v] == 0 {
                queue.push(v);
            }
        }
    }
    if order.len() != num_locs {
        return None;
    }
    let mut phi = vec![0usize; num_locs];
    for (pos, &loc) in order.iter().enumerate() {
        phi[loc] = num_locs - 1 - pos;
    }
    Some(phi)
}

/// If the subgraph of `its` reachable from `init_loc` is acyclic (a DAG), compute per-location
/// longest remaining path length `depth[loc]` (so `depth[v] + 1 <= depth[u]` for every reachable
/// edge `u -> v` and `depth[init_loc]` is the longest syntactic path length from `init_loc`).
/// Returns `None` if a reachable cycle exists.
pub(crate) fn reachable_dag_depths(its: &MultiLocIts) -> Option<Vec<usize>> {
    let reach = its.reachable_locs();
    let mut edges: Vec<(usize, usize)> = Vec::new();
    for r in &its.rules {
        if reach[r.from_loc] {
            edges.push((r.from_loc, r.to_loc));
        }
    }
    let pot = dag_potential(its.num_locs, &edges)?;
    let mut locs: Vec<usize> = (0..its.num_locs).collect();
    // Process in increasing order of potential (sinks first).
    locs.sort_by_key(|&l| pot[l]);
    let mut depth = vec![0usize; its.num_locs];
    for u in locs {
        if !reach[u] {
            continue;
        }
        let mut best = 0usize;
        for r in &its.rules {
            if r.from_loc == u {
                best = best.max(depth[r.to_loc] + 1);
            }
        }
        depth[u] = best;
    }
    Some(depth)
}
