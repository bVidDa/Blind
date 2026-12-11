//! Native Petri net (`.pnml`) & biochemical CRN (`.sbml`) lowering to canonical role-disjoint
//! TIPL `L0` programs (`lower_petri_net_to_tipl`).
//!
//! Compiles arbitrary Petri transitions with exact single-firing round-robin semantics:
//! - Read-arcs / catalysts (`p` in both inputs and outputs with weight 1) via guard + constant-1 ping-pong.
//! - High-stoichiometry reactants (`k * p -> out`, `k >= 2`) & multi-reactant transitions via
//!   atomic sequential extraction with exact rollback when any reactant is insufficient.
//! - Zero-reactant inflows (`empty -> out`) and arbitrary output multiplicities (`-> k * q`).

use blind_bigint::Nat;
use blind_codec::{decode, encode, Limits, Node, Row};
use serde::{Deserialize, Serialize};
use smallvec::SmallVec;
use std::collections::{BTreeMap, HashMap};

const MAX_TRANSITION_TOKENS: u64 = 64;

/// A single Petri net transition / biochemical reaction.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PetriTransition {
    pub name: String,
    pub inputs: Vec<(String, u64)>,
    pub outputs: Vec<(String, u64)>,
}

/// Canonical TIPL `L0` lowering of a Petri net / SBML reaction network.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct LoweredPetri {
    pub pid: String,
    pub width: usize,
    pub ops_count: usize,
    pub initial: Vec<String>,
    pub place_to_var: BTreeMap<String, usize>,
    pub ops: Vec<(Vec<u32>, Vec<u32>, Vec<u32>)>,
}

struct AuxPool {
    next_var: u32,
    raw_init: Vec<Nat>,
    c_a: Option<u32>,
    t1: Option<u32>,
    t2: Option<u32>,
    t3: Option<u32>,
}

impl AuxPool {
    fn new(raw_init: Vec<Nat>) -> Self {
        Self {
            next_var: raw_init.len() as u32,
            raw_init,
            c_a: None,
            t1: None,
            t2: None,
            t3: None,
        }
    }
    fn alloc(&mut self, slot: &mut Option<u32>, init: u64) -> u32 {
        if let Some(v) = *slot {
            return v;
        }
        let v = self.next_var;
        self.next_var += 1;
        self.raw_init.push(Nat::from_u64(init));
        *slot = Some(v);
        v
    }
    fn ca(&mut self) -> u32 {
        let mut s = self.c_a;
        let v = self.alloc(&mut s, 1);
        self.c_a = s;
        v
    }
    fn t1(&mut self) -> u32 {
        let mut s = self.t1;
        let v = self.alloc(&mut s, 0);
        self.t1 = s;
        v
    }
    fn t2(&mut self) -> u32 {
        let mut s = self.t2;
        let v = self.alloc(&mut s, 0);
        self.t2 = s;
        v
    }
    fn t3(&mut self) -> u32 {
        let mut s = self.t3;
        let v = self.alloc(&mut s, 0);
        self.t3 = s;
        v
    }
}

fn push_row(ops: &mut Vec<Row>, srcs: &[u32], guards: &[u32], tgts: &[u32]) -> Result<(), String> {
    let row = Row::new(
        SmallVec::<[u32; 2]>::from_slice(srcs),
        SmallVec::<[u32; 2]>::from_slice(guards),
        SmallVec::<[u32; 2]>::from_slice(tgts),
    );
    row.validate_disjoint()
        .map_err(|e| format!("internal lowering role clash: {e}"))?;
    ops.push(row);
    Ok(())
}

/// Fan out a binary fire-token `start_tok in {0, 1}` into `restore_ca` (optional) and every token
/// in `out_tokens` (including duplicates), using only `start_tok` and one alternate aux register.
fn emit_fanout(
    ops: &mut Vec<Row>,
    pool: &mut AuxPool,
    start_tok: u32,
    alt_kind: u8,
    restore_ca: Option<u32>,
    out_tokens: &[u32],
) -> Result<(), String> {
    let mut rem: Vec<u32> = Vec::with_capacity(out_tokens.len() + 1);
    if let Some(ca) = restore_ca {
        rem.push(ca);
    }
    rem.extend_from_slice(out_tokens);
    if rem.is_empty() {
        return push_row(ops, &[start_tok], &[], &[]);
    }
    let (mut cur, mut alt_opt) = (start_tok, None);
    loop {
        if rem.len() == 1 {
            return push_row(ops, &[cur], &[], &[rem[0]]);
        }
        if rem.len() == 2 && rem[0] != rem[1] {
            return push_row(ops, &[cur], &[], &[rem[0], rem[1]]);
        }
        let alt = alt_opt.unwrap_or_else(|| if alt_kind == 2 { pool.t2() } else { pool.t3() });
        let t0 = rem.remove(0);
        push_row(ops, &[cur], &[], &[alt, t0])?;
        alt_opt = Some(cur);
        cur = alt;
    }
}

fn aggregate_arc_map(
    arcs: &[(String, u64)],
    place_idx: &HashMap<String, u32>,
    tr_name: &str,
) -> Result<BTreeMap<u32, u64>, String> {
    let (mut map, mut total) = (BTreeMap::new(), 0u64);
    for (p, w) in arcs {
        let &pid = place_idx
            .get(p)
            .ok_or_else(|| format!("transition '{tr_name}' references unknown place '{p}'"))?;
        if *w == 0 {
            continue;
        }
        total = total.checked_add(*w).filter(|&t| t <= MAX_TRANSITION_TOKENS)
            .ok_or_else(|| format!("transition '{tr_name}' exceeds max token stoichiometry ({MAX_TRANSITION_TOKENS})"))?;
        *map.entry(pid).or_insert(0) += *w;
    }
    Ok(map)
}

fn finish_multi_extract(
    ops: &mut Vec<Row>,
    pool: &mut AuxPool,
    ca: u32,
    t1: u32,
    consumed: &[u32],
    out_tokens: &[u32],
) -> Result<(), String> {
    let t2 = pool.t2();
    for i in 1..consumed.len() {
        let pi = consumed[i];
        push_row(ops, &[t1], &[pi], &[t2])?;
        emit_fanout(ops, pool, t1, 3, Some(ca), &consumed[0..i])?;
        push_row(ops, &[pi, t2], &[], &[t1])?;
    }
    emit_fanout(ops, pool, t1, 3, Some(ca), out_tokens)
}

fn lower_transition(
    ops: &mut Vec<Row>,
    pool: &mut AuxPool,
    guards: &[u32],
    consumed: &[u32],
    out_tokens: &[u32],
) -> Result<(), String> {
    if consumed.is_empty() && out_tokens.is_empty() {
        return Ok(());
    }
    let (ca, t1) = (pool.ca(), pool.t1());

    // Multi-guard (> 2 read-arcs): chain guards 2 at a time into a single binary token.
    if guards.len() > 2 {
        let t2 = pool.t2();
        push_row(ops, &[ca], &guards[0..2], &[t1])?;
        let (mut live, mut other) = (t1, t2);
        for chunk in guards[2..].chunks(2) {
            push_row(ops, &[live], chunk, &[other])?;
            push_row(ops, &[live], &[], &[ca])?;
            core::mem::swap(&mut live, &mut other);
        }
        if consumed.is_empty() {
            return emit_fanout(ops, pool, live, 3, Some(ca), out_tokens);
        }
        push_row(ops, &[consumed[0], live], &[], &[other])?;
        push_row(ops, &[live], &[], &[ca])?;
        if consumed.len() == 1 {
            return emit_fanout(ops, pool, other, 3, Some(ca), out_tokens);
        }
        if other != t1 {
            push_row(ops, &[other], &[], &[t1])?;
        }
        return finish_multi_extract(ops, pool, ca, t1, consumed, out_tokens);
    }

    // Case 0: 0-reactant inflow or pure read-arc(s) (guards.len() <= 2).
    if consumed.is_empty() {
        if out_tokens.len() == 1 && !guards.contains(&out_tokens[0]) {
            push_row(ops, &[ca], guards, &[t1, out_tokens[0]])?;
            return push_row(ops, &[t1], &[], &[ca]);
        }
        push_row(ops, &[ca], guards, &[t1])?;
        return emit_fanout(ops, pool, t1, 2, Some(ca), out_tokens);
    }

    // Case 1: single consumed token `p` with weight 1 (guards.len() <= 2).
    if consumed.len() == 1 {
        let p = consumed[0];
        if out_tokens.is_empty() {
            push_row(ops, &[p, ca], guards, &[t1])?;
            return push_row(ops, &[t1], &[], &[ca]);
        }
        if out_tokens.len() == 1 && out_tokens[0] != p && !guards.contains(&out_tokens[0]) {
            push_row(ops, &[p, ca], guards, &[t1])?;
            return push_row(ops, &[t1], &[], &[ca, out_tokens[0]]);
        }
        if out_tokens.len() == 2
            && out_tokens[0] == out_tokens[1]
            && out_tokens[0] != p
            && !guards.contains(&out_tokens[0])
        {
            push_row(ops, &[p, ca], guards, &[t1, out_tokens[0]])?;
            return push_row(ops, &[t1], &[], &[ca, out_tokens[0]]);
        }
        push_row(ops, &[p, ca], guards, &[t1])?;
        return emit_fanout(ops, pool, t1, 2, Some(ca), out_tokens);
    }

    // Case 2 fast path: K == 2 (`2*p -> out` or `p0 + p1 -> out`) with 0..=2 distinct targets != p1.
    if consumed.len() == 2
        && out_tokens.len() <= 2
        && (out_tokens.len() < 2 || out_tokens[0] != out_tokens[1])
        && !out_tokens.contains(&consumed[1])
    {
        let ((p0, p1), t2) = ((consumed[0], consumed[1]), pool.t2());
        push_row(ops, &[p0, ca], guards, &[t1])?;
        push_row(ops, &[t1], &[p1], &[t2, ca])?;
        push_row(ops, &[t1], &[], &[p0, ca])?;
        return push_row(ops, &[p1, t2], &[], out_tokens);
    }

    // Case 2 general: K >= 2 sequential extraction with exact rollback of `consumed[0..i]`.
    push_row(ops, &[consumed[0], ca], guards, &[t1])?;
    finish_multi_extract(ops, pool, ca, t1, consumed, out_tokens)
}

/// Lower a Petri net / SBML reaction network into a canonical, role-disjoint TIPL `L0` program
/// with exact single-firing round-robin semantics and canonical encoded `pid`.
pub fn lower_petri_net_to_tipl(
    places: &[(String, Nat)],
    transitions: &[PetriTransition],
) -> Result<LoweredPetri, String> {
    if places.is_empty() {
        return Err("petri net must have at least one place".into());
    }
    if transitions.is_empty() {
        return Err("petri net must have at least one transition".into());
    }
    let mut place_idx: HashMap<String, u32> = HashMap::with_capacity(places.len());
    let mut raw_init: Vec<Nat> = Vec::with_capacity(places.len() + 4);
    for (name, mark) in places {
        if name.is_empty() {
            return Err("place name must be non-empty".into());
        }
        let id = raw_init.len() as u32;
        if place_idx.insert(name.clone(), id).is_some() {
            return Err(format!("duplicate place name '{name}'"));
        }
        raw_init.push(mark.clone());
    }

    let (mut pool, mut rows) = (AuxPool::new(raw_init), Vec::new());
    for tr in transitions {
        let pre = aggregate_arc_map(&tr.inputs, &place_idx, &tr.name)?;
        let post = aggregate_arc_map(&tr.outputs, &place_idx, &tr.name)?;
        let (mut guards, mut consumed, mut out_tokens) = (Vec::new(), Vec::new(), Vec::new());
        for (&p, &w_pre) in &pre {
            let w_post = post.get(&p).copied().unwrap_or(0);
            if w_pre == 1 && w_post >= 1 {
                guards.push(p);
                for _ in 0..(w_post - 1) {
                    out_tokens.push(p);
                }
            } else {
                for _ in 0..w_pre {
                    consumed.push(p);
                }
                for _ in 0..w_post {
                    out_tokens.push(p);
                }
            }
        }
        for (&p, &w_post) in &post {
            if !pre.contains_key(&p) {
                for _ in 0..w_post {
                    out_tokens.push(p);
                }
            }
        }
        lower_transition(&mut rows, &mut pool, &guards, &consumed, &out_tokens)?;
    }
    if rows.is_empty() {
        return Err("petri net produced zero active TIPL operations".into());
    }

    let nodes: Vec<Node> = rows.into_iter().map(Node::Ordinary).collect();
    let lim = Limits::l0();
    let (pid, order) = encode(&nodes, &lim).map_err(|e| format!("encode error: {e}"))?;
    let canon_nodes = decode(&pid, &lim, None).map_err(|e| format!("decode error: {e}"))?;
    let width = order.len();
    let (mut initial, mut orig_to_canon) =
        (Vec::with_capacity(width), HashMap::with_capacity(width));
    for (ci, &ov) in order.iter().enumerate() {
        orig_to_canon.insert(ov, ci);
        initial.push(
            pool.raw_init
                .get(ov as usize)
                .cloned()
                .unwrap_or(Nat::ZERO)
                .to_decimal_string(),
        );
    }
    let mut place_to_var = BTreeMap::new();
    for (name, _) in places {
        if let Some(&ci) = place_idx.get(name).and_then(|o| orig_to_canon.get(o)) {
            place_to_var.insert(name.clone(), ci);
        }
    }
    let ops: Vec<(Vec<u32>, Vec<u32>, Vec<u32>)> = canon_nodes
        .into_iter()
        .map(|n| match n {
            Node::Ordinary(r) => (r.sources.to_vec(), r.guards.to_vec(), r.targets.to_vec()),
            Node::Call { .. } => unreachable!("L0 program has no Call nodes"),
        })
        .collect();
    let ops_count = ops.len();
    Ok(LoweredPetri {
        pid: pid.to_decimal_string(),
        width,
        ops_count,
        initial,
        place_to_var,
        ops,
    })
}
