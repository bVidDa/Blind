//! 100% Sound Closed Tape Language (CTL) Regular Invariant Decider & Independent Micro-Verifier.
//!
//! Represents a regular tape invariant as a pair of finite-state deterministic automata
//! `(left_dfa, right_dfa)` reading each half-tape from the blank outer end (`0^∞`) toward the head,
//! together with a closed set of allowed abstract configurations `(state, left_dfa_state, head, right_dfa_state)`.
//!
//! Soundness guarantee: `decide_ctl` ONLY returns a [`CtlCertificate`] after the independent
//! micro-verifier [`verify_ctl_certificate`] confirms:
//! 1. Blank-invariance: `left_dfa[0][0] == 0` and `right_dfa[0][0] == 0`.
//! 2. Initial blank configuration `(0, 0, 0, 0)` is in `allowed`.
//! 3. Inductive closure under EVERY transition (covering both empty `[]` and non-empty `b :: bs`
//!    pop branches on the left/right tape).
//! 4. No `(q, h)` present in `allowed` triggers a HALT transition.
//!
//! Strictly zero-float.

use std::collections::{BTreeSet, HashMap, VecDeque};

use serde::{Deserialize, Serialize};

use super::sim::{Dir, FastTape, TuringMachine};

/// Self-contained, independently micro-verifiable Closed Tape Language (CTL) certificate.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CtlCertificate {
    pub num_states: u8,
    pub num_symbols: u8,
    /// Block size / period parameter `b` (`1..=4`) or `0` for parity/general regular DFA.
    pub block_size: u8,
    /// Strategy description for diagnostics.
    pub strategy: String,
    /// Left half-tape DFA: `left_dfa[s][sym] = s'`, with `left_dfa[0][0] == 0`.
    pub left_dfa: Vec<Vec<u16>>,
    /// Right half-tape DFA: `right_dfa[s][sym] = s'`, with `right_dfa[0][0] == 0`.
    pub right_dfa: Vec<Vec<u16>>,
    /// Sorted, deduplicated allowed abstract tuples `(tm_state, left_state, head_sym, right_state)`.
    pub allowed: Vec<(u8, u16, u8, u16)>,
}

/// Independent micro-verifier for [`CtlCertificate`] directly against `tm.table`.
///
/// If this returns `true`, `tm` is mathematically guaranteed to NEVER halt from the blank tape.
#[must_use]
pub fn verify_ctl_certificate(tm: &TuringMachine, cert: &CtlCertificate) -> bool {
    if cert.num_states != tm.num_states || cert.num_symbols != tm.num_symbols {
        return false;
    }
    let q_n = tm.num_states;
    let k_n = tm.num_symbols;
    let k_usize = usize::from(k_n);

    if cert.left_dfa.is_empty() || cert.right_dfa.is_empty() {
        return false;
    }
    let nl = cert.left_dfa.len();
    let nr = cert.right_dfa.len();
    let Ok(nl_u16) = u16::try_from(nl) else {
        return false;
    };
    let Ok(nr_u16) = u16::try_from(nr) else {
        return false;
    };

    // Validate DFA tables and blank-invariance `delta[0][0] == 0`.
    for row in &cert.left_dfa {
        if row.len() != k_usize || row.iter().any(|&s| s >= nl_u16) {
            return false;
        }
    }
    for row in &cert.right_dfa {
        if row.len() != k_usize || row.iter().any(|&s| s >= nr_u16) {
            return false;
        }
    }
    if cert.left_dfa[0][0] != 0 || cert.right_dfa[0][0] != 0 {
        return false;
    }

    // Build fast membership table and validate bounds.
    let mut allowed_set: BTreeSet<(u8, u16, u8, u16)> = BTreeSet::new();
    for &(q, l, h, r) in &cert.allowed {
        if q >= q_n || l >= nl_u16 || h >= k_n || r >= nr_u16 {
            return false;
        }
        allowed_set.insert((q, l, h, r));
    }

    // 1. Initial blank configuration (state A=0, left=[], head=0, right=[]) must be allowed.
    if !allowed_set.contains(&(0, 0, 0, 0)) {
        return false;
    }

    // Precompute reverse transitions for O(1) predecessor lookup.
    let mut left_preds: Vec<Vec<(u16, u8)>> = vec![Vec::new(); nl];
    for (s, row) in cert.left_dfa.iter().enumerate() {
        let s_u16 = u16::try_from(s).unwrap_or(0);
        for (sym, &dst) in row.iter().enumerate() {
            left_preds[usize::from(dst)].push((s_u16, u8::try_from(sym).unwrap_or(0)));
        }
    }
    let mut right_preds: Vec<Vec<(u16, u8)>> = vec![Vec::new(); nr];
    for (s, row) in cert.right_dfa.iter().enumerate() {
        let s_u16 = u16::try_from(s).unwrap_or(0);
        for (sym, &dst) in row.iter().enumerate() {
            right_preds[usize::from(dst)].push((s_u16, u8::try_from(sym).unwrap_or(0)));
        }
    }

    // 2. Inductive closure & No-Halt for every abstract configuration in `allowed`.
    for &(q, l, h, r) in &allowed_set {
        let tr = tm.transition(q, h);
        let Some(ns) = tr.next_state else {
            return false;
        };
        let w = usize::from(tr.write);
        match tr.dir {
            Dir::Right => {
                let l_next = cert.left_dfa[usize::from(l)][w];
                // Branch 1: `c.right == []` (possible whenever `r == 0`).
                if r == 0 && !allowed_set.contains(&(ns, l_next, 0, 0)) {
                    return false;
                }
                // Branch 2: `c.right == b :: bs` with `right_dfa[evalR(bs)][b] == r`.
                for &(r_prev, b) in &right_preds[usize::from(r)] {
                    if !allowed_set.contains(&(ns, l_next, b, r_prev)) {
                        return false;
                    }
                }
            }
            Dir::Left => {
                let r_next = cert.right_dfa[usize::from(r)][w];
                // Branch 1: `c.left == []` (possible whenever `l == 0`).
                if l == 0 && !allowed_set.contains(&(ns, 0, 0, r_next)) {
                    return false;
                }
                // Branch 2: `c.left == b :: bs` with `left_dfa[evalL(bs)][b] == l`.
                for &(l_prev, b) in &left_preds[usize::from(l)] {
                    if !allowed_set.contains(&(ns, l_prev, b, r_next)) {
                        return false;
                    }
                }
            }
        }
    }

    true
}

/// Base regular DFA template over alphabet `0..K`, always satisfying `delta[0][0] == 0`.
#[derive(Clone, Debug)]
struct DfaTable {
    /// `delta[state][sym] = next_state`.
    delta: Vec<Vec<u16>>,
}

impl DfaTable {
    /// Build a `(p, b, k)` prefix + block-phase + suffix DFA:
    /// - State `0`: blank `0^∞` (`0 -> 0`).
    /// - Non-blank words of length `<= max(p, k)`: exact word state (with first symbol `!= 0`).
    /// - Longer words: state `(phase = (len - p) % b, last k symbols)`.
    fn modular_suffix(k_syms: u8, prefix_len: usize, block_size: usize, suffix_len: usize) -> Self {
        let k_usize = usize::from(k_syms);
        let b = block_size.max(1);

        #[derive(Clone, PartialEq, Eq, Hash)]
        enum Key {
            Blank,
            Exact(Vec<u8>),
            Mod { phase: usize, suf: Vec<u8> },
        }

        let mut id_map: HashMap<Key, u16> = HashMap::new();
        let mut keys: Vec<Key> = Vec::new();
        let mut delta: Vec<Vec<u16>> = Vec::new();

        let intern = |key: Key,
                      id_map: &mut HashMap<Key, u16>,
                      keys: &mut Vec<Key>,
                      delta: &mut Vec<Vec<u16>>|
         -> u16 {
            if let Some(&id) = id_map.get(&key) {
                return id;
            }
            let id = u16::try_from(keys.len()).expect("DFA state count fits u16");
            id_map.insert(key.clone(), id);
            keys.push(key);
            delta.push(vec![0; k_usize]);
            id
        };

        intern(Key::Blank, &mut id_map, &mut keys, &mut delta);

        let exact_cap = prefix_len.max(suffix_len);
        let mut idx = 0usize;
        while idx < keys.len() {
            let cur = keys[idx].clone();
            for sym in 0..k_syms {
                let next_key = match &cur {
                    Key::Blank => {
                        if sym == 0 {
                            Key::Blank
                        } else if exact_cap >= 1 {
                            Key::Exact(vec![sym])
                        } else {
                            Key::Mod {
                                phase: 1 % b,
                                suf: if suffix_len == 0 {
                                    Vec::new()
                                } else {
                                    vec![sym]
                                },
                            }
                        }
                    }
                    Key::Exact(w) => {
                        let mut nw = w.clone();
                        nw.push(sym);
                        if nw.len() <= exact_cap {
                            Key::Exact(nw)
                        } else {
                            let phase = (nw.len() - prefix_len) % b;
                            let suf = if suffix_len == 0 {
                                Vec::new()
                            } else {
                                nw[nw.len() - suffix_len..].to_vec()
                            };
                            Key::Mod { phase, suf }
                        }
                    }
                    Key::Mod { phase, suf } => {
                        let mut nsuf = suf.clone();
                        if suffix_len > 0 {
                            if nsuf.len() == suffix_len {
                                nsuf.remove(0);
                            }
                            nsuf.push(sym);
                        }
                        Key::Mod {
                            phase: (phase + 1) % b,
                            suf: nsuf,
                        }
                    }
                };
                let dst = intern(next_key, &mut id_map, &mut keys, &mut delta);
                delta[idx][usize::from(sym)] = dst;
            }
            idx += 1;
        }

        Self { delta }
    }

    /// Build a `(non_zero_count mod m, last_k)` parity/modular-weight DFA.
    fn nonzero_mod(k_syms: u8, modulus: usize, suffix_len: usize) -> Self {
        let k_usize = usize::from(k_syms);
        let m = modulus.max(1);

        #[derive(Clone, PartialEq, Eq, Hash)]
        enum Key {
            Blank,
            State { count_mod: usize, suf: Vec<u8> },
        }

        let mut id_map: HashMap<Key, u16> = HashMap::new();
        let mut keys: Vec<Key> = Vec::new();
        let mut delta: Vec<Vec<u16>> = Vec::new();

        let intern = |key: Key,
                      id_map: &mut HashMap<Key, u16>,
                      keys: &mut Vec<Key>,
                      delta: &mut Vec<Vec<u16>>|
         -> u16 {
            if let Some(&id) = id_map.get(&key) {
                return id;
            }
            let id = u16::try_from(keys.len()).expect("DFA state count fits u16");
            id_map.insert(key.clone(), id);
            keys.push(key);
            delta.push(vec![0; k_usize]);
            id
        };

        intern(Key::Blank, &mut id_map, &mut keys, &mut delta);

        let mut idx = 0usize;
        while idx < keys.len() {
            let cur = keys[idx].clone();
            for sym in 0..k_syms {
                let inc = usize::from(sym != 0);
                let next_key = match &cur {
                    Key::Blank => {
                        if sym == 0 {
                            Key::Blank
                        } else {
                            Key::State {
                                count_mod: 1 % m,
                                suf: if suffix_len == 0 {
                                    Vec::new()
                                } else {
                                    vec![sym]
                                },
                            }
                        }
                    }
                    Key::State { count_mod, suf } => {
                        let mut nsuf = suf.clone();
                        if suffix_len > 0 {
                            if nsuf.len() == suffix_len {
                                nsuf.remove(0);
                            }
                            nsuf.push(sym);
                        }
                        Key::State {
                            count_mod: (count_mod + inc) % m,
                            suf: nsuf,
                        }
                    }
                };
                let dst = intern(next_key, &mut id_map, &mut keys, &mut delta);
                delta[idx][usize::from(sym)] = dst;
            }
            idx += 1;
        }

        Self { delta }
    }
}

/// Trace-pruned DFA: redirects unobserved transitions to a dead `sink` state,
/// while preserving `base` so BFS can unprune individual transitions on demand.
struct PrunedDfa {
    base: Vec<Vec<u16>>,
    cur: Vec<Vec<u16>>,
    sink: u16,
}

impl PrunedDfa {
    fn from_trace(base: &DfaTable, words: &[Vec<u8>], k_syms: u8) -> Self {
        let n = base.delta.len();
        let k_usize = usize::from(k_syms);
        let sink = u16::try_from(n).expect("DFA states fit u16");

        let mut observed = vec![vec![false; k_usize]; n];
        observed[0][0] = true; // Blank-invariance is always preserved.
        for w in words {
            let mut s = 0usize;
            for &b in w {
                let bi = usize::from(b);
                observed[s][bi] = true;
                s = usize::from(base.delta[s][bi]);
            }
        }

        let mut cur = Vec::with_capacity(n + 1);
        for s in 0..n {
            let mut row = vec![sink; k_usize];
            for bi in 0..k_usize {
                if observed[s][bi] {
                    row[bi] = base.delta[s][bi];
                }
            }
            cur.push(row);
        }
        cur.push(vec![sink; k_usize]); // sink self-loops on all symbols

        Self {
            base: base.delta.clone(),
            cur,
            sink,
        }
    }

    fn unprune(&mut self, state: u16, sym: u8) -> bool {
        let s = usize::from(state);
        let bi = usize::from(sym);
        if s >= self.base.len() || self.cur[s][bi] != self.sink {
            return false;
        }
        self.cur[s][bi] = self.base[s][bi];
        true
    }
}

enum BfsOutcome {
    Closed(BTreeSet<(u8, u16, u8, u16)>),
    HitSinkLeft(u16, u8),
    HitSinkRight(u16, u8),
    Failed,
}

/// Run exact least-fixpoint BFS closure on `(left_dfa, right_dfa)` with strict node budget.
fn run_ctl_bfs(
    tm: &TuringMachine,
    left_dfa: &[Vec<u16>],
    right_dfa: &[Vec<u16>],
    left_sink: Option<u16>,
    right_sink: Option<u16>,
    node_budget: usize,
) -> BfsOutcome {
    let nl = left_dfa.len();
    let nr = right_dfa.len();

    let mut left_preds: Vec<Vec<(u16, u8)>> = vec![Vec::new(); nl];
    for (s, row) in left_dfa.iter().enumerate() {
        let s_u16 = u16::try_from(s).unwrap_or(0);
        if Some(s_u16) == left_sink {
            continue;
        }
        for (sym, &dst) in row.iter().enumerate() {
            if Some(dst) != left_sink {
                left_preds[usize::from(dst)].push((s_u16, u8::try_from(sym).unwrap_or(0)));
            }
        }
    }

    let mut right_preds: Vec<Vec<(u16, u8)>> = vec![Vec::new(); nr];
    for (s, row) in right_dfa.iter().enumerate() {
        let s_u16 = u16::try_from(s).unwrap_or(0);
        if Some(s_u16) == right_sink {
            continue;
        }
        for (sym, &dst) in row.iter().enumerate() {
            if Some(dst) != right_sink {
                right_preds[usize::from(dst)].push((s_u16, u8::try_from(sym).unwrap_or(0)));
            }
        }
    }

    let mut visited: BTreeSet<(u8, u16, u8, u16)> = BTreeSet::new();
    let mut queue: VecDeque<(u8, u16, u8, u16)> = VecDeque::new();
    visited.insert((0, 0, 0, 0));
    queue.push_back((0, 0, 0, 0));

    while let Some((q, l, h, r)) = queue.pop_front() {
        let tr = tm.transition(q, h);
        let Some(ns) = tr.next_state else {
            return BfsOutcome::Failed;
        };
        let w_u8 = tr.write;
        let w = usize::from(w_u8);

        match tr.dir {
            Dir::Right => {
                let l_next = left_dfa[usize::from(l)][w];
                if Some(l_next) == left_sink {
                    return BfsOutcome::HitSinkLeft(l, w_u8);
                }
                if r == 0 && visited.insert((ns, l_next, 0, 0)) {
                    if visited.len() > node_budget {
                        return BfsOutcome::Failed;
                    }
                    queue.push_back((ns, l_next, 0, 0));
                }
                for &(r_prev, b) in &right_preds[usize::from(r)] {
                    if visited.insert((ns, l_next, b, r_prev)) {
                        if visited.len() > node_budget {
                            return BfsOutcome::Failed;
                        }
                        queue.push_back((ns, l_next, b, r_prev));
                    }
                }
            }
            Dir::Left => {
                let r_next = right_dfa[usize::from(r)][w];
                if Some(r_next) == right_sink {
                    return BfsOutcome::HitSinkRight(r, w_u8);
                }
                if l == 0 && visited.insert((ns, 0, 0, r_next)) {
                    if visited.len() > node_budget {
                        return BfsOutcome::Failed;
                    }
                    queue.push_back((ns, 0, 0, r_next));
                }
                for &(l_prev, b) in &left_preds[usize::from(l)] {
                    if visited.insert((ns, l_prev, b, r_next)) {
                        if visited.len() > node_budget {
                            return BfsOutcome::Failed;
                        }
                        queue.push_back((ns, l_prev, b, r_next));
                    }
                }
            }
        }
    }

    BfsOutcome::Closed(visited)
}

/// Compact a verified DFA + allowed set to ONLY the DFA states actually used in `allowed`
/// (plus at most 1 dead sink state if any unused transition exists), keeping `0 -> 0`.
fn compact_and_build_cert(
    tm: &TuringMachine,
    block_size: u8,
    strategy: String,
    left_dfa: &[Vec<u16>],
    right_dfa: &[Vec<u16>],
    allowed: &BTreeSet<(u8, u16, u8, u16)>,
) -> Option<CtlCertificate> {
    let k_usize = usize::from(tm.num_symbols);

    let compact_side =
        |dfa: &[Vec<u16>], used: &BTreeSet<u16>| -> (Vec<Vec<u16>>, HashMap<u16, u16>) {
            let mut remap: HashMap<u16, u16> = HashMap::new();
            remap.insert(0, 0);
            let mut ordered: Vec<u16> = vec![0];
            for &s in used {
                if s != 0 {
                    let id = u16::try_from(ordered.len()).expect("compacted DFA fits u16");
                    remap.insert(s, id);
                    ordered.push(s);
                }
            }
            let mut needs_sink = false;
            for &old_s in &ordered {
                for &dst in &dfa[usize::from(old_s)] {
                    if !remap.contains_key(&dst) {
                        needs_sink = true;
                    }
                }
            }
            let sink_id = u16::try_from(ordered.len()).expect("sink fits u16");
            let mut out = Vec::with_capacity(ordered.len() + usize::from(needs_sink));
            for &old_s in &ordered {
                let row = dfa[usize::from(old_s)]
                    .iter()
                    .map(|dst| remap.get(dst).copied().unwrap_or(sink_id))
                    .collect();
                out.push(row);
            }
            if needs_sink {
                out.push(vec![sink_id; k_usize]);
            }
            (out, remap)
        };

    let mut used_l: BTreeSet<u16> = BTreeSet::new();
    let mut used_r: BTreeSet<u16> = BTreeSet::new();
    used_l.insert(0);
    used_r.insert(0);
    for &(_, l, _, r) in allowed {
        used_l.insert(l);
        used_r.insert(r);
    }

    let (c_left, map_l) = compact_side(left_dfa, &used_l);
    let (c_right, map_r) = compact_side(right_dfa, &used_r);

    let mut c_allowed: Vec<(u8, u16, u8, u16)> = allowed
        .iter()
        .map(|&(q, l, h, r)| (q, map_l[&l], h, map_r[&r]))
        .collect();
    c_allowed.sort_unstable();
    c_allowed.dedup();

    let cert = CtlCertificate {
        num_states: tm.num_states,
        num_symbols: tm.num_symbols,
        block_size,
        strategy,
        left_dfa: c_left,
        right_dfa: c_right,
        allowed: c_allowed,
    };

    // SOUNDNESS GATE: independent micro-verifier MUST accept!
    if verify_ctl_certificate(tm, &cert) {
        Some(cert)
    } else {
        None
    }
}

/// Try a candidate `(left_base, right_base)` pair, first unpruned (if small) and then trace-pruned
/// with on-demand unpruning.
#[allow(clippy::too_many_arguments)]
fn try_candidate_pair(
    tm: &TuringMachine,
    block_size: u8,
    strategy: &str,
    left_base: &DfaTable,
    right_base: &DfaTable,
    left_words: &[Vec<u8>],
    right_words: &[Vec<u8>],
    node_budget: usize,
) -> Option<CtlCertificate> {
    // 1. Direct unpruned closure if both DFAs are tiny.
    if left_base.delta.len() <= 8 && right_base.delta.len() <= 8 {
        if let BfsOutcome::Closed(allowed) = run_ctl_bfs(
            tm,
            &left_base.delta,
            &right_base.delta,
            None,
            None,
            node_budget,
        ) {
            if let Some(cert) = compact_and_build_cert(
                tm,
                block_size,
                strategy.to_owned(),
                &left_base.delta,
                &right_base.delta,
                &allowed,
            ) {
                return Some(cert);
            }
        }
    }

    // 2. Trace-pruned closure with bounded on-demand unpruning.
    let mut left_pruned = PrunedDfa::from_trace(left_base, left_words, tm.num_symbols);
    let mut right_pruned = PrunedDfa::from_trace(right_base, right_words, tm.num_symbols);

    for _ in 0..24 {
        match run_ctl_bfs(
            tm,
            &left_pruned.cur,
            &right_pruned.cur,
            Some(left_pruned.sink),
            Some(right_pruned.sink),
            node_budget,
        ) {
            BfsOutcome::Closed(allowed) => {
                if let Some(cert) = compact_and_build_cert(
                    tm,
                    block_size,
                    format!("{strategy}_pruned"),
                    &left_pruned.cur,
                    &right_pruned.cur,
                    &allowed,
                ) {
                    return Some(cert);
                }
                return None;
            }
            BfsOutcome::HitSinkLeft(s, sym) => {
                if !left_pruned.unprune(s, sym) {
                    return None;
                }
            }
            BfsOutcome::HitSinkRight(s, sym) => {
                if !right_pruned.unprune(s, sym) {
                    return None;
                }
            }
            BfsOutcome::Failed => return None,
        }
    }
    None
}

type TraceWords = (Vec<Vec<u8>>, Vec<Vec<u8>>);
type DfaSpec = (usize, usize, usize);

/// Collect concrete trimmed half-tapes from a short exact trace (returns `None` if TM halts).
fn collect_trace_words(tm: &TuringMachine, max_trace_steps: u64) -> Option<TraceWords> {
    const MAX_UNIQUE_WORDS: usize = 512;
    let steps = max_trace_steps.min(2_500);
    let mut tape = FastTape::new();
    let mut left_set: BTreeSet<Vec<u8>> = BTreeSet::new();
    let mut right_set: BTreeSet<Vec<u8>> = BTreeSet::new();
    left_set.insert(Vec::new());
    right_set.insert(Vec::new());

    for _ in 0..steps {
        if tape.step(tm) {
            return None;
        }
        if left_set.len() < MAX_UNIQUE_WORDS {
            left_set.insert(tape.trimmed_left_outer_to_head());
        }
        if right_set.len() < MAX_UNIQUE_WORDS {
            right_set.insert(tape.trimmed_right_outer_to_head());
        }
    }
    Some((
        left_set.into_iter().collect(),
        right_set.into_iter().collect(),
    ))
}

/// Attempt to prove `tm` never halts by synthesizing a micro-verified [`CtlCertificate`].
///
/// Tries block sizes `b = 1, 2, 3, 4` (with prefix caps `p = 0, 1, 2` and suffix memory `k = 0, 1, 2`),
/// nonzero-weight parity DFAs, and asymmetric combinations under strict node budgets (`< 10 ms`).
/// Returns `Some(cert)` ONLY when [`verify_ctl_certificate`] returns `true`.
#[must_use]
pub fn decide_ctl(tm: &TuringMachine, max_trace_steps: u64) -> Option<CtlCertificate> {
    let (left_words, right_words) = collect_trace_words(tm, max_trace_steps)?;
    let k_syms = tm.num_symbols;
    let node_budget = 2_500usize;

    // Candidate specifications `(block_size, prefix_len, suffix_len, label)`.
    // Ordered from smallest DFA to richer block-CTL DFAs (`b = 1, 2, 3, 4`).
    let symmetric_specs: &[(usize, usize, usize, &str)] = &[
        (1, 0, 0, "ctl_b1_p0_k0"),
        (1, 0, 1, "ctl_b1_p0_k1"),
        (1, 1, 1, "ctl_b1_p1_k1"),
        (2, 0, 0, "ctl_b2_p0_k0"),
        (2, 0, 1, "ctl_b2_p0_k1"),
        (2, 1, 1, "ctl_b2_p1_k1"),
        (1, 0, 2, "ctl_b1_p0_k2"),
        (2, 2, 1, "ctl_b2_p2_k1"),
        (3, 0, 1, "ctl_b3_p0_k1"),
        (3, 1, 1, "ctl_b3_p1_k1"),
        (2, 0, 2, "ctl_b2_p0_k2"),
        (2, 1, 2, "ctl_b2_p1_k2"),
        (4, 0, 1, "ctl_b4_p0_k1"),
        (4, 1, 1, "ctl_b4_p1_k1"),
        (1, 0, 3, "ctl_b1_p0_k3"),
        (3, 0, 2, "ctl_b3_p0_k2"),
        (3, 1, 2, "ctl_b3_p1_k2"),
        (2, 2, 2, "ctl_b2_p2_k2"),
        (4, 0, 2, "ctl_b4_p0_k2"),
        (4, 1, 2, "ctl_b4_p1_k2"),
    ];

    for &(b, p, k, label) in symmetric_specs {
        // Guard state explosion for multi-symbol (3x3+) TMs.
        if k_syms > 2 && (k >= 2 || p >= 2 || b >= 4) {
            continue;
        }
        let dfa = DfaTable::modular_suffix(k_syms, p, b, k);
        if dfa.delta.len() > 24 {
            continue;
        }
        let b_u8 = u8::try_from(b).unwrap_or(1);
        if let Some(cert) = try_candidate_pair(
            tm,
            b_u8,
            label,
            &dfa,
            &dfa,
            &left_words,
            &right_words,
            node_budget,
        ) {
            return Some(cert);
        }
    }

    // Non-zero count parity/modular DFAs (`m = 2, 3`, `k = 0, 1`).
    for &(m, k, label) in &[
        (2usize, 0usize, "ctl_nzmod2_k0"),
        (2, 1, "ctl_nzmod2_k1"),
        (3, 0, "ctl_nzmod3_k0"),
        (3, 1, "ctl_nzmod3_k1"),
    ] {
        let dfa = DfaTable::nonzero_mod(k_syms, m, k);
        if dfa.delta.len() > 20 {
            continue;
        }
        if let Some(cert) = try_candidate_pair(
            tm,
            0,
            label,
            &dfa,
            &dfa,
            &left_words,
            &right_words,
            node_budget,
        ) {
            return Some(cert);
        }
    }

    // Asymmetric pairs (e.g., bouncer with block period b1 on left and b2 on right).
    if k_syms == 2 {
        let asym_pairs: &[(DfaSpec, DfaSpec, &str)] = &[
            ((2, 1, 1), (1, 0, 2), "ctl_asym_211_102"),
            ((1, 0, 2), (2, 1, 1), "ctl_asym_102_211"),
            ((3, 1, 1), (2, 1, 1), "ctl_asym_311_211"),
            ((2, 1, 1), (3, 1, 1), "ctl_asym_211_311"),
            ((4, 1, 1), (2, 1, 1), "ctl_asym_411_211"),
            ((2, 1, 1), (4, 1, 1), "ctl_asym_211_411"),
            ((3, 0, 2), (2, 0, 1), "ctl_asym_302_201"),
            ((2, 0, 1), (3, 0, 2), "ctl_asym_201_302"),
        ];
        for &((b1, p1, k1), (b2, p2, k2), label) in asym_pairs {
            let dl = DfaTable::modular_suffix(k_syms, p1, b1, k1);
            let dr = DfaTable::modular_suffix(k_syms, p2, b2, k2);
            let b_u8 = u8::try_from(b1.max(b2)).unwrap_or(2);
            if let Some(cert) = try_candidate_pair(
                tm,
                b_u8,
                label,
                &dl,
                &dr,
                &left_words,
                &right_words,
                node_budget,
            ) {
                return Some(cert);
            }
        }
    }

    None
}
