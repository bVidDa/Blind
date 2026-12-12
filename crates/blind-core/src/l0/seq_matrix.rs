//! Short-lived compilation state for related sequences. Never shared across batches.
use super::seq_synth::{SeqSynthMethod, SynthesizedSequenceProgram};
use crate::d0::{synthesize_matrix_dag, NatMatrix};
use crate::literal::{check_state_budget, step_ops_nat, step_region_literal};
use blind_bigint::{BitBudget, Nat};
use blind_codec::{decode, Limits};
use blind_ir::{lower_tree, RegionIr};
use std::sync::Arc;

const SLOTS: usize = 4;
const MAX_BYTES: usize = 8192;

pub(super) struct MatrixCompiler {
    max_ops: Option<usize>,
    cap: usize,
    entries: Vec<Entry>,
    payload: usize,
}

struct Entry {
    matrix: NatMatrix,
    program: Template,
    bytes: usize,
}

pub(super) struct Template {
    pub(super) pid: String,
    pub(super) ir: Arc<RegionIr>,
    pub(super) indexmap: Vec<u32>,
    pub(super) ops: usize,
}

impl Template {
    pub(super) fn compile(matrix: &NatMatrix, max_ops: Option<usize>) -> Option<Self> {
        let syn = synthesize_matrix_dag(matrix, max_ops).ok()?;
        let ir = lower_tree(&decode(&syn.pid, &Limits::d0(), None).ok()?).ok()?;
        Some(Self {
            pid: syn.pid.to_decimal_string(),
            ir,
            indexmap: syn.indexmap,
            ops: syn.ops.len(),
        })
    }

    // Only flat, linear D0 code. Matching each column and resetting all auxiliary
    // coordinates proves the transition for arbitrary natural principal inputs.
    fn certifies(&self, m: &NatMatrix) -> bool {
        let Some(ops) = self.ir.flat_ops() else {
            return false;
        };
        if self.ir.has_guards
            || self.ir.has_deltas
            || ops.len() != self.ops
            || m.rows != m.cols
            || self.indexmap.len() != m.rows
            || self
                .indexmap
                .iter()
                .enumerate()
                .any(|(i, &v)| v as usize >= self.ir.width || self.indexmap[..i].contains(&v))
        {
            return false;
        }
        let mut state = vec![Nat::ZERO; self.ir.width];
        for (j, &input) in self.indexmap.iter().enumerate() {
            state[input as usize] = Nat::ONE;
            step_ops_nat(ops, &mut state);
            for (i, &v) in self.indexmap.iter().enumerate() {
                if &state[v as usize] != m.get(i, j) {
                    return false;
                }
                state[v as usize] = Nat::ZERO;
            }
            if state.iter().any(|x| !x.is_zero()) {
                return false;
            }
        }
        true
    }

    fn verify(&self, init: &[Nat], out: usize, seq: &[Nat]) -> Option<(Vec<String>, usize)> {
        let mut state = vec![Nat::ZERO; self.ir.width];
        for (i, val) in init.iter().enumerate() {
            *state.get_mut(*self.indexmap.get(i)? as usize)? = val.clone();
        }
        let output = *self.indexmap.get(out)? as usize;
        if state.get(output)? != seq.first()? {
            return None;
        }
        let budget = BitBudget::default();
        check_state_budget(&state, &budget).ok()?;
        let initial = state.iter().map(Nat::to_decimal_string).collect();
        for expected in &seq[1..] {
            step_region_literal(&self.ir, &mut state, &budget).ok()?;
            if &state[output] != expected {
                return None;
            }
        }
        Some((initial, output))
    }
}

impl MatrixCompiler {
    pub(super) fn new(max_ops: Option<usize>, cap: usize) -> Self {
        Self {
            max_ops,
            cap: cap.min(MAX_BYTES),
            entries: Vec::new(),
            payload: 0,
        }
    }

    pub(super) fn max_ops(&self) -> Option<usize> {
        self.max_ops
    }

    fn remove(&mut self, pos: usize) {
        self.payload -= self.entries.swap_remove(pos).bytes;
    }

    fn remember(&mut self, m: &NatMatrix, program: Template) {
        if m.rows > 6 || m.data.iter().any(|v| !matches!(v, Nat::Small(_))) {
            return;
        }
        // Charge the full reserved vector, all owned buffers, and the Arc counters.
        let bytes = m.data.len() * size_of::<Nat>()
            + program.pid.capacity()
            + program.indexmap.capacity() * size_of::<u32>()
            + program.ir.approx_bytes()
            + 2 * size_of::<usize>();
        let base = size_of::<Self>() + SLOTS * size_of::<Entry>();
        if base + bytes > self.cap || !program.certifies(m) {
            return;
        }
        if self.entries.is_empty() {
            self.entries.reserve_exact(SLOTS);
        }
        while self.entries.len() >= SLOTS || base + self.payload + bytes > self.cap {
            self.remove(m.hash.0[0] as usize % self.entries.len());
        }
        self.entries.push(Entry {
            matrix: m.clone(),
            program,
            bytes,
        });
        self.payload += bytes;
    }

    pub(super) fn compile_and_verify(
        &mut self,
        mat: &NatMatrix,
        init: &[Nat],
        out: usize,
        seq: &[Nat],
        method: SeqSynthMethod,
        recurrence_coeffs: Option<Vec<String>>,
    ) -> Option<SynthesizedSequenceProgram> {
        let finish =
            |pid, width, ops_count, (initial_state, output_var)| SynthesizedSequenceProgram {
                pid,
                width,
                ops_count,
                output_var,
                initial_state,
                recurrence_coeffs,
                method,
                verified_prefix_len: seq.len(),
                limits_mode: "d0".to_string(),
                depth: 0,
            };
        // max_ops is fixed for this compiler's lifetime. Order is checked by inference.
        if let Some(pos) = self
            .entries
            .iter()
            .position(|e| e.matrix.hash == mat.hash && &e.matrix == mat)
        {
            let program = &self.entries[pos].program;
            if let Some(verified) = program.verify(init, out, seq) {
                return Some(finish(
                    program.pid.clone(),
                    program.ir.width,
                    program.ops,
                    verified,
                ));
            }
            self.remove(pos);
        }
        let program = Template::compile(mat, self.max_ops)?;
        let verified = program.verify(init, out, seq)?;
        let (width, ops) = (program.ir.width, program.ops);
        let pid = if self.cap == 0 {
            program.pid
        } else {
            let pid = program.pid.clone();
            self.remember(mat, program);
            pid
        };
        Some(finish(pid, width, ops, verified))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn recurrence(k: u64) -> NatMatrix {
        NatMatrix::from_dense(2, 2, vec![Nat::ZERO, Nat::ONE, Nat::ONE, Nat::from_u64(k)])
    }

    fn synth(c: &mut MatrixCompiler, m: &NatMatrix, k: u64) -> Option<SynthesizedSequenceProgram> {
        c.compile_and_verify(
            m,
            &[Nat::ONE, Nat::ONE],
            0,
            &[Nat::ONE, Nat::ONE, Nat::from_u64(k + 1)],
            SeqSynthMethod::CompanionDag { order: 2 },
            None,
        )
    }

    #[test]
    fn exact_key_and_revalidation_after_a_bad_hit() {
        let mut c = MatrixCompiler::new(None, MAX_BYTES);
        let fib = recurrence(1);
        let first = synth(&mut c, &fib, 1).unwrap();
        assert_eq!(c.entries.len(), 1);
        let mut other = recurrence(2);
        other.hash = fib.hash;
        assert!(!c.entries[0].program.certifies(&other));
        assert_ne!(synth(&mut c, &other, 2).unwrap().pid, first.pid);
        assert_eq!(c.entries.len(), 2);
        // Force a failed hit. The ordinary compiler must replace it.
        c.entries[0].program.indexmap.clear();
        assert_eq!(synth(&mut c, &fib, 1).unwrap(), first);
        assert!(c.entries.iter().all(|e| e.program.certifies(&e.matrix)));
        assert!(synth(&mut c, &fib, 2).is_none());
        assert_eq!(c.entries.len(), 1);
    }

    #[test]
    fn bounded_storage_across_evictions() {
        for cap in [0, 1, 1024, 2048, MAX_BYTES, usize::MAX] {
            let mut c = MatrixCompiler::new(None, cap);
            for k in 1..=9 {
                let m = recurrence(k);
                let result = synth(&mut c, &m, k).unwrap();
                assert_eq!(synth(&mut c, &m, k).unwrap(), result);
                assert!(c.entries.len() <= SLOTS);
                if c.entries.capacity() != 0 {
                    let bytes = size_of::<MatrixCompiler>()
                        + c.entries.capacity() * size_of::<Entry>()
                        + c.entries.iter().map(|e| e.bytes).sum::<usize>();
                    assert!(bytes <= cap.min(MAX_BYTES));
                }
            }
            if cap >= MAX_BYTES {
                assert_eq!(c.entries.len(), SLOTS);
            }
        }
        let mut limited = MatrixCompiler::new(Some(1), MAX_BYTES);
        assert!(synth(&mut limited, &recurrence(1), 1).is_none());
        assert!(limited.entries.is_empty());
    }
}
