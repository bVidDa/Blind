//! Real Busy Beaver (`bbchallenge`) formal decider with 100% sound non-halting certificates
//! (`PeriodicCycler`, `TranslatedCycler`, and Closed Tape Language `CTL`) and standalone
//! Lean 4.37.0 kernel proofs directly over `tmStep` / `tmRun`.
//!
//! Strictly zero-float, zero-axiom, zero-sorry, zero-Mathlib, zero-`native_decide`.

pub mod ctl;
pub mod export_lean;
pub mod sim;

use serde::{Deserialize, Serialize};

pub use ctl::{decide_ctl, verify_ctl_certificate, CtlCertificate};
pub use export_lean::{export_ctl_lean4, export_periodic_lean4, export_translated_lean4};
pub use sim::{
    simulate_tm, verify_periodic_cycler, verify_translated_cycler, Dir, SimOutcome, Transition,
    TuringMachine, ZipperConfig,
};

/// Independently micro-verifiable proof certificate for a non-halting Turing machine.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "method", rename_all = "snake_case")]
pub enum BbNonHaltingProof {
    PeriodicCycler {
        preperiod: u64,
        period: u64,
    },
    TranslatedCycler {
        preperiod: u64,
        period: u64,
        shift: i64,
        checked_window: usize,
    },
    Ctl {
        certificate: CtlCertificate,
    },
}

/// Formal decision verdict returned by [`decide_bb_tm`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum BbVerdict {
    Halted {
        steps: u64,
        ones: u64,
    },
    NonHalting {
        proof: BbNonHaltingProof,
    },
    Unknown {
        steps_simulated: u64,
        reason: String,
    },
}

/// Canonical serde-serializable decision report for a `bbchallenge` Turing machine.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct BbDecision {
    pub canonical_spec: String,
    pub num_states: u8,
    pub num_symbols: u8,
    /// High-level status: `"halted"`, `"non_halting"`, or `"unknown"`.
    pub status: String,
    /// Fine-grained category: `"halted"`, `"periodic_cycler"`, `"translated_cycler"`, `"ctl"`, or `"unknown"`.
    pub category: String,
    pub verdict: BbVerdict,
    /// Standalone Lean 4.37.0 proof script (present when `emit_lean4 == true` and `status == "non_halting"`).
    pub lean4: Option<String>,
}

/// Parse a standard `bbchallenge` TM string, run exact simulation + sound cycle/CTL deciders,
/// and optionally emit a standalone Lean 4.37.0 proof directly over `tmStep`.
pub fn decide_bb_tm(tm_str: &str, max_steps: u64, emit_lean4: bool) -> Result<BbDecision, String> {
    let tm = TuringMachine::parse(tm_str)?;
    let canonical_spec = tm.canonical_spec();

    match simulate_tm(&tm, max_steps) {
        SimOutcome::Halted { steps, ones } => Ok(BbDecision {
            canonical_spec,
            num_states: tm.num_states,
            num_symbols: tm.num_symbols,
            status: "halted".to_owned(),
            category: "halted".to_owned(),
            verdict: BbVerdict::Halted { steps, ones },
            lean4: None,
        }),
        SimOutcome::PeriodicCycler { preperiod, period } => {
            let lean4 = if emit_lean4 {
                Some(export_periodic_lean4(&tm, preperiod, period)?)
            } else {
                None
            };
            Ok(BbDecision {
                canonical_spec,
                num_states: tm.num_states,
                num_symbols: tm.num_symbols,
                status: "non_halting".to_owned(),
                category: "periodic_cycler".to_owned(),
                verdict: BbVerdict::NonHalting {
                    proof: BbNonHaltingProof::PeriodicCycler { preperiod, period },
                },
                lean4,
            })
        }
        SimOutcome::TranslatedCycler {
            preperiod,
            period,
            shift,
            checked_window,
        } => {
            let lean4 = if emit_lean4 {
                Some(export_translated_lean4(&tm, preperiod, period, shift)?)
            } else {
                None
            };
            Ok(BbDecision {
                canonical_spec,
                num_states: tm.num_states,
                num_symbols: tm.num_symbols,
                status: "non_halting".to_owned(),
                category: "translated_cycler".to_owned(),
                verdict: BbVerdict::NonHalting {
                    proof: BbNonHaltingProof::TranslatedCycler {
                        preperiod,
                        period,
                        shift,
                        checked_window,
                    },
                },
                lean4,
            })
        }
        SimOutcome::Running { steps } => {
            if let Some(certificate) = decide_ctl(&tm, max_steps) {
                let lean4 = if emit_lean4 {
                    Some(export_ctl_lean4(&tm, &certificate)?)
                } else {
                    None
                };
                return Ok(BbDecision {
                    canonical_spec,
                    num_states: tm.num_states,
                    num_symbols: tm.num_symbols,
                    status: "non_halting".to_owned(),
                    category: "ctl".to_owned(),
                    verdict: BbVerdict::NonHalting {
                        proof: BbNonHaltingProof::Ctl { certificate },
                    },
                    lean4,
                });
            }
            Ok(BbDecision {
                canonical_spec,
                num_states: tm.num_states,
                num_symbols: tm.num_symbols,
                status: "unknown".to_owned(),
                category: "unknown".to_owned(),
                verdict: BbVerdict::Unknown {
                    steps_simulated: steps,
                    reason: format!(
                        "still running after {steps} steps; no periodic/translated cycle or CTL invariant found"
                    ),
                },
                lean4: None,
            })
        }
    }
}
