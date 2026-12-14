//! Independent, self-contained `SMT-LIB2` (`(set-logic LIA)`) formal proof exporter for `Blind`.
//!
//! Supports BOTH:
//! - Flat L0/D0 programs (`export_smt2_theorem` in [`flat`]) across all 12+ non-termination axioms
//!   and semigroup growth witnesses.
//! - Hierarchical `depth >= 1` `CALL` regions (`export_smt2_region_theorem` in [`hier`]) across
//!   `NoReachableConsumer`, `PeriodicOrbit`, and `RecurrentGuardLock`.

pub(crate) mod common;
mod flat;
mod hier;
mod hier_its;
mod hier_multiloc;

pub use flat::export_smt2_theorem;
pub(crate) use flat::{emit_inductive_smt2_module, SmtInvariantSpec};
pub use hier::export_smt2_region_theorem;
