//! Standalone Zero-`axiom`, Zero-`sorry`, Zero-`native_decide`, Zero-Mathlib Lean 4.37.0
//! Proof Exporter for the `L1H1-D0` `|B| = 1` Decidability Dichotomy (`BlindL1H1D0Decidable`).
//!
//! Backed directly by the kernel-audited `lean/BlindTheory/Theorems/L1H1D0Decidable.lean`
//! module via `include_str!` (zero runtime I/O, strictly zero-float, `wasm32`-clean).

/// Emit the complete, standalone, zero-`axiom`, zero-`sorry`, zero-Mathlib Lean 4.37.0 module
/// `namespace BlindL1H1D0Decidable` certifying the `L1H1-D0` `|B| = 1` decidability theorem.
#[must_use]
pub fn export_lean4_l1h1_d0_decidable() -> String {
    LEAN4_L1H1_D0_DECIDABLE_MODULE.to_owned()
}

const LEAN4_L1H1_D0_DECIDABLE_MODULE: &str =
    include_str!("../../../../lean/BlindTheory/Theorems/L1H1D0Decidable.lean");
