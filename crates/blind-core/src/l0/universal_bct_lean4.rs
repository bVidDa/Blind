//! Standalone Zero-`axiom`, Zero-`sorry`, Zero-Mathlib Lean 4.37.0 Proof Exporters for:
//! 1. `export_lean4_universal_bct_soundness()`: Exact inductive step-by-step Bitwise Cyclic Tag
//!    (BCT) simulation soundness proof for the 340-bit `L0` (`347`-bit Canonical), 24-op, 12-var,
//!    8-delta, 29-guard Universal BCT `L0` Machine (`lean/BlindTheory/Theorems/UniversalBct340.lean`).
//! 2. `export_lean4_one_op_l0_bound()`: Exact theorem proving every 1-op `L0` program is
//!    idempotent (`stepOp op (stepOp op s) = stepOp op s`) and stabilizes in `<= 1` pass,
//!    establishing the strict `k >= 2` op lower bound for universal `L0`
//!    (`lean/BlindTheory/Theorems/OneOpBound.lean`).
//!
//! Backed directly by kernel-audited `.lean` modules via `include_str!` (`wasm32`-clean).

const UNIVERSAL_BCT_340_LEAN: &str =
    include_str!("../../../../lean/BlindTheory/Theorems/UniversalBct340.lean");
const ONE_OP_L0_BOUND_LEAN: &str =
    include_str!("../../../../lean/BlindTheory/Theorems/OneOpBound.lean");

/// Export a standalone, zero-`axiom`, zero-`sorry`, zero-Mathlib Lean 4.37.0 soundness proof
/// verifying step-by-step Bitwise Cyclic Tag (BCT) simulation by the 340-bit, 24-op, 12-var
/// Guarded Native BCT Universal `L0` Machine.
pub fn export_lean4_universal_bct_soundness() -> Result<String, String> {
    Ok(UNIVERSAL_BCT_340_LEAN.to_owned())
}

/// Export a standalone, zero-`axiom`, zero-`sorry`, zero-Mathlib Lean 4.37.0 proof establishing
/// that every single-instruction (`k = 1`) `L0` TIPL program is idempotent
/// (`∀ (w : Nat) (op : L0Op w) (s : State w), stepOp op (stepOp op s) = stepOp op s`) and
/// stabilizes in `<= 1` pass, proving universal `L0` strictly requires `k >= 2` instructions.
#[must_use]
pub fn export_lean4_one_op_l0_bound() -> String {
    ONE_OP_L0_BOUND_LEAN.to_owned()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exported_lean4_proofs_have_zero_axioms_and_zero_sorry() {
        let bct_lean = export_lean4_universal_bct_soundness().unwrap();
        assert!(!bct_lean.contains("axiom "));
        assert!(!bct_lean.contains("sorry"));
        assert!(!bct_lean.contains("native_decide"));
        assert!(!bct_lean.contains("set_option linter."));
        assert!(bct_lean.contains("namespace BlindUniversalBCT"));
        assert!(bct_lean.contains("theorem stepPass_eq_flat"));
        assert!(bct_lean.contains("theorem halt_fixed_point"));
        assert!(bct_lean.contains("theorem bct_step_halts"));
        assert!(bct_lean.contains("theorem bct_step_simulates"));
        assert!(bct_lean.contains("theorem control_token_conserved_bct"));

        let bound_lean = export_lean4_one_op_l0_bound();
        assert!(!bound_lean.contains("axiom "));
        assert!(!bound_lean.contains("sorry"));
        assert!(!bound_lean.contains("native_decide"));
        assert!(!bound_lean.contains("set_option linter."));
        assert!(bound_lean.contains("namespace BlindOneOpL0Bound"));
        assert!(bound_lean.contains(
            "∀ (w : Nat) (op : L0Op w) (s : State w), stepOp op (stepOp op s) = stepOp op s"
        ));
        assert!(bound_lean.contains("theorem one_op_l0_stabilizes"));
        assert!(bound_lean.contains("theorem one_op_cannot_step_twice"));
    }
}
