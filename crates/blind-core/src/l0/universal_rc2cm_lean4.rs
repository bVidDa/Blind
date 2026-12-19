//! Standalone Zero-`axiom`, Zero-`sorry`, Zero-Mathlib Lean 4.37.0 Proof Exporters for
//! `U-RC2CM` `L1` Universal Machines:
//! 1. `export_lean4_universal_rc2cm_canon_soundness()`: Exact `L1` step semantics (including
//!    iterated `CALL`) soundness proof for `U-RC2CM-Canon` (`222`b Canonical / `221`b `L1`,
//!    `namespace BlindUniversalRc2cmCanon`).
//! 2. `export_lean4_universal_rc2cm_d0_soundness()`: Exact `L1` step semantics (including all
//!    3 `CALL`s — two guarded zero-delta calls + iterated base-4 decoder `CALL`) soundness proof
//!    for `U-RC2CM-D0` (`254`b `L1+D0+V12` / `281`b Canonical, `namespace BlindUniversalRc2cmD0`).
//!
//! Backed directly by kernel-audited `.lean` modules via `include_str!` (`wasm32`-clean).

const UNIVERSAL_RC2CM_CANON_LEAN: &str =
    include_str!("../../../../lean/BlindTheory/Theorems/UniversalRc2cmCanon222.lean");
const UNIVERSAL_RC2CM_D0_LEAN: &str =
    include_str!("../../../../lean/BlindTheory/Theorems/UniversalRc2cmD0254.lean");

/// Export a standalone, zero-`axiom`, zero-`sorry`, zero-Mathlib Lean 4.37.0 soundness proof
/// verifying `L1` step semantics (including iterated `CALL`) for `U-RC2CM-Canon` (`222`b Canonical).
pub fn export_lean4_universal_rc2cm_canon_soundness() -> Result<String, String> {
    Ok(UNIVERSAL_RC2CM_CANON_LEAN.to_owned())
}

/// Export a standalone, zero-`axiom`, zero-`sorry`, zero-Mathlib Lean 4.37.0 soundness proof
/// verifying `L1` step semantics (including all 3 `CALL`s) for `U-RC2CM-D0` (`254`b `L1+D0+V12` / `281`b Canonical).
pub fn export_lean4_universal_rc2cm_d0_soundness() -> Result<String, String> {
    Ok(UNIVERSAL_RC2CM_D0_LEAN.to_owned())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exported_rc2cm_lean4_proofs_have_zero_axioms_and_zero_sorry() {
        let canon = export_lean4_universal_rc2cm_canon_soundness().unwrap();
        assert!(!canon.contains("axiom "));
        assert!(!canon.contains("sorry"));
        assert!(!canon.contains("native_decide"));
        assert!(!canon.contains("set_option linter."));
        assert!(canon.contains("namespace BlindUniversalRc2cmCanon"));
        assert!(canon.contains("theorem halt_fixed_point"));
        assert!(canon.contains("theorem rc2cm_canon_step_simulates"));

        let d0 = export_lean4_universal_rc2cm_d0_soundness().unwrap();
        assert!(!d0.contains("axiom "));
        assert!(!d0.contains("sorry"));
        assert!(!d0.contains("native_decide"));
        assert!(!d0.contains("set_option linter."));
        assert!(d0.contains("namespace BlindUniversalRc2cmD0"));
        assert!(d0.contains("theorem halt_fixed_point_zero"));
        assert!(d0.contains("theorem halt_drain_s0"));
        assert!(d0.contains("theorem rc2cm_d0_step_simulates"));
    }
}
