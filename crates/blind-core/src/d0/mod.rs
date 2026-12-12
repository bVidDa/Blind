pub mod bisim;
pub mod budget_bound;
pub mod crt;
pub mod edge_dd;
pub mod edge_dd_v3;
pub mod guard_flow;
pub mod leaf_algebra;
pub mod leaf_matrix;
pub mod leaf_synth;
pub mod leaf_synth_opt;
pub mod matrix;
pub mod mortality;
mod periodic;
pub mod power;
pub mod qdq_int8;
pub mod qdq_lean4;
pub mod scc;
pub mod semigroup_growth;
pub mod support;
pub mod synth_dag;
mod synth_prune;
pub mod synth_search;
pub mod synthesis;
pub mod unipotent;

pub use bisim::{behavioral_hash_d0, behavioral_hash_pure_d0_matrix, BehavioralHash};
pub use budget_bound::check_matrix_power_budget;
pub use crt::{ComponentOrbitPlan, CrtQueryResult, CrtQueryResult128, MAX_COMP_ORBIT};
pub use edge_dd::{
    compile_edge_dd, EdgeDd, EdgeDdHash, EdgeNode, EdgeOp, EdgeRef, EDGE_DD_TERMINAL,
    MAX_EDGE_DD_NODES,
};
pub use guard_flow::{GuardFlowPlan, PredicateEvalResult};
pub use leaf_algebra::{
    compile_leaf_matrix_symbolic, compose_step, essential_vars, normalize_dead_ports,
    restrict_zero_vars, MAX_BDD_NODES, MAX_SYMBOLIC_LEAF_REL_VARS,
};
pub use leaf_matrix::{
    compile_leaf_matrix, format_leaf_matrix, parse_leaf_matrix, synthesize_leaf_matrix, LeafMatrix,
    LeafMatrixHash, LeafNode,
};
pub use leaf_synth_opt::verify_leaf_candidate_exact;
pub use matrix::{MatrixHash, NatMatrix};
pub use mortality::{
    analyze_d0_mortality, eval_dormant_d0_persistent, eval_dormant_d0_persistent_precomputed,
    is_sum_non_increasing, prove_d0_never, DormantJumpSummary, MonomialRigidity, MortalityReport,
    PersistentGuardFlow,
};
pub use power::{
    apply_cayley_hamilton, should_use_cayley_hamilton, try_apply_unipotent_power,
    CayleyHamiltonPlan, MatrixPowerCache, MatrixPowerPlan, PreparedMatrix, TransientPeelPlan,
    UnipotentPlan,
};
pub use scc::try_apply_scc_power;
pub use semigroup_growth::{
    classify_guarded_d0_ops_growth, classify_semigroup_growth, poly_growth_bits_within_budget,
    SemigroupGrowth,
};
pub use support::{MaskKey, SupportGraph, SupportHash, SupportMatrix, SupportNode};
pub use synth_dag::{
    build_scalar_chain_ops, dag_improvement_ratio_bps, optimize_d0_ops_local,
    synthesize_matrix_dag, verify_d0_realization,
};
pub use synth_search::{
    canonical_search_leaf, canonical_search_matrix, canonical_search_signed,
    verify_d0_leaf_by_mask_bank, CanonicalSearchResult, SearchConfig,
};
pub use synthesis::{
    shortest_matrix_word, synthesize_matrix, synthesize_signed_matrix, MatrixSynthesis,
};
