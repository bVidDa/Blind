pub mod algebraic_ring;
pub mod blind_query;
pub mod bounds;
pub mod cfinite_positivity;
pub mod champion_catalog;
mod cone_algebra;
mod cone_eval;
pub mod cone_router;
pub(crate) mod cone_router_eval;
pub mod cone_unroll;
pub mod const_guard;
pub mod cvass_never;
pub mod dynamic;
pub mod ehrhart;
pub mod ehrhart_decomp;
pub mod euclidean_never;
pub mod fast_census;
pub mod geometric_accel;
pub mod grading;
pub mod hier_past_basin;
pub mod homogeneous_scaling;
pub mod macro_step;
pub mod modular_cone_router;
pub mod modular_epoch;
pub mod modular_epoch_export;
pub mod pair;
pub mod parametric_util;
pub mod pass_polyhedron;
pub mod pass_polyhedron_export;
pub mod pass_polyhedron_pullback;
pub mod past_basin;
pub mod past_density;
pub mod periodic_block;
pub mod periodic_orbit;
pub mod periodic_stride;
pub mod petri_lowering;
pub mod phase;
pub mod phase_atlas;
pub mod phase_atlas_arith;
mod phase_atlas_euclid;
pub mod phase_atlas_export;
pub mod pisano_accel;
pub mod pisano_lean4;
pub mod pisano_never;
pub mod plan;
pub mod poly_roots;
pub mod positive_fir;
pub mod positive_regime;
pub mod prime_frontier;
pub mod prime_sieve;
pub mod rational_spectrum;
pub mod relay_fusion;
pub mod resources;
pub mod returns;
mod returns_loops;
pub mod scc_dag;
pub mod seq_hankel;
mod seq_matrix;
pub mod seq_synth;
pub mod seq_synth_hier;
pub mod seq_synth_quasi;
pub mod simd_census;
mod simd_census_stack;
pub mod sink_slice;
pub mod skolem_signed;
pub mod tropical_octagon;
pub mod two_op_decidable_lean4;
pub mod universal_bct;
pub mod universal_bct_lean4;
pub mod universal_cts;
pub mod universal_cts_lean4;
pub mod universal_l0;
pub mod universal_rc2cm;
pub mod universal_rc2cm_lean4;

pub use blind_query::{
    atlas_is_phase_mixed, atlas_total_never_density, probe_age_tube_l0, query_programs_l0,
    query_programs_l0_with_threads, BlindQueryHit, BlindQueryReport, BlindQuerySpec,
    DEFAULT_QUERY_LIMIT, MAX_QUERY_LIMIT,
};
pub use bounds::{
    classify_bounds, find_small_potential, first_zero_saturated, try_eval_produced_reservoir,
    try_prove_never_after_horizon, BoundCertificate, BoundKind, FiniteSupplyProfile,
};
pub use cfinite_positivity::{
    count_real_roots_in, isolate_real_roots, poly_eval_dyadic_sign, CFiniteRecurrence, Dyadic,
    DyadicInterval,
};
pub use champion_catalog::{champion_catalog, ChampionEntry};
pub use cone_router::{
    try_prove_never_cone_router, verify_cone_router_cert, ConeRouterCert, RouterConeNode,
    RouterTransition,
};
pub use cone_unroll::{
    compile_cone_branch_plan, is_cone_closed_l0, try_eval_cone_unroll, ConeBranchPlan,
};
pub use const_guard::{
    emit_lean4_const_guard_body, emit_smt2_const_guard_module, try_prove_never_const_guard,
    validate_and_simplify_const_guards, verify_const_guard_cert, ConstGuardSimplified,
};
pub use cvass_never::{
    find_pass_modular_never_cert, try_prove_never_cvass_mod, verify_farkas_cert,
    verify_pass_modular_cert, NeverCertificate, MAX_GUARD_LOCK_PREFIX,
};
pub use dynamic::{eval_l0_dynamic, fit_newton_if_exact, NewtonPoly};
pub use ehrhart::{
    compute_cone_densities, count_lattice_points_in_box, ehrhart_polynomial_lattice_cone,
    eval_ehrhart_poly, polytope_unit_cube_volume_exact, ConeDensityReport, ExactRatio,
    LinearHalfspace, Rat,
};
pub use ehrhart_decomp::{
    cone_interior_witness_nat, order_polytope_linear_extensions,
    polytope_volume_and_witness_decomp, rational_witness_to_nat, MAX_DECOMP_DIM,
};
pub use euclidean_never::{
    is_euclidean_component_closed, try_eval_euclidean, try_prove_never_euclidean,
    verify_euclidean_never_cert, EuclideanConeSpec, EuclideanNeverCert, EuclideanTerminalKind,
};
pub use geometric_accel::{
    is_geometric_component_closed, try_eval_geometric, try_prove_never_geometric,
    verify_geometric_never_cert, GeometricNeverCert, SaturatedTerminalCert,
};
pub use grading::{
    compile_grading_plan, find_maximal_rational_grading, try_eval_graded, verify_grading,
    GradingLayer, GradingPlan, KerFaceKind,
};
pub use hier_past_basin::{
    try_prove_never_hier_backward_basin, try_prove_never_hier_direct_basin,
    try_prove_never_hier_stuttering_basin, verify_hier_backward_basin_cert, HierBackwardBasinCert,
    HierBackwardBasinKind,
};
pub use homogeneous_scaling::{
    try_prove_never_homogeneous_scaling, verify_homogeneous_scaling_cert, HomogeneousScalingCert,
    MAX_SCALING_PERIOD, MAX_SCALING_PREFIX,
};
pub use macro_step::{
    detect_macro_step, detect_macro_step_budget, macro_step_eval, run_funnel_screen,
    try_first_zero_macro_step, FunnelReport, MacroStepAccel, MacroStepEvalResult, MAX_MACRO_PERIOD,
};
pub use modular_cone_router::{
    try_prove_never_modular_cone_router, verify_modular_cone_router_cert, ModularConeRouterCert,
    ModularRouterConeNode, ModularRouterTransition, MAX_MOD_RESIDUES_PER_CONE,
    MAX_MOD_ROUTER_BRANCHES, MAX_MOD_ROUTER_CONES, MAX_MOD_ROUTER_INEQS, MAX_MOD_ROUTER_MOD,
    MAX_MOD_VERIFY_TRANSIENT,
};
pub use modular_epoch::{
    try_eval_modular_epoch, try_prove_never_modular_epoch, verify_modular_epoch_cert, EpochMode,
    ModularEpochCert, MAX_EPOCH_BOUNCE, MAX_EPOCH_MODES, MAX_EPOCH_OPS, MAX_EPOCH_PREFIX,
    MAX_EPOCH_WIDTH,
};
pub use modular_epoch_export::{emit_lean4_modular_epoch_body, emit_smt2_modular_epoch_module};
pub use pair::try_eval_synchronized_pair;
pub use parametric_util::{
    is_parametric_closed_l0, try_eval_parametric_l0, try_prove_never_parametric,
};
pub use pass_polyhedron::{
    try_prove_never_pass_linear, verify_pass_linear_cert, BranchFarkasWitness, PassLinearIneq,
    PassLinearInvariantCert,
};
pub use pass_polyhedron_export::{emit_lean4_pass_linear_body, emit_smt2_pass_linear_spec};
pub use past_basin::{
    try_prove_never_backward_basin, verify_backward_basin_cert, BackwardBasinCert,
    BackwardBasinConeSpec, BACKWARD_BASIN_MAX_CONES, BACKWARD_BASIN_MAX_DEPTH,
};
pub use past_density::{exact_goe_density, past_forest_profile, PastForestProfile};
pub use periodic_block::{
    analyze_core_outer_quotient, compile_periodic_block_plan, is_outer_d0_quotient_covered,
    try_eval_periodic_block, try_eval_quotient_components, CoreOuterQuotient, PeriodicBlockPlan,
    SubComponent,
};
pub use periodic_orbit::{
    try_prove_never_periodic_orbit, verify_periodic_orbit_cert, PeriodicOrbitCert,
    MAX_PERIODIC_PERIOD, MAX_PERIODIC_PREFIX,
};
pub use periodic_stride::{
    try_eval_periodic_stride, try_prove_never_periodic_stride, verify_periodic_stride_cert,
    DeltaBranch, PeriodicAffineStrideCert, StrideOpChoice, MAX_STRIDE_OPS, MAX_STRIDE_PERIOD,
    MAX_STRIDE_PREFIX, MAX_STRIDE_WIDTH,
};
pub use petri_lowering::{lower_petri_net_to_tipl, LoweredPetri, PetriTransition};
pub use phase::eval_l0_collaborative;
pub use phase_atlas::{
    build_phase_atlas, try_certify_never_from_atlas, PhaseAtlas, PhaseCertKind, PhaseKind,
    PhaseLookupResult, PhaseRegion,
};
pub use phase_atlas_arith::ArithFilter;
pub use phase_atlas_export::{emit_lean4_phase_atlas_region, emit_smt2_phase_atlas_region};
pub use pisano_lean4::{
    emit_lean4_pisano_doubling, emit_lean4_pisano_doubling_body, emit_smt2_pisano_doubling_module,
};
pub use pisano_never::{
    try_prove_never_pisano_doubling, verify_pisano_doubling_cert, PisanoDoublingCert,
    PisanoRegTemplate,
};
pub use plan::{DeltaPlan, DormantPlan, L0Plan, L0PlanExt, L0PlanKind, PostPass1};
pub use positive_fir::{try_shortcut_reservoir_step, PositiveFirClock};
pub use positive_regime::{
    try_eval_positive_regime, try_prove_never_positive_regime, verify_positive_regime_cert,
    PositiveRegimeCert,
};
pub use prime_frontier::{decode_l0_u64_to_compact, hunt_prime_frontier, PrimeFrontierReport};
pub use prime_sieve::{
    prime_decompose, prime_decompose_level3, prime_decompose_with_level, PrimeDecompResult,
    PrimeSieveLevel,
};
pub use rational_spectrum::{
    analyze_rational_spectrum, berkowitz_charpoly, berkowitz_charpoly_nat,
    factor_rational_spectrum, try_eval_cyclotomic_power, RationalSpectrum,
};
pub use relay_fusion::{
    classify_ops_monotonicity, classify_pid_l0_monotonicity, fuse_relays, MonotonicityClass,
    PingPongPair, RelayElimination, RelayFusionResult,
};
pub use resources::{eval_l0_component, eval_pure_d0};
pub use returns::try_eval_finite_returns;
pub use scc_dag::{
    build_directed_scc_dag, try_eval_scc_dag, try_eval_triangular_core_outer, DirectedSccDag,
};
pub use seq_hankel::{
    hankel_fast_screen, hankel_fast_screen_mod_p, hankel_fast_screen_nat, HankelScreen,
    HANKEL_MOD_P,
};
pub use seq_synth::{
    infer_minimal_cfinite_recurrence, synthesize_program_for_sequence,
    synthesize_programs_for_sequences, SeqSynthMethod, SynthesizedSequenceProgram,
};
pub use seq_synth_hier::{
    infer_linear_multiplicative_recurrence, infer_rational_p_recurrence, infer_stern_diatomic,
    try_synthesize_prec_call_loop, try_synthesize_prec_rational_call,
    try_synthesize_stern_diatomic_call,
};
pub use seq_synth_quasi::{
    build_quasi_pascal_matrix, infer_quasi_polynomial_diffs, try_synthesize_quasi_polynomial_pascal,
};
pub use simd_census::{
    hunt_frontier_batch, hunt_frontier_batch_filtered, run_l0_simd_census, SimdCensusSummary,
    SimdHuntReport,
};
pub use sink_slice::{
    backward_dep_cone, emit_lean4_sink_projected_body, emit_smt2_sink_projected_module,
    try_prove_never_sink_sliced, validate_and_project_sink_slice, verify_sink_slice_cert,
    ProjectedProgram,
};
pub use tropical_octagon::{
    find_inductive_dominant_deltas, step_pass_octagon, try_prove_never_octagon,
    verify_octagon_never_cert, DominantDelta, OctagonBound, OctagonDbm, OctagonNeverCert,
};
pub use two_op_decidable_lean4::{
    enumerate_all_771_k2_primes_with_witnesses, export_two_op_decidable_lean4, TwoOpCensusSummary,
    TwoOpPrimeWitness, TwoOpWitness,
};
pub use universal_bct::{
    build_universal_bct_l0, compile_cts_to_bct, decode_bct_data, encode_bct_cursor,
    encode_bct_data, encode_bct_program, eval_bct_ref, eval_universal_bct_l0, BctEvalResult,
    BctRefResult, UniversalBctL0,
};
pub use universal_bct_lean4::{export_lean4_one_op_l0_bound, export_lean4_universal_bct_soundness};
pub use universal_cts::{
    build_universal_cts_l0, compile_fused_l0, compile_two_tag_to_cts, decode_cts_data,
    encode_cts_cursor, encode_cts_data, encode_cts_program, eval_cts_reference,
    eval_fused_reference, eval_two_tag_reference, eval_universal_cts_l0, universal_cts_program,
    CtsEvalResult, FusedEvalResult, FusedL0Instr, TwoTagEvalResult, TwoTagSystem,
    UniversalCtsEvalResult, UniversalCtsMachine, CTS_HALT_STATE, CTS_REG_B, CTS_REG_C, CTS_REG_D,
    CTS_REG_M, CTS_REG_P, CTS_REG_T,
};
pub use universal_cts_lean4::{export_lean4_fused_soundness, export_lean4_universal_cts_soundness};
pub use universal_rc2cm::{
    build_universal_rc2cm, compile_minsky_to_rc2cm, eval_minsky_ref, eval_universal_rc2cm,
    MinskyInstr, MinskyRefResult, Rc2cmEvalResult, Rc2cmVariant, UniversalRc2cmL1,
};
pub use universal_rc2cm_lean4::{
    export_lean4_universal_rc2cm_canon_soundness, export_lean4_universal_rc2cm_d0_soundness,
};
