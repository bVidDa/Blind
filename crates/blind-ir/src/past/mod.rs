//! "Forest of the Past" (`P^{-1}`): exact concrete and symbolic backward pre-image engine
//! and exact backward halting basin saturation for flat TIPL programs.
//!
//! Zero floating-point arithmetic, zero `blind-core` dependency, `wasm32`-clean.

pub mod age;
mod age_bounds;
pub mod basin;
pub mod concrete;
pub mod fast_u64;
pub mod hier_past;
mod hier_past_call;
pub mod l1h1_d0_past;
mod region_age;
mod region_constraints;
mod sink;
pub mod symbolic;
pub mod wcc_past;

pub use age::{compute_past_age, AgeKind, AgeResult};
pub use basin::{compute_backward_basin, state_in_basin, BackwardBasinResult};
pub use concrete::{
    box_goe_permille, has_concrete_predecessor, inv_prog_concrete, is_conservative_ops,
    past_ancestor_tree, step_op_nat, step_ops_nat, step_ops_nat_in_place, InDegreeKind,
    PastCellInfo, PastTreeResult,
};
pub use fast_u64::{box_goe_permille_fast, has_concrete_predecessor_u64, PreparedPastOps};
pub use hier_past::{inv_region_concrete, MAX_PAST_NESTING_DEPTH};
pub use l1h1_d0_past::{PreparedL1H1D0Past, RegionImageConstraints};
pub use symbolic::{
    cone_subsumes, is_symbolic_garden_of_eden, pullback_op, pullback_op_checked, pullback_prog,
    PastCone, PastConeLimit, PastExpr, MAX_PAST_INEQS, MAX_PAST_VARS,
};
pub use wcc_past::{compute_past_age_region, partition_region_static_wccs, WccComponent};
