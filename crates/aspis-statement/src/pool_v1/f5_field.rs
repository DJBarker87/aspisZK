#![allow(dead_code, unused_imports)]
//! Drop-in alias layer over `aspis_core::field::quintic` matching `point_field.rs`.

pub use aspis_core::field::quintic::{
    fold_m31, m31_dot as qm31_m31_dot, pack_base4 as qm31_pack_base4, red1, red_u64,
    sum_products2 as qm31_sum_products2, sum_products3 as qm31_sum_products3,
    sum_products3_prepared as qm31_sum_products3_prepared, sum_products4 as qm31_sum_products4,
    DenseDot, Prepared, Prepared as PreparedQm31Multiplier, Quintic, Quintic as QM31, ScalarDot,
    P_U32, P_U64,
};
pub use aspis_core::field::M31;
