import AspisV2.Funs
import AspisV2Pin8.Funs

/-!
# Unchanged V2-PIN-8 Verifier Leaf Equalities (`VerifierLeafNK`)

Proves `AspisV2Pin8.<f> = AspisV2.<f>` bottom-up for all 599 unchanged
functions reachable from `verify_unobserved_with_slices` and `r1_pool_adapter_w24.binding_24`.
Each proof unfolds only the target definition and rewrites using its direct callees.
-/

namespace V2.NKRefine.VerifierLeaf
open Aeneas Aeneas.Std
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

theorem eq_Slice_Insts_CoreCmpPartialEqArray {T : Type _} {U : Type _} : @AspisV2Pin8.Slice.Insts.CoreCmpPartialEqArray T U = @AspisV2.Slice.Insts.CoreCmpPartialEqArray T U := by
  unfold AspisV2Pin8.Slice.Insts.CoreCmpPartialEqArray AspisV2.Slice.Insts.CoreCmpPartialEqArray
  rfl

theorem eq_aspis_core_field_P : AspisV2Pin8.aspis_core.field.P = AspisV2.aspis_core.field.P := by
  unfold AspisV2Pin8.aspis_core.field.P AspisV2.aspis_core.field.P
  rfl

theorem eq_aspis_core_field_reduce_u64 : AspisV2Pin8.aspis_core.field.reduce_u64 = AspisV2.aspis_core.field.reduce_u64 := by
  unfold AspisV2Pin8.aspis_core.field.reduce_u64 AspisV2.aspis_core.field.reduce_u64
  try simp only [eq_aspis_core_field_P]
  try rfl

theorem eq_aspis_core_field_M31_mul : AspisV2Pin8.aspis_core.field.M31.mul = AspisV2.aspis_core.field.M31.mul := by
  unfold AspisV2Pin8.aspis_core.field.M31.mul AspisV2.aspis_core.field.M31.mul
  try simp only [eq_aspis_core_field_reduce_u64]
  try rfl

theorem eq_aspis_core_field_M31_reduce_u64 : AspisV2Pin8.aspis_core.field.M31.reduce_u64 = AspisV2.aspis_core.field.M31.reduce_u64 := by
  unfold AspisV2Pin8.aspis_core.field.M31.reduce_u64 AspisV2.aspis_core.field.M31.reduce_u64
  try simp only [eq_aspis_core_field_reduce_u64]
  try rfl

theorem eq_aspis_core_field_M31_sub : AspisV2Pin8.aspis_core.field.M31.sub = AspisV2.aspis_core.field.M31.sub := by
  unfold AspisV2Pin8.aspis_core.field.M31.sub AspisV2.aspis_core.field.M31.sub
  try simp only [eq_aspis_core_field_P]
  try rfl

theorem eq_aspis_core_field_CM31_mul : AspisV2Pin8.aspis_core.field.CM31.mul = AspisV2.aspis_core.field.CM31.mul := by
  unfold AspisV2Pin8.aspis_core.field.CM31.mul AspisV2.aspis_core.field.CM31.mul
  try simp only [eq_aspis_core_field_M31_mul, eq_aspis_core_field_M31_reduce_u64, eq_aspis_core_field_M31_sub]
  try rfl

theorem eq_aspis_core_field_CM31_new : AspisV2Pin8.aspis_core.field.CM31.new = AspisV2.aspis_core.field.CM31.new := by
  unfold AspisV2Pin8.aspis_core.field.CM31.new AspisV2.aspis_core.field.CM31.new
  rfl

theorem eq_aspis_core_field_M31_Insts_CoreCmpPartialEqM31_eq : AspisV2Pin8.aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq = AspisV2.aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq := by
  unfold AspisV2Pin8.aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq AspisV2.aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq
  rfl

theorem eq_aspis_core_field_M31_Insts_CoreCmpPartialEqM31 : AspisV2Pin8.aspis_core.field.M31.Insts.CoreCmpPartialEqM31 = AspisV2.aspis_core.field.M31.Insts.CoreCmpPartialEqM31 := by
  unfold AspisV2Pin8.aspis_core.field.M31.Insts.CoreCmpPartialEqM31 AspisV2.aspis_core.field.M31.Insts.CoreCmpPartialEqM31
  try simp only [eq_aspis_core_field_M31_Insts_CoreCmpPartialEqM31_eq]
  try rfl

theorem eq_aspis_core_field_M31_ONE : AspisV2Pin8.aspis_core.field.M31.ONE = AspisV2.aspis_core.field.M31.ONE := by
  unfold AspisV2Pin8.aspis_core.field.M31.ONE AspisV2.aspis_core.field.M31.ONE
  rfl

theorem eq_aspis_core_field_M31_add : AspisV2Pin8.aspis_core.field.M31.add = AspisV2.aspis_core.field.M31.add := by
  unfold AspisV2Pin8.aspis_core.field.M31.add AspisV2.aspis_core.field.M31.add
  try simp only [eq_aspis_core_field_P]
  try rfl

theorem eq_aspis_core_field_M31_double : AspisV2Pin8.aspis_core.field.M31.double = AspisV2.aspis_core.field.M31.double := by
  unfold AspisV2Pin8.aspis_core.field.M31.double AspisV2.aspis_core.field.M31.double
  try simp only [eq_aspis_core_field_M31_add]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_Insts_CoreCmpPartialEqQuintic_eq : AspisV2Pin8.aspis_core.field.quintic.Quintic.Insts.CoreCmpPartialEqQuintic.eq = AspisV2.aspis_core.field.quintic.Quintic.Insts.CoreCmpPartialEqQuintic.eq := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.Insts.CoreCmpPartialEqQuintic.eq AspisV2.aspis_core.field.quintic.Quintic.Insts.CoreCmpPartialEqQuintic.eq
  rfl

theorem eq_aspis_core_field_decic_Decic_Insts_CoreCmpPartialEqDecic_eq : AspisV2Pin8.aspis_core.field.decic.Decic.Insts.CoreCmpPartialEqDecic.eq = AspisV2.aspis_core.field.decic.Decic.Insts.CoreCmpPartialEqDecic.eq := by
  unfold AspisV2Pin8.aspis_core.field.decic.Decic.Insts.CoreCmpPartialEqDecic.eq AspisV2.aspis_core.field.decic.Decic.Insts.CoreCmpPartialEqDecic.eq
  try simp only [eq_aspis_core_field_quintic_Quintic_Insts_CoreCmpPartialEqQuintic_eq]
  try rfl

theorem eq_aspis_core_field_decic_Decic_Insts_CoreCmpPartialEqDecic : AspisV2Pin8.aspis_core.field.decic.Decic.Insts.CoreCmpPartialEqDecic = AspisV2.aspis_core.field.decic.Decic.Insts.CoreCmpPartialEqDecic := by
  unfold AspisV2Pin8.aspis_core.field.decic.Decic.Insts.CoreCmpPartialEqDecic AspisV2.aspis_core.field.decic.Decic.Insts.CoreCmpPartialEqDecic
  try simp only [eq_aspis_core_field_decic_Decic_Insts_CoreCmpPartialEqDecic_eq]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_ONE : AspisV2Pin8.aspis_core.field.quintic.Quintic.ONE = AspisV2.aspis_core.field.quintic.Quintic.ONE := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.ONE AspisV2.aspis_core.field.quintic.Quintic.ONE
  rfl

theorem eq_aspis_core_field_quintic_Quintic_ZERO : AspisV2Pin8.aspis_core.field.quintic.Quintic.ZERO = AspisV2.aspis_core.field.quintic.Quintic.ZERO := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.ZERO AspisV2.aspis_core.field.quintic.Quintic.ZERO
  rfl

theorem eq_aspis_core_field_decic_Decic_ONE : AspisV2Pin8.aspis_core.field.decic.Decic.ONE = AspisV2.aspis_core.field.decic.Decic.ONE := by
  unfold AspisV2Pin8.aspis_core.field.decic.Decic.ONE AspisV2.aspis_core.field.decic.Decic.ONE
  try simp only [eq_aspis_core_field_quintic_Quintic_ONE, eq_aspis_core_field_quintic_Quintic_ZERO]
  try rfl

theorem eq_aspis_core_field_decic_Decic_ZERO : AspisV2Pin8.aspis_core.field.decic.Decic.ZERO = AspisV2.aspis_core.field.decic.Decic.ZERO := by
  unfold AspisV2Pin8.aspis_core.field.decic.Decic.ZERO AspisV2.aspis_core.field.decic.Decic.ZERO
  try simp only [eq_aspis_core_field_quintic_Quintic_ZERO]
  try rfl

theorem eq_aspis_core_field_quintic_P_U32 : AspisV2Pin8.aspis_core.field.quintic.P_U32 = AspisV2.aspis_core.field.quintic.P_U32 := by
  unfold AspisV2Pin8.aspis_core.field.quintic.P_U32 AspisV2.aspis_core.field.quintic.P_U32
  rfl

theorem eq_aspis_core_field_quintic_Quintic_add_loop_body : AspisV2Pin8.aspis_core.field.quintic.Quintic.add_loop.body = AspisV2.aspis_core.field.quintic.Quintic.add_loop.body := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.add_loop.body AspisV2.aspis_core.field.quintic.Quintic.add_loop.body
  try simp only [eq_aspis_core_field_quintic_P_U32]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_add_loop : AspisV2Pin8.aspis_core.field.quintic.Quintic.add_loop = AspisV2.aspis_core.field.quintic.Quintic.add_loop := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.add_loop AspisV2.aspis_core.field.quintic.Quintic.add_loop
  try simp only [eq_aspis_core_field_quintic_Quintic_add_loop_body]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_add : AspisV2Pin8.aspis_core.field.quintic.Quintic.add = AspisV2.aspis_core.field.quintic.Quintic.add := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.add AspisV2.aspis_core.field.quintic.Quintic.add
  try simp only [eq_aspis_core_field_quintic_Quintic_add_loop]
  try rfl

theorem eq_aspis_core_field_decic_Decic_add : AspisV2Pin8.aspis_core.field.decic.Decic.add = AspisV2.aspis_core.field.decic.Decic.add := by
  unfold AspisV2Pin8.aspis_core.field.decic.Decic.add AspisV2.aspis_core.field.decic.Decic.add
  try simp only [eq_aspis_core_field_quintic_Quintic_add]
  try rfl

theorem eq_aspis_core_field_decic_Decic_add_f : AspisV2Pin8.aspis_core.field.decic.Decic.add_f = AspisV2.aspis_core.field.decic.Decic.add_f := by
  unfold AspisV2Pin8.aspis_core.field.decic.Decic.add_f AspisV2.aspis_core.field.decic.Decic.add_f
  try simp only [eq_aspis_core_field_quintic_Quintic_add]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_from_limbs : AspisV2Pin8.aspis_core.field.quintic.Quintic.from_limbs = AspisV2.aspis_core.field.quintic.Quintic.from_limbs := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.from_limbs AspisV2.aspis_core.field.quintic.Quintic.from_limbs
  try simp only [eq_aspis_core_field_quintic_P_U32]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_from_le_bytes : AspisV2Pin8.aspis_core.field.quintic.Quintic.from_le_bytes = AspisV2.aspis_core.field.quintic.Quintic.from_le_bytes := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.from_le_bytes AspisV2.aspis_core.field.quintic.Quintic.from_le_bytes
  try simp only [eq_aspis_core_field_quintic_Quintic_from_limbs]
  try rfl

theorem eq_aspis_core_field_decic_Decic_from_le_bytes : AspisV2Pin8.aspis_core.field.decic.Decic.from_le_bytes = AspisV2.aspis_core.field.decic.Decic.from_le_bytes := by
  unfold AspisV2Pin8.aspis_core.field.decic.Decic.from_le_bytes AspisV2.aspis_core.field.decic.Decic.from_le_bytes
  try simp only [eq_aspis_core_field_quintic_Quintic_from_le_bytes]
  try rfl

theorem eq_aspis_core_field_quintic_P_U64 : AspisV2Pin8.aspis_core.field.quintic.P_U64 = AspisV2.aspis_core.field.quintic.P_U64 := by
  unfold AspisV2Pin8.aspis_core.field.quintic.P_U64 AspisV2.aspis_core.field.quintic.P_U64
  rfl

theorem eq_aspis_core_field_decic_Decic_mul_OFF128 : AspisV2Pin8.aspis_core.field.decic.Decic.mul.OFF128 = AspisV2.aspis_core.field.decic.Decic.mul.OFF128 := by
  unfold AspisV2Pin8.aspis_core.field.decic.Decic.mul.OFF128 AspisV2.aspis_core.field.decic.Decic.mul.OFF128
  try simp only [eq_aspis_core_field_quintic_P_U64]
  try rfl

theorem eq_aspis_core_field_decic_Decic_mul_OFF64 : AspisV2Pin8.aspis_core.field.decic.Decic.mul.OFF64 = AspisV2.aspis_core.field.decic.Decic.mul.OFF64 := by
  unfold AspisV2Pin8.aspis_core.field.decic.Decic.mul.OFF64 AspisV2.aspis_core.field.decic.Decic.mul.OFF64
  try simp only [eq_aspis_core_field_quintic_P_U64]
  try rfl

theorem eq_aspis_core_field_quintic_fold_m31 : AspisV2Pin8.aspis_core.field.quintic.fold_m31 = AspisV2.aspis_core.field.quintic.fold_m31 := by
  unfold AspisV2Pin8.aspis_core.field.quintic.fold_m31 AspisV2.aspis_core.field.quintic.fold_m31
  try simp only [eq_aspis_core_field_quintic_P_U64]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_mul_raw : AspisV2Pin8.aspis_core.field.quintic.Quintic.mul_raw = AspisV2.aspis_core.field.quintic.Quintic.mul_raw := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.mul_raw AspisV2.aspis_core.field.quintic.Quintic.mul_raw
  try simp only [eq_aspis_core_field_quintic_fold_m31]
  try rfl

theorem eq_aspis_core_field_quintic_red1 : AspisV2Pin8.aspis_core.field.quintic.red1 = AspisV2.aspis_core.field.quintic.red1 := by
  unfold AspisV2Pin8.aspis_core.field.quintic.red1 AspisV2.aspis_core.field.quintic.red1
  try simp only [eq_aspis_core_field_quintic_P_U64, eq_aspis_core_field_quintic_fold_m31]
  try rfl

theorem eq_aspis_core_field_decic_Decic_mul : AspisV2Pin8.aspis_core.field.decic.Decic.mul = AspisV2.aspis_core.field.decic.Decic.mul := by
  unfold AspisV2Pin8.aspis_core.field.decic.Decic.mul AspisV2.aspis_core.field.decic.Decic.mul
  try simp only [eq_aspis_core_field_decic_Decic_mul_OFF128, eq_aspis_core_field_decic_Decic_mul_OFF64, eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_mul_raw, eq_aspis_core_field_quintic_red1]
  try rfl

theorem eq_aspis_core_field_decic_Decic_mul_add_OFF128 : AspisV2Pin8.aspis_core.field.decic.Decic.mul_add.OFF128 = AspisV2.aspis_core.field.decic.Decic.mul_add.OFF128 := by
  unfold AspisV2Pin8.aspis_core.field.decic.Decic.mul_add.OFF128 AspisV2.aspis_core.field.decic.Decic.mul_add.OFF128
  try simp only [eq_aspis_core_field_quintic_P_U64]
  try rfl

theorem eq_aspis_core_field_decic_Decic_mul_add_OFF64 : AspisV2Pin8.aspis_core.field.decic.Decic.mul_add.OFF64 = AspisV2.aspis_core.field.decic.Decic.mul_add.OFF64 := by
  unfold AspisV2Pin8.aspis_core.field.decic.Decic.mul_add.OFF64 AspisV2.aspis_core.field.decic.Decic.mul_add.OFF64
  try simp only [eq_aspis_core_field_quintic_P_U64]
  try rfl

theorem eq_aspis_core_field_decic_Decic_mul_add : AspisV2Pin8.aspis_core.field.decic.Decic.mul_add = AspisV2.aspis_core.field.decic.Decic.mul_add := by
  unfold AspisV2Pin8.aspis_core.field.decic.Decic.mul_add AspisV2.aspis_core.field.decic.Decic.mul_add
  try simp only [eq_aspis_core_field_decic_Decic_mul_add_OFF128, eq_aspis_core_field_decic_Decic_mul_add_OFF64, eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_mul_raw, eq_aspis_core_field_quintic_red1]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_mul : AspisV2Pin8.aspis_core.field.quintic.Quintic.mul = AspisV2.aspis_core.field.quintic.Quintic.mul := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.mul AspisV2.aspis_core.field.quintic.Quintic.mul
  try simp only [eq_aspis_core_field_quintic_Quintic_mul_raw, eq_aspis_core_field_quintic_red1]
  try rfl

theorem eq_aspis_core_field_decic_Decic_mul_f : AspisV2Pin8.aspis_core.field.decic.Decic.mul_f = AspisV2.aspis_core.field.decic.Decic.mul_f := by
  unfold AspisV2Pin8.aspis_core.field.decic.Decic.mul_f AspisV2.aspis_core.field.decic.Decic.mul_f
  try simp only [eq_aspis_core_field_quintic_Quintic_mul]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_mul_add : AspisV2Pin8.aspis_core.field.quintic.Quintic.mul_add = AspisV2.aspis_core.field.quintic.Quintic.mul_add := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.mul_add AspisV2.aspis_core.field.quintic.Quintic.mul_add
  try simp only [eq_aspis_core_field_quintic_Quintic_mul_raw, eq_aspis_core_field_quintic_red1]
  try rfl

theorem eq_aspis_core_field_decic_Decic_mul_f_add : AspisV2Pin8.aspis_core.field.decic.Decic.mul_f_add = AspisV2.aspis_core.field.decic.Decic.mul_f_add := by
  unfold AspisV2Pin8.aspis_core.field.decic.Decic.mul_f_add AspisV2.aspis_core.field.decic.Decic.mul_f_add
  try simp only [eq_aspis_core_field_quintic_Quintic_mul_add]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_mul_m31 : AspisV2Pin8.aspis_core.field.quintic.Quintic.mul_m31 = AspisV2.aspis_core.field.quintic.Quintic.mul_m31 := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.mul_m31 AspisV2.aspis_core.field.quintic.Quintic.mul_m31
  try simp only [eq_aspis_core_field_quintic_red1]
  try rfl

theorem eq_aspis_core_field_decic_Decic_mul_m31 : AspisV2Pin8.aspis_core.field.decic.Decic.mul_m31 = AspisV2.aspis_core.field.decic.Decic.mul_m31 := by
  unfold AspisV2Pin8.aspis_core.field.decic.Decic.mul_m31 AspisV2.aspis_core.field.decic.Decic.mul_m31
  try simp only [eq_aspis_core_field_quintic_Quintic_mul_m31]
  try rfl

theorem eq_aspis_core_field_decic_Decic_new : AspisV2Pin8.aspis_core.field.decic.Decic.new = AspisV2.aspis_core.field.decic.Decic.new := by
  unfold AspisV2Pin8.aspis_core.field.decic.Decic.new AspisV2.aspis_core.field.decic.Decic.new
  rfl

theorem eq_aspis_core_field_quintic_Quintic_sub_loop_body : AspisV2Pin8.aspis_core.field.quintic.Quintic.sub_loop.body = AspisV2.aspis_core.field.quintic.Quintic.sub_loop.body := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.sub_loop.body AspisV2.aspis_core.field.quintic.Quintic.sub_loop.body
  try simp only [eq_aspis_core_field_quintic_P_U32]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_sub_loop : AspisV2Pin8.aspis_core.field.quintic.Quintic.sub_loop = AspisV2.aspis_core.field.quintic.Quintic.sub_loop := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.sub_loop AspisV2.aspis_core.field.quintic.Quintic.sub_loop
  try simp only [eq_aspis_core_field_quintic_Quintic_sub_loop_body]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_sub : AspisV2Pin8.aspis_core.field.quintic.Quintic.sub = AspisV2.aspis_core.field.quintic.Quintic.sub := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.sub AspisV2.aspis_core.field.quintic.Quintic.sub
  try simp only [eq_aspis_core_field_quintic_Quintic_sub_loop]
  try rfl

theorem eq_aspis_core_field_decic_Decic_sub : AspisV2Pin8.aspis_core.field.decic.Decic.sub = AspisV2.aspis_core.field.decic.Decic.sub := by
  unfold AspisV2Pin8.aspis_core.field.decic.Decic.sub AspisV2.aspis_core.field.decic.Decic.sub
  try simp only [eq_aspis_core_field_quintic_Quintic_sub]
  try rfl

theorem eq_aspis_core_field_decic_Decic_sub_f : AspisV2Pin8.aspis_core.field.decic.Decic.sub_f = AspisV2.aspis_core.field.decic.Decic.sub_f := by
  unfold AspisV2Pin8.aspis_core.field.decic.Decic.sub_f AspisV2.aspis_core.field.decic.Decic.sub_f
  try simp only [eq_aspis_core_field_quintic_Quintic_sub]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_write_le_bytes : AspisV2Pin8.aspis_core.field.quintic.Quintic.write_le_bytes = AspisV2.aspis_core.field.quintic.Quintic.write_le_bytes := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.write_le_bytes AspisV2.aspis_core.field.quintic.Quintic.write_le_bytes
  rfl

theorem eq_aspis_core_field_quintic_Quintic_to_le_bytes : AspisV2Pin8.aspis_core.field.quintic.Quintic.to_le_bytes = AspisV2.aspis_core.field.quintic.Quintic.to_le_bytes := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.to_le_bytes AspisV2.aspis_core.field.quintic.Quintic.to_le_bytes
  try simp only [eq_aspis_core_field_quintic_Quintic_write_le_bytes]
  try rfl

theorem eq_aspis_core_field_decic_Decic_to_le_bytes : AspisV2Pin8.aspis_core.field.decic.Decic.to_le_bytes = AspisV2.aspis_core.field.decic.Decic.to_le_bytes := by
  unfold AspisV2Pin8.aspis_core.field.decic.Decic.to_le_bytes AspisV2.aspis_core.field.decic.Decic.to_le_bytes
  try simp only [eq_aspis_core_field_quintic_Quintic_to_le_bytes]
  try rfl

theorem eq_aspis_core_field_quintic_red_u64 : AspisV2Pin8.aspis_core.field.quintic.red_u64 = AspisV2.aspis_core.field.quintic.red_u64 := by
  unfold AspisV2Pin8.aspis_core.field.quintic.red_u64 AspisV2.aspis_core.field.quintic.red_u64
  try simp only [eq_aspis_core_field_quintic_P_U64, eq_aspis_core_field_quintic_fold_m31]
  try rfl

theorem eq_aspis_core_field_quintic_DenseDot_finish : AspisV2Pin8.aspis_core.field.quintic.DenseDot.finish = AspisV2.aspis_core.field.quintic.DenseDot.finish := by
  unfold AspisV2Pin8.aspis_core.field.quintic.DenseDot.finish AspisV2.aspis_core.field.quintic.DenseDot.finish
  try simp only [eq_aspis_core_field_quintic_red_u64]
  try rfl

theorem eq_aspis_core_field_decic_DenseDotGF_finish : AspisV2Pin8.aspis_core.field.decic.DenseDotGF.finish = AspisV2.aspis_core.field.decic.DenseDotGF.finish := by
  unfold AspisV2Pin8.aspis_core.field.decic.DenseDotGF.finish AspisV2.aspis_core.field.decic.DenseDotGF.finish
  try simp only [eq_aspis_core_field_quintic_DenseDot_finish]
  try rfl

theorem eq_aspis_core_field_quintic_DenseDot_new : AspisV2Pin8.aspis_core.field.quintic.DenseDot.new = AspisV2.aspis_core.field.quintic.DenseDot.new := by
  unfold AspisV2Pin8.aspis_core.field.quintic.DenseDot.new AspisV2.aspis_core.field.quintic.DenseDot.new
  rfl

theorem eq_aspis_core_field_decic_DenseDotGF_new : AspisV2Pin8.aspis_core.field.decic.DenseDotGF.new = AspisV2.aspis_core.field.decic.DenseDotGF.new := by
  unfold AspisV2Pin8.aspis_core.field.decic.DenseDotGF.new AspisV2.aspis_core.field.decic.DenseDotGF.new
  try simp only [eq_aspis_core_field_quintic_DenseDot_new]
  try rfl

theorem eq_aspis_core_field_quintic_DenseDot_push : AspisV2Pin8.aspis_core.field.quintic.DenseDot.push = AspisV2.aspis_core.field.quintic.DenseDot.push := by
  unfold AspisV2Pin8.aspis_core.field.quintic.DenseDot.push AspisV2.aspis_core.field.quintic.DenseDot.push
  try simp only [eq_aspis_core_field_quintic_Quintic_mul_raw]
  try rfl

theorem eq_aspis_core_field_decic_DenseDotGF_push : AspisV2Pin8.aspis_core.field.decic.DenseDotGF.push = AspisV2.aspis_core.field.decic.DenseDotGF.push := by
  unfold AspisV2Pin8.aspis_core.field.decic.DenseDotGF.push AspisV2.aspis_core.field.decic.DenseDotGF.push
  try simp only [eq_aspis_core_field_quintic_DenseDot_push]
  try rfl

theorem eq_aspis_core_field_quintic_gamma_sample_f_M : AspisV2Pin8.aspis_core.field.quintic.gamma_sample_f.M = AspisV2.aspis_core.field.quintic.gamma_sample_f.M := by
  unfold AspisV2Pin8.aspis_core.field.quintic.gamma_sample_f.M AspisV2.aspis_core.field.quintic.gamma_sample_f.M
  rfl

theorem eq_aspis_core_field_quintic_gamma_sample_f_loop0_body : AspisV2Pin8.aspis_core.field.quintic.gamma_sample_f_loop0.body = AspisV2.aspis_core.field.quintic.gamma_sample_f_loop0.body := by
  unfold AspisV2Pin8.aspis_core.field.quintic.gamma_sample_f_loop0.body AspisV2.aspis_core.field.quintic.gamma_sample_f_loop0.body
  try simp only [eq_aspis_core_field_quintic_gamma_sample_f_M]
  try rfl

theorem eq_aspis_core_field_quintic_gamma_sample_f_loop0 : AspisV2Pin8.aspis_core.field.quintic.gamma_sample_f_loop0 = AspisV2.aspis_core.field.quintic.gamma_sample_f_loop0 := by
  unfold AspisV2Pin8.aspis_core.field.quintic.gamma_sample_f_loop0 AspisV2.aspis_core.field.quintic.gamma_sample_f_loop0
  try simp only [eq_aspis_core_field_quintic_gamma_sample_f_loop0_body]
  try rfl

theorem eq_aspis_core_field_quintic_gamma_sample_f_loop1_body : AspisV2Pin8.aspis_core.field.quintic.gamma_sample_f_loop1.body = AspisV2.aspis_core.field.quintic.gamma_sample_f_loop1.body := by
  unfold AspisV2Pin8.aspis_core.field.quintic.gamma_sample_f_loop1.body AspisV2.aspis_core.field.quintic.gamma_sample_f_loop1.body
  try simp only [eq_aspis_core_field_quintic_gamma_sample_f_M]
  try rfl

theorem eq_aspis_core_field_quintic_gamma_sample_f_loop1 : AspisV2Pin8.aspis_core.field.quintic.gamma_sample_f_loop1 = AspisV2.aspis_core.field.quintic.gamma_sample_f_loop1 := by
  unfold AspisV2Pin8.aspis_core.field.quintic.gamma_sample_f_loop1 AspisV2.aspis_core.field.quintic.gamma_sample_f_loop1
  try simp only [eq_aspis_core_field_quintic_gamma_sample_f_loop1_body]
  try rfl

theorem eq_aspis_core_field_quintic_gamma_sample_f : AspisV2Pin8.aspis_core.field.quintic.gamma_sample_f = AspisV2.aspis_core.field.quintic.gamma_sample_f := by
  unfold AspisV2Pin8.aspis_core.field.quintic.gamma_sample_f AspisV2.aspis_core.field.quintic.gamma_sample_f
  try simp only [eq_aspis_core_field_quintic_gamma_sample_f_M, eq_aspis_core_field_quintic_gamma_sample_f_loop0, eq_aspis_core_field_quintic_gamma_sample_f_loop1]
  try rfl

theorem eq_aspis_core_field_quintic_ordinary_sample_f_M : AspisV2Pin8.aspis_core.field.quintic.ordinary_sample_f.M = AspisV2.aspis_core.field.quintic.ordinary_sample_f.M := by
  unfold AspisV2Pin8.aspis_core.field.quintic.ordinary_sample_f.M AspisV2.aspis_core.field.quintic.ordinary_sample_f.M
  rfl

theorem eq_aspis_core_field_quintic_ordinary_sample_f : AspisV2Pin8.aspis_core.field.quintic.ordinary_sample_f = AspisV2.aspis_core.field.quintic.ordinary_sample_f := by
  unfold AspisV2Pin8.aspis_core.field.quintic.ordinary_sample_f AspisV2.aspis_core.field.quintic.ordinary_sample_f
  try simp only [eq_aspis_core_field_quintic_ordinary_sample_f_M]
  try rfl

theorem eq_aspis_core_field_decic_gamma_sample_g : AspisV2Pin8.aspis_core.field.decic.gamma_sample_g = AspisV2.aspis_core.field.decic.gamma_sample_g := by
  unfold AspisV2Pin8.aspis_core.field.decic.gamma_sample_g AspisV2.aspis_core.field.decic.gamma_sample_g
  try simp only [eq_aspis_core_field_quintic_gamma_sample_f, eq_aspis_core_field_quintic_ordinary_sample_f]
  try rfl

theorem eq_aspis_core_field_decic_ordinary_sample_g : AspisV2Pin8.aspis_core.field.decic.ordinary_sample_g = AspisV2.aspis_core.field.decic.ordinary_sample_g := by
  unfold AspisV2Pin8.aspis_core.field.decic.ordinary_sample_g AspisV2.aspis_core.field.decic.ordinary_sample_g
  try simp only [eq_aspis_core_field_quintic_ordinary_sample_f]
  try rfl

theorem eq_aspis_core_field_quintic_FROB1 : AspisV2Pin8.aspis_core.field.quintic.FROB1 = AspisV2.aspis_core.field.quintic.FROB1 := by
  unfold AspisV2Pin8.aspis_core.field.quintic.FROB1 AspisV2.aspis_core.field.quintic.FROB1
  rfl

theorem eq_aspis_core_field_quintic_FROB2 : AspisV2Pin8.aspis_core.field.quintic.FROB2 = AspisV2.aspis_core.field.quintic.FROB2 := by
  unfold AspisV2Pin8.aspis_core.field.quintic.FROB2 AspisV2.aspis_core.field.quintic.FROB2
  rfl

theorem eq_aspis_core_field_quintic_Prepared_mul : AspisV2Pin8.aspis_core.field.quintic.Prepared.mul = AspisV2.aspis_core.field.quintic.Prepared.mul := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Prepared.mul AspisV2.aspis_core.field.quintic.Prepared.mul
  try simp only [eq_aspis_core_field_quintic_fold_m31, eq_aspis_core_field_quintic_red1]
  try rfl

theorem eq_aspis_core_field_quintic_Prepared_mul_add : AspisV2Pin8.aspis_core.field.quintic.Prepared.mul_add = AspisV2.aspis_core.field.quintic.Prepared.mul_add := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Prepared.mul_add AspisV2.aspis_core.field.quintic.Prepared.mul_add
  try simp only [eq_aspis_core_field_quintic_fold_m31, eq_aspis_core_field_quintic_red1]
  try rfl

theorem eq_aspis_core_field_quintic_Prepared_new : AspisV2Pin8.aspis_core.field.quintic.Prepared.new = AspisV2.aspis_core.field.quintic.Prepared.new := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Prepared.new AspisV2.aspis_core.field.quintic.Prepared.new
  try simp only [eq_aspis_core_field_quintic_red1]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_Insts_CoreCloneClone_clone : AspisV2Pin8.aspis_core.field.quintic.Quintic.Insts.CoreCloneClone.clone = AspisV2.aspis_core.field.quintic.Quintic.Insts.CoreCloneClone.clone := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.Insts.CoreCloneClone.clone AspisV2.aspis_core.field.quintic.Quintic.Insts.CoreCloneClone.clone
  rfl

theorem eq_aspis_core_field_quintic_Quintic_Insts_CoreCloneClone : AspisV2Pin8.aspis_core.field.quintic.Quintic.Insts.CoreCloneClone = AspisV2.aspis_core.field.quintic.Quintic.Insts.CoreCloneClone := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.Insts.CoreCloneClone AspisV2.aspis_core.field.quintic.Quintic.Insts.CoreCloneClone
  try simp only [eq_aspis_core_field_quintic_Quintic_Insts_CoreCloneClone_clone]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_Insts_CoreCmpPartialEqQuintic : AspisV2Pin8.aspis_core.field.quintic.Quintic.Insts.CoreCmpPartialEqQuintic = AspisV2.aspis_core.field.quintic.Quintic.Insts.CoreCmpPartialEqQuintic := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.Insts.CoreCmpPartialEqQuintic AspisV2.aspis_core.field.quintic.Quintic.Insts.CoreCmpPartialEqQuintic
  try simp only [eq_aspis_core_field_quintic_Quintic_Insts_CoreCmpPartialEqQuintic_eq]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_Insts_CoreMarkerCopy : AspisV2Pin8.aspis_core.field.quintic.Quintic.Insts.CoreMarkerCopy = AspisV2.aspis_core.field.quintic.Quintic.Insts.CoreMarkerCopy := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.Insts.CoreMarkerCopy AspisV2.aspis_core.field.quintic.Quintic.Insts.CoreMarkerCopy
  try simp only [eq_aspis_core_field_quintic_Quintic_Insts_CoreCloneClone]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_add_m31 : AspisV2Pin8.aspis_core.field.quintic.Quintic.add_m31 = AspisV2.aspis_core.field.quintic.Quintic.add_m31 := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.add_m31 AspisV2.aspis_core.field.quintic.Quintic.add_m31
  try simp only [eq_aspis_core_field_quintic_P_U32]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_double : AspisV2Pin8.aspis_core.field.quintic.Quintic.double = AspisV2.aspis_core.field.quintic.Quintic.double := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.double AspisV2.aspis_core.field.quintic.Quintic.double
  try simp only [eq_aspis_core_field_quintic_Quintic_add]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_from_m31 : AspisV2Pin8.aspis_core.field.quintic.Quintic.from_m31 = AspisV2.aspis_core.field.quintic.Quintic.from_m31 := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.from_m31 AspisV2.aspis_core.field.quintic.Quintic.from_m31
  rfl

theorem eq_aspis_core_field_quintic_Quintic_square : AspisV2Pin8.aspis_core.field.quintic.Quintic.square = AspisV2.aspis_core.field.quintic.Quintic.square := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.square AspisV2.aspis_core.field.quintic.Quintic.square
  try simp only [eq_aspis_core_field_quintic_fold_m31, eq_aspis_core_field_quintic_red1]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_pow5 : AspisV2Pin8.aspis_core.field.quintic.Quintic.pow5 = AspisV2.aspis_core.field.quintic.Quintic.pow5 := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.pow5 AspisV2.aspis_core.field.quintic.Quintic.pow5
  try simp only [eq_aspis_core_field_quintic_Quintic_mul, eq_aspis_core_field_quintic_Quintic_square]
  try rfl

theorem eq_aspis_core_field_quintic_QuinticCirclePoint_Insts_CoreCmpPartialEqQuinticCirclePoint_eq : AspisV2Pin8.aspis_core.field.quintic.QuinticCirclePoint.Insts.CoreCmpPartialEqQuinticCirclePoint.eq = AspisV2.aspis_core.field.quintic.QuinticCirclePoint.Insts.CoreCmpPartialEqQuinticCirclePoint.eq := by
  unfold AspisV2Pin8.aspis_core.field.quintic.QuinticCirclePoint.Insts.CoreCmpPartialEqQuinticCirclePoint.eq AspisV2.aspis_core.field.quintic.QuinticCirclePoint.Insts.CoreCmpPartialEqQuinticCirclePoint.eq
  try simp only [eq_aspis_core_field_quintic_Quintic_Insts_CoreCmpPartialEqQuintic_eq]
  try rfl

theorem eq_aspis_core_field_quintic_ScalarDot_finish : AspisV2Pin8.aspis_core.field.quintic.ScalarDot.finish = AspisV2.aspis_core.field.quintic.ScalarDot.finish := by
  unfold AspisV2Pin8.aspis_core.field.quintic.ScalarDot.finish AspisV2.aspis_core.field.quintic.ScalarDot.finish
  try simp only [eq_aspis_core_field_quintic_red_u64]
  try rfl

theorem eq_aspis_core_field_quintic_ScalarDot_new : AspisV2Pin8.aspis_core.field.quintic.ScalarDot.new = AspisV2.aspis_core.field.quintic.ScalarDot.new := by
  unfold AspisV2Pin8.aspis_core.field.quintic.ScalarDot.new AspisV2.aspis_core.field.quintic.ScalarDot.new
  rfl

theorem eq_aspis_core_field_quintic_ScalarDot_push : AspisV2Pin8.aspis_core.field.quintic.ScalarDot.push = AspisV2.aspis_core.field.quintic.ScalarDot.push := by
  unfold AspisV2Pin8.aspis_core.field.quintic.ScalarDot.push AspisV2.aspis_core.field.quintic.ScalarDot.push
  try simp only [eq_aspis_core_field_quintic_fold_m31]
  try rfl

theorem eq_aspis_core_field_quintic_frob_apply : AspisV2Pin8.aspis_core.field.quintic.frob_apply = AspisV2.aspis_core.field.quintic.frob_apply := by
  unfold AspisV2Pin8.aspis_core.field.quintic.frob_apply AspisV2.aspis_core.field.quintic.frob_apply
  try simp only [eq_aspis_core_field_quintic_fold_m31, eq_aspis_core_field_quintic_red1]
  try rfl

theorem eq_aspis_core_field_quintic_m31_mul_fast : AspisV2Pin8.aspis_core.field.quintic.m31_mul_fast = AspisV2.aspis_core.field.quintic.m31_mul_fast := by
  unfold AspisV2Pin8.aspis_core.field.quintic.m31_mul_fast AspisV2.aspis_core.field.quintic.m31_mul_fast
  try simp only [eq_aspis_core_field_quintic_red1]
  try rfl

theorem eq_aspis_core_field_quintic_m31_sqn_loop_body : AspisV2Pin8.aspis_core.field.quintic.m31_sqn_loop.body = AspisV2.aspis_core.field.quintic.m31_sqn_loop.body := by
  unfold AspisV2Pin8.aspis_core.field.quintic.m31_sqn_loop.body AspisV2.aspis_core.field.quintic.m31_sqn_loop.body
  try simp only [eq_aspis_core_field_quintic_m31_mul_fast]
  try rfl

theorem eq_aspis_core_field_quintic_m31_sqn_loop : AspisV2Pin8.aspis_core.field.quintic.m31_sqn_loop = AspisV2.aspis_core.field.quintic.m31_sqn_loop := by
  unfold AspisV2Pin8.aspis_core.field.quintic.m31_sqn_loop AspisV2.aspis_core.field.quintic.m31_sqn_loop
  try simp only [eq_aspis_core_field_quintic_m31_sqn_loop_body]
  try rfl

theorem eq_aspis_core_field_quintic_m31_sqn : AspisV2Pin8.aspis_core.field.quintic.m31_sqn = AspisV2.aspis_core.field.quintic.m31_sqn := by
  unfold AspisV2Pin8.aspis_core.field.quintic.m31_sqn AspisV2.aspis_core.field.quintic.m31_sqn
  try simp only [eq_aspis_core_field_quintic_m31_sqn_loop]
  try rfl

theorem eq_aspis_core_field_quintic_m31_inv : AspisV2Pin8.aspis_core.field.quintic.m31_inv = AspisV2.aspis_core.field.quintic.m31_inv := by
  unfold AspisV2Pin8.aspis_core.field.quintic.m31_inv AspisV2.aspis_core.field.quintic.m31_inv
  try simp only [eq_aspis_core_field_quintic_m31_mul_fast, eq_aspis_core_field_quintic_m31_sqn]
  try rfl

theorem eq_aspis_core_field_quintic_inv_f : AspisV2Pin8.aspis_core.field.quintic.inv_f = AspisV2.aspis_core.field.quintic.inv_f := by
  unfold AspisV2Pin8.aspis_core.field.quintic.inv_f AspisV2.aspis_core.field.quintic.inv_f
  try simp only [eq_aspis_core_field_quintic_FROB1, eq_aspis_core_field_quintic_FROB2, eq_aspis_core_field_quintic_Quintic_Insts_CoreCmpPartialEqQuintic_eq, eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_field_quintic_Quintic_mul, eq_aspis_core_field_quintic_Quintic_mul_m31, eq_aspis_core_field_quintic_fold_m31, eq_aspis_core_field_quintic_frob_apply, eq_aspis_core_field_quintic_m31_inv, eq_aspis_core_field_quintic_red1]
  try rfl

theorem eq_aspis_core_field_quintic_circle_point_from_param_f : AspisV2Pin8.aspis_core.field.quintic.circle_point_from_param_f = AspisV2.aspis_core.field.quintic.circle_point_from_param_f := by
  unfold AspisV2Pin8.aspis_core.field.quintic.circle_point_from_param_f AspisV2.aspis_core.field.quintic.circle_point_from_param_f
  try simp only [eq_aspis_core_field_quintic_Quintic_ONE, eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_double, eq_aspis_core_field_quintic_Quintic_mul, eq_aspis_core_field_quintic_Quintic_square, eq_aspis_core_field_quintic_Quintic_sub, eq_aspis_core_field_quintic_inv_f]
  try rfl

theorem eq_aspis_core_field_quintic_double_x_f : AspisV2Pin8.aspis_core.field.quintic.double_x_f = AspisV2.aspis_core.field.quintic.double_x_f := by
  unfold AspisV2Pin8.aspis_core.field.quintic.double_x_f AspisV2.aspis_core.field.quintic.double_x_f
  try simp only [eq_aspis_core_field_quintic_Quintic_ONE, eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_square, eq_aspis_core_field_quintic_Quintic_sub]
  try rfl

theorem eq_aspis_core_field_quintic_m31_dot_loop_body : AspisV2Pin8.aspis_core.field.quintic.m31_dot_loop.body = AspisV2.aspis_core.field.quintic.m31_dot_loop.body := by
  unfold AspisV2Pin8.aspis_core.field.quintic.m31_dot_loop.body AspisV2.aspis_core.field.quintic.m31_dot_loop.body
  try simp only [eq_aspis_core_field_quintic_ScalarDot_push]
  try rfl

theorem eq_aspis_core_field_quintic_m31_dot_loop : AspisV2Pin8.aspis_core.field.quintic.m31_dot_loop = AspisV2.aspis_core.field.quintic.m31_dot_loop := by
  unfold AspisV2Pin8.aspis_core.field.quintic.m31_dot_loop AspisV2.aspis_core.field.quintic.m31_dot_loop
  try simp only [eq_aspis_core_field_quintic_m31_dot_loop_body]
  try rfl

theorem eq_aspis_core_field_quintic_m31_dot : AspisV2Pin8.aspis_core.field.quintic.m31_dot = AspisV2.aspis_core.field.quintic.m31_dot := by
  unfold AspisV2Pin8.aspis_core.field.quintic.m31_dot AspisV2.aspis_core.field.quintic.m31_dot
  try simp only [eq_aspis_core_field_quintic_ScalarDot_finish, eq_aspis_core_field_quintic_ScalarDot_new, eq_aspis_core_field_quintic_m31_dot_loop]
  try rfl

theorem eq_aspis_core_field_quintic_pack_base4 : AspisV2Pin8.aspis_core.field.quintic.pack_base4 = AspisV2.aspis_core.field.quintic.pack_base4 := by
  unfold AspisV2Pin8.aspis_core.field.quintic.pack_base4 AspisV2.aspis_core.field.quintic.pack_base4
  try simp only [eq_aspis_core_field_quintic_red1]
  try rfl

theorem eq_aspis_core_field_quintic_sum_products4 : AspisV2Pin8.aspis_core.field.quintic.sum_products4 = AspisV2.aspis_core.field.quintic.sum_products4 := by
  unfold AspisV2Pin8.aspis_core.field.quintic.sum_products4 AspisV2.aspis_core.field.quintic.sum_products4
  try simp only [eq_aspis_core_field_quintic_DenseDot_finish, eq_aspis_core_field_quintic_DenseDot_new, eq_aspis_core_field_quintic_DenseDot_push]
  try rfl

theorem eq_aspis_core_r0_FIBRE_COUNT : AspisV2Pin8.aspis_core.r0.FIBRE_COUNT = AspisV2.aspis_core.r0.FIBRE_COUNT := by
  unfold AspisV2Pin8.aspis_core.r0.FIBRE_COUNT AspisV2.aspis_core.r0.FIBRE_COUNT
  rfl

theorem eq_aspis_core_r0_domain_FibreIndex_get : AspisV2Pin8.aspis_core.r0.domain.FibreIndex.get = AspisV2.aspis_core.r0.domain.FibreIndex.get := by
  unfold AspisV2Pin8.aspis_core.r0.domain.FibreIndex.get AspisV2.aspis_core.r0.domain.FibreIndex.get
  rfl

theorem eq_aspis_core_r0_domain_FibreIndex_new : AspisV2Pin8.aspis_core.r0.domain.FibreIndex.new = AspisV2.aspis_core.r0.domain.FibreIndex.new := by
  unfold AspisV2Pin8.aspis_core.r0.domain.FibreIndex.new AspisV2.aspis_core.r0.domain.FibreIndex.new
  try simp only [eq_aspis_core_r0_FIBRE_COUNT]
  try rfl

theorem eq_aspis_core_r0_heap_filled_closure_Insts_CoreOpsFunctionFnOnceTupleTryReserveErrorError_call_once {T : Type _} : @AspisV2Pin8.aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError.call_once T = @AspisV2.aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError.call_once T := by
  unfold AspisV2Pin8.aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError.call_once AspisV2.aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError.call_once
  rfl

theorem eq_aspis_core_r0_heap_filled_closure_Insts_CoreOpsFunctionFnOnceTupleTryReserveErrorError {T : Type _} : @AspisV2Pin8.aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError T = @AspisV2.aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError T := by
  unfold AspisV2Pin8.aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError AspisV2.aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError
  try simp only [eq_aspis_core_r0_heap_filled_closure_Insts_CoreOpsFunctionFnOnceTupleTryReserveErrorError_call_once]
  try rfl

theorem eq_aspis_core_r0_heap_filled {T : Type _} : @AspisV2Pin8.aspis_core.r0.heap.filled T = @AspisV2.aspis_core.r0.heap.filled T := by
  unfold AspisV2Pin8.aspis_core.r0.heap.filled AspisV2.aspis_core.r0.heap.filled
  try simp only [eq_aspis_core_r0_heap_filled_closure_Insts_CoreOpsFunctionFnOnceTupleTryReserveErrorError]
  try rfl

theorem eq_aspis_core_r0_merkle_C1_TAG : AspisV2Pin8.aspis_core.r0.merkle.C1_TAG = AspisV2.aspis_core.r0.merkle.C1_TAG := by
  unfold AspisV2Pin8.aspis_core.r0.merkle.C1_TAG AspisV2.aspis_core.r0.merkle.C1_TAG
  rfl

theorem eq_aspis_core_r0_merkle_C2_TAG : AspisV2Pin8.aspis_core.r0.merkle.C2_TAG = AspisV2.aspis_core.r0.merkle.C2_TAG := by
  unfold AspisV2Pin8.aspis_core.r0.merkle.C2_TAG AspisV2.aspis_core.r0.merkle.C2_TAG
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_BASE_COLS : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.BASE_COLS = AspisV2.aspis_r1_cost_probe.f5w24_format.BASE_COLS := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.BASE_COLS AspisV2.aspis_r1_cost_probe.f5w24_format.BASE_COLS
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_F_BYTES : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.F_BYTES = AspisV2.aspis_r1_cost_probe.f5w24_format.F_BYTES := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.F_BYTES AspisV2.aspis_r1_cost_probe.f5w24_format.F_BYTES
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_C1_POINT_BYTES : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.C1_POINT_BYTES = AspisV2.aspis_r1_cost_probe.f5w24_format.C1_POINT_BYTES := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.C1_POINT_BYTES AspisV2.aspis_r1_cost_probe.f5w24_format.C1_POINT_BYTES
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_BASE_COLS, eq_aspis_r1_cost_probe_f5w24_format_F_BYTES]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_C1_LEAF_BYTES : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.C1_LEAF_BYTES = AspisV2.aspis_r1_cost_probe.f5w24_format.C1_LEAF_BYTES := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.C1_LEAF_BYTES AspisV2.aspis_r1_cost_probe.f5w24_format.C1_LEAF_BYTES
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_C1_POINT_BYTES]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_C2_POINT_BYTES : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.C2_POINT_BYTES = AspisV2.aspis_r1_cost_probe.f5w24_format.C2_POINT_BYTES := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.C2_POINT_BYTES AspisV2.aspis_r1_cost_probe.f5w24_format.C2_POINT_BYTES
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_F_BYTES]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_C2_LEAF_BYTES : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.C2_LEAF_BYTES = AspisV2.aspis_r1_cost_probe.f5w24_format.C2_LEAF_BYTES := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.C2_LEAF_BYTES AspisV2.aspis_r1_cost_probe.f5w24_format.C2_LEAF_BYTES
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_C2_POINT_BYTES]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_G_BYTES : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.G_BYTES = AspisV2.aspis_r1_cost_probe.f5w24_format.G_BYTES := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.G_BYTES AspisV2.aspis_r1_cost_probe.f5w24_format.G_BYTES
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_CERTIFICATE_BYTES : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.CERTIFICATE_BYTES = AspisV2.aspis_r1_cost_probe.f5w24_format.CERTIFICATE_BYTES := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.CERTIFICATE_BYTES AspisV2.aspis_r1_cost_probe.f5w24_format.CERTIFICATE_BYTES
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_G_BYTES]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_COLS : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.COLS = AspisV2.aspis_r1_cost_probe.f5w24_format.COLS := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.COLS AspisV2.aspis_r1_cost_probe.f5w24_format.COLS
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_FINAL_BYTES : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.FINAL_BYTES = AspisV2.aspis_r1_cost_probe.f5w24_format.FINAL_BYTES := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.FINAL_BYTES AspisV2.aspis_r1_cost_probe.f5w24_format.FINAL_BYTES
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_G_BYTES]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_FOLDED_LEAF_BYTES : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.FOLDED_LEAF_BYTES = AspisV2.aspis_r1_cost_probe.f5w24_format.FOLDED_LEAF_BYTES := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.FOLDED_LEAF_BYTES AspisV2.aspis_r1_cost_probe.f5w24_format.FOLDED_LEAF_BYTES
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_G_BYTES]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_FOLDED_ROOT_BYTES : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.FOLDED_ROOT_BYTES = AspisV2.aspis_r1_cost_probe.f5w24_format.FOLDED_ROOT_BYTES := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.FOLDED_ROOT_BYTES AspisV2.aspis_r1_cost_probe.f5w24_format.FOLDED_ROOT_BYTES
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_FOLD_ROUND_COEFFS : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.FOLD_ROUND_COEFFS = AspisV2.aspis_r1_cost_probe.f5w24_format.FOLD_ROUND_COEFFS := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.FOLD_ROUND_COEFFS AspisV2.aspis_r1_cost_probe.f5w24_format.FOLD_ROUND_COEFFS
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_QUERIES : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.QUERIES = AspisV2.aspis_r1_cost_probe.f5w24_format.QUERIES := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.QUERIES AspisV2.aspis_r1_cost_probe.f5w24_format.QUERIES
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_GEOMETRY_BYTES : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.GEOMETRY_BYTES = AspisV2.aspis_r1_cost_probe.f5w24_format.GEOMETRY_BYTES := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.GEOMETRY_BYTES AspisV2.aspis_r1_cost_probe.f5w24_format.GEOMETRY_BYTES
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_QUERIES]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_HEADER_BYTES : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.HEADER_BYTES = AspisV2.aspis_r1_cost_probe.f5w24_format.HEADER_BYTES := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.HEADER_BYTES AspisV2.aspis_r1_cost_probe.f5w24_format.HEADER_BYTES
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_INACTIVE_BYTES : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.INACTIVE_BYTES = AspisV2.aspis_r1_cost_probe.f5w24_format.INACTIVE_BYTES := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.INACTIVE_BYTES AspisV2.aspis_r1_cost_probe.f5w24_format.INACTIVE_BYTES
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_MAGIC : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.MAGIC = AspisV2.aspis_r1_cost_probe.f5w24_format.MAGIC := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.MAGIC AspisV2.aspis_r1_cost_probe.f5w24_format.MAGIC
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_SLOT_NODES : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.SLOT_NODES = AspisV2.aspis_r1_cost_probe.f5w24_format.SLOT_NODES := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.SLOT_NODES AspisV2.aspis_r1_cost_probe.f5w24_format.SLOT_NODES
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_NODES_BYTES : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.NODES_BYTES = AspisV2.aspis_r1_cost_probe.f5w24_format.NODES_BYTES := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.NODES_BYTES AspisV2.aspis_r1_cost_probe.f5w24_format.NODES_BYTES
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_SLOT_NODES]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_OFF_HEADER : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.OFF_HEADER = AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_HEADER := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.OFF_HEADER AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_HEADER
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_OFF_SEMANTIC : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.OFF_SEMANTIC = AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_SEMANTIC := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.OFF_SEMANTIC AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_SEMANTIC
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_HEADER_BYTES, eq_aspis_r1_cost_probe_f5w24_format_OFF_HEADER]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_SEM_ROUND_COEFFS : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.SEM_ROUND_COEFFS = AspisV2.aspis_r1_cost_probe.f5w24_format.SEM_ROUND_COEFFS := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.SEM_ROUND_COEFFS AspisV2.aspis_r1_cost_probe.f5w24_format.SEM_ROUND_COEFFS
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_SEMANTIC_PREFIX_BYTES : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.SEMANTIC_PREFIX_BYTES = AspisV2.aspis_r1_cost_probe.f5w24_format.SEMANTIC_PREFIX_BYTES := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.SEMANTIC_PREFIX_BYTES AspisV2.aspis_r1_cost_probe.f5w24_format.SEMANTIC_PREFIX_BYTES
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_COLS, eq_aspis_r1_cost_probe_f5w24_format_F_BYTES, eq_aspis_r1_cost_probe_f5w24_format_SEM_ROUND_COEFFS]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_SEMANTIC_BYTES : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.SEMANTIC_BYTES = AspisV2.aspis_r1_cost_probe.f5w24_format.SEMANTIC_BYTES := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.SEMANTIC_BYTES AspisV2.aspis_r1_cost_probe.f5w24_format.SEMANTIC_BYTES
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_SEMANTIC_PREFIX_BYTES]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_OFF_OOD : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.OFF_OOD = AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_OOD := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.OFF_OOD AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_OOD
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_OFF_SEMANTIC, eq_aspis_r1_cost_probe_f5w24_format_SEMANTIC_BYTES]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_OOD_POINTS : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.OOD_POINTS = AspisV2.aspis_r1_cost_probe.f5w24_format.OOD_POINTS := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.OOD_POINTS AspisV2.aspis_r1_cost_probe.f5w24_format.OOD_POINTS
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_OOD_ENDPOINTS_BYTES : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.OOD_ENDPOINTS_BYTES = AspisV2.aspis_r1_cost_probe.f5w24_format.OOD_ENDPOINTS_BYTES := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.OOD_ENDPOINTS_BYTES AspisV2.aspis_r1_cost_probe.f5w24_format.OOD_ENDPOINTS_BYTES
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_COLS, eq_aspis_r1_cost_probe_f5w24_format_F_BYTES, eq_aspis_r1_cost_probe_f5w24_format_OOD_POINTS]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_OFF_INACTIVE : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.OFF_INACTIVE = AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_INACTIVE := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.OFF_INACTIVE AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_INACTIVE
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_OFF_OOD, eq_aspis_r1_cost_probe_f5w24_format_OOD_ENDPOINTS_BYTES]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_OFF_ROUND0 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.OFF_ROUND0 = AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_ROUND0 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.OFF_ROUND0 AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_ROUND0
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_INACTIVE_BYTES, eq_aspis_r1_cost_probe_f5w24_format_OFF_INACTIVE]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_ROUND_BYTES : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.ROUND_BYTES = AspisV2.aspis_r1_cost_probe.f5w24_format.ROUND_BYTES := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.ROUND_BYTES AspisV2.aspis_r1_cost_probe.f5w24_format.ROUND_BYTES
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_FOLD_ROUND_COEFFS, eq_aspis_r1_cost_probe_f5w24_format_G_BYTES]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_OFF_FOLDED_ROOT : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.OFF_FOLDED_ROOT = AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_FOLDED_ROOT := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.OFF_FOLDED_ROOT AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_FOLDED_ROOT
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_OFF_ROUND0, eq_aspis_r1_cost_probe_f5w24_format_ROUND_BYTES]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_OFF_ROUND1 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.OFF_ROUND1 = AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_ROUND1 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.OFF_ROUND1 AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_ROUND1
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_FOLDED_ROOT_BYTES, eq_aspis_r1_cost_probe_f5w24_format_OFF_FOLDED_ROOT]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_OFF_FINAL : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.OFF_FINAL = AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_FINAL := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.OFF_FINAL AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_FINAL
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_OFF_ROUND1, eq_aspis_r1_cost_probe_f5w24_format_ROUND_BYTES]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_OFF_OPENINGS : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.OFF_OPENINGS = AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_OPENINGS := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.OFF_OPENINGS AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_OPENINGS
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_FINAL_BYTES, eq_aspis_r1_cost_probe_f5w24_format_OFF_FINAL]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_OPENING_BYTES : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.OPENING_BYTES = AspisV2.aspis_r1_cost_probe.f5w24_format.OPENING_BYTES := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.OPENING_BYTES AspisV2.aspis_r1_cost_probe.f5w24_format.OPENING_BYTES
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_C1_LEAF_BYTES, eq_aspis_r1_cost_probe_f5w24_format_C2_LEAF_BYTES, eq_aspis_r1_cost_probe_f5w24_format_FOLDED_LEAF_BYTES]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_OPENINGS_BYTES : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.OPENINGS_BYTES = AspisV2.aspis_r1_cost_probe.f5w24_format.OPENINGS_BYTES := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.OPENINGS_BYTES AspisV2.aspis_r1_cost_probe.f5w24_format.OPENINGS_BYTES
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_OPENING_BYTES, eq_aspis_r1_cost_probe_f5w24_format_QUERIES]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_OFF_NODES : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.OFF_NODES = AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_NODES := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.OFF_NODES AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_NODES
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_OFF_OPENINGS, eq_aspis_r1_cost_probe_f5w24_format_OPENINGS_BYTES]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_OFF_CERTIFICATE : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.OFF_CERTIFICATE = AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_CERTIFICATE := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.OFF_CERTIFICATE AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_CERTIFICATE
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_NODES_BYTES, eq_aspis_r1_cost_probe_f5w24_format_OFF_NODES]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_OFF_GEOMETRY : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.OFF_GEOMETRY = AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_GEOMETRY := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.OFF_GEOMETRY AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_GEOMETRY
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_CERTIFICATE_BYTES, eq_aspis_r1_cost_probe_f5w24_format_OFF_CERTIFICATE]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_PROOF_BYTES : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.PROOF_BYTES = AspisV2.aspis_r1_cost_probe.f5w24_format.PROOF_BYTES := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.PROOF_BYTES AspisV2.aspis_r1_cost_probe.f5w24_format.PROOF_BYTES
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_GEOMETRY_BYTES, eq_aspis_r1_cost_probe_f5w24_format_OFF_GEOMETRY]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_TREE_LEVELS : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.TREE_LEVELS = AspisV2.aspis_r1_cost_probe.f5w24_format.TREE_LEVELS := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.TREE_LEVELS AspisV2.aspis_r1_cost_probe.f5w24_format.TREE_LEVELS
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_scan_words_canonical_HIGHS : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.scan_words_canonical.HIGHS = AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical.HIGHS := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.scan_words_canonical.HIGHS AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical.HIGHS
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_scan_words_canonical_ONES : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.scan_words_canonical.ONES = AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical.ONES := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.scan_words_canonical.ONES AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical.ONES
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_scan_words_canonical_loop0_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.scan_words_canonical_loop0.body = AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical_loop0.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.scan_words_canonical_loop0.body AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical_loop0.body
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_scan_words_canonical_ONES]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_scan_words_canonical_loop0 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.scan_words_canonical_loop0 = AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical_loop0 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.scan_words_canonical_loop0 AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical_loop0
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_scan_words_canonical_loop0_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_scan_words_canonical_loop1_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.scan_words_canonical_loop1.body = AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical_loop1.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.scan_words_canonical_loop1.body AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical_loop1.body
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_scan_words_canonical_ONES]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_scan_words_canonical_loop1 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.scan_words_canonical_loop1 = AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical_loop1 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.scan_words_canonical_loop1 AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical_loop1
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_scan_words_canonical_loop1_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_scan_words_canonical : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.scan_words_canonical = AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.scan_words_canonical AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical
  try simp only [eq_aspis_core_field_P, eq_aspis_r1_cost_probe_f5w24_format_scan_words_canonical_HIGHS, eq_aspis_r1_cost_probe_f5w24_format_scan_words_canonical_loop0, eq_aspis_r1_cost_probe_f5w24_format_scan_words_canonical_loop1]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_canonical_scan_f5_loop_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.canonical_scan_f5_loop.body = AspisV2.aspis_r1_cost_probe.f5w24_format.canonical_scan_f5_loop.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.canonical_scan_f5_loop.body AspisV2.aspis_r1_cost_probe.f5w24_format.canonical_scan_f5_loop.body
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_C1_LEAF_BYTES, eq_aspis_r1_cost_probe_f5w24_format_C2_LEAF_BYTES, eq_aspis_r1_cost_probe_f5w24_format_FOLDED_LEAF_BYTES, eq_aspis_r1_cost_probe_f5w24_format_OPENING_BYTES, eq_aspis_r1_cost_probe_f5w24_format_scan_words_canonical]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_canonical_scan_f5_loop : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.canonical_scan_f5_loop = AspisV2.aspis_r1_cost_probe.f5w24_format.canonical_scan_f5_loop := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.canonical_scan_f5_loop AspisV2.aspis_r1_cost_probe.f5w24_format.canonical_scan_f5_loop
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_canonical_scan_f5_loop_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_canonical_scan_f5 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.canonical_scan_f5 = AspisV2.aspis_r1_cost_probe.f5w24_format.canonical_scan_f5 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.canonical_scan_f5 AspisV2.aspis_r1_cost_probe.f5w24_format.canonical_scan_f5
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_OFF_FOLDED_ROOT, eq_aspis_r1_cost_probe_f5w24_format_OFF_NODES, eq_aspis_r1_cost_probe_f5w24_format_OFF_OOD, eq_aspis_r1_cost_probe_f5w24_format_OFF_OPENINGS, eq_aspis_r1_cost_probe_f5w24_format_OFF_ROUND1, eq_aspis_r1_cost_probe_f5w24_format_QUERIES, eq_aspis_r1_cost_probe_f5w24_format_canonical_scan_f5_loop, eq_aspis_r1_cost_probe_f5w24_format_scan_words_canonical]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_row_shape_f5 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.row_shape_f5 = AspisV2.aspis_r1_cost_probe.f5w24_format.row_shape_f5 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.row_shape_f5 AspisV2.aspis_r1_cost_probe.f5w24_format.row_shape_f5
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_COLS, eq_aspis_r1_cost_probe_f5w24_format_F_BYTES, eq_aspis_r1_cost_probe_f5w24_format_SEM_ROUND_COEFFS]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_parse_record_f5 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.parse_record_f5 = AspisV2.aspis_r1_cost_probe.f5w24_format.parse_record_f5 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.parse_record_f5 AspisV2.aspis_r1_cost_probe.f5w24_format.parse_record_f5
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_row_shape_f5]
  try rfl

theorem eq_aspis_r1_cost_probe_transport_Variant_tag : AspisV2Pin8.aspis_r1_cost_probe.transport.Variant.tag = AspisV2.aspis_r1_cost_probe.transport.Variant.tag := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.transport.Variant.tag AspisV2.aspis_r1_cost_probe.transport.Variant.tag
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_parse_shape_f5 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.parse_shape_f5 = AspisV2.aspis_r1_cost_probe.f5w24_format.parse_shape_f5 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.parse_shape_f5 AspisV2.aspis_r1_cost_probe.f5w24_format.parse_shape_f5
  try simp only [eq_Slice_Insts_CoreCmpPartialEqArray, eq_aspis_r1_cost_probe_f5w24_format_MAGIC, eq_aspis_r1_cost_probe_f5w24_format_PROOF_BYTES, eq_aspis_r1_cost_probe_transport_Variant_tag]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_slot_offset_loop_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.slot_offset_loop.body = AspisV2.aspis_r1_cost_probe.f5w24_format.slot_offset_loop.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.slot_offset_loop.body AspisV2.aspis_r1_cost_probe.f5w24_format.slot_offset_loop.body
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_SLOT_NODES]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_slot_offset_loop : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.slot_offset_loop = AspisV2.aspis_r1_cost_probe.f5w24_format.slot_offset_loop := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.slot_offset_loop AspisV2.aspis_r1_cost_probe.f5w24_format.slot_offset_loop
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_slot_offset_loop_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_format_slot_offset : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.slot_offset = AspisV2.aspis_r1_cost_probe.f5w24_format.slot_offset := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.slot_offset AspisV2.aspis_r1_cost_probe.f5w24_format.slot_offset
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_OFF_NODES, eq_aspis_r1_cost_probe_f5w24_format_slot_offset_loop]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_PrefixedNode_digest_mut : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode.digest_mut = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode.digest_mut := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode.digest_mut AspisV2.aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode.digest_mut
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_PrefixedNode_new_parent_prefixed : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode.new_parent_prefixed = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode.new_parent_prefixed := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode.new_parent_prefixed AspisV2.aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode.new_parent_prefixed
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_ROW_CLAIMS : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.ROW_CLAIMS = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.ROW_CLAIMS := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.ROW_CLAIMS AspisV2.aspis_r1_cost_probe.f5w24_one_tx.ROW_CLAIMS
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_ROW_ROUND : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.ROW_ROUND = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.ROW_ROUND := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.ROW_ROUND AspisV2.aspis_r1_cost_probe.f5w24_one_tx.ROW_ROUND
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_batch_leaf_into_f5_FOLD_OFF : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.batch_leaf_into_f5.FOLD_OFF = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.batch_leaf_into_f5.FOLD_OFF := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.batch_leaf_into_f5.FOLD_OFF AspisV2.aspis_r1_cost_probe.f5w24_one_tx.batch_leaf_into_f5.FOLD_OFF
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_C1_LEAF_BYTES, eq_aspis_r1_cost_probe_f5w24_format_C2_LEAF_BYTES]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_batch_leaf_into_f5 {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.batch_leaf_into_f5 H = @AspisV2.aspis_r1_cost_probe.f5w24_one_tx.batch_leaf_into_f5 H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.batch_leaf_into_f5 AspisV2.aspis_r1_cost_probe.f5w24_one_tx.batch_leaf_into_f5
  try simp only [eq_aspis_core_r0_merkle_C1_TAG, eq_aspis_core_r0_merkle_C2_TAG, eq_aspis_r1_cost_probe_f5w24_format_C1_LEAF_BYTES, eq_aspis_r1_cost_probe_f5w24_format_C2_LEAF_BYTES, eq_aspis_r1_cost_probe_f5w24_format_FOLDED_LEAF_BYTES, eq_aspis_r1_cost_probe_f5w24_one_tx_batch_leaf_into_f5_FOLD_OFF]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_checked_geometry_f5_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once AspisV2.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_checked_geometry_f5_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError AspisV2.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_checked_geometry_f5_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_checked_geometry_f5_closure_1_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once AspisV2.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_checked_geometry_f5_closure_1_Insts_CoreOpsFunctionFnOnceTupleErrorError : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError AspisV2.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_checked_geometry_f5_closure_1_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_checked_geometry_f5_closure_2_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once AspisV2.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_checked_geometry_f5_closure_2_Insts_CoreOpsFunctionFnOnceTupleErrorError : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorError = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorError := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorError AspisV2.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorError
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_checked_geometry_f5_closure_2_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_checked_geometry_f5_closure_3_closure_Insts_CoreOpsFunctionFnOnceTupleTryFromSliceErrorError_call_once : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5.closure_3.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError.call_once = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5.closure_3.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError.call_once := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5.closure_3.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError.call_once AspisV2.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5.closure_3.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError.call_once
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_checked_geometry_f5_closure_3_closure_Insts_CoreOpsFunctionFnOnceTupleTryFromSliceErrorError : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5.closure_3.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5.closure_3.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5.closure_3.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError AspisV2.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5.closure_3.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_checked_geometry_f5_closure_3_closure_Insts_CoreOpsFunctionFnOnceTupleTryFromSliceErrorError_call_once]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_checked_geometry_f5_closure_3_Insts_CoreOpsFunctionFnPairM31Shared0SliceU8ResultM31Error_call : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5.closure_3.Insts.CoreOpsFunctionFnPairM31Shared0SliceU8ResultM31Error.call = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5.closure_3.Insts.CoreOpsFunctionFnPairM31Shared0SliceU8ResultM31Error.call := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5.closure_3.Insts.CoreOpsFunctionFnPairM31Shared0SliceU8ResultM31Error.call AspisV2.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5.closure_3.Insts.CoreOpsFunctionFnPairM31Shared0SliceU8ResultM31Error.call
  try simp only [eq_aspis_core_field_M31_Insts_CoreCmpPartialEqM31, eq_aspis_core_field_M31_ONE, eq_aspis_core_field_M31_mul, eq_aspis_core_field_P, eq_aspis_r1_cost_probe_f5w24_one_tx_checked_geometry_f5_closure_3_closure_Insts_CoreOpsFunctionFnOnceTupleTryFromSliceErrorError]
  try rfl

theorem eq_aspis_r1_cost_probe_fast_domain_TABLE_A : AspisV2Pin8.aspis_r1_cost_probe.fast_domain.TABLE_A = AspisV2.aspis_r1_cost_probe.fast_domain.TABLE_A := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.fast_domain.TABLE_A AspisV2.aspis_r1_cost_probe.fast_domain.TABLE_A
  rfl

theorem eq_aspis_r1_cost_probe_fast_domain_TABLE_B : AspisV2Pin8.aspis_r1_cost_probe.fast_domain.TABLE_B = AspisV2.aspis_r1_cost_probe.fast_domain.TABLE_B := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.fast_domain.TABLE_B AspisV2.aspis_r1_cost_probe.fast_domain.TABLE_B
  rfl

theorem eq_aspis_r1_cost_probe_fast_domain_table_value : AspisV2Pin8.aspis_r1_cost_probe.fast_domain.table_value = AspisV2.aspis_r1_cost_probe.fast_domain.table_value := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.fast_domain.table_value AspisV2.aspis_r1_cost_probe.fast_domain.table_value
  try simp only [eq_aspis_core_field_CM31_new]
  try rfl

theorem eq_aspis_r1_cost_probe_fast_domain_fibre_point : AspisV2Pin8.aspis_r1_cost_probe.fast_domain.fibre_point = AspisV2.aspis_r1_cost_probe.fast_domain.fibre_point := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.fast_domain.fibre_point AspisV2.aspis_r1_cost_probe.fast_domain.fibre_point
  try simp only [eq_aspis_core_field_CM31_mul, eq_aspis_core_r0_domain_FibreIndex_get, eq_aspis_r1_cost_probe_fast_domain_TABLE_A, eq_aspis_r1_cost_probe_fast_domain_TABLE_B, eq_aspis_r1_cost_probe_fast_domain_table_value]
  try rfl

theorem eq_aspis_r1_cost_probe_fast_domain_line_node : AspisV2Pin8.aspis_r1_cost_probe.fast_domain.line_node = AspisV2.aspis_r1_cost_probe.fast_domain.line_node := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.fast_domain.line_node AspisV2.aspis_r1_cost_probe.fast_domain.line_node
  try simp only [eq_aspis_core_field_M31_ONE, eq_aspis_core_field_M31_double, eq_aspis_core_field_M31_mul, eq_aspis_core_field_M31_sub, eq_aspis_r1_cost_probe_fast_domain_fibre_point]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_checked_geometry_f5_loop_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5_loop.body = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5_loop.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5_loop.body AspisV2.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5_loop.body
  try simp only [eq_aspis_core_field_M31_ONE, eq_aspis_core_field_M31_double, eq_aspis_core_field_M31_mul, eq_aspis_core_field_M31_sub, eq_aspis_core_r0_domain_FibreIndex_new, eq_aspis_r1_cost_probe_f5w24_one_tx_checked_geometry_f5_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError, eq_aspis_r1_cost_probe_f5w24_one_tx_checked_geometry_f5_closure_1_Insts_CoreOpsFunctionFnOnceTupleErrorError, eq_aspis_r1_cost_probe_f5w24_one_tx_checked_geometry_f5_closure_2_Insts_CoreOpsFunctionFnOnceTupleErrorError, eq_aspis_r1_cost_probe_f5w24_one_tx_checked_geometry_f5_closure_3_Insts_CoreOpsFunctionFnPairM31Shared0SliceU8ResultM31Error_call, eq_aspis_r1_cost_probe_fast_domain_fibre_point, eq_aspis_r1_cost_probe_fast_domain_line_node]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_checked_geometry_f5_loop : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5_loop = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5_loop := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5_loop AspisV2.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5_loop
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_checked_geometry_f5_loop_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_checked_geometry_f5 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5 = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5 AspisV2.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_GEOMETRY_BYTES, eq_aspis_r1_cost_probe_f5w24_format_QUERIES, eq_aspis_r1_cost_probe_f5w24_one_tx_checked_geometry_f5_loop]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_claims_bytes_g : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.claims_bytes_g = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.claims_bytes_g := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.claims_bytes_g AspisV2.aspis_r1_cost_probe.f5w24_one_tx.claims_bytes_g
  try simp only [eq_aspis_core_field_decic_Decic_to_le_bytes]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_cubic_g : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.cubic_g = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.cubic_g := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.cubic_g AspisV2.aspis_r1_cost_probe.f5w24_one_tx.cubic_g
  try simp only [eq_aspis_core_field_decic_Decic_mul_add]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_equality_tables_f5_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once AspisV2.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_equality_tables_f5_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError AspisV2.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_equality_tables_f5_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_equality_tables_f5_closure_1_Insts_CoreOpsFunctionFnMutTupleUsizeArrayQuintic4_call_mut : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeArrayQuintic4.call_mut = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeArrayQuintic4.call_mut := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeArrayQuintic4.call_mut AspisV2.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeArrayQuintic4.call_mut
  try simp only [eq_aspis_core_field_quintic_Quintic_ONE, eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_mul, eq_aspis_core_field_quintic_Quintic_sub]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_equality_tables_f5_closure_1_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayQuintic4_call_once : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayQuintic4.call_once = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayQuintic4.call_once := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayQuintic4.call_once AspisV2.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayQuintic4.call_once
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_equality_tables_f5_closure_1_Insts_CoreOpsFunctionFnMutTupleUsizeArrayQuintic4_call_mut]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_equality_tables_f5_closure_1_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayQuintic4 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayQuintic4 = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayQuintic4 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayQuintic4 AspisV2.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayQuintic4
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_equality_tables_f5_closure_1_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayQuintic4_call_once]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_equality_tables_f5_closure_1_Insts_CoreOpsFunctionFnMutTupleUsizeArrayQuintic4 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeArrayQuintic4 = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeArrayQuintic4 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeArrayQuintic4 AspisV2.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeArrayQuintic4
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_equality_tables_f5_closure_1_Insts_CoreOpsFunctionFnMutTupleUsizeArrayQuintic4_call_mut, eq_aspis_r1_cost_probe_f5w24_one_tx_equality_tables_f5_closure_1_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayQuintic4]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_equality_tables_f5_loop0_loop0_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0_loop0.body = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0_loop0.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0_loop0.body AspisV2.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0_loop0.body
  try simp only [eq_aspis_core_field_quintic_Prepared_mul, eq_aspis_core_field_quintic_Quintic_sub]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_equality_tables_f5_loop0_loop0 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0_loop0 = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0_loop0 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0_loop0 AspisV2.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0_loop0
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_equality_tables_f5_loop0_loop0_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_equality_tables_f5_loop0_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0.body = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0.body AspisV2.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0.body
  try simp only [eq_aspis_core_field_quintic_Prepared_new, eq_aspis_r1_cost_probe_f5w24_one_tx_equality_tables_f5_loop0_loop0]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_equality_tables_f5_loop0 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0 = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0 AspisV2.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_equality_tables_f5_loop0_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_equality_tables_f5 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5 = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5 AspisV2.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5
  try simp only [eq_aspis_core_field_quintic_Quintic_Insts_CoreMarkerCopy, eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_r0_heap_filled, eq_aspis_r1_cost_probe_f5w24_one_tx_equality_tables_f5_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError, eq_aspis_r1_cost_probe_f5w24_one_tx_equality_tables_f5_closure_1_Insts_CoreOpsFunctionFnMutTupleUsizeArrayQuintic4, eq_aspis_r1_cost_probe_f5w24_one_tx_equality_tables_f5_loop0]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_ext_col_vals_f_loop0_loop0_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop0_loop0.body = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop0_loop0.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop0_loop0.body AspisV2.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop0_loop0.body
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_ext_col_vals_f_loop0_loop0 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop0_loop0 = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop0_loop0 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop0_loop0 AspisV2.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop0_loop0
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_ext_col_vals_f_loop0_loop0_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_lane_vals_f_loop0_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop0.body = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop0.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop0.body AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop0.body
  try simp only [eq_aspis_core_field_quintic_P_U64, eq_aspis_core_field_quintic_fold_m31]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_lane_vals_f_loop0 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop0 = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop0 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop0 AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop0
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_lane_vals_f_loop0_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_lane_vals_f_loop1_loop0_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1_loop0.body = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1_loop0.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1_loop0.body AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1_loop0.body
  try simp only [eq_aspis_core_field_quintic_fold_m31]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_lane_vals_f_loop1_loop0 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1_loop0 = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1_loop0 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1_loop0 AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1_loop0
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_lane_vals_f_loop1_loop0_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_lane_vals_f_loop1_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1.body = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1.body AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1.body
  try simp only [eq_aspis_core_field_quintic_red_u64, eq_aspis_r1_cost_probe_f5w24_one_tx_lane_vals_f_loop1_loop0]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_lane_vals_f_loop1 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1 = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1 AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_lane_vals_f_loop1_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_lane_vals_f : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f
  try simp only [eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_r1_cost_probe_f5w24_format_OPENING_BYTES, eq_aspis_r1_cost_probe_f5w24_format_QUERIES, eq_aspis_r1_cost_probe_f5w24_one_tx_lane_vals_f_loop0, eq_aspis_r1_cost_probe_f5w24_one_tx_lane_vals_f_loop1]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_ext_col_vals_f_loop0_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop0.body = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop0.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop0.body AspisV2.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop0.body
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_ext_col_vals_f_loop0_loop0, eq_aspis_r1_cost_probe_f5w24_one_tx_lane_vals_f]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_ext_col_vals_f_loop0 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop0 = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop0 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop0 AspisV2.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop0
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_ext_col_vals_f_loop0_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_ext_col_vals_f_loop1_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop1.body = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop1.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop1.body AspisV2.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop1.body
  try simp only [eq_aspis_core_field_quintic_red1]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_ext_col_vals_f_loop1 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop1 = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop1 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop1 AspisV2.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop1
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_ext_col_vals_f_loop1_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_ext_col_vals_f : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f AspisV2.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f
  try simp only [eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_r1_cost_probe_f5w24_one_tx_ext_col_vals_f_loop0, eq_aspis_r1_cost_probe_f5w24_one_tx_ext_col_vals_f_loop1]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_weights_field_f : AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.field_f = AspisV2.aspis_r1_cost_probe.f5w24_weights.field_f := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.field_f AspisV2.aspis_r1_cost_probe.f5w24_weights.field_f
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_final_message_at_g_loop0_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop0.body = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop0.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop0.body AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop0.body
  try simp only [eq_aspis_core_field_quintic_DenseDot_push, eq_aspis_r1_cost_probe_f5w24_weights_field_f]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_final_message_at_g_loop0 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop0 = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop0 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop0 AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop0
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_final_message_at_g_loop0_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_final_message_at_g_loop1_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop1.body = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop1.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop1.body AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop1.body
  try simp only [eq_aspis_core_field_quintic_DenseDot_push, eq_aspis_r1_cost_probe_f5w24_weights_field_f]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_final_message_at_g_loop1 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop1 = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop1 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop1 AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop1
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_final_message_at_g_loop1_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_final_message_at_g : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g
  try simp only [eq_aspis_core_field_decic_Decic_new, eq_aspis_core_field_quintic_DenseDot_finish, eq_aspis_core_field_quintic_DenseDot_new, eq_aspis_r1_cost_probe_f5w24_one_tx_final_message_at_g_loop0, eq_aspis_r1_cost_probe_f5w24_one_tx_final_message_at_g_loop1]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_absorb {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.absorb H = @AspisV2.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.absorb H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.absorb AspisV2.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.absorb
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_block {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.block H = @AspisV2.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.block H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.block AspisV2.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.block
  try simp only [eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_absorb]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_scalar_f {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.scalar_f H = @AspisV2.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.scalar_f H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.scalar_f AspisV2.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.scalar_f
  try simp only [eq_aspis_core_field_quintic_gamma_sample_f, eq_aspis_core_field_quintic_ordinary_sample_f, eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_block]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_final_rounds_g_loop_body {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g_loop.body H = @AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g_loop.body H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g_loop.body AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g_loop.body
  try simp only [eq_aspis_core_field_decic_Decic_from_le_bytes, eq_aspis_core_field_decic_Decic_mul_f_add, eq_aspis_core_field_decic_Decic_sub, eq_aspis_r1_cost_probe_f5w24_one_tx_ROW_ROUND, eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_scalar_f]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_final_rounds_g_loop {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g_loop H = @AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g_loop H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g_loop AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g_loop
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_final_rounds_g_loop_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_final_rounds_g {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g H = @AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g
  try simp only [eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_r1_cost_probe_f5w24_one_tx_final_rounds_g_loop]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_final_sumcheck_checks_f5_closure_Insts_CoreOpsFunctionFnOnceTupleTryFromSliceErrorError_call_once {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_sumcheck_checks_f5.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError.call_once H = @AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_sumcheck_checks_f5.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError.call_once H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_sumcheck_checks_f5.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError.call_once AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_sumcheck_checks_f5.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError.call_once
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_final_sumcheck_checks_f5_closure_Insts_CoreOpsFunctionFnOnceTupleTryFromSliceErrorError {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_sumcheck_checks_f5.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError H = @AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_sumcheck_checks_f5.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_sumcheck_checks_f5.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_sumcheck_checks_f5.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_final_sumcheck_checks_f5_closure_Insts_CoreOpsFunctionFnOnceTupleTryFromSliceErrorError_call_once]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_weights_field_g : AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.field_g = AspisV2.aspis_r1_cost_probe.f5w24_weights.field_g := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.field_g AspisV2.aspis_r1_cost_probe.f5w24_weights.field_g
  try simp only [eq_aspis_r1_cost_probe_f5w24_weights_field_f]
  try rfl

theorem eq_aspis_r1_cost_probe_weights_QUARTER : AspisV2Pin8.aspis_r1_cost_probe.weights.QUARTER = AspisV2.aspis_r1_cost_probe.weights.QUARTER := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.weights.QUARTER AspisV2.aspis_r1_cost_probe.weights.QUARTER
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_finish_relation_round_g : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.finish_relation_round_g = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.finish_relation_round_g := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.finish_relation_round_g AspisV2.aspis_r1_cost_probe.f5w24_one_tx.finish_relation_round_g
  try simp only [eq_aspis_core_field_decic_Decic_mul_add, eq_aspis_core_field_decic_Decic_mul_m31, eq_aspis_core_field_decic_Decic_sub, eq_aspis_r1_cost_probe_f5w24_weights_field_g, eq_aspis_r1_cost_probe_weights_QUARTER]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_insert_key_loop_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.insert_key_loop.body = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.insert_key_loop.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.insert_key_loop.body AspisV2.aspis_r1_cost_probe.f5w24_one_tx.insert_key_loop.body
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_insert_key_loop : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.insert_key_loop = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.insert_key_loop := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.insert_key_loop AspisV2.aspis_r1_cost_probe.f5w24_one_tx.insert_key_loop
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_insert_key_loop_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_insert_key : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.insert_key = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.insert_key := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.insert_key AspisV2.aspis_r1_cost_probe.f5w24_one_tx.insert_key
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_insert_key_loop]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_joint_base_g_loop0_loop0_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0_loop0.body = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0_loop0.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0_loop0.body AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0_loop0.body
  try simp only [eq_aspis_core_field_quintic_DenseDot_push]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_joint_base_g_loop0_loop0 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0_loop0 = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0_loop0 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0_loop0 AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0_loop0
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_joint_base_g_loop0_loop0_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_joint_base_g_loop0_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0.body = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0.body AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0.body
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_BASE_COLS, eq_aspis_r1_cost_probe_f5w24_one_tx_joint_base_g_loop0_loop0, eq_aspis_r1_cost_probe_f5w24_one_tx_lane_vals_f]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_joint_base_g_loop0 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0 = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0 AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_joint_base_g_loop0_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_joint_base_g_loop1_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop1.body = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop1.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop1.body AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop1.body
  try simp only [eq_aspis_core_field_quintic_DenseDot_push]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_joint_base_g_loop1 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop1 = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop1 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop1 AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop1
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_joint_base_g_loop1_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_joint_base_g_loop2_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop2.body = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop2.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop2.body AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop2.body
  try simp only [eq_aspis_core_field_decic_Decic_new, eq_aspis_core_field_quintic_DenseDot_finish, eq_aspis_core_field_quintic_Quintic_add]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_joint_base_g_loop2 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop2 = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop2 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop2 AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop2
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_joint_base_g_loop2_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_joint_base_g : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g
  try simp only [eq_aspis_core_field_decic_Decic_ZERO, eq_aspis_core_field_quintic_DenseDot_new, eq_aspis_r1_cost_probe_f5w24_format_BASE_COLS, eq_aspis_r1_cost_probe_f5w24_format_C1_LEAF_BYTES, eq_aspis_r1_cost_probe_f5w24_format_OPENINGS_BYTES, eq_aspis_r1_cost_probe_f5w24_one_tx_ext_col_vals_f, eq_aspis_r1_cost_probe_f5w24_one_tx_joint_base_g_loop0, eq_aspis_r1_cost_probe_f5w24_one_tx_joint_base_g_loop1, eq_aspis_r1_cost_probe_f5w24_one_tx_joint_base_g_loop2, eq_aspis_r1_cost_probe_f5w24_one_tx_lane_vals_f]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_line_sums_half_g_FOLDED_OFF : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g.FOLDED_OFF = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g.FOLDED_OFF := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g.FOLDED_OFF AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g.FOLDED_OFF
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_C1_LEAF_BYTES, eq_aspis_r1_cost_probe_f5w24_format_C2_LEAF_BYTES]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_line_sums_half_g_loop0_loop0_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0_loop0.body = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0_loop0.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0_loop0.body AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0_loop0.body
  try simp only [eq_aspis_core_field_quintic_P_U64, eq_aspis_core_field_quintic_fold_m31, eq_aspis_core_field_quintic_red1]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_line_sums_half_g_loop0_loop0 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0_loop0 = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0_loop0 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0_loop0 AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0_loop0
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_line_sums_half_g_loop0_loop0_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_line_sums_half_g_loop0_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0.body = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0.body AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0.body
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_FOLDED_LEAF_BYTES, eq_aspis_r1_cost_probe_f5w24_format_OPENING_BYTES, eq_aspis_r1_cost_probe_f5w24_format_QUERIES, eq_aspis_r1_cost_probe_f5w24_one_tx_line_sums_half_g_FOLDED_OFF, eq_aspis_r1_cost_probe_f5w24_one_tx_line_sums_half_g_loop0_loop0, eq_aspis_r1_cost_probe_f5w24_weights_field_f]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_line_sums_half_g_loop0 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0 = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0 AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_line_sums_half_g_loop0_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_line_sums_half_g_loop1_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop1.body = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop1.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop1.body AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop1.body
  try simp only [eq_aspis_core_field_quintic_DenseDot_push]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_line_sums_half_g_loop1 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop1 = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop1 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop1 AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop1
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_line_sums_half_g_loop1_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_line_sums_half_g_loop2_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop2.body = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop2.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop2.body AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop2.body
  try simp only [eq_aspis_core_field_quintic_DenseDot_push]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_line_sums_half_g_loop2 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop2 = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop2 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop2 AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop2
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_line_sums_half_g_loop2_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_line_sums_half_g_loop3_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop3.body = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop3.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop3.body AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop3.body
  try simp only [eq_aspis_core_field_quintic_DenseDot_push]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_line_sums_half_g_loop3 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop3 = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop3 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop3 AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop3
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_line_sums_half_g_loop3_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_line_sums_half_g_loop4_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop4.body = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop4.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop4.body AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop4.body
  try simp only [eq_aspis_core_field_quintic_DenseDot_push]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_line_sums_half_g_loop4 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop4 = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop4 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop4 AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop4
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_line_sums_half_g_loop4_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_line_sums_half_g_loop5_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop5.body = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop5.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop5.body AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop5.body
  try simp only [eq_aspis_core_field_quintic_DenseDot_push]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_line_sums_half_g_loop5 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop5 = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop5 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop5 AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop5
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_line_sums_half_g_loop5_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_line_sums_half_g : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g
  try simp only [eq_aspis_core_field_quintic_DenseDot_finish, eq_aspis_core_field_quintic_DenseDot_new, eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_r1_cost_probe_f5w24_format_QUERIES, eq_aspis_r1_cost_probe_f5w24_one_tx_line_sums_half_g_loop0, eq_aspis_r1_cost_probe_f5w24_one_tx_line_sums_half_g_loop1, eq_aspis_r1_cost_probe_f5w24_one_tx_line_sums_half_g_loop2, eq_aspis_r1_cost_probe_f5w24_one_tx_line_sums_half_g_loop3, eq_aspis_r1_cost_probe_f5w24_one_tx_line_sums_half_g_loop4, eq_aspis_r1_cost_probe_f5w24_one_tx_line_sums_half_g_loop5]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_line_sums_and_cubic_g : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_and_cubic_g = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_and_cubic_g := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_and_cubic_g AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_and_cubic_g
  try simp only [eq_aspis_core_field_decic_Decic_new, eq_aspis_r1_cost_probe_f5w24_one_tx_cubic_g, eq_aspis_r1_cost_probe_f5w24_one_tx_line_sums_half_g]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_merged_keys_f5_loop0_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.merged_keys_f5_loop0.body = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.merged_keys_f5_loop0.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.merged_keys_f5_loop0.body AspisV2.aspis_r1_cost_probe.f5w24_one_tx.merged_keys_f5_loop0.body
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_merged_keys_f5_loop0 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.merged_keys_f5_loop0 = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.merged_keys_f5_loop0 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.merged_keys_f5_loop0 AspisV2.aspis_r1_cost_probe.f5w24_one_tx.merged_keys_f5_loop0
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_merged_keys_f5_loop0_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_merged_keys_f5_loop1_loop0_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.merged_keys_f5_loop1_loop0.body = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.merged_keys_f5_loop1_loop0.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.merged_keys_f5_loop1_loop0.body AspisV2.aspis_r1_cost_probe.f5w24_one_tx.merged_keys_f5_loop1_loop0.body
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_QUERIES, eq_aspis_r1_cost_probe_f5w24_one_tx_insert_key]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_merged_keys_f5_loop1_loop0 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.merged_keys_f5_loop1_loop0 = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.merged_keys_f5_loop1_loop0 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.merged_keys_f5_loop1_loop0 AspisV2.aspis_r1_cost_probe.f5w24_one_tx.merged_keys_f5_loop1_loop0
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_merged_keys_f5_loop1_loop0_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_merged_keys_f5_loop1_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.merged_keys_f5_loop1.body = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.merged_keys_f5_loop1.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.merged_keys_f5_loop1.body AspisV2.aspis_r1_cost_probe.f5w24_one_tx.merged_keys_f5_loop1.body
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_merged_keys_f5_loop1_loop0]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_merged_keys_f5_loop1 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.merged_keys_f5_loop1 = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.merged_keys_f5_loop1 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.merged_keys_f5_loop1 AspisV2.aspis_r1_cost_probe.f5w24_one_tx.merged_keys_f5_loop1
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_merged_keys_f5_loop1_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_merged_keys_f5 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.merged_keys_f5 = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.merged_keys_f5 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.merged_keys_f5 AspisV2.aspis_r1_cost_probe.f5w24_one_tx.merged_keys_f5
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_QUERIES, eq_aspis_r1_cost_probe_f5w24_one_tx_merged_keys_f5_loop0, eq_aspis_r1_cost_probe_f5w24_one_tx_merged_keys_f5_loop1]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_merged_merkle_f5_loop_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.merged_merkle_f5_loop.body = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.merged_merkle_f5_loop.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.merged_merkle_f5_loop.body AspisV2.aspis_r1_cost_probe.f5w24_one_tx.merged_merkle_f5_loop.body
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_merged_merkle_f5_loop : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.merged_merkle_f5_loop = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.merged_merkle_f5_loop := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.merged_merkle_f5_loop AspisV2.aspis_r1_cost_probe.f5w24_one_tx.merged_merkle_f5_loop
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_merged_merkle_f5_loop_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_padding_check_loop_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.padding_check_loop.body = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.padding_check_loop.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.padding_check_loop.body AspisV2.aspis_r1_cost_probe.f5w24_one_tx.padding_check_loop.body
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_padding_check_loop : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.padding_check_loop = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.padding_check_loop := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.padding_check_loop AspisV2.aspis_r1_cost_probe.f5w24_one_tx.padding_check_loop
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_padding_check_loop_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_padding_check : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.padding_check = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.padding_check := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.padding_check AspisV2.aspis_r1_cost_probe.f5w24_one_tx.padding_check
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_padding_check_loop]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_strict_order_loop_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.strict_order_loop.body = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.strict_order_loop.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.strict_order_loop.body AspisV2.aspis_r1_cost_probe.f5w24_one_tx.strict_order_loop.body
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_strict_order_loop : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.strict_order_loop = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.strict_order_loop := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.strict_order_loop AspisV2.aspis_r1_cost_probe.f5w24_one_tx.strict_order_loop
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_strict_order_loop_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_strict_order : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.strict_order = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.strict_order := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.strict_order AspisV2.aspis_r1_cost_probe.f5w24_one_tx.strict_order
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_strict_order_loop]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_parent_level_loop_body {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.parent_level_loop.body H = @AspisV2.aspis_r1_cost_probe.f5w24_one_tx.parent_level_loop.body H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.parent_level_loop.body AspisV2.aspis_r1_cost_probe.f5w24_one_tx.parent_level_loop.body
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_PrefixedNode_digest_mut]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_parent_level_loop {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.parent_level_loop H = @AspisV2.aspis_r1_cost_probe.f5w24_one_tx.parent_level_loop H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.parent_level_loop AspisV2.aspis_r1_cost_probe.f5w24_one_tx.parent_level_loop
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_parent_level_loop_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_parent_level {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.parent_level H = @AspisV2.aspis_r1_cost_probe.f5w24_one_tx.parent_level H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.parent_level AspisV2.aspis_r1_cost_probe.f5w24_one_tx.parent_level
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_parent_level_loop]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_verify_parents_prefixed_f5_loop_body {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_prefixed_f5_loop.body H = @AspisV2.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_prefixed_f5_loop.body H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_prefixed_f5_loop.body AspisV2.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_prefixed_f5_loop.body
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_TREE_LEVELS, eq_aspis_r1_cost_probe_f5w24_one_tx_parent_level]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_verify_parents_prefixed_f5_loop {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_prefixed_f5_loop H = @AspisV2.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_prefixed_f5_loop H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_prefixed_f5_loop AspisV2.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_prefixed_f5_loop
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_verify_parents_prefixed_f5_loop_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_verify_parents_prefixed_f5 {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_prefixed_f5 H = @AspisV2.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_prefixed_f5 H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_prefixed_f5 AspisV2.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_prefixed_f5
  try simp only [eq_Slice_Insts_CoreCmpPartialEqArray, eq_aspis_r1_cost_probe_f5w24_format_QUERIES, eq_aspis_r1_cost_probe_f5w24_format_TREE_LEVELS, eq_aspis_r1_cost_probe_f5w24_one_tx_PrefixedNode_new_parent_prefixed, eq_aspis_r1_cost_probe_f5w24_one_tx_padding_check, eq_aspis_r1_cost_probe_f5w24_one_tx_strict_order, eq_aspis_r1_cost_probe_f5w24_one_tx_verify_parents_prefixed_f5_loop]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_merged_tree_f5_loop_body {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_f5_loop.body H = @AspisV2.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_f5_loop.body H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_f5_loop.body AspisV2.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_f5_loop.body
  try simp only [eq_Slice_Insts_CoreCmpPartialEqArray, eq_aspis_r1_cost_probe_f5w24_format_OFF_OPENINGS, eq_aspis_r1_cost_probe_f5w24_format_OPENING_BYTES, eq_aspis_r1_cost_probe_f5w24_format_slot_offset, eq_aspis_r1_cost_probe_f5w24_one_tx_PrefixedNode_digest_mut, eq_aspis_r1_cost_probe_f5w24_one_tx_batch_leaf_into_f5, eq_aspis_r1_cost_probe_f5w24_one_tx_verify_parents_prefixed_f5]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_merged_tree_f5_loop {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_f5_loop H = @AspisV2.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_f5_loop H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_f5_loop AspisV2.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_f5_loop
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_merged_tree_f5_loop_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_merged_tree_f5 {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_f5 H = @AspisV2.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_f5 H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_f5 AspisV2.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_f5
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_PrefixedNode_new_parent_prefixed, eq_aspis_r1_cost_probe_f5w24_one_tx_merged_tree_f5_loop]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_padding_pair_check_loop_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.padding_pair_check_loop.body = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.padding_pair_check_loop.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.padding_pair_check_loop.body AspisV2.aspis_r1_cost_probe.f5w24_one_tx.padding_pair_check_loop.body
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_padding_pair_check_loop : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.padding_pair_check_loop = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.padding_pair_check_loop := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.padding_pair_check_loop AspisV2.aspis_r1_cost_probe.f5w24_one_tx.padding_pair_check_loop
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_padding_pair_check_loop_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_padding_pair_check : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.padding_pair_check = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.padding_pair_check := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.padding_pair_check AspisV2.aspis_r1_cost_probe.f5w24_one_tx.padding_pair_check
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_padding_pair_check_loop]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_parent_pair_level_loop_body {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.parent_pair_level_loop.body H = @AspisV2.aspis_r1_cost_probe.f5w24_one_tx.parent_pair_level_loop.body H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.parent_pair_level_loop.body AspisV2.aspis_r1_cost_probe.f5w24_one_tx.parent_pair_level_loop.body
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_PrefixedNode_digest_mut]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_parent_pair_level_loop {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.parent_pair_level_loop H = @AspisV2.aspis_r1_cost_probe.f5w24_one_tx.parent_pair_level_loop H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.parent_pair_level_loop AspisV2.aspis_r1_cost_probe.f5w24_one_tx.parent_pair_level_loop
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_parent_pair_level_loop_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_parent_pair_level {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.parent_pair_level H = @AspisV2.aspis_r1_cost_probe.f5w24_one_tx.parent_pair_level H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.parent_pair_level AspisV2.aspis_r1_cost_probe.f5w24_one_tx.parent_pair_level
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_parent_pair_level_loop]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_verify_parents_pair_prefixed_f5_loop_body {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_pair_prefixed_f5_loop.body H = @AspisV2.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_pair_prefixed_f5_loop.body H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_pair_prefixed_f5_loop.body AspisV2.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_pair_prefixed_f5_loop.body
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_TREE_LEVELS, eq_aspis_r1_cost_probe_f5w24_one_tx_parent_pair_level]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_verify_parents_pair_prefixed_f5_loop {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_pair_prefixed_f5_loop H = @AspisV2.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_pair_prefixed_f5_loop H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_pair_prefixed_f5_loop AspisV2.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_pair_prefixed_f5_loop
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_verify_parents_pair_prefixed_f5_loop_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_verify_parents_pair_prefixed_f5 {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_pair_prefixed_f5 H = @AspisV2.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_pair_prefixed_f5 H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_pair_prefixed_f5 AspisV2.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_pair_prefixed_f5
  try simp only [eq_Slice_Insts_CoreCmpPartialEqArray, eq_aspis_r1_cost_probe_f5w24_format_QUERIES, eq_aspis_r1_cost_probe_f5w24_format_TREE_LEVELS, eq_aspis_r1_cost_probe_f5w24_one_tx_PrefixedNode_new_parent_prefixed, eq_aspis_r1_cost_probe_f5w24_one_tx_padding_pair_check, eq_aspis_r1_cost_probe_f5w24_one_tx_strict_order, eq_aspis_r1_cost_probe_f5w24_one_tx_verify_parents_pair_prefixed_f5_loop]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_merged_tree_pair_f5_loop_body {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_pair_f5_loop.body H = @AspisV2.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_pair_f5_loop.body H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_pair_f5_loop.body AspisV2.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_pair_f5_loop.body
  try simp only [eq_Slice_Insts_CoreCmpPartialEqArray, eq_aspis_r1_cost_probe_f5w24_format_OFF_OPENINGS, eq_aspis_r1_cost_probe_f5w24_format_OPENING_BYTES, eq_aspis_r1_cost_probe_f5w24_format_slot_offset, eq_aspis_r1_cost_probe_f5w24_one_tx_PrefixedNode_digest_mut, eq_aspis_r1_cost_probe_f5w24_one_tx_batch_leaf_into_f5, eq_aspis_r1_cost_probe_f5w24_one_tx_verify_parents_pair_prefixed_f5]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_merged_tree_pair_f5_loop {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_pair_f5_loop H = @AspisV2.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_pair_f5_loop H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_pair_f5_loop AspisV2.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_pair_f5_loop
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_merged_tree_pair_f5_loop_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_merged_tree_pair_f5 {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_pair_f5 H = @AspisV2.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_pair_f5 H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_pair_f5 AspisV2.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_pair_f5
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_PrefixedNode_new_parent_prefixed, eq_aspis_r1_cost_probe_f5w24_one_tx_merged_tree_pair_f5_loop]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_merged_merkle_f5 {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.merged_merkle_f5 H = @AspisV2.aspis_r1_cost_probe.f5w24_one_tx.merged_merkle_f5 H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.merged_merkle_f5 AspisV2.aspis_r1_cost_probe.f5w24_one_tx.merged_merkle_f5
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_QUERIES, eq_aspis_r1_cost_probe_f5w24_one_tx_merged_keys_f5, eq_aspis_r1_cost_probe_f5w24_one_tx_merged_merkle_f5_loop, eq_aspis_r1_cost_probe_f5w24_one_tx_merged_tree_f5, eq_aspis_r1_cost_probe_f5w24_one_tx_merged_tree_pair_f5]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_projected_f5_loop_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.projected_f5_loop.body = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.projected_f5_loop.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.projected_f5_loop.body AspisV2.aspis_r1_cost_probe.f5w24_one_tx.projected_f5_loop.body
  try simp only [eq_aspis_core_field_M31_mul, eq_aspis_core_field_quintic_Quintic_mul_m31, eq_aspis_r1_cost_probe_weights_QUARTER]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_projected_f5_loop : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.projected_f5_loop = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.projected_f5_loop := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.projected_f5_loop AspisV2.aspis_r1_cost_probe.f5w24_one_tx.projected_f5_loop
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_projected_f5_loop_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_projected_f5 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.projected_f5 = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.projected_f5 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.projected_f5 AspisV2.aspis_r1_cost_probe.f5w24_one_tx.projected_f5
  try simp only [eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_r1_cost_probe_f5w24_format_QUERIES, eq_aspis_r1_cost_probe_f5w24_one_tx_projected_f5_loop]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_query_weight_mle_pairs_f5_closure_closure_Insts_CoreOpsFunctionFnMutTupleU32U64_call_mut : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleU32U64.call_mut = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleU32U64.call_mut := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleU32U64.call_mut AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleU32U64.call_mut
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_query_weight_mle_pairs_f5_closure_closure_Insts_CoreOpsFunctionFnOnceTupleU32U64_call_once : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32U64.call_once = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32U64.call_once := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32U64.call_once AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32U64.call_once
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_query_weight_mle_pairs_f5_closure_closure_Insts_CoreOpsFunctionFnMutTupleU32U64_call_mut]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_query_weight_mle_pairs_f5_closure_closure_Insts_CoreOpsFunctionFnOnceTupleU32U64 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32U64 = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32U64 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32U64 AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU32U64
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_query_weight_mle_pairs_f5_closure_closure_Insts_CoreOpsFunctionFnOnceTupleU32U64_call_once]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_query_weight_mle_pairs_f5_closure_closure_Insts_CoreOpsFunctionFnMutTupleU32U64 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleU32U64 = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleU32U64 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleU32U64 AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleU32U64
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_query_weight_mle_pairs_f5_closure_closure_Insts_CoreOpsFunctionFnMutTupleU32U64_call_mut, eq_aspis_r1_cost_probe_f5w24_one_tx_query_weight_mle_pairs_f5_closure_closure_Insts_CoreOpsFunctionFnOnceTupleU32U64]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_query_weight_mle_pairs_f5_closure_closure_1_Insts_CoreOpsFunctionFnMutTupleU32U64_call_mut : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure_1.Insts.CoreOpsFunctionFnMutTupleU32U64.call_mut = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure_1.Insts.CoreOpsFunctionFnMutTupleU32U64.call_mut := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure_1.Insts.CoreOpsFunctionFnMutTupleU32U64.call_mut AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure_1.Insts.CoreOpsFunctionFnMutTupleU32U64.call_mut
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_query_weight_mle_pairs_f5_closure_closure_1_Insts_CoreOpsFunctionFnOnceTupleU32U64_call_once : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32U64.call_once = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32U64.call_once := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32U64.call_once AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32U64.call_once
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_query_weight_mle_pairs_f5_closure_closure_1_Insts_CoreOpsFunctionFnMutTupleU32U64_call_mut]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_query_weight_mle_pairs_f5_closure_closure_1_Insts_CoreOpsFunctionFnOnceTupleU32U64 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32U64 = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32U64 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32U64 AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32U64
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_query_weight_mle_pairs_f5_closure_closure_1_Insts_CoreOpsFunctionFnOnceTupleU32U64_call_once]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_query_weight_mle_pairs_f5_closure_closure_1_Insts_CoreOpsFunctionFnMutTupleU32U64 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure_1.Insts.CoreOpsFunctionFnMutTupleU32U64 = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure_1.Insts.CoreOpsFunctionFnMutTupleU32U64 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure_1.Insts.CoreOpsFunctionFnMutTupleU32U64 AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure_1.Insts.CoreOpsFunctionFnMutTupleU32U64
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_query_weight_mle_pairs_f5_closure_closure_1_Insts_CoreOpsFunctionFnMutTupleU32U64_call_mut, eq_aspis_r1_cost_probe_f5w24_one_tx_query_weight_mle_pairs_f5_closure_closure_1_Insts_CoreOpsFunctionFnOnceTupleU32U64]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_query_weight_mle_pairs_f5_closure_closure_2_Insts_CoreOpsFunctionFnMutTupleU32U64_call_mut : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure_2.Insts.CoreOpsFunctionFnMutTupleU32U64.call_mut = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure_2.Insts.CoreOpsFunctionFnMutTupleU32U64.call_mut := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure_2.Insts.CoreOpsFunctionFnMutTupleU32U64.call_mut AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure_2.Insts.CoreOpsFunctionFnMutTupleU32U64.call_mut
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_query_weight_mle_pairs_f5_closure_closure_2_Insts_CoreOpsFunctionFnOnceTupleU32U64_call_once : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure_2.Insts.CoreOpsFunctionFnOnceTupleU32U64.call_once = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure_2.Insts.CoreOpsFunctionFnOnceTupleU32U64.call_once := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure_2.Insts.CoreOpsFunctionFnOnceTupleU32U64.call_once AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure_2.Insts.CoreOpsFunctionFnOnceTupleU32U64.call_once
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_query_weight_mle_pairs_f5_closure_closure_2_Insts_CoreOpsFunctionFnMutTupleU32U64_call_mut]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_query_weight_mle_pairs_f5_closure_closure_2_Insts_CoreOpsFunctionFnOnceTupleU32U64 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure_2.Insts.CoreOpsFunctionFnOnceTupleU32U64 = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure_2.Insts.CoreOpsFunctionFnOnceTupleU32U64 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure_2.Insts.CoreOpsFunctionFnOnceTupleU32U64 AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure_2.Insts.CoreOpsFunctionFnOnceTupleU32U64
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_query_weight_mle_pairs_f5_closure_closure_2_Insts_CoreOpsFunctionFnOnceTupleU32U64_call_once]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_query_weight_mle_pairs_f5_closure_closure_2_Insts_CoreOpsFunctionFnMutTupleU32U64 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure_2.Insts.CoreOpsFunctionFnMutTupleU32U64 = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure_2.Insts.CoreOpsFunctionFnMutTupleU32U64 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure_2.Insts.CoreOpsFunctionFnMutTupleU32U64 AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.closure_2.Insts.CoreOpsFunctionFnMutTupleU32U64
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_query_weight_mle_pairs_f5_closure_closure_2_Insts_CoreOpsFunctionFnMutTupleU32U64_call_mut, eq_aspis_r1_cost_probe_f5w24_one_tx_query_weight_mle_pairs_f5_closure_closure_2_Insts_CoreOpsFunctionFnOnceTupleU32U64]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_query_weight_mle_pairs_f5_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayU6453_call_mut : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayU6453.call_mut = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayU6453.call_mut := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayU6453.call_mut AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayU6453.call_mut
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_query_weight_mle_pairs_f5_closure_closure_Insts_CoreOpsFunctionFnMutTupleU32U64, eq_aspis_r1_cost_probe_f5w24_one_tx_query_weight_mle_pairs_f5_closure_closure_1_Insts_CoreOpsFunctionFnMutTupleU32U64, eq_aspis_r1_cost_probe_f5w24_one_tx_query_weight_mle_pairs_f5_closure_closure_2_Insts_CoreOpsFunctionFnMutTupleU32U64]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_query_weight_mle_pairs_f5_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayArrayU6453_call_once : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayU6453.call_once = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayU6453.call_once := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayU6453.call_once AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayU6453.call_once
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_query_weight_mle_pairs_f5_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayU6453_call_mut]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_query_weight_mle_pairs_f5_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayArrayU6453 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayU6453 = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayU6453 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayU6453 AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayU6453
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_query_weight_mle_pairs_f5_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayArrayU6453_call_once]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_query_weight_mle_pairs_f5_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayU6453 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayU6453 = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayU6453 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayU6453 AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayU6453
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_query_weight_mle_pairs_f5_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayU6453_call_mut, eq_aspis_r1_cost_probe_f5w24_one_tx_query_weight_mle_pairs_f5_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayArrayU6453]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_query_weight_mle_pairs_f5_loop0_loop0_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0_loop0.body = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0_loop0.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0_loop0.body AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0_loop0.body
  try simp only [eq_aspis_core_field_M31_ONE, eq_aspis_core_field_M31_double, eq_aspis_core_field_M31_mul, eq_aspis_core_field_M31_sub, eq_aspis_core_field_quintic_Quintic_mul, eq_aspis_core_field_quintic_red_u64]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_query_weight_mle_pairs_f5_loop0_loop0 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0_loop0 = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0_loop0 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0_loop0 AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0_loop0
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_query_weight_mle_pairs_f5_loop0_loop0_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_query_weight_mle_pairs_f5_loop0_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0.body = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0.body AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0.body
  try simp only [eq_aspis_core_field_M31_ONE, eq_aspis_core_field_M31_double, eq_aspis_core_field_M31_mul, eq_aspis_core_field_M31_sub, eq_aspis_core_field_quintic_DenseDot_push, eq_aspis_core_field_quintic_Quintic_ONE, eq_aspis_r1_cost_probe_f5w24_one_tx_query_weight_mle_pairs_f5_loop0_loop0]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_query_weight_mle_pairs_f5_loop0 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0 = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0 AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0
  try simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_query_weight_mle_pairs_f5_loop0_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_one_tx_query_weight_mle_pairs_f5 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5 = AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5 AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5
  try simp only [eq_aspis_core_field_quintic_DenseDot_finish, eq_aspis_core_field_quintic_DenseDot_new, eq_aspis_r1_cost_probe_f5w24_format_QUERIES, eq_aspis_r1_cost_probe_f5w24_one_tx_query_weight_mle_pairs_f5_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayU6453, eq_aspis_r1_cost_probe_f5w24_one_tx_query_weight_mle_pairs_f5_loop0]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_OOD_MAX_ATTEMPTS : AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.OOD_MAX_ATTEMPTS = AspisV2.aspis_r1_cost_probe.f5w24_verify.OOD_MAX_ATTEMPTS := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.OOD_MAX_ATTEMPTS AspisV2.aspis_r1_cost_probe.f5w24_verify.OOD_MAX_ATTEMPTS
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_new {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.new H = @AspisV2.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.new H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.new AspisV2.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.new
  try simp only [eq_aspis_r1_cost_probe_transport_Variant_tag]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_queries_loop0_loop0_loop0_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries_loop0_loop0_loop0.body = AspisV2.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries_loop0_loop0_loop0.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries_loop0_loop0_loop0.body AspisV2.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries_loop0_loop0_loop0.body
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_queries_loop0_loop0_loop0 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries_loop0_loop0_loop0 = AspisV2.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries_loop0_loop0_loop0 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries_loop0_loop0_loop0 AspisV2.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries_loop0_loop0_loop0
  try simp only [eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_queries_loop0_loop0_loop0_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_queries_loop0_loop0_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries_loop0_loop0.body = AspisV2.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries_loop0_loop0.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries_loop0_loop0.body AspisV2.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries_loop0_loop0.body
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_QUERIES, eq_aspis_r1_cost_probe_f5w24_format_TREE_LEVELS, eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_queries_loop0_loop0_loop0]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_queries_loop0_loop0 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries_loop0_loop0 = AspisV2.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries_loop0_loop0 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries_loop0_loop0 AspisV2.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries_loop0_loop0
  try simp only [eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_queries_loop0_loop0_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_queries_loop0_body {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries_loop0.body H = @AspisV2.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries_loop0.body H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries_loop0.body AspisV2.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries_loop0.body
  try simp only [eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_queries_loop0_loop0]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_queries_loop0 {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries_loop0 H = @AspisV2.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries_loop0 H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries_loop0 AspisV2.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries_loop0
  try simp only [eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_queries_loop0_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_queries {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries H = @AspisV2.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries AspisV2.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries
  try simp only [eq_aspis_r1_cost_probe_f5w24_format_QUERIES, eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_absorb, eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_queries_loop0]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_resume {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.resume H = @AspisV2.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.resume H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.resume AspisV2.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.resume
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_sample_affine_g_loop_body {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.sample_affine_g_loop.body H = @AspisV2.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.sample_affine_g_loop.body H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.sample_affine_g_loop.body AspisV2.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.sample_affine_g_loop.body
  try simp only [eq_aspis_core_field_decic_ordinary_sample_g, eq_aspis_r1_cost_probe_f5w24_format_COLS]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_sample_affine_g_loop {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.sample_affine_g_loop H = @AspisV2.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.sample_affine_g_loop H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.sample_affine_g_loop AspisV2.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.sample_affine_g_loop
  try simp only [eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_sample_affine_g_loop_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_sample_affine_g {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.sample_affine_g H = @AspisV2.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.sample_affine_g H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.sample_affine_g AspisV2.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.sample_affine_g
  try simp only [eq_aspis_core_field_decic_Decic_ONE, eq_aspis_core_field_decic_Decic_ZERO, eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_absorb, eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_sample_affine_g_loop]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_scalar_g {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.scalar_g H = @AspisV2.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.scalar_g H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.scalar_g AspisV2.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.scalar_g
  try simp only [eq_aspis_core_field_decic_gamma_sample_g, eq_aspis_core_field_decic_ordinary_sample_g, eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_absorb]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_batch_parts_and_horner_g_commuted_loop0_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop0.body = AspisV2.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop0.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop0.body AspisV2.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop0.body
  try simp only [eq_aspis_core_field_quintic_Prepared_mul_add, eq_aspis_r1_cost_probe_f5w24_format_COLS, eq_aspis_r1_cost_probe_f5w24_weights_field_f]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_batch_parts_and_horner_g_commuted_loop0 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop0 = AspisV2.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop0 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop0 AspisV2.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop0
  try simp only [eq_aspis_r1_cost_probe_f5w24_verify_batch_parts_and_horner_g_commuted_loop0_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_batch_parts_and_horner_g_commuted_loop1_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop1.body = AspisV2.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop1.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop1.body AspisV2.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop1.body
  try simp only [eq_aspis_core_field_quintic_DenseDot_push, eq_aspis_r1_cost_probe_f5w24_format_COLS]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_batch_parts_and_horner_g_commuted_loop1 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop1 = AspisV2.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop1 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop1 AspisV2.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop1
  try simp only [eq_aspis_r1_cost_probe_f5w24_verify_batch_parts_and_horner_g_commuted_loop1_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_batch_parts_and_horner_g_commuted_loop2_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop2.body = AspisV2.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop2.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop2.body AspisV2.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop2.body
  try simp only [eq_aspis_core_field_quintic_DenseDot_push, eq_aspis_r1_cost_probe_f5w24_format_COLS]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_batch_parts_and_horner_g_commuted_loop2 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop2 = AspisV2.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop2 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop2 AspisV2.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop2
  try simp only [eq_aspis_r1_cost_probe_f5w24_verify_batch_parts_and_horner_g_commuted_loop2_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_batch_parts_and_horner_g_commuted : AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted = AspisV2.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted AspisV2.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted
  try simp only [eq_aspis_core_field_decic_Decic_mul_f_add, eq_aspis_core_field_decic_Decic_new, eq_aspis_core_field_quintic_DenseDot_finish, eq_aspis_core_field_quintic_DenseDot_new, eq_aspis_core_field_quintic_Prepared_new, eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_field_quintic_Quintic_add, eq_aspis_r1_cost_probe_f5w24_verify_batch_parts_and_horner_g_commuted_loop0, eq_aspis_r1_cost_probe_f5w24_verify_batch_parts_and_horner_g_commuted_loop1, eq_aspis_r1_cost_probe_f5w24_verify_batch_parts_and_horner_g_commuted_loop2]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_decode_f_slice_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once : AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.decode_f_slice.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once = AspisV2.aspis_r1_cost_probe.f5w24_verify.decode_f_slice.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.decode_f_slice.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once AspisV2.aspis_r1_cost_probe.f5w24_verify.decode_f_slice.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_decode_f_slice_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError : AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.decode_f_slice.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError = AspisV2.aspis_r1_cost_probe.f5w24_verify.decode_f_slice.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.decode_f_slice.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError AspisV2.aspis_r1_cost_probe.f5w24_verify.decode_f_slice.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError
  try simp only [eq_aspis_r1_cost_probe_f5w24_verify_decode_f_slice_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_decode_f_slice_loop_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.decode_f_slice_loop.body = AspisV2.aspis_r1_cost_probe.f5w24_verify.decode_f_slice_loop.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.decode_f_slice_loop.body AspisV2.aspis_r1_cost_probe.f5w24_verify.decode_f_slice_loop.body
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_decode_f_slice_loop : AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.decode_f_slice_loop = AspisV2.aspis_r1_cost_probe.f5w24_verify.decode_f_slice_loop := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.decode_f_slice_loop AspisV2.aspis_r1_cost_probe.f5w24_verify.decode_f_slice_loop
  try simp only [eq_aspis_r1_cost_probe_f5w24_verify_decode_f_slice_loop_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_decode_f_slice : AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.decode_f_slice = AspisV2.aspis_r1_cost_probe.f5w24_verify.decode_f_slice := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.decode_f_slice AspisV2.aspis_r1_cost_probe.f5w24_verify.decode_f_slice
  try simp only [eq_aspis_core_field_quintic_Quintic_Insts_CoreMarkerCopy, eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_r0_heap_filled, eq_aspis_r1_cost_probe_f5w24_format_F_BYTES, eq_aspis_r1_cost_probe_f5w24_verify_decode_f_slice_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError, eq_aspis_r1_cost_probe_f5w24_verify_decode_f_slice_loop]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_wide_round_f5_loop0_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop0.body = AspisV2.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop0.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop0.body AspisV2.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop0.body
  try simp only [eq_aspis_r1_cost_probe_f5w24_weights_field_f]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_wide_round_f5_loop0 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop0 = AspisV2.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop0 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop0 AspisV2.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop0
  try simp only [eq_aspis_r1_cost_probe_f5w24_verify_wide_round_f5_loop0_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_wide_round_f5_loop1_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop1.body = AspisV2.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop1.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop1.body AspisV2.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop1.body
  try simp only [eq_aspis_core_field_quintic_P_U32]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_wide_round_f5_loop1 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop1 = AspisV2.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop1 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop1 AspisV2.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop1
  try simp only [eq_aspis_r1_cost_probe_f5w24_verify_wide_round_f5_loop1_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_wide_round_f5_loop2_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop2.body = AspisV2.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop2.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop2.body AspisV2.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop2.body
  try simp only [eq_aspis_core_field_quintic_Prepared_mul_add]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_wide_round_f5_loop2 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop2 = AspisV2.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop2 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop2 AspisV2.aspis_r1_cost_probe.f5w24_verify.wide_round_f5_loop2
  try simp only [eq_aspis_r1_cost_probe_f5w24_verify_wide_round_f5_loop2_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_wide_round_f5 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.wide_round_f5 = AspisV2.aspis_r1_cost_probe.f5w24_verify.wide_round_f5 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.wide_round_f5 AspisV2.aspis_r1_cost_probe.f5w24_verify.wide_round_f5
  try simp only [eq_aspis_core_field_quintic_Prepared_mul_add, eq_aspis_core_field_quintic_Prepared_new, eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_field_quintic_red_u64, eq_aspis_r1_cost_probe_f5w24_format_F_BYTES, eq_aspis_r1_cost_probe_f5w24_verify_wide_round_f5_loop0, eq_aspis_r1_cost_probe_f5w24_verify_wide_round_f5_loop1, eq_aspis_r1_cost_probe_f5w24_verify_wide_round_f5_loop2, eq_aspis_r1_cost_probe_f5w24_weights_field_f]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_read_row {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.read_row H = @AspisV2.aspis_r1_cost_probe.f5w24_verify.read_row H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.read_row AspisV2.aspis_r1_cost_probe.f5w24_verify.read_row
  try simp only [eq_aspis_core_field_quintic_Quintic_from_le_bytes, eq_aspis_core_field_quintic_ordinary_sample_f, eq_aspis_r1_cost_probe_f5w24_format_F_BYTES, eq_aspis_r1_cost_probe_f5w24_format_parse_record_f5, eq_aspis_r1_cost_probe_f5w24_format_row_shape_f5, eq_aspis_r1_cost_probe_f5w24_verify_wide_round_f5]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_read_rows_loop_body {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.read_rows_loop.body H = @AspisV2.aspis_r1_cost_probe.f5w24_verify.read_rows_loop.body H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.read_rows_loop.body AspisV2.aspis_r1_cost_probe.f5w24_verify.read_rows_loop.body
  try simp only [eq_aspis_r1_cost_probe_f5w24_verify_read_row]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_read_rows_loop {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.read_rows_loop H = @AspisV2.aspis_r1_cost_probe.f5w24_verify.read_rows_loop H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.read_rows_loop AspisV2.aspis_r1_cost_probe.f5w24_verify.read_rows_loop
  try simp only [eq_aspis_r1_cost_probe_f5w24_verify_read_rows_loop_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_read_rows {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.read_rows H = @AspisV2.aspis_r1_cost_probe.f5w24_verify.read_rows H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.read_rows AspisV2.aspis_r1_cost_probe.f5w24_verify.read_rows
  try simp only [eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_r1_cost_probe_f5w24_verify_read_rows_loop]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_read_state_f5_with_slices_closure_Insts_CoreOpsFunctionFnOnceTupleTupleError_call_once {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once H = @AspisV2.aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once AspisV2.aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_read_state_f5_with_slices_closure_Insts_CoreOpsFunctionFnOnceTupleTupleError {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError H = @AspisV2.aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError AspisV2.aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError
  try simp only [eq_aspis_r1_cost_probe_f5w24_verify_read_state_f5_with_slices_closure_Insts_CoreOpsFunctionFnOnceTupleTupleError_call_once]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_read_state_f5_with_slices_closure_1_Insts_CoreOpsFunctionFnOnceTupleTryFromSliceErrorError_call_once {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError.call_once H = @AspisV2.aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError.call_once H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError.call_once AspisV2.aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError.call_once
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_read_state_f5_with_slices_closure_1_Insts_CoreOpsFunctionFnOnceTupleTryFromSliceErrorError {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError H = @AspisV2.aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError AspisV2.aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError
  try simp only [eq_aspis_r1_cost_probe_f5w24_verify_read_state_f5_with_slices_closure_1_Insts_CoreOpsFunctionFnOnceTupleTryFromSliceErrorError_call_once]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_read_state_f5_with_slices_closure_2_Insts_CoreOpsFunctionFnOnceTupleTupleError_call_once {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices.closure_2.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once H = @AspisV2.aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices.closure_2.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices.closure_2.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once AspisV2.aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices.closure_2.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_read_state_f5_with_slices_closure_2_Insts_CoreOpsFunctionFnOnceTupleTupleError {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices.closure_2.Insts.CoreOpsFunctionFnOnceTupleTupleError H = @AspisV2.aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices.closure_2.Insts.CoreOpsFunctionFnOnceTupleTupleError H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices.closure_2.Insts.CoreOpsFunctionFnOnceTupleTupleError AspisV2.aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices.closure_2.Insts.CoreOpsFunctionFnOnceTupleTupleError
  try simp only [eq_aspis_r1_cost_probe_f5w24_verify_read_state_f5_with_slices_closure_2_Insts_CoreOpsFunctionFnOnceTupleTupleError_call_once]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_sample_ood_f_simul_loop0_loop0_body {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0_loop0.body H = @AspisV2.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0_loop0.body H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0_loop0.body AspisV2.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0_loop0.body
  try simp only [eq_aspis_core_field_quintic_circle_point_from_param_f, eq_aspis_core_field_quintic_ordinary_sample_f, eq_aspis_r1_cost_probe_f5w24_verify_OOD_MAX_ATTEMPTS]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_sample_ood_f_simul_loop0_loop0 {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0_loop0 H = @AspisV2.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0_loop0 H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0_loop0 AspisV2.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0_loop0
  try simp only [eq_aspis_r1_cost_probe_f5w24_verify_sample_ood_f_simul_loop0_loop0_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_sample_ood_f_simul_loop0_body {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0.body H = @AspisV2.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0.body H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0.body AspisV2.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0.body
  try simp only [eq_aspis_core_field_quintic_QuinticCirclePoint_Insts_CoreCmpPartialEqQuinticCirclePoint_eq, eq_aspis_r1_cost_probe_f5w24_verify_sample_ood_f_simul_loop0_loop0]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_sample_ood_f_simul_loop0 {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0 H = @AspisV2.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0 H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0 AspisV2.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0
  try simp only [eq_aspis_r1_cost_probe_f5w24_verify_sample_ood_f_simul_loop0_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_verify_sample_ood_f_simul {H : Type _} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul H = @AspisV2.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul H := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul AspisV2.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul
  try simp only [eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_r1_cost_probe_f5w24_verify_sample_ood_f_simul_loop0]
  try rfl

theorem eq_aspis_r1_cost_probe_transport_TAU : AspisV2Pin8.aspis_r1_cost_probe.transport.TAU = AspisV2.aspis_r1_cost_probe.transport.TAU := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.transport.TAU AspisV2.aspis_r1_cost_probe.transport.TAU
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_weights_PointWeightsF5W24_at_table_g_closure_Insts_CoreOpsFunctionFnTupleShared0ArrayQuintic10UsizeShared1ArrayDecic4Decic_call : AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g.closure.Insts.CoreOpsFunctionFnTupleShared0ArrayQuintic10UsizeShared1ArrayDecic4Decic.call = AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g.closure.Insts.CoreOpsFunctionFnTupleShared0ArrayQuintic10UsizeShared1ArrayDecic4Decic.call := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g.closure.Insts.CoreOpsFunctionFnTupleShared0ArrayQuintic10UsizeShared1ArrayDecic4Decic.call AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g.closure.Insts.CoreOpsFunctionFnTupleShared0ArrayQuintic10UsizeShared1ArrayDecic4Decic.call
  try simp only [eq_aspis_core_field_decic_Decic_ONE, eq_aspis_core_field_decic_Decic_mul_f_add, eq_aspis_core_field_decic_Decic_sub, eq_aspis_core_field_decic_Decic_sub_f, eq_aspis_core_field_quintic_Quintic_ONE, eq_aspis_r1_cost_probe_transport_TAU]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_weights_PointWeightsF5W24_at_table_g_closure_1_Insts_CoreOpsFunctionFnMutTupleQuinticQuintic_call_mut : AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g.closure_1.Insts.CoreOpsFunctionFnMutTupleQuinticQuintic.call_mut = AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g.closure_1.Insts.CoreOpsFunctionFnMutTupleQuinticQuintic.call_mut := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g.closure_1.Insts.CoreOpsFunctionFnMutTupleQuinticQuintic.call_mut AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g.closure_1.Insts.CoreOpsFunctionFnMutTupleQuinticQuintic.call_mut
  try simp only [eq_aspis_core_field_quintic_Quintic_ONE, eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_sub]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_weights_PointWeightsF5W24_at_table_g_closure_1_Insts_CoreOpsFunctionFnOnceTupleQuinticQuintic_call_once : AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g.closure_1.Insts.CoreOpsFunctionFnOnceTupleQuinticQuintic.call_once = AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g.closure_1.Insts.CoreOpsFunctionFnOnceTupleQuinticQuintic.call_once := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g.closure_1.Insts.CoreOpsFunctionFnOnceTupleQuinticQuintic.call_once AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g.closure_1.Insts.CoreOpsFunctionFnOnceTupleQuinticQuintic.call_once
  try simp only [eq_aspis_r1_cost_probe_f5w24_weights_PointWeightsF5W24_at_table_g_closure_1_Insts_CoreOpsFunctionFnMutTupleQuinticQuintic_call_mut]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_weights_PointWeightsF5W24_at_table_g_closure_1_Insts_CoreOpsFunctionFnOnceTupleQuinticQuintic : AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g.closure_1.Insts.CoreOpsFunctionFnOnceTupleQuinticQuintic = AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g.closure_1.Insts.CoreOpsFunctionFnOnceTupleQuinticQuintic := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g.closure_1.Insts.CoreOpsFunctionFnOnceTupleQuinticQuintic AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g.closure_1.Insts.CoreOpsFunctionFnOnceTupleQuinticQuintic
  try simp only [eq_aspis_r1_cost_probe_f5w24_weights_PointWeightsF5W24_at_table_g_closure_1_Insts_CoreOpsFunctionFnOnceTupleQuinticQuintic_call_once]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_weights_PointWeightsF5W24_at_table_g_closure_1_Insts_CoreOpsFunctionFnMutTupleQuinticQuintic : AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g.closure_1.Insts.CoreOpsFunctionFnMutTupleQuinticQuintic = AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g.closure_1.Insts.CoreOpsFunctionFnMutTupleQuinticQuintic := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g.closure_1.Insts.CoreOpsFunctionFnMutTupleQuinticQuintic AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g.closure_1.Insts.CoreOpsFunctionFnMutTupleQuinticQuintic
  try simp only [eq_aspis_r1_cost_probe_f5w24_weights_PointWeightsF5W24_at_table_g_closure_1_Insts_CoreOpsFunctionFnMutTupleQuinticQuintic_call_mut, eq_aspis_r1_cost_probe_f5w24_weights_PointWeightsF5W24_at_table_g_closure_1_Insts_CoreOpsFunctionFnOnceTupleQuinticQuintic]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_weights_PointWeightsF5W24_at_table_g_loop0_loop0_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop0_loop0.body = AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop0_loop0.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop0_loop0.body AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop0_loop0.body
  try simp only [eq_aspis_core_field_quintic_DenseDot_finish, eq_aspis_core_field_quintic_DenseDot_new, eq_aspis_core_field_quintic_DenseDot_push, eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_mul]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_weights_PointWeightsF5W24_at_table_g_loop0_loop0 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop0_loop0 = AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop0_loop0 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop0_loop0 AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop0_loop0
  try simp only [eq_aspis_r1_cost_probe_f5w24_weights_PointWeightsF5W24_at_table_g_loop0_loop0_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_weights_PointWeightsF5W24_at_table_g_loop0_loop1_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop0_loop1.body = AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop0_loop1.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop0_loop1.body AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop0_loop1.body
  try simp only [eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_mul]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_weights_PointWeightsF5W24_at_table_g_loop0_loop1 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop0_loop1 = AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop0_loop1 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop0_loop1 AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop0_loop1
  try simp only [eq_aspis_r1_cost_probe_f5w24_weights_PointWeightsF5W24_at_table_g_loop0_loop1_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_weights_PointWeightsF5W24_at_table_g_loop0_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop0.body = AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop0.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop0.body AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop0.body
  try simp only [eq_aspis_core_field_quintic_Quintic_ONE, eq_aspis_core_field_quintic_Quintic_mul, eq_aspis_r1_cost_probe_f5w24_weights_PointWeightsF5W24_at_table_g_loop0_loop0, eq_aspis_r1_cost_probe_f5w24_weights_PointWeightsF5W24_at_table_g_loop0_loop1]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_weights_PointWeightsF5W24_at_table_g_loop0 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop0 = AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop0 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop0 AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop0
  try simp only [eq_aspis_r1_cost_probe_f5w24_weights_PointWeightsF5W24_at_table_g_loop0_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_weights_PointWeightsF5W24_at_table_g_loop1_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop1.body = AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop1.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop1.body AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop1.body
  try simp only [eq_aspis_core_field_decic_Decic_add_f, eq_aspis_core_field_decic_DenseDotGF_finish, eq_aspis_core_field_decic_DenseDotGF_new, eq_aspis_core_field_decic_DenseDotGF_push]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_weights_PointWeightsF5W24_at_table_g_loop1 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop1 = AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop1 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop1 AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop1
  try simp only [eq_aspis_r1_cost_probe_f5w24_weights_PointWeightsF5W24_at_table_g_loop1_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_weights_PointWeightsF5W24_at_table_g_loop2_loop0_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop2_loop0.body = AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop2_loop0.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop2_loop0.body AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop2_loop0.body
  try simp only [eq_aspis_core_field_quintic_Quintic_ONE, eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_mul, eq_aspis_core_field_quintic_Quintic_sub, eq_aspis_r1_cost_probe_transport_TAU]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_weights_PointWeightsF5W24_at_table_g_loop2_loop0 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop2_loop0 = AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop2_loop0 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop2_loop0 AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop2_loop0
  try simp only [eq_aspis_r1_cost_probe_f5w24_weights_PointWeightsF5W24_at_table_g_loop2_loop0_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_weights_PointWeightsF5W24_at_table_g_loop2_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop2.body = AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop2.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop2.body AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop2.body
  try simp only [eq_aspis_core_field_decic_Decic_add, eq_aspis_core_field_decic_Decic_mul, eq_aspis_core_field_decic_Decic_mul_f, eq_aspis_core_field_quintic_Quintic_ONE, eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_mul, eq_aspis_r1_cost_probe_f5w24_weights_PointWeightsF5W24_at_table_g_closure_Insts_CoreOpsFunctionFnTupleShared0ArrayQuintic10UsizeShared1ArrayDecic4Decic_call, eq_aspis_r1_cost_probe_f5w24_weights_PointWeightsF5W24_at_table_g_loop2_loop0]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_weights_PointWeightsF5W24_at_table_g_loop2 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop2 = AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop2 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop2 AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop2
  try simp only [eq_aspis_r1_cost_probe_f5w24_weights_PointWeightsF5W24_at_table_g_loop2_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_weights_PointWeightsF5W24_new_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once : AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once = AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once
  rfl

theorem eq_aspis_r1_cost_probe_f5w24_weights_PointWeightsF5W24_new_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError : AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError = AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError
  try simp only [eq_aspis_r1_cost_probe_f5w24_weights_PointWeightsF5W24_new_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_weights_PointWeightsF5W24_new_loop0_loop0_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new_loop0_loop0.body = AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new_loop0_loop0.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new_loop0_loop0.body AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new_loop0_loop0.body
  try simp only [eq_aspis_core_field_quintic_Quintic_ONE, eq_aspis_core_field_quintic_Quintic_mul, eq_aspis_core_field_quintic_double_x_f]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_weights_PointWeightsF5W24_new_loop0_loop0 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new_loop0_loop0 = AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new_loop0_loop0 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new_loop0_loop0 AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new_loop0_loop0
  try simp only [eq_aspis_r1_cost_probe_f5w24_weights_PointWeightsF5W24_new_loop0_loop0_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_weights_PointWeightsF5W24_new_loop0_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new_loop0.body = AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new_loop0.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new_loop0.body AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new_loop0.body
  try simp only [eq_aspis_core_field_quintic_Quintic_ONE, eq_aspis_core_field_quintic_Quintic_mul, eq_aspis_core_field_quintic_double_x_f, eq_aspis_r1_cost_probe_f5w24_weights_PointWeightsF5W24_new_loop0_loop0]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_weights_PointWeightsF5W24_new_loop0 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new_loop0 = AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new_loop0 := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new_loop0 AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new_loop0
  try simp only [eq_aspis_r1_cost_probe_f5w24_weights_PointWeightsF5W24_new_loop0_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5_poseidon_successor_point_f_loop_body : AspisV2Pin8.aspis_statement.pool_v1.f5_poseidon.successor_point_f_loop.body = AspisV2.aspis_statement.pool_v1.f5_poseidon.successor_point_f_loop.body := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5_poseidon.successor_point_f_loop.body AspisV2.aspis_statement.pool_v1.f5_poseidon.successor_point_f_loop.body
  try simp only [eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_mul, eq_aspis_core_field_quintic_Quintic_sub]
  try rfl

theorem eq_aspis_statement_pool_v1_f5_poseidon_successor_point_f_loop : AspisV2Pin8.aspis_statement.pool_v1.f5_poseidon.successor_point_f_loop = AspisV2.aspis_statement.pool_v1.f5_poseidon.successor_point_f_loop := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5_poseidon.successor_point_f_loop AspisV2.aspis_statement.pool_v1.f5_poseidon.successor_point_f_loop
  try simp only [eq_aspis_statement_pool_v1_f5_poseidon_successor_point_f_loop_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5_poseidon_successor_point_f : AspisV2Pin8.aspis_statement.pool_v1.f5_poseidon.successor_point_f = AspisV2.aspis_statement.pool_v1.f5_poseidon.successor_point_f := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5_poseidon.successor_point_f AspisV2.aspis_statement.pool_v1.f5_poseidon.successor_point_f
  try simp only [eq_aspis_core_field_quintic_Quintic_ONE, eq_aspis_statement_pool_v1_f5_poseidon_successor_point_f_loop]
  try rfl

theorem eq_aspis_statement_pool_v1_f5_poseidon_xor12_point_f : AspisV2Pin8.aspis_statement.pool_v1.f5_poseidon.xor12_point_f = AspisV2.aspis_statement.pool_v1.f5_poseidon.xor12_point_f := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5_poseidon.xor12_point_f AspisV2.aspis_statement.pool_v1.f5_poseidon.xor12_point_f
  try simp only [eq_aspis_core_field_quintic_Quintic_ONE, eq_aspis_core_field_quintic_Quintic_sub]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_weights_PointWeightsF5W24_new : AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new = AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new
  try simp only [eq_aspis_core_field_quintic_Quintic_Insts_CoreMarkerCopy, eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_r0_heap_filled, eq_aspis_r1_cost_probe_f5w24_weights_PointWeightsF5W24_new_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError, eq_aspis_r1_cost_probe_f5w24_weights_PointWeightsF5W24_new_loop0, eq_aspis_statement_pool_v1_f5_poseidon_successor_point_f, eq_aspis_statement_pool_v1_f5_poseidon_xor12_point_f]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_weights_accum_inactive_and_mask_f_loop_body : AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.accum_inactive_and_mask_f_loop.body = AspisV2.aspis_r1_cost_probe.f5w24_weights.accum_inactive_and_mask_f_loop.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.accum_inactive_and_mask_f_loop.body AspisV2.aspis_r1_cost_probe.f5w24_weights.accum_inactive_and_mask_f_loop.body
  try simp only [eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_mul, eq_aspis_core_field_quintic_Quintic_square]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_weights_accum_inactive_and_mask_f_loop : AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.accum_inactive_and_mask_f_loop = AspisV2.aspis_r1_cost_probe.f5w24_weights.accum_inactive_and_mask_f_loop := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.accum_inactive_and_mask_f_loop AspisV2.aspis_r1_cost_probe.f5w24_weights.accum_inactive_and_mask_f_loop
  try simp only [eq_aspis_r1_cost_probe_f5w24_weights_accum_inactive_and_mask_f_loop_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_weights_powers_f_loop_body {N : Std.Usize} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.powers_f_loop.body N = @AspisV2.aspis_r1_cost_probe.f5w24_weights.powers_f_loop.body N := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.powers_f_loop.body AspisV2.aspis_r1_cost_probe.f5w24_weights.powers_f_loop.body
  try simp only [eq_aspis_core_field_quintic_Quintic_mul]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_weights_powers_f_loop {N : Std.Usize} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.powers_f_loop N = @AspisV2.aspis_r1_cost_probe.f5w24_weights.powers_f_loop N := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.powers_f_loop AspisV2.aspis_r1_cost_probe.f5w24_weights.powers_f_loop
  try simp only [eq_aspis_r1_cost_probe_f5w24_weights_powers_f_loop_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_weights_powers_f : AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.powers_f = AspisV2.aspis_r1_cost_probe.f5w24_weights.powers_f := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.powers_f AspisV2.aspis_r1_cost_probe.f5w24_weights.powers_f
  try simp only [eq_aspis_core_field_quintic_Quintic_ONE, eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_r1_cost_probe_f5w24_weights_powers_f_loop]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_weights_powers_g_loop_body {N : Std.Usize} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.powers_g_loop.body N = @AspisV2.aspis_r1_cost_probe.f5w24_weights.powers_g_loop.body N := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.powers_g_loop.body AspisV2.aspis_r1_cost_probe.f5w24_weights.powers_g_loop.body
  try simp only [eq_aspis_core_field_decic_Decic_mul]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_weights_powers_g_loop {N : Std.Usize} : @AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.powers_g_loop N = @AspisV2.aspis_r1_cost_probe.f5w24_weights.powers_g_loop N := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.powers_g_loop AspisV2.aspis_r1_cost_probe.f5w24_weights.powers_g_loop
  try simp only [eq_aspis_r1_cost_probe_f5w24_weights_powers_g_loop_body]
  try rfl

theorem eq_aspis_r1_cost_probe_f5w24_weights_powers_g : AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.powers_g = AspisV2.aspis_r1_cost_probe.f5w24_weights.powers_g := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.powers_g AspisV2.aspis_r1_cost_probe.f5w24_weights.powers_g
  try simp only [eq_aspis_core_field_decic_Decic_ONE, eq_aspis_core_field_decic_Decic_ZERO, eq_aspis_r1_cost_probe_f5w24_weights_powers_g_loop]
  try rfl

theorem eq_aspis_r1_cost_probe_r1_wire_DOMAIN : AspisV2Pin8.aspis_r1_cost_probe.r1_wire.DOMAIN = AspisV2.aspis_r1_cost_probe.r1_wire.DOMAIN := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.r1_wire.DOMAIN AspisV2.aspis_r1_cost_probe.r1_wire.DOMAIN
  rfl

theorem eq_aspis_r1_cost_probe_weights_PERM : AspisV2Pin8.aspis_r1_cost_probe.weights.PERM = AspisV2.aspis_r1_cost_probe.weights.PERM := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.weights.PERM AspisV2.aspis_r1_cost_probe.weights.PERM
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_COPY_PATTERNS_24_COUNT : AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.COPY_PATTERNS_24_COUNT = AspisV2.aspis_statement.pool_v1.f5w24_copy.COPY_PATTERNS_24_COUNT := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.COPY_PATTERNS_24_COUNT AspisV2.aspis_statement.pool_v1.f5w24_copy.COPY_PATTERNS_24_COUNT
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_GL_LOCALS : AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.GL_LOCALS = AspisV2.aspis_statement.pool_v1.f5w24_copy.GL_LOCALS := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.GL_LOCALS AspisV2.aspis_statement.pool_v1.f5w24_copy.GL_LOCALS
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_GL_OFFSETS : AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.GL_OFFSETS = AspisV2.aspis_statement.pool_v1.f5w24_copy.GL_OFFSETS := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.GL_OFFSETS AspisV2.aspis_statement.pool_v1.f5w24_copy.GL_OFFSETS
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_GPL_LOCALS : AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.GPL_LOCALS = AspisV2.aspis_statement.pool_v1.f5w24_copy.GPL_LOCALS := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.GPL_LOCALS AspisV2.aspis_statement.pool_v1.f5w24_copy.GPL_LOCALS
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_GPL_OFFSETS : AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.GPL_OFFSETS = AspisV2.aspis_statement.pool_v1.f5w24_copy.GPL_OFFSETS := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.GPL_OFFSETS AspisV2.aspis_statement.pool_v1.f5w24_copy.GPL_OFFSETS
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_GPL_PATS : AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.GPL_PATS = AspisV2.aspis_statement.pool_v1.f5w24_copy.GPL_PATS := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.GPL_PATS AspisV2.aspis_statement.pool_v1.f5w24_copy.GPL_PATS
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_N_GL : AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.N_GL = AspisV2.aspis_statement.pool_v1.f5w24_copy.N_GL := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.N_GL AspisV2.aspis_statement.pool_v1.f5w24_copy.N_GL
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_N_SCRATCH : AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.N_SCRATCH = AspisV2.aspis_statement.pool_v1.f5w24_copy.N_SCRATCH := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.N_SCRATCH AspisV2.aspis_statement.pool_v1.f5w24_copy.N_SCRATCH
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_expand_loop0_loop0_body {N : Std.Usize} : @AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0_loop0.body N = @AspisV2.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0_loop0.body N := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0_loop0.body AspisV2.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0_loop0.body
  try simp only [eq_aspis_core_field_quintic_Prepared_mul, eq_aspis_core_field_quintic_Quintic_sub]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_expand_loop0_loop0 {N : Std.Usize} : @AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0_loop0 N = @AspisV2.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0_loop0 N := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0_loop0 AspisV2.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0_loop0
  try simp only [eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_expand_loop0_loop0_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_expand_loop0_body {N : Std.Usize} : @AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0.body N = @AspisV2.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0.body N := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0.body AspisV2.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0.body
  try simp only [eq_aspis_core_field_quintic_Prepared_new, eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_expand_loop0_loop0]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_expand_loop0 {N : Std.Usize} : @AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0 N = @AspisV2.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0 N := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0 AspisV2.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0
  try simp only [eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_expand_loop0_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_expand : AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand = AspisV2.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand AspisV2.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand
  try simp only [eq_aspis_core_field_quintic_Quintic_ONE, eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_expand_loop0]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_boxed_at_point : AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.boxed_at_point = AspisV2.aspis_statement.pool_v1.f5w24_copy.Selectors24.boxed_at_point := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.boxed_at_point AspisV2.aspis_statement.pool_v1.f5w24_copy.Selectors24.boxed_at_point
  try simp only [eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_expand]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_row : AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.row = AspisV2.aspis_statement.pool_v1.f5w24_copy.Selectors24.row := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.row AspisV2.aspis_statement.pool_v1.f5w24_copy.Selectors24.row
  try simp only [eq_aspis_core_field_quintic_Quintic_mul]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_copy_residual_24 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.copy_residual_24 = AspisV2.aspis_statement.pool_v1.f5w24_copy.copy_residual_24 := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.copy_residual_24 AspisV2.aspis_statement.pool_v1.f5w24_copy.copy_residual_24
  try simp only [eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_mul, eq_aspis_core_field_quintic_Quintic_sub]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_evaluate_pair_with_selectors_24_TAG_BASE : AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24.TAG_BASE = AspisV2.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24.TAG_BASE := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24.TAG_BASE AspisV2.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24.TAG_BASE
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_evaluate_pair_with_selectors_24_loop1_body : AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop1.body = AspisV2.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop1.body := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop1.body AspisV2.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop1.body
  try simp only [eq_aspis_core_field_quintic_red1, eq_aspis_statement_pool_v1_f5w24_copy_N_SCRATCH]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_evaluate_pair_with_selectors_24_loop1 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop1 = AspisV2.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop1 := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop1 AspisV2.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop1
  try simp only [eq_aspis_statement_pool_v1_f5w24_copy_evaluate_pair_with_selectors_24_loop1_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_evaluate_pair_with_selectors_24_loop2_loop1_body : AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop1.body = AspisV2.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop1.body := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop1.body AspisV2.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop1.body
  try simp only [eq_aspis_core_field_quintic_Quintic_mul_raw, eq_aspis_statement_pool_v1_f5w24_copy_GPL_LOCALS, eq_aspis_statement_pool_v1_f5w24_copy_GPL_PATS, eq_aspis_statement_pool_v1_f5w24_copy_N_GL]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_evaluate_pair_with_selectors_24_loop2_loop1 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop1 = AspisV2.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop1 := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop1 AspisV2.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop1
  try simp only [eq_aspis_statement_pool_v1_f5w24_copy_evaluate_pair_with_selectors_24_loop2_loop1_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_evaluate_pair_with_selectors_24_loop2_loop2_body : AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop2.body = AspisV2.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop2.body := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop2.body AspisV2.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop2.body
  try simp only [eq_aspis_core_field_quintic_DenseDot_push, eq_aspis_core_field_quintic_red1, eq_aspis_statement_pool_v1_f5w24_copy_COPY_PATTERNS_24_COUNT]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_evaluate_pair_with_selectors_24_loop2_loop2 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop2 = AspisV2.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop2 := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop2 AspisV2.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop2
  try simp only [eq_aspis_statement_pool_v1_f5w24_copy_evaluate_pair_with_selectors_24_loop2_loop2_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_link_weight_24 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.link_weight_24 = AspisV2.aspis_statement.pool_v1.f5w24_copy.link_weight_24 := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.link_weight_24 AspisV2.aspis_statement.pool_v1.f5w24_copy.link_weight_24
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_pattern_values_windowed_24_loop_body : AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.pattern_values_windowed_24_loop.body = AspisV2.aspis_statement.pool_v1.f5w24_copy.pattern_values_windowed_24_loop.body := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.pattern_values_windowed_24_loop.body AspisV2.aspis_statement.pool_v1.f5w24_copy.pattern_values_windowed_24_loop.body
  try simp only [eq_aspis_core_field_quintic_Prepared_mul]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_pattern_values_windowed_24_loop : AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.pattern_values_windowed_24_loop = AspisV2.aspis_statement.pool_v1.f5w24_copy.pattern_values_windowed_24_loop := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.pattern_values_windowed_24_loop AspisV2.aspis_statement.pool_v1.f5w24_copy.pattern_values_windowed_24_loop
  try simp only [eq_aspis_statement_pool_v1_f5w24_copy_pattern_values_windowed_24_loop_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_pattern_values_windowed_24 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.pattern_values_windowed_24 = AspisV2.aspis_statement.pool_v1.f5w24_copy.pattern_values_windowed_24 := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.pattern_values_windowed_24 AspisV2.aspis_statement.pool_v1.f5w24_copy.pattern_values_windowed_24
  try simp only [eq_aspis_core_field_quintic_DenseDot_finish, eq_aspis_core_field_quintic_DenseDot_new, eq_aspis_core_field_quintic_DenseDot_push, eq_aspis_core_field_quintic_Prepared_mul, eq_aspis_core_field_quintic_Prepared_new, eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_mul, eq_aspis_core_field_quintic_Quintic_square, eq_aspis_statement_pool_v1_f5w24_copy_pattern_values_windowed_24_loop]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_add_dot3_m31 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.add_dot3_m31 = AspisV2.aspis_statement.pool_v1.f5w24_poseidon.add_dot3_m31 := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.add_dot3_m31 AspisV2.aspis_statement.pool_v1.f5w24_poseidon.add_dot3_m31
  try simp only [eq_aspis_core_field_quintic_red_u64]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_eval_double_24_f_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic_call_mut : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut = AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut
  try simp only [eq_aspis_core_field_quintic_pack_base4]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_eval_double_24_f_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic_call_once : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once = AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_eval_double_24_f_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic_call_mut]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_eval_double_24_f_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic = AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_eval_double_24_f_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic_call_once]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_eval_double_24_f_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic = AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_eval_double_24_f_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic_call_mut, eq_aspis_statement_pool_v1_f5w24_poseidon_eval_double_24_f_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_internal_linear_lazy_24_f_loop0_body : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop0.body = AspisV2.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop0.body := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop0.body AspisV2.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop0.body
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_internal_linear_lazy_24_f_loop0 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop0 = AspisV2.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop0 := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop0 AspisV2.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop0
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_internal_linear_lazy_24_f_loop0_body]
  try rfl

theorem eq_aspis_statement_poseidon24_INTERNAL_SHIFTS_24 : AspisV2Pin8.aspis_statement.poseidon24.INTERNAL_SHIFTS_24 = AspisV2.aspis_statement.poseidon24.INTERNAL_SHIFTS_24 := by
  unfold AspisV2Pin8.aspis_statement.poseidon24.INTERNAL_SHIFTS_24 AspisV2.aspis_statement.poseidon24.INTERNAL_SHIFTS_24
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_internal_linear_lazy_24_f_loop1_body : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop1.body = AspisV2.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop1.body := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop1.body AspisV2.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop1.body
  try simp only [eq_aspis_core_field_quintic_red1, eq_aspis_statement_poseidon24_INTERNAL_SHIFTS_24]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_internal_linear_lazy_24_f_loop1 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop1 = AspisV2.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop1 := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop1 AspisV2.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop1
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_internal_linear_lazy_24_f_loop1_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_internal_linear_lazy_24_f : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f = AspisV2.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f AspisV2.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f
  try simp only [eq_aspis_core_field_quintic_P_U64, eq_aspis_core_field_quintic_red1, eq_aspis_statement_pool_v1_f5w24_poseidon_internal_linear_lazy_24_f_loop0, eq_aspis_statement_pool_v1_f5w24_poseidon_internal_linear_lazy_24_f_loop1]
  try rfl

theorem eq_aspis_statement_poseidon24_INTERNAL_24 : AspisV2Pin8.aspis_statement.poseidon24.INTERNAL_24 = AspisV2.aspis_statement.poseidon24.INTERNAL_24 := by
  unfold AspisV2Pin8.aspis_statement.poseidon24.INTERNAL_24 AspisV2.aspis_statement.poseidon24.INTERNAL_24
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_eval_double_24_f : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f = AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f
  try simp only [eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_pow5, eq_aspis_core_field_quintic_m31_dot, eq_aspis_statement_pool_v1_f5w24_poseidon_eval_double_24_f_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic, eq_aspis_statement_pool_v1_f5w24_poseidon_internal_linear_lazy_24_f, eq_aspis_statement_poseidon24_INTERNAL_24]
  try rfl

theorem eq_aspis_statement_poseidon24_EXTERNAL_FINAL_24 : AspisV2Pin8.aspis_statement.poseidon24.EXTERNAL_FINAL_24 = AspisV2.aspis_statement.poseidon24.EXTERNAL_FINAL_24 := by
  unfold AspisV2Pin8.aspis_statement.poseidon24.EXTERNAL_FINAL_24 AspisV2.aspis_statement.poseidon24.EXTERNAL_FINAL_24
  rfl

theorem eq_aspis_statement_poseidon24_EXTERNAL_INITIAL_24 : AspisV2Pin8.aspis_statement.poseidon24.EXTERNAL_INITIAL_24 = AspisV2.aspis_statement.poseidon24.EXTERNAL_INITIAL_24 := by
  unfold AspisV2Pin8.aspis_statement.poseidon24.EXTERNAL_INITIAL_24 AspisV2.aspis_statement.poseidon24.EXTERNAL_INITIAL_24
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_eval_full_24_f_loop0_body : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f_loop0.body = AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f_loop0.body := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f_loop0.body AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f_loop0.body
  try simp only [eq_aspis_core_field_quintic_Quintic_pow5, eq_aspis_statement_pool_v1_f5w24_poseidon_add_dot3_m31, eq_aspis_statement_poseidon24_EXTERNAL_FINAL_24, eq_aspis_statement_poseidon24_EXTERNAL_INITIAL_24]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_eval_full_24_f_loop0 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f_loop0 = AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f_loop0 := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f_loop0 AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f_loop0
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_eval_full_24_f_loop0_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_eval_full_24_f_loop1_body : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f_loop1.body = AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f_loop1.body := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f_loop1.body AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f_loop1.body
  try simp only [eq_aspis_core_field_quintic_Quintic_pow5, eq_aspis_statement_pool_v1_f5w24_poseidon_add_dot3_m31, eq_aspis_statement_poseidon24_EXTERNAL_FINAL_24, eq_aspis_statement_poseidon24_EXTERNAL_INITIAL_24]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_eval_full_24_f_loop1 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f_loop1 = AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f_loop1 := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f_loop1 AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f_loop1
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_eval_full_24_f_loop1_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_lazy_24_f_loop0_loop0_body : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0_loop0.body = AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0_loop0.body := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0_loop0.body AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0_loop0.body
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_lazy_24_f_loop0_loop0 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0_loop0 = AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0_loop0 := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0_loop0 AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0_loop0
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_lazy_24_f_loop0_loop0_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_lazy_24_f_loop0_body : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0.body = AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0.body := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0.body AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0.body
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_lazy_24_f_loop0_loop0]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_lazy_24_f_loop0 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0 = AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0 := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0 AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_lazy_24_f_loop0_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_lazy_24_f_loop1_body : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop1.body = AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop1.body := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop1.body AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop1.body
  try simp only [eq_aspis_core_field_quintic_red1]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_lazy_24_f_loop1 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop1 = AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop1 := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop1 AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop1
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_lazy_24_f_loop1_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_lazy_24_f : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f = AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_lazy_24_f_loop0, eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_lazy_24_f_loop1]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_packed_24_f_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic_call_mut : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut = AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut
  try simp only [eq_aspis_core_field_quintic_pack_base4]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_packed_24_f_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic_call_once : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once = AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_packed_24_f_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic_call_mut]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_packed_24_f_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic = AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_packed_24_f_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic_call_once]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_packed_24_f_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic = AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_packed_24_f_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic_call_mut, eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_packed_24_f_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_packed_24_f : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f = AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_lazy_24_f, eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_packed_24_f_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_eval_full_24_f : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f = AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_eval_full_24_f_loop0, eq_aspis_statement_pool_v1_f5w24_poseidon_eval_full_24_f_loop1, eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_lazy_24_f, eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_packed_24_f]
  try rfl

theorem eq_aspis_statement_poseidon24_POSEIDON24_RATE : AspisV2Pin8.aspis_statement.poseidon24.POSEIDON24_RATE = AspisV2.aspis_statement.poseidon24.POSEIDON24_RATE := by
  unfold AspisV2Pin8.aspis_statement.poseidon24.POSEIDON24_RATE AspisV2.aspis_statement.poseidon24.POSEIDON24_RATE
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_eval_leading_24_f_loop0_body : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop0.body = AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop0.body := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop0.body AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop0.body
  try simp only [eq_aspis_core_field_quintic_Quintic_add, eq_aspis_statement_poseidon24_POSEIDON24_RATE]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_eval_leading_24_f_loop0 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop0 = AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop0 := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop0 AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop0
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_eval_leading_24_f_loop0_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_eval_leading_24_f_loop1_body : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop1.body = AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop1.body := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop1.body AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop1.body
  try simp only [eq_aspis_core_field_quintic_Quintic_add_m31, eq_aspis_core_field_quintic_Quintic_pow5, eq_aspis_statement_poseidon24_EXTERNAL_INITIAL_24]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_eval_leading_24_f_loop1 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop1 = AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop1 := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop1 AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop1
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_eval_leading_24_f_loop1_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_eval_leading_24_f_loop2_body : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop2.body = AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop2.body := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop2.body AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop2.body
  try simp only [eq_aspis_core_field_quintic_Quintic_add_m31, eq_aspis_core_field_quintic_Quintic_pow5, eq_aspis_statement_poseidon24_EXTERNAL_INITIAL_24]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_eval_leading_24_f_loop2 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop2 = AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop2 := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop2 AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop2
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_eval_leading_24_f_loop2_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_eval_leading_24_f : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f = AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_eval_leading_24_f_loop0, eq_aspis_statement_pool_v1_f5w24_poseidon_eval_leading_24_f_loop1, eq_aspis_statement_pool_v1_f5w24_poseidon_eval_leading_24_f_loop2, eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_lazy_24_f, eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_packed_24_f]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_eval_quad_24_f_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic_call_mut : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_quad_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut = AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_quad_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_quad_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_quad_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut
  try simp only [eq_aspis_core_field_quintic_pack_base4]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_eval_quad_24_f_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic_call_once : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_quad_24_f.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once = AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_quad_24_f.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_quad_24_f.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_quad_24_f.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_eval_quad_24_f_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic_call_mut]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_eval_quad_24_f_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_quad_24_f.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic = AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_quad_24_f.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_quad_24_f.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_quad_24_f.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_eval_quad_24_f_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic_call_once]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_eval_quad_24_f_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_quad_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic = AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_quad_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_quad_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_quad_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_eval_quad_24_f_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic_call_mut, eq_aspis_statement_pool_v1_f5w24_poseidon_eval_quad_24_f_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_eval_quad_24_f : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_quad_24_f = AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_quad_24_f := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_quad_24_f AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_quad_24_f
  try simp only [eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_pow5, eq_aspis_core_field_quintic_Quintic_sub, eq_aspis_core_field_quintic_m31_dot, eq_aspis_core_field_quintic_pack_base4, eq_aspis_statement_pool_v1_f5w24_poseidon_eval_quad_24_f_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic, eq_aspis_statement_pool_v1_f5w24_poseidon_internal_linear_lazy_24_f, eq_aspis_statement_poseidon24_INTERNAL_24]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_evaluate_poseidon24_quad_f_loop_body : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.evaluate_poseidon24_quad_f_loop.body = AspisV2.aspis_statement.pool_v1.f5w24_poseidon.evaluate_poseidon24_quad_f_loop.body := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.evaluate_poseidon24_quad_f_loop.body AspisV2.aspis_statement.pool_v1.f5w24_poseidon.evaluate_poseidon24_quad_f_loop.body
  try simp only [eq_aspis_core_field_quintic_Prepared_mul, eq_aspis_core_field_quintic_Quintic_sub, eq_aspis_core_field_quintic_pack_base4, eq_aspis_core_field_quintic_sum_products4]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_evaluate_poseidon24_quad_f_loop : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.evaluate_poseidon24_quad_f_loop = AspisV2.aspis_statement.pool_v1.f5w24_poseidon.evaluate_poseidon24_quad_f_loop := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.evaluate_poseidon24_quad_f_loop AspisV2.aspis_statement.pool_v1.f5w24_poseidon.evaluate_poseidon24_quad_f_loop
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_evaluate_poseidon24_quad_f_loop_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_evaluate_poseidon24_quad_f : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.evaluate_poseidon24_quad_f = AspisV2.aspis_statement.pool_v1.f5w24_poseidon.evaluate_poseidon24_quad_f := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.evaluate_poseidon24_quad_f AspisV2.aspis_statement.pool_v1.f5w24_poseidon.evaluate_poseidon24_quad_f
  try simp only [eq_aspis_core_field_quintic_Prepared_mul, eq_aspis_core_field_quintic_Prepared_new, eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_mul, eq_aspis_statement_pool_v1_f5w24_poseidon_eval_double_24_f, eq_aspis_statement_pool_v1_f5w24_poseidon_eval_full_24_f, eq_aspis_statement_pool_v1_f5w24_poseidon_eval_leading_24_f, eq_aspis_statement_pool_v1_f5w24_poseidon_eval_quad_24_f, eq_aspis_statement_pool_v1_f5w24_poseidon_evaluate_poseidon24_quad_f_loop]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_H1_COL_W24 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.H1_COL_W24 = AspisV2.aspis_statement.pool_v1.f5w24_terminal.H1_COL_W24 := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.H1_COL_W24 AspisV2.aspis_statement.pool_v1.f5w24_terminal.H1_COL_W24
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_H2_COL_W24 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.H2_COL_W24 = AspisV2.aspis_statement.pool_v1.f5w24_terminal.H2_COL_W24 := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.H2_COL_W24 AspisV2.aspis_statement.pool_v1.f5w24_terminal.H2_COL_W24
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_VALUE_AUX_BLOCK : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.VALUE_AUX_BLOCK = AspisV2.aspis_statement.pool_v1.f5w24_terminal.VALUE_AUX_BLOCK := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.VALUE_AUX_BLOCK AspisV2.aspis_statement.pool_v1.f5w24_terminal.VALUE_AUX_BLOCK
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_preweighted_shared_loop0_loop0_body : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared_loop0_loop0.body = AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared_loop0_loop0.body := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared_loop0_loop0.body AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared_loop0_loop0.body
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_preweighted_shared_loop0_loop0 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared_loop0_loop0 = AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared_loop0_loop0 := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared_loop0_loop0 AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared_loop0_loop0
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_preweighted_shared_loop0_loop0_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_preweighted_shared_loop0_body : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared_loop0.body = AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared_loop0.body := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared_loop0.body AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared_loop0.body
  try simp only [eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_mul, eq_aspis_core_field_quintic_pack_base4, eq_aspis_statement_pool_v1_f5w24_terminal_add_preweighted_shared_loop0_loop0]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_preweighted_shared_loop0 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared_loop0 = AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared_loop0 := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared_loop0 AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared_loop0
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_preweighted_shared_loop0_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_preweighted_shared : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared = AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_preweighted_shared_loop0]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_occupancy_lanes_24 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_occupancy_lanes_24 = AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_occupancy_lanes_24 := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_occupancy_lanes_24 AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_occupancy_lanes_24
  try simp only [eq_aspis_core_field_quintic_Quintic_ONE, eq_aspis_core_field_quintic_Quintic_mul, eq_aspis_core_field_quintic_Quintic_sub, eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_row, eq_aspis_statement_pool_v1_f5w24_terminal_VALUE_AUX_BLOCK, eq_aspis_statement_pool_v1_f5w24_terminal_add_preweighted_shared]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_path_lanes_24_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic_call_mut : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut = AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut
  try simp only [eq_aspis_core_field_quintic_Quintic_sub]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_path_lanes_24_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic_call_once : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once = AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_path_lanes_24_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic_call_mut]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_path_lanes_24_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic = AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_path_lanes_24_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic_call_once]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_path_lanes_24_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic = AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_path_lanes_24_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic_call_mut, eq_aspis_statement_pool_v1_f5w24_terminal_add_path_lanes_24_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_path_lanes_24_closure_1_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic_call_mut : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut = AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut
  try simp only [eq_aspis_core_field_quintic_Quintic_sub]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_path_lanes_24_closure_1_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic_call_once : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once = AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_path_lanes_24_closure_1_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic_call_mut]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_path_lanes_24_closure_1_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic = AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_path_lanes_24_closure_1_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic_call_once]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_path_lanes_24_closure_1_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic = AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_path_lanes_24_closure_1_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic_call_mut, eq_aspis_statement_pool_v1_f5w24_terminal_add_path_lanes_24_closure_1_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_preweighted_loop_body : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_loop.body = AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_loop.body := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_loop.body AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_loop.body
  try simp only [eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_pack_base4]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_preweighted_loop : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_loop = AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_loop := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_loop AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_loop
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_preweighted_loop_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_preweighted : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_preweighted = AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_preweighted := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_preweighted AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_preweighted
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_preweighted_loop]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_sum_high_loop0_loop0_body : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.sum_high_loop0_loop0.body = AspisV2.aspis_statement.pool_v1.f5w24_terminal.sum_high_loop0_loop0.body := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.sum_high_loop0_loop0.body AspisV2.aspis_statement.pool_v1.f5w24_terminal.sum_high_loop0_loop0.body
  try simp only [eq_aspis_core_field_quintic_Quintic_add]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_sum_high_loop0_loop0 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.sum_high_loop0_loop0 = AspisV2.aspis_statement.pool_v1.f5w24_terminal.sum_high_loop0_loop0 := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.sum_high_loop0_loop0 AspisV2.aspis_statement.pool_v1.f5w24_terminal.sum_high_loop0_loop0
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_sum_high_loop0_loop0_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_sum_high_loop0_body : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.sum_high_loop0.body = AspisV2.aspis_statement.pool_v1.f5w24_terminal.sum_high_loop0.body := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.sum_high_loop0.body AspisV2.aspis_statement.pool_v1.f5w24_terminal.sum_high_loop0.body
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_sum_high_loop0_loop0]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_sum_high_loop0 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.sum_high_loop0 = AspisV2.aspis_statement.pool_v1.f5w24_terminal.sum_high_loop0 := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.sum_high_loop0 AspisV2.aspis_statement.pool_v1.f5w24_terminal.sum_high_loop0
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_sum_high_loop0_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_sum_high : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.sum_high = AspisV2.aspis_statement.pool_v1.f5w24_terminal.sum_high := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.sum_high AspisV2.aspis_statement.pool_v1.f5w24_terminal.sum_high
  try simp only [eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_statement_pool_v1_f5w24_terminal_sum_high_loop0]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_path_lanes_24 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24 = AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24 := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24 AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24
  try simp only [eq_aspis_core_field_quintic_Quintic_ONE, eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_mul, eq_aspis_core_field_quintic_Quintic_sub, eq_aspis_statement_pool_v1_f5w24_terminal_add_path_lanes_24_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic, eq_aspis_statement_pool_v1_f5w24_terminal_add_path_lanes_24_closure_1_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic, eq_aspis_statement_pool_v1_f5w24_terminal_add_preweighted, eq_aspis_statement_pool_v1_f5w24_terminal_add_preweighted_shared, eq_aspis_statement_pool_v1_f5w24_terminal_sum_high]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_Insts_CoreOpsFunctionFnMutTupleUsizeScalarDot_call_mut : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot.call_mut = AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot.call_mut := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot.call_mut AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot.call_mut
  try simp only [eq_aspis_core_field_quintic_ScalarDot_new]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeScalarDot_call_once : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeScalarDot.call_once = AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeScalarDot.call_once := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeScalarDot.call_once AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeScalarDot.call_once
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_Insts_CoreOpsFunctionFnMutTupleUsizeScalarDot_call_mut]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeScalarDot : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeScalarDot = AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeScalarDot := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeScalarDot AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeScalarDot
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeScalarDot_call_once]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_Insts_CoreOpsFunctionFnMutTupleUsizeScalarDot : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot = AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_Insts_CoreOpsFunctionFnMutTupleUsizeScalarDot_call_mut, eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeScalarDot]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_1_Insts_CoreOpsFunctionFnMutTupleUsizeScalarDot_call_mut : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot.call_mut = AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot.call_mut := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot.call_mut AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot.call_mut
  try simp only [eq_aspis_core_field_quintic_ScalarDot_new]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_1_Insts_CoreOpsFunctionFnOnceTupleUsizeScalarDot_call_once : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeScalarDot.call_once = AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeScalarDot.call_once := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeScalarDot.call_once AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeScalarDot.call_once
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_1_Insts_CoreOpsFunctionFnMutTupleUsizeScalarDot_call_mut]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_1_Insts_CoreOpsFunctionFnOnceTupleUsizeScalarDot : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeScalarDot = AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeScalarDot := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeScalarDot AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeScalarDot
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_1_Insts_CoreOpsFunctionFnOnceTupleUsizeScalarDot_call_once]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_1_Insts_CoreOpsFunctionFnMutTupleUsizeScalarDot : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot = AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_1_Insts_CoreOpsFunctionFnMutTupleUsizeScalarDot_call_mut, eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_1_Insts_CoreOpsFunctionFnOnceTupleUsizeScalarDot]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_2_Insts_CoreOpsFunctionFnMutTupleUsizeScalarDot_call_mut : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot.call_mut = AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot.call_mut := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot.call_mut AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot.call_mut
  try simp only [eq_aspis_core_field_quintic_ScalarDot_new]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_2_Insts_CoreOpsFunctionFnOnceTupleUsizeScalarDot_call_once : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeScalarDot.call_once = AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeScalarDot.call_once := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeScalarDot.call_once AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeScalarDot.call_once
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_2_Insts_CoreOpsFunctionFnMutTupleUsizeScalarDot_call_mut]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_2_Insts_CoreOpsFunctionFnOnceTupleUsizeScalarDot : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeScalarDot = AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeScalarDot := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeScalarDot AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeScalarDot
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_2_Insts_CoreOpsFunctionFnOnceTupleUsizeScalarDot_call_once]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_2_Insts_CoreOpsFunctionFnMutTupleUsizeScalarDot : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot = AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_2_Insts_CoreOpsFunctionFnMutTupleUsizeScalarDot_call_mut, eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_2_Insts_CoreOpsFunctionFnOnceTupleUsizeScalarDot]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_finish_bucket : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.finish_bucket = AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.finish_bucket := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.finish_bucket AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.finish_bucket
  try simp only [eq_aspis_core_field_quintic_Prepared_mul, eq_aspis_core_field_quintic_Prepared_new, eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_mul, eq_aspis_core_field_quintic_Quintic_sub, eq_aspis_core_field_quintic_ScalarDot_finish, eq_aspis_core_field_quintic_pack_base4]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_push_digest_loop_body : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.push_digest_loop.body = AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.push_digest_loop.body := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.push_digest_loop.body AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.push_digest_loop.body
  try simp only [eq_aspis_core_field_quintic_ScalarDot_push]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_push_digest_loop : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.push_digest_loop = AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.push_digest_loop := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.push_digest_loop AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.push_digest_loop
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_push_digest_loop_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_push_digest : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.push_digest = AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.push_digest := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.push_digest AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.push_digest
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_push_digest_loop]
  try rfl

theorem eq_aspis_statement_poseidon24_PAIR_EMPTY_ROOTS_24 : AspisV2Pin8.aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24 = AspisV2.aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24 := by
  unfold AspisV2Pin8.aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24 AspisV2.aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_loop_body : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24_loop.body = AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24_loop.body := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24_loop.body AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24_loop.body
  try simp only [eq_aspis_core_field_quintic_Quintic_add, eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_push_digest, eq_aspis_statement_poseidon24_PAIR_EMPTY_ROOTS_24]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_loop : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24_loop = AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24_loop := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24_loop AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24_loop
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_loop_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_bounded_append_carry_loop_body : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.bounded_append_carry_loop.body = AspisV2.aspis_statement.pool_v1.f5w24_terminal.bounded_append_carry_loop.body := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.bounded_append_carry_loop.body AspisV2.aspis_statement.pool_v1.f5w24_terminal.bounded_append_carry_loop.body
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_bounded_append_carry_loop : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.bounded_append_carry_loop = AspisV2.aspis_statement.pool_v1.f5w24_terminal.bounded_append_carry_loop := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.bounded_append_carry_loop AspisV2.aspis_statement.pool_v1.f5w24_terminal.bounded_append_carry_loop
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_bounded_append_carry_loop_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_bounded_append_carry : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.bounded_append_carry = AspisV2.aspis_statement.pool_v1.f5w24_terminal.bounded_append_carry := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.bounded_append_carry AspisV2.aspis_statement.pool_v1.f5w24_terminal.bounded_append_carry
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_bounded_append_carry_loop]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_types_PaymentPublic24_anchor_root : AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.anchor_root = AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.anchor_root := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.anchor_root AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.anchor_root
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_types_PaymentPublic24_nullifier : AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.nullifier = AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.nullifier := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.nullifier AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.nullifier
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24 = AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24 := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24 AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24
  try simp only [eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_field_quintic_Quintic_add, eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_Insts_CoreOpsFunctionFnMutTupleUsizeScalarDot, eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_1_Insts_CoreOpsFunctionFnMutTupleUsizeScalarDot, eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_2_Insts_CoreOpsFunctionFnMutTupleUsizeScalarDot, eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_finish_bucket, eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_push_digest, eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_loop, eq_aspis_statement_pool_v1_f5w24_terminal_bounded_append_carry, eq_aspis_statement_pool_v1_f5w24_types_PaymentPublic24_anchor_root, eq_aspis_statement_pool_v1_f5w24_types_PaymentPublic24_nullifier]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_value_lanes_24_loop0_body : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24_loop0.body = AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24_loop0.body := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24_loop0.body AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24_loop0.body
  try simp only [eq_aspis_core_field_quintic_Quintic_square, eq_aspis_core_field_quintic_Quintic_sub]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_value_lanes_24_loop0 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24_loop0 = AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24_loop0 := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24_loop0 AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24_loop0
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_value_lanes_24_loop0_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_value_lanes_24_loop1_body : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24_loop1.body = AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24_loop1.body := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24_loop1.body AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24_loop1.body
  try simp only [eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_mul_m31, eq_aspis_core_field_quintic_Quintic_square, eq_aspis_core_field_quintic_Quintic_sub]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_value_lanes_24_loop1 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24_loop1 = AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24_loop1 := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24_loop1 AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24_loop1
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_value_lanes_24_loop1_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_lift_m31 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.lift_m31 = AspisV2.aspis_statement.pool_v1.f5w24_terminal.lift_m31 := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.lift_m31 AspisV2.aspis_statement.pool_v1.f5w24_terminal.lift_m31
  try simp only [eq_aspis_core_field_quintic_Quintic_from_m31]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_reconstruct_10_24_loop_body : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.reconstruct_10_24_loop.body = AspisV2.aspis_statement.pool_v1.f5w24_terminal.reconstruct_10_24_loop.body := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.reconstruct_10_24_loop.body AspisV2.aspis_statement.pool_v1.f5w24_terminal.reconstruct_10_24_loop.body
  try simp only [eq_aspis_core_field_quintic_Quintic_add]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_reconstruct_10_24_loop : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.reconstruct_10_24_loop = AspisV2.aspis_statement.pool_v1.f5w24_terminal.reconstruct_10_24_loop := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.reconstruct_10_24_loop AspisV2.aspis_statement.pool_v1.f5w24_terminal.reconstruct_10_24_loop
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_reconstruct_10_24_loop_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_reconstruct_10_24 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.reconstruct_10_24 = AspisV2.aspis_statement.pool_v1.f5w24_terminal.reconstruct_10_24 := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.reconstruct_10_24 AspisV2.aspis_statement.pool_v1.f5w24_terminal.reconstruct_10_24
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_reconstruct_10_24_loop]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_value_lanes_24 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24 = AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24 := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24 AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24
  try simp only [eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_mul, eq_aspis_core_field_quintic_Quintic_mul_m31, eq_aspis_core_field_quintic_Quintic_sub, eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_row, eq_aspis_statement_pool_v1_f5w24_terminal_VALUE_AUX_BLOCK, eq_aspis_statement_pool_v1_f5w24_terminal_add_preweighted, eq_aspis_statement_pool_v1_f5w24_terminal_add_preweighted_shared, eq_aspis_statement_pool_v1_f5w24_terminal_add_value_lanes_24_loop0, eq_aspis_statement_pool_v1_f5w24_terminal_add_value_lanes_24_loop1, eq_aspis_statement_pool_v1_f5w24_terminal_lift_m31, eq_aspis_statement_pool_v1_f5w24_terminal_reconstruct_10_24]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_equality_value_24_loop_body : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.equality_value_24_loop.body = AspisV2.aspis_statement.pool_v1.f5w24_terminal.equality_value_24_loop.body := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.equality_value_24_loop.body AspisV2.aspis_statement.pool_v1.f5w24_terminal.equality_value_24_loop.body
  try simp only [eq_aspis_core_field_quintic_Quintic_ONE, eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_mul, eq_aspis_core_field_quintic_Quintic_sub]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_equality_value_24_loop : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.equality_value_24_loop = AspisV2.aspis_statement.pool_v1.f5w24_terminal.equality_value_24_loop := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.equality_value_24_loop AspisV2.aspis_statement.pool_v1.f5w24_terminal.equality_value_24_loop
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_equality_value_24_loop_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_equality_value_24 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.equality_value_24 = AspisV2.aspis_statement.pool_v1.f5w24_terminal.equality_value_24 := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.equality_value_24 AspisV2.aspis_statement.pool_v1.f5w24_terminal.equality_value_24
  try simp only [eq_aspis_core_field_quintic_Quintic_ONE, eq_aspis_statement_pool_v1_f5w24_terminal_equality_value_24_loop]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_terminal_f5w24_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic_call_mut : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut = AspisV2.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut AspisV2.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_terminal_f5w24_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic_call_once : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once = AspisV2.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once AspisV2.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_terminal_f5w24_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic_call_mut]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_terminal_f5w24_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic = AspisV2.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic AspisV2.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_terminal_f5w24_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic_call_once]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_terminal_f5w24_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic = AspisV2.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic AspisV2.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_terminal_f5w24_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic_call_mut, eq_aspis_statement_pool_v1_f5w24_terminal_terminal_f5w24_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_terminal_f5w24_loop0_body : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop0.body = AspisV2.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop0.body := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop0.body AspisV2.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop0.body
  try simp only [eq_aspis_core_field_quintic_Quintic_add]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_terminal_f5w24_loop0 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop0 = AspisV2.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop0 := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop0 AspisV2.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop0
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_terminal_f5w24_loop0_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_terminal_f5w24_loop1_body : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop1.body = AspisV2.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop1.body := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop1.body AspisV2.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop1.body
  try simp only [eq_aspis_core_field_quintic_Prepared_mul_add]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_terminal_f5w24_loop1 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop1 = AspisV2.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop1 := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop1 AspisV2.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop1
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_terminal_f5w24_loop1_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_terminal_f5w24_loop2_body : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop2.body = AspisV2.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop2.body := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop2.body AspisV2.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop2.body
  try simp only [eq_aspis_core_field_quintic_Prepared_mul_add]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_terminal_f5w24_loop2 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop2 = AspisV2.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop2 := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop2 AspisV2.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop2
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_terminal_f5w24_loop2_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_validate_transition_24_loop_body : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.validate_transition_24_loop.body = AspisV2.aspis_statement.pool_v1.f5w24_terminal.validate_transition_24_loop.body := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.validate_transition_24_loop.body AspisV2.aspis_statement.pool_v1.f5w24_terminal.validate_transition_24_loop.body
  try simp only [eq_aspis_core_field_M31_Insts_CoreCmpPartialEqM31, eq_aspis_statement_poseidon24_PAIR_EMPTY_ROOTS_24]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_validate_transition_24_loop : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.validate_transition_24_loop = AspisV2.aspis_statement.pool_v1.f5w24_terminal.validate_transition_24_loop := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.validate_transition_24_loop AspisV2.aspis_statement.pool_v1.f5w24_terminal.validate_transition_24_loop
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_validate_transition_24_loop_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_types_TREE_DEPTH_24 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24 = AspisV2.aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24 := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24 AspisV2.aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_types_PAIR_CAPACITY_24 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.PAIR_CAPACITY_24 = AspisV2.aspis_statement.pool_v1.f5w24_types.PAIR_CAPACITY_24 := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.PAIR_CAPACITY_24 AspisV2.aspis_statement.pool_v1.f5w24_types.PAIR_CAPACITY_24
  try simp only [eq_aspis_statement_pool_v1_f5w24_types_TREE_DEPTH_24]
  try rfl

theorem eq_core_option_Option_Insts_CoreCmpPartialEqOption {T : Type _} : @AspisV2Pin8.core.option.Option.Insts.CoreCmpPartialEqOption T = @AspisV2.core.option.Option.Insts.CoreCmpPartialEqOption T := by
  unfold AspisV2Pin8.core.option.Option.Insts.CoreCmpPartialEqOption AspisV2.core.option.Option.Insts.CoreCmpPartialEqOption
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_validate_transition_24 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.validate_transition_24 = AspisV2.aspis_statement.pool_v1.f5w24_terminal.validate_transition_24 := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.validate_transition_24 AspisV2.aspis_statement.pool_v1.f5w24_terminal.validate_transition_24
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_bounded_append_carry, eq_aspis_statement_pool_v1_f5w24_terminal_validate_transition_24_loop, eq_aspis_statement_pool_v1_f5w24_types_PAIR_CAPACITY_24, eq_core_option_Option_Insts_CoreCmpPartialEqOption]
  try rfl

theorem eq_aspis_statement_poseidon24_POSEIDON24_DIGEST_ELEMS : AspisV2Pin8.aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS = AspisV2.aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS := by
  unfold AspisV2Pin8.aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS AspisV2.aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS
  rfl

theorem eq_aspis_statement_poseidon24_encode_digest24_canonical_loop_body : AspisV2Pin8.aspis_statement.poseidon24.encode_digest24_canonical_loop.body = AspisV2.aspis_statement.poseidon24.encode_digest24_canonical_loop.body := by
  unfold AspisV2Pin8.aspis_statement.poseidon24.encode_digest24_canonical_loop.body AspisV2.aspis_statement.poseidon24.encode_digest24_canonical_loop.body
  try simp only [eq_aspis_statement_poseidon24_POSEIDON24_DIGEST_ELEMS]
  try rfl

theorem eq_aspis_statement_poseidon24_encode_digest24_canonical_loop : AspisV2Pin8.aspis_statement.poseidon24.encode_digest24_canonical_loop = AspisV2.aspis_statement.poseidon24.encode_digest24_canonical_loop := by
  unfold AspisV2Pin8.aspis_statement.poseidon24.encode_digest24_canonical_loop AspisV2.aspis_statement.poseidon24.encode_digest24_canonical_loop
  try simp only [eq_aspis_statement_poseidon24_encode_digest24_canonical_loop_body]
  try rfl

theorem eq_aspis_statement_poseidon24_encode_digest24_canonical : AspisV2Pin8.aspis_statement.poseidon24.encode_digest24_canonical = AspisV2.aspis_statement.poseidon24.encode_digest24_canonical := by
  unfold AspisV2Pin8.aspis_statement.poseidon24.encode_digest24_canonical AspisV2.aspis_statement.poseidon24.encode_digest24_canonical
  try simp only [eq_aspis_statement_poseidon24_encode_digest24_canonical_loop]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_types_IncrementalMerkleTree24_encode_loop_body : AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.encode_loop.body = AspisV2.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.encode_loop.body := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.encode_loop.body AspisV2.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.encode_loop.body
  try simp only [eq_aspis_statement_pool_v1_f5w24_types_TREE_DEPTH_24, eq_aspis_statement_poseidon24_encode_digest24_canonical]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_types_IncrementalMerkleTree24_encode_loop : AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.encode_loop = AspisV2.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.encode_loop := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.encode_loop AspisV2.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.encode_loop
  try simp only [eq_aspis_statement_pool_v1_f5w24_types_IncrementalMerkleTree24_encode_loop_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_types_IncrementalMerkleTree24_encode : AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.encode = AspisV2.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.encode := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.encode AspisV2.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.encode
  try simp only [eq_aspis_statement_pool_v1_f5w24_types_IncrementalMerkleTree24_encode_loop, eq_aspis_statement_poseidon24_encode_digest24_canonical]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_types_MAGIC_TRANSFER_24 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.MAGIC_TRANSFER_24 = AspisV2.aspis_statement.pool_v1.f5w24_types.MAGIC_TRANSFER_24 := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.MAGIC_TRANSFER_24 AspisV2.aspis_statement.pool_v1.f5w24_types.MAGIC_TRANSFER_24
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_types_MAGIC_WITHDRAWAL_24 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.MAGIC_WITHDRAWAL_24 = AspisV2.aspis_statement.pool_v1.f5w24_types.MAGIC_WITHDRAWAL_24 := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.MAGIC_WITHDRAWAL_24 AspisV2.aspis_statement.pool_v1.f5w24_types.MAGIC_WITHDRAWAL_24
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_types_PAYMENT_STATEMENT_24_BYTES : AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.PAYMENT_STATEMENT_24_BYTES = AspisV2.aspis_statement.pool_v1.f5w24_types.PAYMENT_STATEMENT_24_BYTES := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.PAYMENT_STATEMENT_24_BYTES AspisV2.aspis_statement.pool_v1.f5w24_types.PAYMENT_STATEMENT_24_BYTES
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_types_PairVerifiedAfterstate24_encode : AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.PairVerifiedAfterstate24.encode = AspisV2.aspis_statement.pool_v1.f5w24_types.PairVerifiedAfterstate24.encode := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.PairVerifiedAfterstate24.encode AspisV2.aspis_statement.pool_v1.f5w24_types.PairVerifiedAfterstate24.encode
  try simp only [eq_aspis_statement_pool_v1_f5w24_types_IncrementalMerkleTree24_encode]
  try rfl

theorem eq_aspis_statement_poseidon24_digest24_canonical_loop_body : AspisV2Pin8.aspis_statement.poseidon24.digest24_canonical_loop.body = AspisV2.aspis_statement.poseidon24.digest24_canonical_loop.body := by
  unfold AspisV2Pin8.aspis_statement.poseidon24.digest24_canonical_loop.body AspisV2.aspis_statement.poseidon24.digest24_canonical_loop.body
  try simp only [eq_aspis_core_field_P, eq_aspis_statement_poseidon24_POSEIDON24_DIGEST_ELEMS]
  try rfl

theorem eq_aspis_statement_poseidon24_digest24_canonical_loop : AspisV2Pin8.aspis_statement.poseidon24.digest24_canonical_loop = AspisV2.aspis_statement.poseidon24.digest24_canonical_loop := by
  unfold AspisV2Pin8.aspis_statement.poseidon24.digest24_canonical_loop AspisV2.aspis_statement.poseidon24.digest24_canonical_loop
  try simp only [eq_aspis_statement_poseidon24_digest24_canonical_loop_body]
  try rfl

theorem eq_aspis_statement_poseidon24_digest24_canonical : AspisV2Pin8.aspis_statement.poseidon24.digest24_canonical = AspisV2.aspis_statement.poseidon24.digest24_canonical := by
  unfold AspisV2Pin8.aspis_statement.poseidon24.digest24_canonical AspisV2.aspis_statement.poseidon24.digest24_canonical
  try simp only [eq_aspis_statement_poseidon24_digest24_canonical_loop]
  try rfl

theorem eq_aspis_statement_spend_VALUE_LIMIT : AspisV2Pin8.aspis_statement.spend.VALUE_LIMIT = AspisV2.aspis_statement.spend.VALUE_LIMIT := by
  unfold AspisV2Pin8.aspis_statement.spend.VALUE_LIMIT AspisV2.aspis_statement.spend.VALUE_LIMIT
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_types_PaymentPublic24_validate : AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.validate = AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.validate := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.validate AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.validate
  try simp only [eq_aspis_core_field_P, eq_aspis_statement_poseidon24_digest24_canonical, eq_aspis_statement_spend_VALUE_LIMIT]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_types_PaymentPublic24_encode : AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.encode = AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.encode := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.encode AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.encode
  try simp only [eq_aspis_statement_pool_v1_f5w24_types_MAGIC_TRANSFER_24, eq_aspis_statement_pool_v1_f5w24_types_MAGIC_WITHDRAWAL_24, eq_aspis_statement_pool_v1_f5w24_types_PaymentPublic24_validate, eq_aspis_statement_poseidon24_encode_digest24_canonical]
  try rfl

theorem eq_aspis_statement_poseidon24_POSEIDON24_DIGEST_BYTES : AspisV2Pin8.aspis_statement.poseidon24.POSEIDON24_DIGEST_BYTES = AspisV2.aspis_statement.poseidon24.POSEIDON24_DIGEST_BYTES := by
  unfold AspisV2Pin8.aspis_statement.poseidon24.POSEIDON24_DIGEST_BYTES AspisV2.aspis_statement.poseidon24.POSEIDON24_DIGEST_BYTES
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_types_TREE_STATE_24_BYTES : AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.TREE_STATE_24_BYTES = AspisV2.aspis_statement.pool_v1.f5w24_types.TREE_STATE_24_BYTES := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.TREE_STATE_24_BYTES AspisV2.aspis_statement.pool_v1.f5w24_types.TREE_STATE_24_BYTES
  try simp only [eq_aspis_statement_pool_v1_f5w24_types_TREE_DEPTH_24, eq_aspis_statement_poseidon24_POSEIDON24_DIGEST_BYTES]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_types_PairForestTerminalStatement24_encode_public_bytes : AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24.encode_public_bytes = AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24.encode_public_bytes := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24.encode_public_bytes AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24.encode_public_bytes
  try simp only [eq_aspis_statement_pool_v1_f5w24_types_IncrementalMerkleTree24_encode, eq_aspis_statement_pool_v1_f5w24_types_PAYMENT_STATEMENT_24_BYTES, eq_aspis_statement_pool_v1_f5w24_types_PairVerifiedAfterstate24_encode, eq_aspis_statement_pool_v1_f5w24_types_PaymentPublic24_encode, eq_aspis_statement_pool_v1_f5w24_types_TREE_STATE_24_BYTES]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_types_PaymentPublic24_asset_id : AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.asset_id = AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.asset_id := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.asset_id AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.asset_id
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_types_PaymentPublic24_deployment_domain : AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.deployment_domain = AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.deployment_domain := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.deployment_domain AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.deployment_domain
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_types_PaymentPublic24_fee_amount : AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.fee_amount = AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.fee_amount := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.fee_amount AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.fee_amount
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_types_PaymentPublic24_pool : AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.pool = AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.pool := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.pool AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.pool
  rfl

theorem eq_aspis_statement_poseidon2_MERKLE_NODE_COMPRESSION_V3_TWEAK : AspisV2Pin8.aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK = AspisV2.aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK := by
  unfold AspisV2Pin8.aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK AspisV2.aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK
  rfl

theorem eq_aspis_statement_poseidon24_DOMAIN_CHANGE_SALT : AspisV2Pin8.aspis_statement.poseidon24.DOMAIN_CHANGE_SALT = AspisV2.aspis_statement.poseidon24.DOMAIN_CHANGE_SALT := by
  unfold AspisV2Pin8.aspis_statement.poseidon24.DOMAIN_CHANGE_SALT AspisV2.aspis_statement.poseidon24.DOMAIN_CHANGE_SALT
  rfl

theorem eq_aspis_statement_poseidon24_DOMAIN_RECIPIENT_SALT : AspisV2Pin8.aspis_statement.poseidon24.DOMAIN_RECIPIENT_SALT = AspisV2.aspis_statement.poseidon24.DOMAIN_RECIPIENT_SALT := by
  unfold AspisV2Pin8.aspis_statement.poseidon24.DOMAIN_RECIPIENT_SALT AspisV2.aspis_statement.poseidon24.DOMAIN_RECIPIENT_SALT
  rfl

theorem eq_aspis_statement_spend_DOMAIN_NOTE : AspisV2Pin8.aspis_statement.spend.DOMAIN_NOTE = AspisV2.aspis_statement.spend.DOMAIN_NOTE := by
  unfold AspisV2Pin8.aspis_statement.spend.DOMAIN_NOTE AspisV2.aspis_statement.spend.DOMAIN_NOTE
  rfl

theorem eq_aspis_statement_spend_DOMAIN_NULLIFIER : AspisV2Pin8.aspis_statement.spend.DOMAIN_NULLIFIER = AspisV2.aspis_statement.spend.DOMAIN_NULLIFIER := by
  unfold AspisV2Pin8.aspis_statement.spend.DOMAIN_NULLIFIER AspisV2.aspis_statement.spend.DOMAIN_NULLIFIER
  rfl

theorem eq_r1_pool_adapter_w24_sol_hash : AspisV2Pin8.r1_pool_adapter_w24.sol_hash = AspisV2.r1_pool_adapter_w24.sol_hash := by
  unfold AspisV2Pin8.r1_pool_adapter_w24.sol_hash AspisV2.r1_pool_adapter_w24.sol_hash
  rfl

theorem eq_r1_pool_adapter_w24_binding_24 : AspisV2Pin8.r1_pool_adapter_w24.binding_24 = AspisV2.r1_pool_adapter_w24.binding_24 := by
  unfold AspisV2Pin8.r1_pool_adapter_w24.binding_24 AspisV2.r1_pool_adapter_w24.binding_24
  try simp only [eq_r1_pool_adapter_w24_sol_hash]
  try rfl

end V2.NKRefine.VerifierLeaf
