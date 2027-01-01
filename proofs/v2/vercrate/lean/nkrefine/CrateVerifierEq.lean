import SolmathFields.Funs
import AspisV2Pin8.Funs

/-!
# Exact Equality of Emitted Verifier `solmath_fields.*` Definitions with `SolmathFields`

Proves `AspisV2Pin8.solmath_fields.<f> = SolmathFields.<f>` bottom-up for all 94
crate definitions emitted into `AspisV2Pin8/Funs.lean` (via `charon --include solmath_fields`),
so every theorem proved in the crate's own Lean suite (`Field.lean`, `Inv.lean`, `Bytes.lean`,
`Quintic.lean`, `Decic.lean`) transfers directly to the verifier translation.
-/

namespace V2.NKRefine.CrateVerifierEq
open Aeneas Aeneas.Std
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

private theorem eq_option_try_branch {T : Type _} :
    @_root_.core.option.Option.Insts.CoreOpsTry_traitTry.branch T =
      @SolmathFields.core.option.Option.Insts.CoreOpsTry_traitTry.branch T := by
  funext x
  cases x <;> simp [_root_.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    SolmathFields.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    Aeneas.Std.bind_ok]

private theorem eq_option_from_residual (T : Type _) :
    _root_.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual T =
      SolmathFields.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual T := by
  funext x
  cases x with
  | none => simp [_root_.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
      SolmathFields.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
      core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, Aeneas.Std.bind_ok]
  | some n => exact nomatch n

private theorem p_u64_lit : (2147483647#u64 : U64) = SolmathFields.quintic.P_U64 := by
  unfold SolmathFields.quintic.P_U64; rfl

theorem eq_crate_quintic_Quintic_ONE : AspisV2Pin8.solmath_fields.quintic.Quintic.ONE = SolmathFields.quintic.Quintic.ONE := by
  unfold AspisV2Pin8.solmath_fields.quintic.Quintic.ONE SolmathFields.quintic.Quintic.ONE
  try rfl

theorem eq_crate_quintic_Quintic_ZERO : AspisV2Pin8.solmath_fields.quintic.Quintic.ZERO = SolmathFields.quintic.Quintic.ZERO := by
  unfold AspisV2Pin8.solmath_fields.quintic.Quintic.ZERO SolmathFields.quintic.Quintic.ZERO
  try rfl

theorem eq_crate_decic_Decic_ONE : AspisV2Pin8.solmath_fields.decic.Decic.ONE = SolmathFields.decic.Decic.ONE := by
  unfold AspisV2Pin8.solmath_fields.decic.Decic.ONE SolmathFields.decic.Decic.ONE
  try simp only [eq_crate_quintic_Quintic_ONE, eq_crate_quintic_Quintic_ZERO]
  try rfl

theorem eq_crate_decic_Decic_ZERO : AspisV2Pin8.solmath_fields.decic.Decic.ZERO = SolmathFields.decic.Decic.ZERO := by
  unfold AspisV2Pin8.solmath_fields.decic.Decic.ZERO SolmathFields.decic.Decic.ZERO
  try simp only [eq_crate_quintic_Quintic_ZERO]
  try rfl

theorem eq_crate_quintic_P_U64 : AspisV2Pin8.solmath_fields.quintic.P_U64 = SolmathFields.quintic.P_U64 := by
  unfold AspisV2Pin8.solmath_fields.quintic.P_U64 SolmathFields.quintic.P_U64
  try simp only [p_u64_lit]
  try rfl

theorem eq_crate_quintic_Quintic_add_loop_body : AspisV2Pin8.solmath_fields.quintic.Quintic.add_loop.body = SolmathFields.quintic.Quintic.add_loop.body := by
  unfold AspisV2Pin8.solmath_fields.quintic.Quintic.add_loop.body SolmathFields.quintic.Quintic.add_loop.body
  try simp only [eq_crate_quintic_P_U64]
  try rfl

theorem eq_crate_quintic_Quintic_add_loop : AspisV2Pin8.solmath_fields.quintic.Quintic.add_loop = SolmathFields.quintic.Quintic.add_loop := by
  unfold AspisV2Pin8.solmath_fields.quintic.Quintic.add_loop SolmathFields.quintic.Quintic.add_loop
  try simp only [eq_crate_quintic_Quintic_add_loop_body]
  try rfl

theorem eq_crate_quintic_Quintic_add : AspisV2Pin8.solmath_fields.quintic.Quintic.add = SolmathFields.quintic.Quintic.add := by
  unfold AspisV2Pin8.solmath_fields.quintic.Quintic.add SolmathFields.quintic.Quintic.add
  try simp only [eq_crate_quintic_Quintic_add_loop]
  try rfl

theorem eq_crate_decic_Decic_add : AspisV2Pin8.solmath_fields.decic.Decic.add = SolmathFields.decic.Decic.add := by
  unfold AspisV2Pin8.solmath_fields.decic.Decic.add SolmathFields.decic.Decic.add
  try simp only [eq_crate_quintic_Quintic_add]
  try rfl

theorem eq_crate_decic_Decic_add_f : AspisV2Pin8.solmath_fields.decic.Decic.add_f = SolmathFields.decic.Decic.add_f := by
  unfold AspisV2Pin8.solmath_fields.decic.Decic.add_f SolmathFields.decic.Decic.add_f
  try simp only [eq_crate_quintic_Quintic_add]
  try rfl

theorem eq_crate_quintic_P_U32 : AspisV2Pin8.solmath_fields.quintic.P_U32 = SolmathFields.quintic.P_U32 := by
  unfold AspisV2Pin8.solmath_fields.quintic.P_U32 SolmathFields.quintic.P_U32
  try rfl

theorem eq_crate_quintic_Quintic_from_limbs : AspisV2Pin8.solmath_fields.quintic.Quintic.from_limbs = SolmathFields.quintic.Quintic.from_limbs := by
  unfold AspisV2Pin8.solmath_fields.quintic.Quintic.from_limbs SolmathFields.quintic.Quintic.from_limbs
  try simp only [eq_crate_quintic_P_U32]
  try rfl

theorem eq_crate_quintic_Quintic_from_le_bytes : AspisV2Pin8.solmath_fields.quintic.Quintic.from_le_bytes = SolmathFields.quintic.Quintic.from_le_bytes := by
  unfold AspisV2Pin8.solmath_fields.quintic.Quintic.from_le_bytes SolmathFields.quintic.Quintic.from_le_bytes
  try simp only [eq_crate_quintic_Quintic_from_limbs]
  try rfl

theorem eq_crate_decic_Decic_from_le_bytes : AspisV2Pin8.solmath_fields.decic.Decic.from_le_bytes = SolmathFields.decic.Decic.from_le_bytes := by
  unfold AspisV2Pin8.solmath_fields.decic.Decic.from_le_bytes SolmathFields.decic.Decic.from_le_bytes
  try simp only [eq_crate_quintic_Quintic_from_le_bytes, eq_option_try_branch, eq_option_from_residual]
  try rfl

theorem eq_crate_decic_Decic_mul_OFF3 : AspisV2Pin8.solmath_fields.decic.Decic.mul.OFF3 = SolmathFields.decic.Decic.mul.OFF3 := by
  unfold AspisV2Pin8.solmath_fields.decic.Decic.mul.OFF3 SolmathFields.decic.Decic.mul.OFF3
  try simp only [eq_crate_quintic_P_U64]
  try rfl

theorem eq_crate_quintic_Quintic_mul_lazy : AspisV2Pin8.solmath_fields.quintic.Quintic.mul_lazy = SolmathFields.quintic.Quintic.mul_lazy := by
  unfold AspisV2Pin8.solmath_fields.quintic.Quintic.mul_lazy SolmathFields.quintic.Quintic.mul_lazy
  try simp only [eq_crate_quintic_P_U64]
  try rfl

theorem eq_crate_quintic_red1 : AspisV2Pin8.solmath_fields.quintic.red1 = SolmathFields.quintic.red1 := by
  unfold AspisV2Pin8.solmath_fields.quintic.red1 SolmathFields.quintic.red1
  try simp only [eq_crate_quintic_P_U64]
  try rfl

theorem eq_crate_quintic_Quintic_mul : AspisV2Pin8.solmath_fields.quintic.Quintic.mul = SolmathFields.quintic.Quintic.mul := by
  unfold AspisV2Pin8.solmath_fields.quintic.Quintic.mul SolmathFields.quintic.Quintic.mul
  try simp only [eq_crate_quintic_Quintic_mul_lazy, eq_crate_quintic_red1]
  try rfl

theorem eq_crate_decic_Decic_mul : AspisV2Pin8.solmath_fields.decic.Decic.mul = SolmathFields.decic.Decic.mul := by
  unfold AspisV2Pin8.solmath_fields.decic.Decic.mul SolmathFields.decic.Decic.mul
  try simp only [eq_crate_decic_Decic_mul_OFF3, eq_crate_quintic_P_U64, eq_crate_quintic_Quintic_add, eq_crate_quintic_Quintic_mul, eq_crate_quintic_Quintic_mul_lazy, eq_crate_quintic_red1]
  try rfl

theorem eq_crate_decic_Decic_mul_add : AspisV2Pin8.solmath_fields.decic.Decic.mul_add = SolmathFields.decic.Decic.mul_add := by
  unfold AspisV2Pin8.solmath_fields.decic.Decic.mul_add SolmathFields.decic.Decic.mul_add
  try simp only [eq_crate_quintic_P_U64, eq_crate_quintic_Quintic_add, eq_crate_quintic_Quintic_mul, eq_crate_quintic_Quintic_mul_lazy, eq_crate_quintic_red1]
  try rfl

theorem eq_crate_decic_Decic_mul_f : AspisV2Pin8.solmath_fields.decic.Decic.mul_f = SolmathFields.decic.Decic.mul_f := by
  unfold AspisV2Pin8.solmath_fields.decic.Decic.mul_f SolmathFields.decic.Decic.mul_f
  try simp only [eq_crate_quintic_Quintic_mul]
  try rfl

theorem eq_crate_quintic_Quintic_mul_add : AspisV2Pin8.solmath_fields.quintic.Quintic.mul_add = SolmathFields.quintic.Quintic.mul_add := by
  unfold AspisV2Pin8.solmath_fields.quintic.Quintic.mul_add SolmathFields.quintic.Quintic.mul_add
  try simp only [eq_crate_quintic_Quintic_mul_lazy, eq_crate_quintic_red1]
  try rfl

theorem eq_crate_decic_Decic_mul_f_add : AspisV2Pin8.solmath_fields.decic.Decic.mul_f_add = SolmathFields.decic.Decic.mul_f_add := by
  unfold AspisV2Pin8.solmath_fields.decic.Decic.mul_f_add SolmathFields.decic.Decic.mul_f_add
  try simp only [eq_crate_quintic_Quintic_mul_add]
  try rfl

theorem eq_crate_quintic_Quintic_mul_m31 : AspisV2Pin8.solmath_fields.quintic.Quintic.mul_m31 = SolmathFields.quintic.Quintic.mul_m31 := by
  unfold AspisV2Pin8.solmath_fields.quintic.Quintic.mul_m31 SolmathFields.quintic.Quintic.mul_m31
  try simp only [eq_crate_quintic_red1]
  try rfl

theorem eq_crate_decic_Decic_mul_m31 : AspisV2Pin8.solmath_fields.decic.Decic.mul_m31 = SolmathFields.decic.Decic.mul_m31 := by
  unfold AspisV2Pin8.solmath_fields.decic.Decic.mul_m31 SolmathFields.decic.Decic.mul_m31
  try simp only [eq_crate_quintic_Quintic_mul_m31]
  try rfl

theorem eq_crate_decic_Decic_new : AspisV2Pin8.solmath_fields.decic.Decic.new = SolmathFields.decic.Decic.new := by
  unfold AspisV2Pin8.solmath_fields.decic.Decic.new SolmathFields.decic.Decic.new
  try rfl

theorem eq_crate_quintic_Quintic_sub_loop_body : AspisV2Pin8.solmath_fields.quintic.Quintic.sub_loop.body = SolmathFields.quintic.Quintic.sub_loop.body := by
  unfold AspisV2Pin8.solmath_fields.quintic.Quintic.sub_loop.body SolmathFields.quintic.Quintic.sub_loop.body
  try simp only [eq_crate_quintic_P_U64]
  try rfl

theorem eq_crate_quintic_Quintic_sub_loop : AspisV2Pin8.solmath_fields.quintic.Quintic.sub_loop = SolmathFields.quintic.Quintic.sub_loop := by
  unfold AspisV2Pin8.solmath_fields.quintic.Quintic.sub_loop SolmathFields.quintic.Quintic.sub_loop
  try simp only [eq_crate_quintic_Quintic_sub_loop_body]
  try rfl

theorem eq_crate_quintic_Quintic_sub : AspisV2Pin8.solmath_fields.quintic.Quintic.sub = SolmathFields.quintic.Quintic.sub := by
  unfold AspisV2Pin8.solmath_fields.quintic.Quintic.sub SolmathFields.quintic.Quintic.sub
  try simp only [eq_crate_quintic_Quintic_sub_loop]
  try rfl

theorem eq_crate_decic_Decic_sub : AspisV2Pin8.solmath_fields.decic.Decic.sub = SolmathFields.decic.Decic.sub := by
  unfold AspisV2Pin8.solmath_fields.decic.Decic.sub SolmathFields.decic.Decic.sub
  try simp only [eq_crate_quintic_Quintic_sub]
  try rfl

theorem eq_crate_decic_Decic_sub_f : AspisV2Pin8.solmath_fields.decic.Decic.sub_f = SolmathFields.decic.Decic.sub_f := by
  unfold AspisV2Pin8.solmath_fields.decic.Decic.sub_f SolmathFields.decic.Decic.sub_f
  try simp only [eq_crate_quintic_Quintic_sub]
  try rfl

theorem eq_crate_quintic_Quintic_write_le_bytes : AspisV2Pin8.solmath_fields.quintic.Quintic.write_le_bytes = SolmathFields.quintic.Quintic.write_le_bytes := by
  unfold AspisV2Pin8.solmath_fields.quintic.Quintic.write_le_bytes SolmathFields.quintic.Quintic.write_le_bytes
  try rfl

theorem eq_crate_quintic_Quintic_to_le_bytes : AspisV2Pin8.solmath_fields.quintic.Quintic.to_le_bytes = SolmathFields.quintic.Quintic.to_le_bytes := by
  unfold AspisV2Pin8.solmath_fields.quintic.Quintic.to_le_bytes SolmathFields.quintic.Quintic.to_le_bytes
  try simp only [eq_crate_quintic_Quintic_write_le_bytes]
  try rfl

theorem eq_crate_decic_Decic_to_le_bytes : AspisV2Pin8.solmath_fields.decic.Decic.to_le_bytes = SolmathFields.decic.Decic.to_le_bytes := by
  unfold AspisV2Pin8.solmath_fields.decic.Decic.to_le_bytes SolmathFields.decic.Decic.to_le_bytes
  try simp only [eq_crate_quintic_Quintic_to_le_bytes]
  try rfl

theorem eq_crate_quintic_red_u64 : AspisV2Pin8.solmath_fields.quintic.red_u64 = SolmathFields.quintic.red_u64 := by
  unfold AspisV2Pin8.solmath_fields.quintic.red_u64 SolmathFields.quintic.red_u64
  try simp only [eq_crate_quintic_P_U64]
  try rfl

theorem eq_crate_quintic_DenseDot_finish : AspisV2Pin8.solmath_fields.quintic.DenseDot.finish = SolmathFields.quintic.DenseDot.finish := by
  unfold AspisV2Pin8.solmath_fields.quintic.DenseDot.finish SolmathFields.quintic.DenseDot.finish
  try simp only [eq_crate_quintic_red_u64]
  try rfl

theorem eq_crate_decic_DenseDotGF_finish : AspisV2Pin8.solmath_fields.decic.DenseDotGF.finish = SolmathFields.decic.DenseDotGF.finish := by
  unfold AspisV2Pin8.solmath_fields.decic.DenseDotGF.finish SolmathFields.decic.DenseDotGF.finish
  try simp only [eq_crate_quintic_DenseDot_finish]
  try rfl

theorem eq_crate_quintic_DenseDot_new : AspisV2Pin8.solmath_fields.quintic.DenseDot.new = SolmathFields.quintic.DenseDot.new := by
  unfold AspisV2Pin8.solmath_fields.quintic.DenseDot.new SolmathFields.quintic.DenseDot.new
  try rfl

theorem eq_crate_decic_DenseDotGF_new : AspisV2Pin8.solmath_fields.decic.DenseDotGF.new = SolmathFields.decic.DenseDotGF.new := by
  unfold AspisV2Pin8.solmath_fields.decic.DenseDotGF.new SolmathFields.decic.DenseDotGF.new
  try simp only [eq_crate_quintic_DenseDot_new]
  try rfl

theorem eq_crate_quintic_fold_m31 : AspisV2Pin8.solmath_fields.quintic.fold_m31 = SolmathFields.quintic.fold_m31 := by
  unfold AspisV2Pin8.solmath_fields.quintic.fold_m31 SolmathFields.quintic.fold_m31
  try simp only [eq_crate_quintic_P_U64]
  try rfl

theorem eq_crate_quintic_Quintic_mul_raw : AspisV2Pin8.solmath_fields.quintic.Quintic.mul_raw = SolmathFields.quintic.Quintic.mul_raw := by
  unfold AspisV2Pin8.solmath_fields.quintic.Quintic.mul_raw SolmathFields.quintic.Quintic.mul_raw
  try simp only [eq_crate_quintic_fold_m31]
  try rfl

theorem eq_crate_quintic_DenseDot_push : AspisV2Pin8.solmath_fields.quintic.DenseDot.push = SolmathFields.quintic.DenseDot.push := by
  unfold AspisV2Pin8.solmath_fields.quintic.DenseDot.push SolmathFields.quintic.DenseDot.push
  try simp only [eq_crate_quintic_Quintic_mul_raw]
  try rfl

theorem eq_crate_decic_DenseDotGF_push : AspisV2Pin8.solmath_fields.decic.DenseDotGF.push = SolmathFields.decic.DenseDotGF.push := by
  unfold AspisV2Pin8.solmath_fields.decic.DenseDotGF.push SolmathFields.decic.DenseDotGF.push
  try simp only [eq_crate_quintic_DenseDot_push]
  try rfl

theorem eq_crate_quintic_gamma_sample_f_M : AspisV2Pin8.solmath_fields.quintic.gamma_sample_f.M = SolmathFields.quintic.gamma_sample_f.M := by
  unfold AspisV2Pin8.solmath_fields.quintic.gamma_sample_f.M SolmathFields.quintic.gamma_sample_f.M
  try simp only [p_u64_lit]
  try rfl

theorem eq_crate_quintic_gamma_sample_f_loop0_body : AspisV2Pin8.solmath_fields.quintic.gamma_sample_f_loop0.body = SolmathFields.quintic.gamma_sample_f_loop0.body := by
  unfold AspisV2Pin8.solmath_fields.quintic.gamma_sample_f_loop0.body SolmathFields.quintic.gamma_sample_f_loop0.body
  try simp only [eq_crate_quintic_gamma_sample_f_M]
  try rfl

theorem eq_crate_quintic_gamma_sample_f_loop0 : AspisV2Pin8.solmath_fields.quintic.gamma_sample_f_loop0 = SolmathFields.quintic.gamma_sample_f_loop0 := by
  unfold AspisV2Pin8.solmath_fields.quintic.gamma_sample_f_loop0 SolmathFields.quintic.gamma_sample_f_loop0
  try simp only [eq_crate_quintic_gamma_sample_f_loop0_body]
  try rfl

theorem eq_crate_quintic_gamma_sample_f_loop1_body : AspisV2Pin8.solmath_fields.quintic.gamma_sample_f_loop1.body = SolmathFields.quintic.gamma_sample_f_loop1.body := by
  unfold AspisV2Pin8.solmath_fields.quintic.gamma_sample_f_loop1.body SolmathFields.quintic.gamma_sample_f_loop1.body
  try simp only [eq_crate_quintic_gamma_sample_f_M]
  try rfl

theorem eq_crate_quintic_gamma_sample_f_loop1 : AspisV2Pin8.solmath_fields.quintic.gamma_sample_f_loop1 = SolmathFields.quintic.gamma_sample_f_loop1 := by
  unfold AspisV2Pin8.solmath_fields.quintic.gamma_sample_f_loop1 SolmathFields.quintic.gamma_sample_f_loop1
  try simp only [eq_crate_quintic_gamma_sample_f_loop1_body]
  try rfl

theorem eq_crate_quintic_gamma_sample_f : AspisV2Pin8.solmath_fields.quintic.gamma_sample_f = SolmathFields.quintic.gamma_sample_f := by
  unfold AspisV2Pin8.solmath_fields.quintic.gamma_sample_f SolmathFields.quintic.gamma_sample_f
  try simp only [eq_crate_quintic_gamma_sample_f_M, eq_crate_quintic_gamma_sample_f_loop0, eq_crate_quintic_gamma_sample_f_loop1]
  try rfl

theorem eq_crate_quintic_ordinary_sample_f_M : AspisV2Pin8.solmath_fields.quintic.ordinary_sample_f.M = SolmathFields.quintic.ordinary_sample_f.M := by
  unfold AspisV2Pin8.solmath_fields.quintic.ordinary_sample_f.M SolmathFields.quintic.ordinary_sample_f.M
  try simp only [p_u64_lit]
  try rfl

theorem eq_crate_quintic_ordinary_sample_f : AspisV2Pin8.solmath_fields.quintic.ordinary_sample_f = SolmathFields.quintic.ordinary_sample_f := by
  unfold AspisV2Pin8.solmath_fields.quintic.ordinary_sample_f SolmathFields.quintic.ordinary_sample_f
  try simp only [eq_crate_quintic_ordinary_sample_f_M]
  try rfl

theorem eq_crate_decic_gamma_sample_g : AspisV2Pin8.solmath_fields.decic.gamma_sample_g = SolmathFields.decic.gamma_sample_g := by
  unfold AspisV2Pin8.solmath_fields.decic.gamma_sample_g SolmathFields.decic.gamma_sample_g
  try simp only [eq_crate_quintic_gamma_sample_f, eq_crate_quintic_ordinary_sample_f]
  try rfl

theorem eq_crate_decic_ordinary_sample_g : AspisV2Pin8.solmath_fields.decic.ordinary_sample_g = SolmathFields.decic.ordinary_sample_g := by
  unfold AspisV2Pin8.solmath_fields.decic.ordinary_sample_g SolmathFields.decic.ordinary_sample_g
  try simp only [eq_crate_quintic_ordinary_sample_f]
  try rfl

theorem eq_crate_m31_M31_ONE : AspisV2Pin8.solmath_fields.m31.M31.ONE = SolmathFields.m31.M31.ONE := by
  unfold AspisV2Pin8.solmath_fields.m31.M31.ONE SolmathFields.m31.M31.ONE
  try rfl

theorem eq_crate_m31_M31_ZERO : AspisV2Pin8.solmath_fields.m31.M31.ZERO = SolmathFields.m31.M31.ZERO := by
  unfold AspisV2Pin8.solmath_fields.m31.M31.ZERO SolmathFields.m31.M31.ZERO
  try rfl

theorem eq_crate_m31_P : AspisV2Pin8.solmath_fields.m31.P = SolmathFields.m31.P := by
  unfold AspisV2Pin8.solmath_fields.m31.P SolmathFields.m31.P
  try rfl

theorem eq_crate_m31_P64 : AspisV2Pin8.solmath_fields.m31.P64 = SolmathFields.m31.P64 := by
  unfold AspisV2Pin8.solmath_fields.m31.P64 SolmathFields.m31.P64
  try simp only [eq_crate_m31_P]
  try rfl

theorem eq_crate_m31_M31_reduce : AspisV2Pin8.solmath_fields.m31.M31.reduce = SolmathFields.m31.M31.reduce := by
  unfold AspisV2Pin8.solmath_fields.m31.M31.reduce SolmathFields.m31.M31.reduce
  try simp only [eq_crate_m31_P64]
  try rfl

theorem eq_crate_m31_M31_add : AspisV2Pin8.solmath_fields.m31.M31.add = SolmathFields.m31.M31.add := by
  unfold AspisV2Pin8.solmath_fields.m31.M31.add SolmathFields.m31.M31.add
  try simp only [eq_crate_m31_M31_reduce, eq_crate_m31_P64]
  try rfl

theorem eq_crate_m31_M31_double : AspisV2Pin8.solmath_fields.m31.M31.double = SolmathFields.m31.M31.double := by
  unfold AspisV2Pin8.solmath_fields.m31.M31.double SolmathFields.m31.M31.double
  try simp only [eq_crate_m31_M31_add]
  try rfl

theorem eq_crate_m31_M31_new : AspisV2Pin8.solmath_fields.m31.M31.new = SolmathFields.m31.M31.new := by
  unfold AspisV2Pin8.solmath_fields.m31.M31.new SolmathFields.m31.M31.new
  try simp only [eq_crate_m31_P]
  try rfl

theorem eq_crate_m31_M31_from_le_bytes : AspisV2Pin8.solmath_fields.m31.M31.from_le_bytes = SolmathFields.m31.M31.from_le_bytes := by
  unfold AspisV2Pin8.solmath_fields.m31.M31.from_le_bytes SolmathFields.m31.M31.from_le_bytes
  try simp only [eq_crate_m31_M31_new]
  try rfl

theorem eq_crate_m31_M31_get : AspisV2Pin8.solmath_fields.m31.M31.get = SolmathFields.m31.M31.get := by
  unfold AspisV2Pin8.solmath_fields.m31.M31.get SolmathFields.m31.M31.get
  try rfl

theorem eq_crate_m31_M31_mul : AspisV2Pin8.solmath_fields.m31.M31.mul = SolmathFields.m31.M31.mul := by
  unfold AspisV2Pin8.solmath_fields.m31.M31.mul SolmathFields.m31.M31.mul
  try simp only [eq_crate_m31_M31_reduce]
  try rfl

theorem eq_crate_m31_M31_sub : AspisV2Pin8.solmath_fields.m31.M31.sub = SolmathFields.m31.M31.sub := by
  unfold AspisV2Pin8.solmath_fields.m31.M31.sub SolmathFields.m31.M31.sub
  try simp only [eq_crate_m31_M31_reduce, eq_crate_m31_P64]
  try rfl

theorem eq_crate_m31_M31_to_le_bytes : AspisV2Pin8.solmath_fields.m31.M31.to_le_bytes = SolmathFields.m31.M31.to_le_bytes := by
  unfold AspisV2Pin8.solmath_fields.m31.M31.to_le_bytes SolmathFields.m31.M31.to_le_bytes
  try rfl

theorem eq_crate_quintic_FROB1 : AspisV2Pin8.solmath_fields.quintic.FROB1 = SolmathFields.quintic.FROB1 := by
  unfold AspisV2Pin8.solmath_fields.quintic.FROB1 SolmathFields.quintic.FROB1
  try rfl

theorem eq_crate_quintic_FROB2 : AspisV2Pin8.solmath_fields.quintic.FROB2 = SolmathFields.quintic.FROB2 := by
  unfold AspisV2Pin8.solmath_fields.quintic.FROB2 SolmathFields.quintic.FROB2
  try rfl

theorem eq_crate_quintic_Prepared_mul : AspisV2Pin8.solmath_fields.quintic.Prepared.mul = SolmathFields.quintic.Prepared.mul := by
  unfold AspisV2Pin8.solmath_fields.quintic.Prepared.mul SolmathFields.quintic.Prepared.mul
  try simp only [eq_crate_quintic_P_U64, eq_crate_quintic_red1]
  try rfl

theorem eq_crate_quintic_Prepared_mul_add : AspisV2Pin8.solmath_fields.quintic.Prepared.mul_add = SolmathFields.quintic.Prepared.mul_add := by
  unfold AspisV2Pin8.solmath_fields.quintic.Prepared.mul_add SolmathFields.quintic.Prepared.mul_add
  try simp only [eq_crate_quintic_P_U64, eq_crate_quintic_red1]
  try rfl

theorem eq_crate_quintic_Prepared_new : AspisV2Pin8.solmath_fields.quintic.Prepared.new = SolmathFields.quintic.Prepared.new := by
  unfold AspisV2Pin8.solmath_fields.quintic.Prepared.new SolmathFields.quintic.Prepared.new
  try simp only [eq_crate_quintic_red1]
  try rfl

theorem eq_crate_quintic_Quintic_Insts_CoreCmpPartialEqQuintic_eq : AspisV2Pin8.solmath_fields.quintic.Quintic.Insts.CoreCmpPartialEqQuintic.eq = SolmathFields.quintic.Quintic.Insts.CoreCmpPartialEqQuintic.eq := by
  unfold AspisV2Pin8.solmath_fields.quintic.Quintic.Insts.CoreCmpPartialEqQuintic.eq SolmathFields.quintic.Quintic.Insts.CoreCmpPartialEqQuintic.eq
  try rfl

theorem eq_crate_quintic_Quintic_add_m31 : AspisV2Pin8.solmath_fields.quintic.Quintic.add_m31 = SolmathFields.quintic.Quintic.add_m31 := by
  unfold AspisV2Pin8.solmath_fields.quintic.Quintic.add_m31 SolmathFields.quintic.Quintic.add_m31
  try simp only [eq_crate_quintic_P_U64]
  try rfl

theorem eq_crate_quintic_Quintic_double : AspisV2Pin8.solmath_fields.quintic.Quintic.double = SolmathFields.quintic.Quintic.double := by
  unfold AspisV2Pin8.solmath_fields.quintic.Quintic.double SolmathFields.quintic.Quintic.double
  try simp only [eq_crate_quintic_Quintic_add]
  try rfl

theorem eq_crate_quintic_Quintic_from_m31 : AspisV2Pin8.solmath_fields.quintic.Quintic.from_m31 = SolmathFields.quintic.Quintic.from_m31 := by
  unfold AspisV2Pin8.solmath_fields.quintic.Quintic.from_m31 SolmathFields.quintic.Quintic.from_m31
  try rfl

theorem eq_crate_quintic_Quintic_square : AspisV2Pin8.solmath_fields.quintic.Quintic.square = SolmathFields.quintic.Quintic.square := by
  unfold AspisV2Pin8.solmath_fields.quintic.Quintic.square SolmathFields.quintic.Quintic.square
  try simp only [eq_crate_quintic_P_U64, eq_crate_quintic_red1]
  try rfl

theorem eq_crate_quintic_Quintic_pow5 : AspisV2Pin8.solmath_fields.quintic.Quintic.pow5 = SolmathFields.quintic.Quintic.pow5 := by
  unfold AspisV2Pin8.solmath_fields.quintic.Quintic.pow5 SolmathFields.quintic.Quintic.pow5
  try simp only [eq_crate_quintic_Quintic_mul, eq_crate_quintic_Quintic_square]
  try rfl

theorem eq_crate_quintic_ScalarDot_finish : AspisV2Pin8.solmath_fields.quintic.ScalarDot.finish = SolmathFields.quintic.ScalarDot.finish := by
  unfold AspisV2Pin8.solmath_fields.quintic.ScalarDot.finish SolmathFields.quintic.ScalarDot.finish
  try simp only [eq_crate_quintic_red_u64]
  try rfl

theorem eq_crate_quintic_ScalarDot_new : AspisV2Pin8.solmath_fields.quintic.ScalarDot.new = SolmathFields.quintic.ScalarDot.new := by
  unfold AspisV2Pin8.solmath_fields.quintic.ScalarDot.new SolmathFields.quintic.ScalarDot.new
  try rfl

theorem eq_crate_quintic_ScalarDot_push : AspisV2Pin8.solmath_fields.quintic.ScalarDot.push = SolmathFields.quintic.ScalarDot.push := by
  unfold AspisV2Pin8.solmath_fields.quintic.ScalarDot.push SolmathFields.quintic.ScalarDot.push
  try simp only [eq_crate_quintic_fold_m31]
  try rfl

theorem eq_crate_quintic_frob_apply : AspisV2Pin8.solmath_fields.quintic.frob_apply = SolmathFields.quintic.frob_apply := by
  unfold AspisV2Pin8.solmath_fields.quintic.frob_apply SolmathFields.quintic.frob_apply
  try simp only [eq_crate_quintic_red1]
  try rfl

theorem eq_crate_quintic_m31_mul_fast : AspisV2Pin8.solmath_fields.quintic.m31_mul_fast = SolmathFields.quintic.m31_mul_fast := by
  unfold AspisV2Pin8.solmath_fields.quintic.m31_mul_fast SolmathFields.quintic.m31_mul_fast
  try simp only [eq_crate_quintic_red1]
  try rfl

theorem eq_crate_quintic_m31_sqn_loop_body : AspisV2Pin8.solmath_fields.quintic.m31_sqn_loop.body = SolmathFields.quintic.m31_sqn_loop.body := by
  unfold AspisV2Pin8.solmath_fields.quintic.m31_sqn_loop.body SolmathFields.quintic.m31_sqn_loop.body
  try simp only [eq_crate_quintic_m31_mul_fast]
  try rfl

theorem eq_crate_quintic_m31_sqn_loop : AspisV2Pin8.solmath_fields.quintic.m31_sqn_loop = SolmathFields.quintic.m31_sqn_loop := by
  unfold AspisV2Pin8.solmath_fields.quintic.m31_sqn_loop SolmathFields.quintic.m31_sqn_loop
  try simp only [eq_crate_quintic_m31_sqn_loop_body]
  try rfl

theorem eq_crate_quintic_m31_sqn : AspisV2Pin8.solmath_fields.quintic.m31_sqn = SolmathFields.quintic.m31_sqn := by
  unfold AspisV2Pin8.solmath_fields.quintic.m31_sqn SolmathFields.quintic.m31_sqn
  try simp only [eq_crate_quintic_m31_sqn_loop]
  try rfl

theorem eq_crate_quintic_m31_inv_chain : AspisV2Pin8.solmath_fields.quintic.m31_inv_chain = SolmathFields.quintic.m31_inv_chain := by
  unfold AspisV2Pin8.solmath_fields.quintic.m31_inv_chain SolmathFields.quintic.m31_inv_chain
  try simp only [eq_crate_quintic_m31_mul_fast, eq_crate_quintic_m31_sqn]
  try rfl

theorem eq_crate_quintic_inv_f : AspisV2Pin8.solmath_fields.quintic.inv_f = SolmathFields.quintic.inv_f := by
  unfold AspisV2Pin8.solmath_fields.quintic.inv_f SolmathFields.quintic.inv_f
  try simp only [eq_crate_quintic_FROB1, eq_crate_quintic_FROB2, eq_crate_quintic_P_U64, eq_crate_quintic_Quintic_Insts_CoreCmpPartialEqQuintic_eq, eq_crate_quintic_Quintic_ZERO, eq_crate_quintic_Quintic_mul, eq_crate_quintic_Quintic_mul_m31, eq_crate_quintic_frob_apply, eq_crate_quintic_m31_inv_chain, eq_crate_quintic_red1]
  try rfl

theorem eq_crate_quintic_circle_point_from_param_f : AspisV2Pin8.solmath_fields.quintic.circle_point_from_param_f = SolmathFields.quintic.circle_point_from_param_f := by
  unfold AspisV2Pin8.solmath_fields.quintic.circle_point_from_param_f SolmathFields.quintic.circle_point_from_param_f
  try simp only [eq_crate_quintic_Quintic_ONE, eq_crate_quintic_Quintic_add, eq_crate_quintic_Quintic_double, eq_crate_quintic_Quintic_mul, eq_crate_quintic_Quintic_square, eq_crate_quintic_Quintic_sub, eq_crate_quintic_inv_f, eq_option_try_branch, eq_option_from_residual]
  try rfl

theorem eq_crate_quintic_double_x_f : AspisV2Pin8.solmath_fields.quintic.double_x_f = SolmathFields.quintic.double_x_f := by
  unfold AspisV2Pin8.solmath_fields.quintic.double_x_f SolmathFields.quintic.double_x_f
  try simp only [eq_crate_quintic_Quintic_ONE, eq_crate_quintic_Quintic_add, eq_crate_quintic_Quintic_square, eq_crate_quintic_Quintic_sub]
  try rfl

theorem eq_crate_quintic_pack_base4 : AspisV2Pin8.solmath_fields.quintic.pack_base4 = SolmathFields.quintic.pack_base4 := by
  unfold AspisV2Pin8.solmath_fields.quintic.pack_base4 SolmathFields.quintic.pack_base4
  try simp only [eq_crate_quintic_red1]
  try rfl

theorem eq_crate_quintic_sum_products2 : AspisV2Pin8.solmath_fields.quintic.sum_products2 = SolmathFields.quintic.sum_products2 := by
  unfold AspisV2Pin8.solmath_fields.quintic.sum_products2 SolmathFields.quintic.sum_products2
  try simp only [eq_crate_quintic_DenseDot_finish, eq_crate_quintic_DenseDot_new, eq_crate_quintic_DenseDot_push]
  try rfl

theorem eq_crate_quintic_sum_products3 : AspisV2Pin8.solmath_fields.quintic.sum_products3 = SolmathFields.quintic.sum_products3 := by
  unfold AspisV2Pin8.solmath_fields.quintic.sum_products3 SolmathFields.quintic.sum_products3
  try simp only [eq_crate_quintic_DenseDot_finish, eq_crate_quintic_DenseDot_new, eq_crate_quintic_DenseDot_push]
  try rfl

theorem eq_crate_quintic_sum_products3_prepared : AspisV2Pin8.solmath_fields.quintic.sum_products3_prepared = SolmathFields.quintic.sum_products3_prepared := by
  unfold AspisV2Pin8.solmath_fields.quintic.sum_products3_prepared SolmathFields.quintic.sum_products3_prepared
  try simp only [eq_crate_quintic_DenseDot_finish, eq_crate_quintic_DenseDot_new, eq_crate_quintic_DenseDot_push]
  try rfl

theorem eq_crate_quintic_sum_products4 : AspisV2Pin8.solmath_fields.quintic.sum_products4 = SolmathFields.quintic.sum_products4 := by
  unfold AspisV2Pin8.solmath_fields.quintic.sum_products4 SolmathFields.quintic.sum_products4
  try simp only [eq_crate_quintic_DenseDot_finish, eq_crate_quintic_DenseDot_new, eq_crate_quintic_DenseDot_push]
  try rfl

end V2.NKRefine.CrateVerifierEq
