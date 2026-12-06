import CompilerRowCopyLink22
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

/-- The emitted copy weight is always a canonical value of `{0,1}`. -/
theorem copy_weight_canon (w : PoolV1PairCopyWeightV1) (append : U64) (variant : PoolV1PairTraceVariantV1)
    (out : aspis_core.field.M31) (h : copy_weight w append variant=ok out) : CanonM31 out := by
  have hp : (1 : Nat)<P := by simp [P]
  have hone : ∀ x : aspis_core.field.M31, x.val≤1 → CanonM31 x := by
    intro x hx; unfold CanonM31; omega
  cases w with
  | One =>
    simp only [copy_weight] at h
    cases Result.ok_injective h
    exact hone _ (by simp [aspis_core.field.M31.ONE])
  | PrivateTransferOnly =>
    cases variant <;>
    · simp [copy_weight,PoolV1PairTraceVariantV1.Insts.CoreCmpPartialEqPoolV1PairTraceVariantV1.eq,
        PoolV1PairTraceVariantV1.read_discriminant,lift,bind_ok,core.convert.num.FromU32Bool.from] at h
      subst h
      exact hone _ (by simp)
  | WithdrawalOnly =>
    cases variant <;>
    · simp [copy_weight,PoolV1PairTraceVariantV1.Insts.CoreCmpPartialEqPoolV1PairTraceVariantV1.eq,
        PoolV1PairTraceVariantV1.read_discriminant,lift,bind_ok,core.convert.num.FromU32Bool.from] at h
      subst h
      exact hone _ (by simp)
  | AppendCurrentLeft level =>
    have bound : ((U64.wrapping_shr append (core.convert.num.FromU32U8.from level)) &&& 1#u64).val≤1 := by
      rw [UScalar.val_and]; exact Nat.and_le_right
    simp only [copy_weight,lift,bind_ok] at h
    cases Result.ok_injective h
    have cast : (UScalar.cast .U32 ((U64.wrapping_shr append (core.convert.num.FromU32U8.from level)) &&& 1#u64)).val ≤ 1 := by
      simp only [UScalar.cast_val_eq,UScalarTy.numBits]
      rw [Nat.mod_eq_of_lt (by omega)]
      exact bound
    apply hone
    rw [I1.sub32_no_wrap _ _ (by simpa using cast)]
    simp
  | AppendCurrentRight level =>
    have bound : ((U64.wrapping_shr append (core.convert.num.FromU32U8.from level)) &&& 1#u64).val≤1 := by
      rw [UScalar.val_and]; exact Nat.and_le_right
    simp only [copy_weight,lift,bind_ok] at h
    cases Result.ok_injective h
    apply hone
    simp only [UScalar.cast_val_eq,UScalarTy.numBits]
    rw [Nat.mod_eq_of_lt (by omega)]
    exact bound

#print axioms copy_weight_canon
end I3
