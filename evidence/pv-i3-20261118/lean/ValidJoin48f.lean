import ValidJoin48c
import ValidJoin48b
noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_terminal
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

def copyVariantOf48 : R0P.Variant → CopyVariant
  | .privateTransfer => .PrivateTransfer
  | .withdrawal => .Withdrawal

theorem successfulValue_ok48 {T : Type} [Inhabited T] (v : T) :
    successfulValue (Result.ok v) = v := successfulValue_eq _ v rfl

theorem low_bit48 (append : U64) (level : U8) (hlevel : level.val < 64) :
    (UScalar.cast .U32 ((U64.wrapping_shr append (core.convert.num.FromU32U8.from level)) &&& 1#u64)).val =
      (append.val >>> level.val) &&& 1 := by
  have bound : ((U64.wrapping_shr append (core.convert.num.FromU32U8.from level)) &&& 1#u64).val ≤ 1 := by
    rw [UScalar.val_and]
    exact Nat.and_le_right
  rw [UScalar.cast_val_eq]
  change _ % 4294967296 = _
  rw [Nat.mod_eq_of_lt (by omega), UScalar.val_and,
    I2.u64_shr_val30 append _ (by simpa using hlevel)]
  simp only [core.convert.num.FromU32U8.from_val_eq, Nat.shiftRight_eq_div_pow]
  rfl

theorem link_levels48 (e : CopyLink) (he : e ∈ copyLinks.val) : e.weight_level.val < 64 := by
  have hall : copyLinks.val.all (fun e => decide (e.weight_level.val < 64)) = true := by decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp hall) e he)

#print axioms low_bit48
#print axioms link_levels48
end I3
