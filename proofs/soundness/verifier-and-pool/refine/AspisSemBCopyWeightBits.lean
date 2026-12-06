import AspisSemBOffsets
import AspisSemBCopyLinks
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_terminal

def semBCopyVariant : PoolV1PairForestCompiledVariantV1 → R0P.Variant
  | .PrivateTransfer => .privateTransfer
  | .Withdrawal => .withdrawal

/-- Source enum comparison in the corrected discriminant environment. -/
theorem semB_copy_variant_eq (a b : PoolV1PairForestCompiledVariantV1) :
    PoolV1PairForestCompiledVariantV1.Insts.CoreCmpPartialEqPoolV1PairForestCompiledVariantV1.eq a b=
      .ok (decide (semBCopyVariant a=semBCopyVariant b)) := by
  cases a <;> cases b <;> simp [PoolV1PairForestCompiledVariantV1.Insts.CoreCmpPartialEqPoolV1PairForestCompiledVariantV1.eq,
    Discriminant.read_discriminant, PoolV1PairForestCompiledVariantV1.read_discriminant,semBCopyVariant]

/-- The shift and narrowing in link_weight retain exactly one bounded bit. -/
theorem semB_copy_weight_bit (index : U64) (level : U8) (hl : level.val<64) :
    let bit := UScalar.cast .U32 (U64.wrapping_shr index (core.convert.num.FromU32U8.from level) &&& 1#u64)
    bit.val=(index.val >>> level.val) &&& 1 ∧ bit.val≤1 := by
  dsimp only
  have ev : (U64.wrapping_shr index (core.convert.num.FromU32U8.from level) &&& 1#u64).val=
      (index.val >>> level.val) &&& 1 := by
    rw [UScalar.val_and,semB_u64_shift _ _ (by rw [core.convert.num.FromU32U8.from_val_eq]; exact hl),
      core.convert.num.FromU32U8.from_val_eq]
    simp only [show (1#u64).val=1 from by scalar_tac]
  have hb : (index.val >>> level.val) &&& 1≤1 := by
    have h := Nat.mod_lt (index.val >>> level.val) (by omega : 0<2)
    rw [← Nat.and_two_pow_sub_one_eq_mod (index.val >>> level.val) 1] at h
    simp only [show 2^1-1=1 from rfl] at h
    omega
  have ec : (UScalar.cast .U32 (U64.wrapping_shr index (core.convert.num.FromU32U8.from level) &&& 1#u64)).val=
      (index.val >>> level.val) &&& 1 := by
    rw [UScalar.cast_val_eq,ev]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  exact ⟨ec,by rw [ec]; exact hb⟩

#check semB_copy_variant_eq
#check semB_copy_weight_bit
#print axioms semB_copy_variant_eq
#print axioms semB_copy_weight_bit
end AspisRefine.Semantic
