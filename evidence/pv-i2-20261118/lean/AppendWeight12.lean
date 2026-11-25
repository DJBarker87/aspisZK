import AppendForest12
import IndexStorage12
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem append_mask_bound12 (x : U64) : (x &&& 1#u64).val≤1 := by
  rw [UScalar.val_and]
  exact Nat.and_le_right

theorem append_weight_bit12 (p : RP) level index variant weight side
    (hi : p.next_pair_index=index)
    (hw : copy_weight (if side then .AppendCurrentRight level else .AppendCurrentLeft level) index variant = ok weight)
    (nz : weight ≠ aspis_core.field.M31.ZERO) :
    app_bit_r p (core.convert.num.FromU32U8.from level) = ok side := by
  let masked := U64.wrapping_shr index (core.convert.num.FromU32U8.from level) &&& 1#u64
  have bound : masked.val≤1 := append_mask_bound12 _
  have cast : (UScalar.cast .U32 masked).val=masked.val := by
    simp only [UScalar.cast_val_eq,UScalarTy.numBits]
    rw [Nat.mod_eq_of_lt (by omega)]
  have options : masked=0#u64 ∨ masked=1#u64 := by
    have vals : masked.val=0 ∨ masked.val=1 := by omega
    rcases vals with h | h
    · left; exact UScalar.eq_of_val_eq h
    · right; exact UScalar.eq_of_val_eq h
  have maskcall : app_bit_r p (core.convert.num.FromU32U8.from level) = ok (masked != 0#u64) := by
    simp only [app_bit_r,hi,lift,bind_ok,masked]
  have rightCall : copy_weight (.AppendCurrentRight level) index variant = ok (UScalar.cast .U32 masked) := by
    simp only [copy_weight,lift,bind_ok,masked]
  have leftCall : copy_weight (.AppendCurrentLeft level) index variant = ok (U32.wrapping_sub 1#u32 (UScalar.cast .U32 masked)) := by
    simp only [copy_weight,lift,bind_ok,masked]
  have subOne : U32.wrapping_sub 1#u32 1#u32 = 0#u32 := by
    apply UScalar.eq_of_val_eq
    rw [I1.sub32_no_wrap _ _ (by decide)]
    rfl
  rcases options with zero | one
  · have cm : UScalar.cast .U32 masked = 0#u32 := UScalar.eq_of_val_eq (by rw [cast,zero]; rfl)
    cases side
    · simpa [zero] using maskcall
    · have eq := Result.ok_injective (hw.symm.trans rightCall)
      have eq0 : weight=aspis_core.field.M31.ZERO := by simpa only [cm,aspis_core.field.M31.ZERO] using eq
      exact False.elim (nz eq0)
  · have cm : UScalar.cast .U32 masked = 1#u32 := UScalar.eq_of_val_eq (by rw [cast,one]; rfl)
    cases side
    · have eq := Result.ok_injective (hw.symm.trans leftCall)
      have eq0 : weight=aspis_core.field.M31.ZERO := by simpa only [cm,subOne,aspis_core.field.M31.ZERO] using eq
      exact False.elim (nz eq0)
    · simpa only [one,show (1#u64 != 0#u64)=true from (by decide)] using maskcall

#print axioms append_weight_bit12
end I2
