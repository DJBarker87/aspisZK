import R2LAttemptCGuardBalance

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem guard_bit_model_count (platform : I1.PlatformWord64) (row : Usize) (fuel : Nat)
    (bit : U32) (k : Usize) (budget : row.val%16≤k.val+fuel)
    (before : k.val≤row.val%16) (tracks : bit.val=k.val) :
    (guardBitModel row fuel bit k).val = row.val%16 := by
  induction fuel generalizing bit k with
  | zero => simp only [guardBitModel];omega
  | succ fuel ih =>
    have remBound := Nat.mod_lt row.val (by decide : 0<16)
    by_cases run : k.val<row.val%16
    · have next := indexed_usize_progress platform 16 (by decide) k (by omega)
      have bitNext : (U32.wrapping_add bit 1#u32).val=bit.val+1 := by
        rw [U32.wrapping_add_val_eq]
        rw [Nat.mod_eq_of_lt (by simp only [UScalar.size_def,UScalarTy.numBits,show (1#u32).val=1 from rfl];omega)]
        rfl
      simp only [guardBitModel,run,ite_true]
      apply ih
      · rw [next];omega
      · rw [next];omega
      · rw [bitNext,next,tracks]
    · simp only [guardBitModel,run,ite_false];omega

def guardRowBit (row : Usize) : U32 :=
  UScalar.ofNatCore (row.val%16) (by change row.val%16<2^32;have := Nat.mod_lt row.val (by decide : 0<16);omega)

/-- The source's counting loop is exactly the low four-bit row index. -/
theorem guard_bit_count_spec (platform : I1.PlatformWord64) (row : Usize) :
    prover.guard_balanced_column_loop0 row 0#u32 0#usize = ok (guardRowBit row) := by
  rw [guard_bit_loop_spec platform]
  apply congrArg Result.ok
  apply UScalar.eq_of_val_eq
  exact guard_bit_model_count platform row _ 0#u32 0#usize (by simp) (by simp) rfl

/-- This complete native balancing loop is the existing source elimination
loop at factor ONE. It transfers all raw outcomes, not only field inputs. -/
theorem guard_balance_reduce_eq (column dependent : WeightColumn) (n i : Usize) :
    prover.guard_balanced_column_loop1 n column dependent i =
      prover.guard_reduce_column column dependent aspis_core.field.M31.ONE i n := by
  rfl

/-- Complete raw-column result with the derived source bit. No bit-counter,
mask-read or dependent-row-read success assumption remains. -/
theorem guard_balanced_column_bits (platform : I1.PlatformWord64) (raw : GuardRaw) (row n : Usize) :
    prover.guard_balanced_column raw row n =
      if row.val<1024 then
        if (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS[row.val/16]! &&&
            U16.wrapping_shl 1#u16 (guardRowBit row)) = 0#u16 then
          prover.guard_reduce_column raw[row.val]! raw[1023]! aspis_core.field.M31.ONE 0#usize n
        else ok raw[row.val]!
      else fail .arrayOutOfBounds := by
  unfold prover.guard_balanced_column
  by_cases bound : row.val<1024
  · rw [if_pos bound,I2.idx_ok29 raw row bound,bind_ok,guard_bit_count_spec platform,bind_ok,
      (inactive_word_spec row).1,bind_ok]
    have maskBound : (inactiveWord row).val<64 := by rw [(inactive_word_spec row).2];omega
    rw [I2.idx_ok29 aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS (inactiveWord row) maskBound,bind_ok]
    simp only [lift,bind_ok,(inactive_word_spec row).2]
    split
    · rw [I2.idx_ok29 raw 1023#usize (by decide),bind_ok,guard_balance_reduce_eq]
      rfl
    · rfl
  · rw [if_neg bound,guard_index_invalid raw row (by change 1024≤row.val;omega),bind_fail]

#print axioms guard_bit_model_count
#print axioms guard_bit_count_spec
#print axioms guard_balance_reduce_eq
#print axioms guard_balanced_column_bits
end PTOP.R2L.C
end
