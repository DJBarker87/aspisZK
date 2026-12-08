import R2LAttemptCWeightWrite
import R2LAttemptCInactive
import R2LAttemptCEntries

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Exact source counter with arbitrary initial U32, including its wrap. -/
def guardBitModel (row : Usize) : Nat → U32 → Usize → U32
  | 0, bit, _ => bit
  | fuel+1, bit, k =>
    if k.val < row.val%16 then
      guardBitModel row fuel (U32.wrapping_add bit 1#u32) (Usize.wrapping_add k 1#usize)
    else bit

theorem guard_bit_body_spec (row : Usize) (bit : U32) (k : Usize) :
    prover.guard_balanced_column_loop0.body row bit k =
      if k.val < row.val%16 then
        ok (ControlFlow.cont (U32.wrapping_add bit 1#u32,Usize.wrapping_add k 1#usize))
      else ok (.done bit) := by
  rw [prover.guard_balanced_column_loop0.body,(inactive_bit_spec row).1,bind_ok]
  have compare : k < inactiveBit row ↔ k.val < row.val%16 := by
    change k.val < (inactiveBit row).val ↔ k.val < row.val%16
    rw [(inactive_bit_spec row).2]
  simp only [compare,lift,bind_ok]

theorem guard_bit_loop_step (row : Usize) (bit : U32) (k : Usize) :
    prover.guard_balanced_column_loop0 row bit k = (do
      let flow ← prover.guard_balanced_column_loop0.body row bit k
      match flow with
      | .done out => ok out
      | .cont (b,j) => prover.guard_balanced_column_loop0 row b j) := by
  unfold prover.guard_balanced_column_loop0
  rw [loop.eq_1]
  apply congrArg (fun f => prover.guard_balanced_column_loop0.body row bit k >>= f)
  funext flow
  cases flow with
  | done _ => rfl
  | cont p => cases p;rfl

theorem guard_bit_loop_fuel (platform : I1.PlatformWord64) (row : Usize) (fuel : Nat)
    (bit : U32) (k : Usize) (budget : row.val%16 ≤ k.val+fuel) :
    prover.guard_balanced_column_loop0 row bit k = ok (guardBitModel row fuel bit k) := by
  induction fuel generalizing bit k with
  | zero =>
    rw [guard_bit_loop_step]
    simp only [guard_bit_body_spec,show ¬k.val<row.val%16 from by omega,ite_false,bind_ok,guardBitModel]
  | succ fuel ih =>
    rw [guard_bit_loop_step]
    by_cases run : k.val<row.val%16
    · have next := indexed_usize_progress platform 16 (by decide) k
        (by have := Nat.mod_lt row.val (by decide : 0<16);omega)
      simp only [guard_bit_body_spec,run,ite_true,bind_ok,guardBitModel]
      apply ih
      rw [next];omega
    · simp only [guard_bit_body_spec,run,ite_false,bind_ok,guardBitModel]

theorem guard_bit_loop_spec (platform : I1.PlatformWord64) (row : Usize) (bit : U32) (k : Usize) :
    prover.guard_balanced_column_loop0 row bit k =
      ok (guardBitModel row (row.val%16-k.val) bit k) := by
  exact guard_bit_loop_fuel platform row _ bit k (by omega)

/-- The actual raw subtraction convention; only the visited interval changes. -/
def guardBalanceAction (dependent : WeightColumn) (column : WeightColumn) (i : Usize) :
    Result WeightColumn :=
  if i.val < 112 then
    ok (column.set i (guardDifferenceWord column[i.val]!
      (guardProductWord aspis_core.field.M31.ONE dependent[i.val]!)))
  else fail .arrayOutOfBounds

theorem guard_balance_body_spec (n : Usize) (dependent column : WeightColumn) (i : Usize) :
    prover.guard_balanced_column_loop1.body n dependent column i =
      indexedStep n.val (fun k : Usize => k.val) (fun k => Usize.wrapping_add k 1#usize)
        (guardBalanceAction dependent) column i := by
  by_cases run : i<n
  · simp only [prover.guard_balanced_column_loop1.body,indexedStep,run,
      show i.val<n.val from run,ite_true,guard_subtract_cell_spec,guardBalanceAction,lift,bind_ok]
  · simp only [prover.guard_balanced_column_loop1.body,indexedStep,run,
      show ¬i.val<n.val from run,ite_false]

theorem guard_balance_loop_spec (n : Usize) (column dependent : WeightColumn) (i : Usize) :
    prover.guard_balanced_column_loop1 n column dependent i =
      indexedModel n.val (fun k : Usize => k.val) (fun k => Usize.wrapping_add k 1#usize)
        (guardBalanceAction dependent) (n.val-i.val) column i := by
  unfold prover.guard_balanced_column_loop1
  simp only [guard_balance_body_spec]
  exact indexed_loop_spec n.val (fun k : Usize => k.val) (fun k => Usize.wrapping_add k 1#usize)
    (guardBalanceAction dependent) (fun k h => usize_successor_below k n h) column i

/-- Exact source mask selection. Invalid rows fail before any bit or mask read;
the dependent row's fixed bound is discharged. -/
theorem guard_balanced_column_spec (platform : I1.PlatformWord64) (raw : GuardRaw) (row n : Usize) :
    prover.guard_balanced_column raw row n =
      if row.val < 1024 then
        let bit := guardBitModel row (row.val%16) 0#u32 0#usize
        if (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS[row.val/16]! &&& U16.wrapping_shl 1#u16 bit) = 0#u16 then
          indexedModel n.val (fun k : Usize => k.val) (fun k => Usize.wrapping_add k 1#usize)
            (guardBalanceAction raw[1023]!) n.val raw[row.val]! 0#usize
        else ok raw[row.val]!
      else fail .arrayOutOfBounds := by
  unfold prover.guard_balanced_column
  by_cases bound : row.val<1024
  · rw [if_pos bound,I2.idx_ok29 raw row bound,bind_ok,guard_bit_loop_spec platform,bind_ok,
      (inactive_word_spec row).1,bind_ok]
    have maskBound : (inactiveWord row).val<64 := by rw [(inactive_word_spec row).2];omega
    rw [I2.idx_ok29 aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS (inactiveWord row) maskBound,bind_ok]
    simp only [lift,bind_ok,(inactive_word_spec row).2,show (0#usize).val=0 from rfl,Nat.sub_zero]
    split
    · rw [I2.idx_ok29 raw 1023#usize (by decide),bind_ok,guard_balance_loop_spec]
      rfl
    · rfl
  · rw [if_neg bound,guard_index_invalid raw row (by change 1024≤row.val;omega),bind_fail]

#print axioms guard_bit_body_spec
#print axioms guard_bit_loop_step
#print axioms guard_bit_loop_fuel
#print axioms guard_bit_loop_spec
#print axioms guard_balance_body_spec
#print axioms guard_balance_loop_spec
#print axioms guard_balanced_column_spec
end PTOP.R2L.C
end
