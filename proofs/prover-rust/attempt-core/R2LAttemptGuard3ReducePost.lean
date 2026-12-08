import R2LAttemptGuard3Reduce
import R2LAttemptExtraSwapReadback
import R2LAttemptGuardField

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

/-- Offset of the flattened starting coordinate in a natural-number row. -/
def guardRowStart (p : Usize) (r : Nat) : Nat :=
  if r = (guardBlock p).val then (guardOffset p).val else 0

theorem guard_block_start_val (p b : Usize) :
    (guardBlockStart p b).val = guardRowStart p b.val := by
  by_cases h : b = guardBlock p
  · simp only [guardBlockStart, guardRowStart, h, ite_true]
  · have hv : b.val ≠ (guardBlock p).val := fun e => h (UScalar.eq_of_val_eq e)
    simp only [guardBlockStart, guardRowStart, h, hv, ite_false, show (0#usize).val = 0 from rfl]

/-- Pure index core for flattened interval transport. No concrete column is
executed: Euclidean decomposition and offset bounds are sufficient. -/
theorem guard_flat_interval (p : Usize) (r k : Nat) (hk : k < 112) :
    ((guardBlock p).val ≤ r ∧ guardRowStart p r ≤ k) ↔ p.val ≤ 112*r+k := by
  have offsetBound := guard_offset_bound p
  have decomposition := guard_block_offset p
  unfold guardRowStart
  by_cases same : r = (guardBlock p).val
  · rw [if_pos same]
    omega
  · rw [if_neg same]
    omega

/-- Arbitrary starting block, including blocks before or past p's quotient.
Each affected word is reduced once; every other word is preserved. -/
theorem guard3_reduce_pivot_model_readback (platform : I1.PlatformWord64)
    (pivot : Array (Array aspis_core.field.M31 112#usize) 12#usize)
    (factor : aspis_core.field.M31) (p : Usize) (fuel : Nat)
    (column : Array (Array aspis_core.field.M31 112#usize) 12#usize) (b : Usize)
    (budget : 12 ≤ b.val+fuel) :
    ∃ out, guard3ReducePivotModel pivot factor p fuel column b = ok out ∧
      ∀ r k : Nat, r < 12 → k < 112 → (out[r]!)[k]! =
        if b.val ≤ r ∧ guardRowStart p r ≤ k then
          guardDifferenceWord (column[r]!)[k]! (guardProductWord factor (pivot[r]!)[k]!)
        else (column[r]!)[k]! := by
  induction fuel generalizing column b with
  | zero =>
    refine ⟨column, rfl, ?_⟩
    intro r k hr hk
    rw [if_neg (by omega)]
  | succ fuel ih =>
    by_cases hb : b < 12#usize
    · have hbi : b.val < 12 := hb
      have next : (Usize.wrapping_add b 1#usize).val = b.val+1 := by
        simpa only [show (1#usize).val = 1 from rfl] using
          I2.wrap_add_small platform b 1#usize (by change b.val+1 < 65536; omega)
      obtain ⟨row, hrow, rowRead⟩ := guard_reduce_column_readback platform column[b.val]!
        pivot[b.val]! factor (guardBlockStart p b) 112#usize (by decide)
      have modelRow : guardReduceModel pivot[b.val]! factor 112#usize
          (112-(guardBlockStart p b).val) column[b.val]! (guardBlockStart p b) = ok row :=
        (guard_reduce_column_spec platform column[b.val]! pivot[b.val]! factor _ _).symm.trans hrow
      obtain ⟨out, hout, post⟩ := ih (column.set b row) (Usize.wrapping_add b 1#usize) (by rw [next]; omega)
      refine ⟨out, ?_, ?_⟩
      · simp only [guard3ReducePivotModel, hb, ite_true, modelRow, bind_ok]
        exact hout
      · intro r k hr hk
        have reading := post r k hr hk
        by_cases same : r = b.val
        · subst r
          rw [if_neg (by rw [next]; omega), guard_set_read column b b.val row hbi, if_pos rfl] at reading
          have rowCell := rowRead k hk
          simpa only [guard_block_start_val, show (112#usize).val = 112 from rfl,
            hk, and_true, le_refl, true_and] using reading.trans rowCell
        · have frame : (column.set b row)[r]! = column[r]! :=
            (guard_set_read column b r row hbi).trans (if_neg same)
          have interval : ((Usize.wrapping_add b 1#usize).val ≤ r ∧ guardRowStart p r ≤ k) ↔
              (b.val ≤ r ∧ guardRowStart p r ≤ k) := by rw [next]; omega
          simpa only [frame, interval] using reading
    · refine ⟨column, by simp only [guard3ReducePivotModel, hb, ite_false], ?_⟩
      intro r k hr hk
      rw [if_neg (by change ¬b.val < 12 at hb; omega)]

/-- Total raw source reduction from precisely p through the twelve-block end. -/
theorem guard3_reduce_pivot_readback (platform : I1.PlatformWord64)
    (column pivot : Array (Array aspis_core.field.M31 112#usize) 12#usize)
    (factor : aspis_core.field.M31) (p : Usize) :
    ∃ out, prover.guard3.coverage_reduce_pivot column pivot factor p = ok out ∧
      ∀ r k : Nat, r < 12 → k < 112 → (out[r]!)[k]! =
        if p.val ≤ 112*r+k then
          guardDifferenceWord (column[r]!)[k]! (guardProductWord factor (pivot[r]!)[k]!)
        else (column[r]!)[k]! := by
  obtain ⟨out, hout, post⟩ := guard3_reduce_pivot_model_readback platform pivot factor p
    (12-(guardBlock p).val) column (guardBlock p) (by omega)
  refine ⟨out, (guard3_reduce_pivot_spec platform column pivot factor p).trans hout, ?_⟩
  intro r k hr hk
  simpa only [guard_flat_interval p r k hk] using post r k hr hk

theorem guard3_reduce_pivot_field (platform : I1.PlatformWord64)
    (column pivot : Array (Array aspis_core.field.M31 112#usize) 12#usize)
    (factor : aspis_core.field.M31) (p : Usize)
    (cc : ∀ r k : Nat, r < 12 → k < 112 → CanonM31 (column[r]!)[k]!)
    (cp : ∀ r k : Nat, r < 12 → k < 112 → CanonM31 (pivot[r]!)[k]!)
    (cf : CanonM31 factor) :
    ∃ out, prover.guard3.coverage_reduce_pivot column pivot factor p = ok out ∧
      ∀ r k : Nat, r < 12 → k < 112 → CanonM31 (out[r]!)[k]! ∧
        absM31 (out[r]!)[k]! = if p.val ≤ 112*r+k then
          absM31 (column[r]!)[k]! - absM31 factor * absM31 (pivot[r]!)[k]!
        else absM31 (column[r]!)[k]! := by
  obtain ⟨out, hout, post⟩ := guard3_reduce_pivot_readback platform column pivot factor p
  refine ⟨out, hout, ?_⟩
  intro r k hr hk
  rw [post r k hr hk]
  by_cases inside : p.val ≤ 112*r+k
  · simp only [inside, ite_true]
    exact guard_eliminate_word_field _ _ _ (cc r k hr hk) cf (cp r k hr hk)
  · simp only [inside, ite_false]
    exact ⟨cc r k hr hk, True.intro⟩

#print axioms guard_block_start_val
#print axioms guard_flat_interval
#print axioms guard3_reduce_pivot_model_readback
#print axioms guard3_reduce_pivot_readback
#print axioms guard3_reduce_pivot_field
end PTOP.R2L
end
