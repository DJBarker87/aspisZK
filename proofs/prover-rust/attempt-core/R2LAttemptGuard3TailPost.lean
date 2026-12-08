import R2LAttemptGuard3Tail
import R2LAttemptExtraSwapReadback
import R2LAttemptGuardField

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

/-- Every selected block is scaled exactly once, with earlier blocks unchanged.
The argument supplies totality for all raw input words and starting blocks. -/
theorem guard3_tail_model_readback (platform : I1.PlatformWord64)
    (inverse : aspis_core.field.M31) (fuel : Nat)
    (column : Array (Array aspis_core.field.M31 112#usize) 12#usize) (b : Usize)
    (budget : 12 ≤ b.val+fuel) :
    ∃ out, guard3TailModel inverse fuel column b = ok out ∧
      ∀ r k : Nat, r < 12 → k < 112 → (out[r]!)[k]! =
        if b.val ≤ r then guardProductWord (column[r]!)[k]! inverse else (column[r]!)[k]! := by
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
      obtain ⟨row, hrow, rowRead⟩ := guard_normalize_column_readback platform column[b.val]!
        inverse 0#usize 112#usize (by decide)
      have modelRow : guardNormalizeModel inverse 112#usize 112 column[b.val]! 0#usize = ok row :=
        (guard_normalize_column_spec platform column[b.val]! inverse 0#usize 112#usize).symm.trans hrow
      obtain ⟨out, hout, post⟩ := ih (column.set b row) (Usize.wrapping_add b 1#usize) (by rw [next]; omega)
      refine ⟨out, ?_, ?_⟩
      · simp only [guard3TailModel, hb, ite_true, modelRow, bind_ok]
        exact hout
      · intro r k hr hk
        have reading := post r k hr hk
        by_cases same : r = b.val
        · subst r
          rw [if_neg (by rw [next]; omega), guard_set_read column b b.val row hbi, if_pos rfl] at reading
          have rowCell : row[k]! = guardProductWord (column[b.val]!)[k]! inverse := by
            simpa only [show (0#usize).val = 0 from rfl, show (112#usize).val = 112 from rfl,
              Nat.zero_le, hk, and_self, ite_true] using rowRead k hk
          exact reading.trans (rowCell.trans (if_pos (le_refl _)).symm)
        · have frame : (column.set b row)[r]! = column[r]! :=
            (guard_set_read column b r row hbi).trans (if_neg same)
          have interval : (Usize.wrapping_add b 1#usize).val ≤ r ↔ b.val ≤ r := by rw [next]; omega
          simpa only [frame, interval] using reading
    · refine ⟨column, by simp only [guard3TailModel, hb, ite_false], ?_⟩
      intro r k hr hk
      rw [if_neg (by change ¬b.val < 12 at hb; omega)]

/-- Complete raw source readback of the twelve-block normalization wrapper. -/
theorem guard3_normalize_tail_readback (platform : I1.PlatformWord64)
    (column : Array (Array aspis_core.field.M31 112#usize) 12#usize)
    (inverse : aspis_core.field.M31) (b : Usize) :
    ∃ out, prover.guard3.coverage_normalize_tail column inverse b = ok out ∧
      ∀ r k : Nat, r < 12 → k < 112 → (out[r]!)[k]! =
        if b.val ≤ r then guardProductWord (column[r]!)[k]! inverse else (column[r]!)[k]! := by
  rw [guard3_normalize_tail_spec platform]
  exact guard3_tail_model_readback platform inverse _ column b (by omega)

/-- Field interpretation under the exact canonical-input conditions. The
source performs multiplication only; no inverse-at-zero rewrite is involved. -/
theorem guard3_normalize_tail_field (platform : I1.PlatformWord64)
    (column : Array (Array aspis_core.field.M31 112#usize) 12#usize)
    (inverse : aspis_core.field.M31) (b : Usize)
    (cc : ∀ r k : Nat, r < 12 → k < 112 → CanonM31 (column[r]!)[k]!)
    (ci : CanonM31 inverse) :
    ∃ out, prover.guard3.coverage_normalize_tail column inverse b = ok out ∧
      ∀ r k : Nat, r < 12 → k < 112 → CanonM31 (out[r]!)[k]! ∧
        absM31 (out[r]!)[k]! = if b.val ≤ r then
          absM31 (column[r]!)[k]! * absM31 inverse else absM31 (column[r]!)[k]! := by
  obtain ⟨out, hout, post⟩ := guard3_normalize_tail_readback platform column inverse b
  refine ⟨out, hout, ?_⟩
  intro r k hr hk
  rw [post r k hr hk]
  by_cases inside : b.val ≤ r
  · simp only [inside, ite_true]
    exact guard_product_word_field _ _ (cc r k hr hk) ci
  · simp only [inside, ite_false]
    exact ⟨cc r k hr hk, True.intro⟩

#print axioms guard3_tail_model_readback
#print axioms guard3_normalize_tail_readback
#print axioms guard3_normalize_tail_field
end PTOP.R2L
end
