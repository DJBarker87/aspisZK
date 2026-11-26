import AspisRRSalt128Tree

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt129
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance

/-- An unchanged input is preserved by the swap unless it aliases a swapped
input whose two oracle answers differ. -/
theorem unchanged_leaf_swap_cases (H : Bytes → State) (a b x : Bytes) :
    (H ∘ Equiv.swap a b) x = H x ∨
      ((x = a ∨ x = b) ∧ H a ≠ H b) := by
  classical
  by_cases heq : H a = H b
  · left
    by_cases ha : x = a
    · subst x; simp [Function.comp_def, heq]
    · by_cases hb : x = b
      · subst x; simp [Function.comp_def, heq]
      · simp [Function.comp_def, Equiv.swap_apply_def, ha, hb]
  · by_cases ha : x = a
    · exact Or.inr ⟨Or.inl ha, heq⟩
    · by_cases hb : x = b
      · exact Or.inr ⟨Or.inr hb, heq⟩
      · left
        simp [Function.comp_def, Equiv.swap_apply_def, ha, hb]

/-- An unchanged alias of the old address is not preserved when the two
answers differ. -/
theorem old_alias_changes (H : Bytes → State) (a b : Bytes)
    (different : H a ≠ H b) : (H ∘ Equiv.swap a b) a ≠ H a := by
  simpa [Function.comp_def] using different.symm

#print axioms unchanged_leaf_swap_cases
#print axioms old_alias_changes
end AspisRR.RoundSalt129
end
