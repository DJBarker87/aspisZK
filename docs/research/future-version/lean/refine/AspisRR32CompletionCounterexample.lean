import AspisRR32ImmutableCompletion

/-! Save-only witness for the old interface defect. The simulator retains
its incoming table and has no oracle/programming/installation activity. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Repaired
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
variable {Tape : Type}

/-- The OLD interface permits different roots AND labels under one id.
This is a counterexample to the old implication, not to the repaired law. -/
theorem old_allows_root_label_change (tape : Tape) (id : CommitmentId)
    (r s v w : State) (i j : Nat) (different : r ≠ s) :
    ImmutableCompletion (abortSimulator tape)
      (fun _ _ _ => [.save id r i v, .save id s j w]) := by
  intro x h ow member positive
  simp only [abortSimulator, List.mem_singleton] at member
  subst ow
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro pre post id' root pos a value eq
    have hm : CompletionEvent.install id' root pos a value ∈
        [CompletionEvent.save id r i v, CompletionEvent.save id s j w] := by
      rw [eq]
      simp
    simp at hm
  · intro id' root pos value value' first second
    simp only [List.mem_cons, List.mem_singleton] at first second
    rcases first with first | first <;> rcases second with second | second <;>
      cases first <;> cases second
    all_goals first | rfl | exact (different rfl).elim
  · simp [installed]
  · intro av hm
    simp [AspisRR.Repaired.abortRecord, AspisRR.Fixed.abortRecord] at hm
  · simp [AspisRR.Repaired.abortRecord, AspisRR.Fixed.abortRecord, completionStep]

/-- The new root guard excludes the SAME simulator and save trace. -/
theorem repaired_rejects_root_change (tape : Tape) (x : Public) (h : History)
    (id : CommitmentId) (r s v w : State) (i j : Nat) (different : r ≠ s) :
    ¬ ImmutableCompletion32 (abortSimulator tape)
      (fun _ _ _ => [.save id r i v, .save id s j w]) := by
  intro good
  have roots := (good.2 x h (AspisRR.Repaired.abortRecord tape h,1) (by simp [abortSimulator]) (by norm_num)).1
  exact changed_root_fails id r s v w i j different roots

#check @old_allows_root_label_change
#print axioms old_allows_root_label_change
#print axioms repaired_rejects_root_change
end AspisRR.Repaired
end
