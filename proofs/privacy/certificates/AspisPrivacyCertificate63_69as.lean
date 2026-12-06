import AspisPrivacyCertificate63_69ap

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeCollision30P PTOP.ComposeInstance42P PTOP.ComposeInstance43P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Complete actual-attempt criterion: successful entropy is exactly the
absence of its two terminal tags. No law, Good or class premise is used. -/
theorem attempt_entropy_iff69 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (store : Store) :
    (∃ sec, getSecrets (s.data k).coins (s.data k).available = .ok sec) ↔
      (eval H (attemptCode21 s k store)).2.outcome ≠ .terminal .entropyOS ∧
      (eval H (attemptCode21 s k store)).2.outcome ≠ .terminal .entropyZero := by
  constructor
  · rintro ⟨sec,entropy_added⟩
    have exclude_added (tag : Terminal21) (kind_added : tag = .entropyOS ∨ tag = .entropyZero)
        (outcome_added : (eval H (attemptCode21 s k store)).2.outcome = .terminal tag) : False := by
      have prelude_added : PreludeOut42 (eval H (attemptCode21 s k store)).2.outcome := by
        rw [outcome_added]
        rcases kind_added with rfl | rfl <;> trivial
      obtain ⟨why,rejection_added,classification_added⟩ := attempt_rejected43 H s k store prelude_added
      have excluded_added := prelude_success_not_entropy69 H (attemptData7 (backbone21 s).data k store)
        s.publicInput sec why entropy_added rejection_added
      rw [outcome_added] at classification_added
      cases why <;> simp_all [preludeFailure21]
    exact ⟨exclude_added _ (Or.inl rfl),exclude_added _ (Or.inr rfl)⟩
  · intro absent_added
    cases entropy_added : getSecrets (s.data k).coins (s.data k).available with
    | ok sec => exact ⟨sec,rfl⟩
    | error os =>
      have stopped_added := attempt_error30 s k store os entropy_added
      rw [stopped_added] at absent_added
      cases os <;> simp [eval] at absent_added

#print axioms attempt_entropy_iff69
end PTOP.AspisPrivacyCertificate62
