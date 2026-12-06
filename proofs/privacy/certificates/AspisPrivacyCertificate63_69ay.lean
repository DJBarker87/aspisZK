import AspisPrivacyCertificate63_69as

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- The path-class projection forgets no entropy-terminal information. -/
theorem pathClass_entropy_iff69 (o : AttemptOutcome21) :
    (pathClass21 o ≠ Sum.inr (Sum.inl .entropyOS) ∧
      pathClass21 o ≠ Sum.inr (Sum.inl .entropyZero)) ↔
      (o ≠ .terminal .entropyOS ∧ o ≠ .terminal .entropyZero) := by
  cases o <;> simp [pathClass21]

/-- The actual entropy-success test is invariant under equal attempt tags.
The sole ADDED fact is displayed tag equality, not entropy agreement. -/
theorem attempt_entropy_same_tag69 {C D C' D' : Type} (H H' : Hash)
    (s : CallInputs21 C D) (s' : CallInputs21 C' D') (k k' : Nat) (store store' : Store)
    (tag_added : pathClass21 (eval H (attemptCode21 s k store)).2.outcome =
      pathClass21 (eval H' (attemptCode21 s' k' store')).2.outcome) :
    (∃ sec, getSecrets (s.data k).coins (s.data k).available = .ok sec) ↔
      ∃ sec, getSecrets (s'.data k').coins (s'.data k').available = .ok sec := by
  rw [attempt_entropy_iff69,attempt_entropy_iff69,← pathClass_entropy_iff69,← pathClass_entropy_iff69,tag_added]

#print axioms pathClass_entropy_iff69
#print axioms attempt_entropy_same_tag69
end PTOP.AspisPrivacyCertificate62
