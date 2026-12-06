import AspisPrivacyCertificate63_69be

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- The path-class projection retains each terminal tag exactly. -/
theorem pathClass_terminal_iff69 (o : AttemptOutcome21) (tag : Terminal21) :
    pathClass21 o = Sum.inr (Sum.inl tag) ↔ o = .terminal tag := by
  cases o <;> simp [pathClass21]

/-- Equal actual attempt tags fix native material-entry existence. The sole
ADDED fact is tag equality; entropy and reservation agreement are discharged. -/
theorem attempt_material_same_tag69 {C D C' D' : Type} (H H' : Hash)
    (s : CallInputs21 C D) (s' : CallInputs21 C' D') (k k' : Nat) (store store' : Store)
    (tag_added : pathClass21 (eval H (attemptCode21 s k store)).2.outcome =
      pathClass21 (eval H' (attemptCode21 s' k' store')).2.outcome) :
    Nonempty (MaterialEntry35 H (attemptData7 (backbone21 s).data k store) s.publicInput) ↔
      Nonempty (MaterialEntry35 H' (attemptData7 (backbone21 s').data k' store') s'.publicInput) := by
  have same_terminal_added (tag : Terminal21) :
      (eval H (attemptCode21 s k store)).2.outcome = .terminal tag ↔
      (eval H' (attemptCode21 s' k' store')).2.outcome = .terminal tag := by
    rw [← pathClass_terminal_iff69,← pathClass_terminal_iff69,tag_added]
  rw [attempt_material_iff69,attempt_material_iff69]
  exact and_congr (not_congr (same_terminal_added .entropyOS))
    (and_congr (not_congr (same_terminal_added .entropyZero)) (not_congr (same_terminal_added .reservation)))

#print axioms pathClass_terminal_iff69
#print axioms attempt_material_same_tag69
end PTOP.AspisPrivacyCertificate62
