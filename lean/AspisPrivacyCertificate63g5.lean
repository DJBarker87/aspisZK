import AspisPrivacyCertificate63g4
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX
variable (pivot : Fin 10 → Bool)
open PTOP.ComposeReadback50P PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open PTOP.ComposeChallenge40P PTOP.ComposeStagedMatch41P PTOP.ComposeInstance42P PTOP.ComposeInstance43P
open PTOP.ComposeInstance44P PTOP.ComposeReadback47P PTOP.ComposeReadback49P PTOP.ComposeReadback49cP
open ComposeWidths35P ComposeSeparation34P ComposeFactor33P ComposeCollision30P
open ComposeMemo29P ComposeTerminal31P ComposeStaged32P ComposeObligations26P
open ComposeArithmetic22P ComposeArithmetic25P ComposeArithmetic27P ComposeSplit28P
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot SpecAttemptPivot FoldCoset
open ComposeArithmetic17P ComposeArithmetic18P ComposeArithmetic23P ComposeArithmetic24P LinkModel LinkModelPivot
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PTOP.SpecAttempt (Public)
open PVSim.Round23 PVSim.Round23.Provenance PVSim.ConsumerBridge
open PrivacyGame PrivacyGame.Chain TypedAssemblyPivot CausalWitness20P T1AssemblyPivot CallLawPivot
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode
local infix:25 " ≃ₑ " => _root_.Equiv


section Native
variable {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (precheck_added : publicPrecheck21 s = true) (k : Nat) (target : Store)
    (reached_added : Reached35 H s 8 0 store k target) (pub : Publication)
    (stage_added : Stage27 H (attemptInput27 H s k target) (attemptData7 (backbone21 s).data k target) pub)

include precheck_added reached_added stage_added

/-- Full native forest replay containment and faithfulness for any reached publishing stage. -/
theorem native_forest63 :
    ∀ e ∈ forestReadsX s.publicInput (nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k) pub,
      H e.1 = e.2 ∧ e ∈ (eval (nativeLabelHash36s H) (guarded33 s store)).1.map unlabelRead36s := by
  intro e he
  unfold forestReadsX at he
  rw [pub_openings47 H s k target pub stage_added] at he
  simp only [List.mem_flatMap, List.mem_map] at he
  obtain ⟨op, ⟨i, hi, rfl⟩, he⟩ := he
  simp only [queryPathsX, List.mem_append] at he
  rcases he with (he | he) | he
  · exact native_c1_path63 H s store precheck_added k target reached_added pub stage_added i hi e he
  · exact native_c2_path63 H s store precheck_added k target reached_added pub stage_added i hi e he
  · exact native_folded_path63 H s store precheck_added k target reached_added pub stage_added i hi e he

/-- The separate opened-leaf prefix is contained in the same native forest. -/
theorem native_leaves63 :
    ∀ e ∈ leafReads10 s.publicInput ⟨pub, transcriptAnswersX (nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k)⟩,
      H e.1 = e.2 ∧ e ∈ (eval (nativeLabelHash36s H) (guarded33 s store)).1.map unlabelRead36s := by
  intro e he
  exact native_forest63 H s store precheck_added k target reached_added pub stage_added e
    (leafReadsX_sub_forest _ _ _ _ e he)

end Native
#print axioms native_forest63
#print axioms native_leaves63
end PTOP.AspisPrivacyCertificate62
end
