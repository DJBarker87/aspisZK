import ComposeReplayXtp

noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeReplayX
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
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode PVSim.Causal.c2Code3 PVSim.Semantic.c2Input
local infix:25 " ≃ₑ " => _root_.Equiv


/-- The four opening-block answer groups select their TC slots. -/
theorem opening_answer_coordinateX (pub : Publication) (tc : Reader40) (i : Fin 4) (phase : Fin 3) :
    (⟨pub,transcriptAnswersX tc⟩ : GamePublication).answer10 (83+3*i.val+phase.val) =
      tc .opening (if i.val < 3 then 1+3*i.val+phase.val else B40+9+phase.val) := by
  rw [transcript_answer_coordinateX pub tc _ (by omega)]
  have nz : 83+3*i.val+phase.val ≠ 0 := by omega
  have n81 : ¬ 83+3*i.val+phase.val ≤ 81 := by omega
  have n82 : 83+3*i.val+phase.val ≠ 82 := by omega
  have n94 : 83+3*i.val+phase.val ≤ 94 := by omega
  simp only [transcriptCoordinateX,if_neg nz,if_neg n81,if_neg n82,if_pos n94]
  by_cases hi : i.val < 3
  · have hx : 83+3*i.val+phase.val-83 < 9 := by omega
    simp only [hi,if_true,hx]
    congr 1 <;> omega
  · have hx : ¬ 83+3*i.val+phase.val-83 < 9 := by omega
    simp only [hi,if_false,hx]
    congr 1 <;> omega

#print axioms opening_answer_coordinateX
end PTOP.ComposeReplayX
end
