import ComposeReplayXtz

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


/-- ADDED bound identifies one of the 17 query-receipt reads. -/
theorem query_answer_coordinateX (pub : Publication) (tc : Reader40) (n : Nat) (bound_added : n < 17) :
    (⟨pub,transcriptAnswersX tc⟩ : GamePublication).answer10 (95+n) = tc .opening (B40+12+n) := by
  rw [transcript_answer_coordinateX pub tc _ (by omega)]
  have n0 : 95+n ≠ 0 := by omega
  have n81 : ¬ 95+n ≤ 81 := by omega
  have n82 : 95+n ≠ 82 := by omega
  have n94 : ¬ 95+n ≤ 94 := by omega
  by_cases hn : n = 0
  · subst n
    simp only [transcriptCoordinateX,if_neg n0,if_neg n81,if_neg n82,if_neg n94,if_true,Nat.add_zero]
  · have n95 : 95+n ≠ 95 := by omega
    have n111 : 95+n ≤ 111 := by omega
    simp only [transcriptCoordinateX,if_neg n0,if_neg n81,if_neg n82,if_neg n94,if_neg n95,if_pos n111]
    congr 1 <;> omega

/-- ADDED bound identifies a query-receipt TC slot. -/
theorem query_tc_indexX (n : Nat) (bound_added : n < 17) : tcIndex33 (.opening,B40+12+n) := by
  have hB := B40_eq
  have positive : 0 < (2^18 : Nat) := by positivity
  unfold tcIndex33
  simp only [site33]
  unfold openingSite33
  simp only [saltSite33,treeSite33]
  generalize (2^18 : Nat) = N at hB positive ⊢
  split_ifs <;> simp_all <;> omega

#print axioms query_answer_coordinateX
#print axioms query_tc_indexX
end PTOP.ComposeReplayX
end
