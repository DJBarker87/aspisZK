import ComposeReplayXm9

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
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode
local infix:25 " ≃ₑ " => _root_.Equiv


/-- Bounds for a queried tree position and its children at any parent level. -/
theorem query_parent_boundsX (q l : Nat) (hq : q < 2^18) (hl : l < 18) :
    q / 2^l < PModel.width 18 l ∧
    2*((q / 2^l)/2) < PModel.width 18 l ∧
    2*((q / 2^l)/2)+1 < PModel.width 18 l ∧
    (q / 2^l)/2 < PModel.width 18 (l+1) := by
  have hw : 2^(18-l) = 2 * 2^(17-l) := by
    have : 18-l = (17-l)+1 := by omega
    rw [this, pow_succ]; ring
  have hd : q / 2^l < 2^(18-l) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have : 2^(18-l) * 2^l = 2^18 := by rw [← pow_add]; congr 1; omega
    omega
  have hs : 18-(l+1) = 17-l := by omega
  simp only [PModel.width, hs]
  rw [hw] at hd ⊢
  omega

#print axioms query_parent_boundsX
end PTOP.ComposeReplayX
end
