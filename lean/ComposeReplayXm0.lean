import ComposeReplayXg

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


/-- ADDED premises: membership for each of the four replay segments. -/
theorem replayLogX_member_of_parts
    (x : AspisRR.Public) (p : Publication) (variant : PVSim.Prelude.Byte)
    (pv nonce : State) (tc : Reader40) (tr : Block33 → Nat → State)
    (P : Bytes × State → Prop)
    (transcript_added : ∀ e ∈ transcriptLogX x p tc, P e)
    (leaf_added : ∀ e ∈ leafReads10 x ⟨p, transcriptAnswersX tc⟩, P e)
    (path_added : ∀ e ∈ forestReadsX x tr p, P e)
    (head_added : ∀ e ∈ headReadsX x variant pv nonce tr, P e) :
    ∀ e ∈ replayLogX x p variant pv nonce tc tr, P e := by
  intro e he
  simp only [replayLogX, List.mem_append] at he
  rcases he with ((ht | hl) | hp) | hh
  · exact transcript_added e ht
  · exact leaf_added e hl
  · exact path_added e hp
  · exact head_added e hh

#print axioms replayLogX_member_of_parts
end PTOP.ComposeReplayX
end
