import ComposeReplayXf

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


section ProductLengthX
variable {F E : Type} [Field F] [Field E]
  (g : Public F E (SemanticChallenges22 F) 10 64 22)
  (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)
  {C D : Type} (s : CallInputs21 C D) (store : Store)

theorem pubOf50_shapeX (qs : List Nat) (tr : Block33 → Nat → State) (dd : Full F E 10 64 22) :
    (pubOf50 g rep ext qs tr dd).openings.length = 22 ∧
    ∀ q ∈ (pubOf50 g rep ext qs tr dd).openings, pathShapeX q := by
  constructor
  · simp [pubOf50, openingsOf50]
  · intro q hq
    simp only [pubOf50, openingsOf50, List.mem_ofFn] at hq
    obtain ⟨i, rfl⟩ := hq
    simp [pathShapeX, treeHeightX]

theorem publishX_log_length {Pi : Type} (publish0 : PVSim.Causal.Publication → Pi) (pv nonce : State)
    (cu : TCs42 s store × (URecord F 22 × V F E 10 64 22))
    (tr : TRIndex33 (guarded33 s store) → State) :
    (publishX g rep ext s store publish0 pv nonce cu tr).2.length = 1437 := by
  unfold publishX
  apply replayLogX_length
  · exact (pubOf50_shapeX g rep ext _ _ _).1
  · exact (pubOf50_shapeX g rep ext _ _ _).2

#print axioms pubOf50_shapeX
#print axioms publishX_log_length
end ProductLengthX
end PTOP.ComposeReplayX
end
