import ComposeReplayXvg
import ComposeStopV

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


open PTOP.CallLaw31V

open PTOP.ComposeStopV
attribute [local irreducible] pubOf50 publishX attachAttemptX replayLogX

theorem finite_retryX {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (g : Public F E (SemanticChallenges22 F) 10 64 22) (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)
    {C D : Type} (s : CallInputs21 C D) (store : Store) (sigma : ↥(sourceShared35 s store) → State)
    {Pi : Type} (publish0 : Publication → Pi) (pv : State) (k : Nat) (x : Slice38 s store) :
    retry31 (finiteAttemptX g rep ext s store sigma publish0 pv k x) ↔
      retry31 (attemptF38 s store sigma publish0 () k x) := by
  have drops (o : Outcome31 (Pi × List (Bytes × State))) : dropAttemptX o = mapOutcomeX Prod.fst o := by
    cases o with
    | inl e => rfl
    | inr o => cases o <;> rfl
  rw [← attemptFX_projection s store sigma publish0 pv k x, drops, retry_mapX]
  exact retry_mapX _ _

theorem finite_execX {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (g : Public F E (SemanticChallenges22 F) 10 64 22) (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)
    {C D : Type} (s : CallInputs21 C D) (store : Store) (sigma : ↥(sourceShared35 s store) → State)
    {Pi : Type} (publish0 : Publication → Pi) (pv : State) (pre : Columns F 10) (index : Nat)
    (variant : R0P.Variant) (j : Fin 8) (t : Fin 8 → Slice38 s store) :
    ExecAbstractX (finiteAttemptX g rep ext s store sigma publish0 pv) (StopCut43 s store sigma)
      (fun x => ¬ poleV s store rep pre index variant x.1) j t ↔
      ExecStopV s store sigma publish0 rep pre index variant j t := by
  simp only [ExecAbstractX, ExecStopV, notGoodX, not_not, finite_retryX]

#print axioms finite_retryX
#print axioms finite_execX
end PTOP.ComposeReplayX
end
