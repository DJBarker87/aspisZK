import ComposeReplayXvn
import ComposeModelV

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

open PTOP.ComposeStopV PTOP.CausalWitness20V PTOP.ComposeStaged32V
attribute [local irreducible] pubOf50 publishX attachAttemptX replayLogX
set_option maxRecDepth 16384

open PTOP.CallNearV

section ExtendedModelX
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
  (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
  (words : CanonicalWords18 base) (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)
  (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
  (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
  (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
  (queryPoint : Nat → F × F) (foldPoint : Nat → E × E) (hpre : pre ∈ typedColumns base)
  {C D : Type} (s : CallInputs21 C D) (store : Store)
  (sigma : ↥(sourceShared35 s store) → State) {Pi : Type} (publish0 : Publication → Pi) (pv : State)

/-- ADDED match identifies this reachable attempt with the staged model. -/
theorem finiteAttempt_valueX (k : Fin 8) (x : Slice38 s store)
    (matched_added : attemptFX s store sigma publish0 pv () k.val x =
      stagedInstX pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
        s store sigma publish0 pv k.val x) :
    mapOutcomeX Subtype.val (finiteAttemptX g rep ext s store sigma publish0 pv k.val x) =
      attemptFX s store sigma publish0 pv () k.val x := by
  unfold finiteAttemptX
  rw [matched_added]
  generalize hs : stagedInstX pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
      s store sigma publish0 pv k.val x = o
  cases o with
  | inl tag => rfl
  | inr o =>
    cases o with
    | none => rfl
    | some p =>
      have member := stagedInstX_imageX pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint
        hpre s store sigma publish0 pv k x p hs
      simp only [mapOutcomeX, encodeReplay_valueX _ _ _ _ _ _ _ _ member]

#print axioms finiteAttempt_valueX
end ExtendedModelX
end PTOP.ComposeReplayX
end
