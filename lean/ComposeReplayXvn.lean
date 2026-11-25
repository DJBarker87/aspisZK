import ComposeReplayXvm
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

def mapCallX {A B : Type} (f : A → B) {n : Nat} : CallLawPivot.Publication (Outcome31 A) n → CallLawPivot.Publication (Outcome31 B) n :=
  Option.map (fun z => (z.1, mapOutcomeX f z.2))

def mapObservationX {A B : Type} (f : A → B) : Observation31 A → Observation31 B
  | .inl tag => .inl tag
  | .inr none => .inr none
  | .inr (some (i,p)) => .inr (some (i,f p))

theorem call_mapX {X A B : Type} (f : A → B) (g : Nat → X → Outcome31 A) :
    ∀ n k (t : Fin n → X), call31 (fun i x => mapOutcomeX f (g i x)) retry31 n k t =
      mapCallX f (call31 g retry31 n k t) := by
  intro n
  induction n with
  | zero => intro k t; rfl
  | succ n ih =>
    intro k t
    simp only [call31, retry_mapX]
    split
    · rw [ih]
      unfold mapCallX
      cases call31 g retry31 n (k+1) (Fin.tail t) <;> rfl
    · rfl

theorem observation_mapX {A B : Type} (f : A → B) (o : CallLawPivot.Publication (Outcome31 A) 8) :
    modelOutput31 (mapCallX f o) = mapObservationX f (modelOutput31 o) := by
  cases o with
  | none => rfl
  | some z =>
    rcases z with ⟨i, o⟩
    cases o with
    | inl tag => rfl
    | inr p => cases p <;> rfl

#print axioms call_mapX
#print axioms observation_mapX
end PTOP.ComposeReplayX
end
