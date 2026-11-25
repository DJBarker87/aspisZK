import ComposeReplayXur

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


/-- Map only the publication payload, preserving terminals and refusals. -/
def mapOutcomeX {A B : Type} (f : A → B) : Outcome31 A → Outcome31 B
  | .inl e => .inl e
  | .inr none => .inr none
  | .inr (some x) => .inr (some (f x))

theorem retry_mapX {A B : Type} (f : A → B) (o : Outcome31 A) : retry31 (mapOutcomeX f o) ↔ retry31 o := by
  cases o with
  | inl e => rfl
  | inr o => cases o <;> rfl

theorem att_mapX {A B : Type} (f : A → B) (publish : Publication → A) (r : AttemptResult21) :
    mapOutcomeX f (att31 publish r) = att31 (fun p => f (publish p)) r := by
  unfold att31
  cases r.outcome <;> rfl

theorem atCut_mapX {A B : Type} (f : A → B) (a : ArithmeticSite32 → Option ArithmeticCut32)
    (site : ArithmeticSite32) (o : Outcome31 A) :
    mapOutcomeX f (atCut32 a site o) = atCut32 a site (mapOutcomeX f o) := by
  unfold atCut32
  cases a site with
  | none => rfl
  | some cut => cases cut <;> rfl

theorem outcome_if_mapX {A B : Type} (f : A → B) (p : Prop) [Decidable p] (x y : Outcome31 A) :
    mapOutcomeX f (if p then x else y) = if p then mapOutcomeX f x else mapOutcomeX f y := by
  split <;> rfl

theorem afterSample_mapX {PC C A B : Type} (f : A → B) (e : Environment32 PC) (g : Gates32 C)
    (pc : PC) (c : C) (a : ArithmeticSite32 → Option ArithmeticCut32) (o : Outcome31 A) :
    mapOutcomeX f (afterSample32 e g pc c a o) = afterSample32 e g pc c a (mapOutcomeX f o) := by
  unfold afterSample32
  simp only [atCut_mapX, outcome_if_mapX]
  rfl

#print axioms retry_mapX
#print axioms att_mapX
#print axioms atCut_mapX
#print axioms outcome_if_mapX
#print axioms afterSample_mapX
end PTOP.ComposeReplayX
end
