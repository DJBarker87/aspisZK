import ComposeReplayXuz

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


/-- ADDED equality identifies a published result of one arithmetic-cut gate. -/
theorem atCut_publishedX {Pi : Type} (a : ArithmeticSite32 → Option ArithmeticCut32)
    (site : ArithmeticSite32) (o : Outcome31 Pi) (p : Pi)
    (published_added : atCut32 a site o = .inr (some p)) : o = .inr (some p) := by
  unfold atCut32 at published_added
  cases h : a site with
  | none => simpa only [h,Option.elim_none] using published_added
  | some cut =>
    cases cut <;> simp [h,arithmeticOutput32] at published_added

/-- ADDED equality identifies a published result of the staged gates. -/
theorem afterSample_publishedX {PC C Pi : Type} (env : Environment32 PC) (gates : Gates32 C)
    (pc : PC) (c : C) (a : ArithmeticSite32 → Option ArithmeticCut32) (o : Outcome31 Pi) (p : Pi)
    (published_added : afterSample32 env gates pc c a o = .inr (some p)) : o = .inr (some p) := by
  unfold afterSample32 at published_added
  apply atCut_publishedX at published_added
  apply atCut_publishedX at published_added
  split at published_added
  · cases published_added
  · apply atCut_publishedX at published_added
    split at published_added
    · cases published_added
    · split at published_added
      · cases published_added
      · apply atCut_publishedX at published_added
        split at published_added
        · cases published_added
        · apply atCut_publishedX at published_added
          split at published_added
          · cases published_added
          · split at published_added
            · cases published_added
            · split at published_added
              · cases published_added
              · exact published_added

#print axioms atCut_publishedX
#print axioms afterSample_publishedX
end PTOP.ComposeReplayX
end
