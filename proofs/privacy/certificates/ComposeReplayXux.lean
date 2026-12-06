import ComposeReplayXuw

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


/-- ADDED hypothesis says that every Boolean publication probe agrees. -/
theorem outcome_boolean_extX {P : Type} (a b : Outcome31 P)
    (probes_added : ∀ f : P → Bool, mapOutcomeX f a = mapOutcomeX f b) : a = b := by
  cases a with
  | inl e =>
    cases b with
    | inl e' =>
      have h := probes_added (fun _ => false)
      simpa only [mapOutcomeX,Sum.inl.injEq] using h
    | inr b => cases b <;> have h := probes_added (fun _ => false) <;> cases h
  | inr a =>
    cases a with
    | none =>
      cases b with
      | inl e => have h := probes_added (fun _ => false); cases h
      | inr b => cases b with
        | none => rfl
        | some b => have h := probes_added (fun _ => false); cases h
    | some a =>
      cases b with
      | inl e => have h := probes_added (fun _ => false); cases h
      | inr b => cases b with
        | none => have h := probes_added (fun _ => false); cases h
        | some b =>
          have h := probes_added (fun x => decide (x = a))
          simp only [mapOutcomeX,Sum.inr.injEq,Option.some.injEq,decide_true] at h
          have eq : b = a := of_decide_eq_true h.symm
          rw [eq]

/-- Changing only the output map never changes whether an attempt retries. -/
theorem attempt_retry_independentX {C D P Q : Type} (s : CallInputs21 C D) (store : Store)
    (sigma : ↥(sourceShared35 s store) → State) (f : Publication → P) (g : Publication → Q)
    (k : Nat) (x : Slice38 s store) :
    retry31 (attemptF38 s store sigma f () k x) ↔ retry31 (attemptF38 s store sigma g () k x) := by
  unfold attemptF38 att31
  cases h : (iaOut38 s store sigma (rhoT38 s store (fun _ => x)) k
    (stAt38 s store (dig38 s store sigma) k)).outcome <;> simp [h,retry31]

#print axioms outcome_boolean_extX
#print axioms attempt_retry_independentX
end PTOP.ComposeReplayX
end
