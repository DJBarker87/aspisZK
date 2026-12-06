import ComposeReplayXvj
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

theorem abstract_terminalX {X Pi : Type} [Fintype X] [Nonempty X] [Fintype Pi]
    (fN gP : Nat → X → Outcome31 Pi) (good : X → Prop) (bad : (Fin 8 → X) → Prop)
    (v : Nat → Outcome31 Pi → ℚ) (eps : ℚ) (tag : Terminal21)
    (first_added : ∀ t : Fin 8 → X, ¬ bad t → fN 0 (t 0) = .inl tag)
    (public_first_added : ∀ x, gP 0 x = .inl tag)
    (split_added : SplitLaw good (gP 0) (v 0))
    (nonneg_added : ∀ k o, 0 ≤ v k o) (total_added : ∀ k, ∑ o, v k o ≤ 1)
    (pole_added : mass (uniform : X → ℚ) (fun x => ¬ good x) ≤ eps)
    (eps_nonneg_added : 0 ≤ eps) (observe : Observation31 Pi → Prop) :
    let baseline := mass (callLaw31 v retry31 8 0) (fun z => observe (modelOutput31 z))
    mass (uniform : (Fin 8 → X) → ℚ)
      (fun t => observe (modelOutput31 (call31 fN retry31 8 0 t)) ∧ ¬ bad t) ≤ baseline + CallLawPivot.K*eps ∧
    baseline ≤ mass (uniform : (Fin 8 → X) → ℚ)
      (fun t => observe (modelOutput31 (call31 fN retry31 8 0 t)) ∧ ¬ bad t) +
      mass (uniform : (Fin 8 → X) → ℚ) bad + CallLawPivot.K*eps := by
  intro baseline
  have near := near_env31V gP retry31 good v (.inl tag) (by simp [retry31]) public_first_added
    split_added nonneg_added total_added 7 (fun z => observe (modelOutput31 z))
  have hK : (CallLawPivot.K : ℚ) = 8 := by norm_num [CallLawPivot.K]
  have hu : ∀ t : Fin 8 → X, 0 ≤ (uniform : (Fin 8 → X) → ℚ) t := fun _ => uniform_nonneg _
  have hconstant : mass (uniform : (Fin 8 → X) → ℚ)
      (fun _ => observe (modelOutput31 (some (0, .inl tag) : CallLawPivot.Publication (Outcome31 Pi) 8))) =
      if observe (modelOutput31 (some (0, .inl tag) : CallLawPivot.Publication (Outcome31 Pi) 8)) then 1 else 0 := by
    rw [mass_uniform_average]
    split_ifs <;> simp [*, average_const]
  have hn := abs_le.mp near
  rw [← hconstant] at hn
  have hm := killed_pair44 (uniform : (Fin 8 → X) → ℚ) hu
    (fun t => modelOutput31 (call31 fN retry31 8 0 t))
    (fun _ => modelOutput31 (some (0, .inl tag) : CallLawPivot.Publication (Outcome31 Pi) 8)) bad
    (fun t hb => congrArg modelOutput31 (call_terminal31 fN 7 0 t tag (first_added t hb)))
    observe baseline (8*eps) (by linarith [hn.2]) (by linarith [hn.1])
  simpa only [hK] using hm

#print axioms abstract_terminalX
end PTOP.ComposeReplayX
end
