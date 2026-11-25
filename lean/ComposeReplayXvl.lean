import ComposeReplayXvk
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

theorem finite_modelX {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (words : CanonicalWords18 base) (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E) (hpre : pre ∈ typedColumns base)
    {C D : Type} (s : CallInputs21 C D) (store : Store)
    (sigma : ↥(sourceShared35 s store) → State) {Pi : Type} [Fintype Pi]
    (publish0 : PVSim.Causal.Publication → Pi) (pv : State)
    (aTyped : ∀ a, ConcreteSources.aSource base 10 a ∈ typedColumns base)
    (degree : ∀ c, specPassT pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g rep ext queryPoint foldPoint s store c)
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) →
      terminalDegree terminal (issued42 g rep ext queryPoint foldPoint s store c))
    (hprecheck : publicPrecheck21 s = true)
    (eps : ℚ)
    -- ADDED (replaces valid20): validity only at the challenges whose decoded early challenges are not a helper pole
    (valid : validClear pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g rep ext queryPoint foldPoint s store)
      (fun tc => ¬ poleV s store rep pre index variant tc)
      (W42 pivot g rep ext pre index variant queryPoint foldPoint s store))
    (bound : StopBoundExecV s store sigma publish0 rep pre index variant eps)
    (hpole : mass (uniform : Slice38 s store → ℚ) (fun x => poleV s store rep pre index variant x.1) ≤ eps)
    (hmatch_added : ∀ t : Fin 8 → Slice38 s store, ¬ BadT38 s store sigma t → ∀ i : Fin 8,
      (∀ i' : Fin 8, i'.val < i.val → retry31 (finiteAttemptX g rep ext s store sigma publish0 pv i'.val (t i'))) →
      finiteAttemptX g rep ext s store sigma publish0 pv i.val (t i) =
        finiteStageX pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
          s store sigma publish0 pv i.val (t i))
    (observe : Observation31 (ReplayImageX g rep ext s store publish0 pv) → Prop) :
    let v := fun j => attemptLaw32 pivot base (ConcreteSources.aSource base 10)
        (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
        (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
        (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
        (finitePublishX g rep ext s store publish0 pv j) (env42 s store sigma j) (gates42 s store) ()
    let baseline := mass (callLaw31 v retry31 8 0) (fun z => observe (modelOutput31 z))
    mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
      (fun t => observe (modelOutput31 (call31 (finiteAttemptX g rep ext s store sigma publish0 pv) retry31 8 0 t)) ∧
        ¬ BadT38 s store sigma t) ≤ baseline + CallLawPivot.K*eps ∧
    baseline ≤ mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
      (fun t => observe (modelOutput31 (call31 (finiteAttemptX g rep ext s store sigma publish0 pv) retry31 8 0 t)) ∧
        ¬ BadT38 s store sigma t) + mass (uniform : (Fin 8 → Slice38 s store) → ℚ) (BadT38 s store sigma) + CallLawPivot.K*eps := by
  intro v baseline
  by_cases hent : EntersMaterial44 s store
  · exact finite_model_enterX pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
      s store sigma publish0 pv aTyped degree hprecheck eps valid bound hpole hent hmatch_added observe
  · cases hv : environment31 (s.data 0).coins (s.data 0).available store with
    | none => exact absurd hv hent
    | some tag =>
    have he0 : (env42 s store sigma 0).prelude () = some tag := by rw [PTOP.ComposeReadback50P.env0_50]; exact hv
    have first : ∀ t : Fin 8 → Slice38 s store, ¬ BadT38 s store sigma t →
        finiteAttemptX g rep ext s store sigma publish0 pv 0 (t 0) = .inl tag := by
      intro t hb
      have hm := hmatch_added t hb 0 (fun i hi => by omega)
      have hm' : finiteAttemptX g rep ext s store sigma publish0 pv 0 (t 0) =
          finiteStageX pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
            s store sigma publish0 pv 0 (t 0) := by simpa using hm
      rw [hm', finiteStage_eqX]
      simp only [stagedAttempt32, he0, Option.elim_some]
    have pubfirst : ∀ x : Slice38 s store,
        finitePublicX pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
          s store sigma publish0 pv 0 x = .inl tag := by
      intro x
      simp [finitePublicX, publicStagedAttempt32, render32, he0]
    have hs0 : SplitLaw (fun x : Slice38 s store => ¬ poleV s store rep pre index variant x.1) (finitePublicX pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre s store sigma publish0 pv 0) (v 0) :=
        law32_split pivot base (ConcreteSources.aSource base 10)
          (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
          (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
          (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
          (finitePublishX g rep ext s store publish0 pv 0) (fun tc => ¬ poleV s store rep pre index variant tc)
          (env42 s store sigma 0) (gates42 s store) ()
          (W42 pivot g rep ext pre index variant queryPoint foldPoint s store)
          (hW42 pivot g base rep ext pre index variant queryPoint foldPoint s store hpre)
          (fun tc hc r o => staged_pt_env32V pivot base (ConcreteSources.aSource base 10)
            (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
            (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
            (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
            (finitePublishX g rep ext s store publish0 pv 0) (fun tc => ¬ poleV s store rep pre index variant tc)
            aTyped degree (env42 s store sigma 0) (gates42 s store) () tag he0
            (W42 pivot g rep ext pre index variant queryPoint foldPoint s store)
            (hW42 pivot g base rep ext pre index variant queryPoint foldPoint s store hpre) valid tc hc r o)
    have hv0 : ∀ k o, 0 ≤ v k o := fun k o => attemptLaw32_nonneg pivot base (ConcreteSources.aSource base 10)
        (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
        (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
        (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
        (finitePublishX g rep ext s store publish0 pv k) (env42 s store sigma k) (gates42 s store) () o
    have hv1 : ∀ k, ∑ o, v k o ≤ 1 := fun k => attemptLaw32_sum_le pivot base (ConcreteSources.aSource base 10)
        (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
        (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
        (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
        (finitePublishX g rep ext s store publish0 pv k) (env42 s store sigma k) (gates42 s store) ()
    have heps : 0 ≤ eps := by
      have h0 := bound 0
      have hz : 0 ≤ mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
          (fun t => ¬ BadT38 s store sigma t ∧ ExecStopV s store sigma publish0 rep pre index variant 0 t) :=
        mass_nonneg _ (fun _ => by unfold uniform; positivity) _
      linarith
    apply abstract_terminalX (finiteAttemptX g rep ext s store sigma publish0 pv)
      (finitePublicX pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre s store sigma publish0 pv)
      (fun x => ¬ poleV s store rep pre index variant x.1) (BadT38 s store sigma) v eps tag
      first pubfirst hs0 hv0 hv1 ?_ heps observe
    simpa only [not_not] using hpole

#print axioms finite_modelX
end PTOP.ComposeReplayX
end
