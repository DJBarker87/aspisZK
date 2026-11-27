import ComposeReadback50V
/- Pass 37: approx_model50 without validity at pole challenges.  NEW file, suffix V; no existing file edited. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeModelV
variable (pivot : Fin 10 → Bool)
open PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open PTOP.ComposeChallenge40P PTOP.ComposeStagedMatch41P PTOP.ComposeInstance42P PTOP.ComposeInstance43P
open PTOP.ComposeInstance44P PTOP.ComposeStop45P PTOP.ComposeStop46P PTOP.ComposeReadback47P PTOP.ComposeReadback49P PTOP.ComposeReadback49cP
open ComposeWidths35P ComposeSeparation34P ComposeFactor33P ComposeCollision30P
open ComposeMemo29P ComposeTerminal31P ComposeStaged32P ComposeObligations26P
open ComposeArithmetic22P ComposeArithmetic25P ComposeArithmetic27P ComposeSplit28P
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot SpecAttemptPivot FoldCoset
open ComposeArithmetic17P ComposeArithmetic18P ComposeArithmetic23P ComposeArithmetic24P LinkModel LinkModelPivot
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PVSim.Round23 PVSim.Round23.Provenance PVSim.ConsumerBridge
open PrivacyGame PrivacyGame.Chain TypedAssemblyPivot CausalWitness20P T1AssemblyPivot CallLawPivot
open PTOP.SpecAttempt (Public)
open PTOP.ComposeReadback50P PTOP.ComposeReadback50V PTOP.ComposeStopV PTOP.CallNearV PTOP.ComposeFinal52P PTOP.CallLaw31V PTOP.ComposeStaged32V PTOP.CausalWitness20V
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

section ModelV
open ComposeArithmetic24P ComposeArithmetic25P ComposeArithmetic27P

theorem approx_modelV {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (words : CanonicalWords18 base) (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E) (hpre : pre ∈ typedColumns base)
    {C D : Type} (s : CallInputs21 C D) (store : Store)
    (sigma : ↥(sourceShared35 s store) → State) {Pi : Type} [Fintype Pi]
    (publish0 : PVSim.Causal.Publication → Pi)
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
    (hmatch46 : ∀ t : Fin 8 → Slice38 s store, ¬ BadT38 s store sigma t → ∀ i : Fin 8,
      (∀ i' : Fin 8, i'.val < i.val → retry31 (attemptF38 s store sigma publish0 () i'.val (t i'))) →
      attemptF38 s store sigma publish0 () i.val (t i) =
        stagedInst50 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
          s store sigma publish0 i.val (t i))
    (observe : Observation31 Pi → Prop) :
    let baseline := mass (callLaw31 (fun j => attemptLaw32 pivot base (ConcreteSources.aSource base 10)
        (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
        (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
        (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
        (publish50 g rep ext s store publish0) (env42 s store sigma j) (gates42 s store) ())
        retry31 8 0) (fun z => observe (modelOutput31 z))
    mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
      (fun t => observe (modelOutput31 (stagedCall32 (attemptF38 s store sigma publish0) () CallLawPivot.K 0 t)) ∧
        ¬ BadT38 s store sigma t) ≤ baseline + CallLawPivot.K*eps ∧
    baseline ≤ mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
      (fun t => observe (modelOutput31 (stagedCall32 (attemptF38 s store sigma publish0) () CallLawPivot.K 0 t)) ∧
        ¬ BadT38 s store sigma t) +
      mass (uniform : (Fin 8 → Slice38 s store) → ℚ) (BadT38 s store sigma) + CallLawPivot.K*eps := by
  intro baseline
  by_cases hent : EntersMaterial44 s store
  · have hbal := joint42_balanced44 pivot s store g base words layout tower hprecheck hent
    refine approx_coreV pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
      s store sigma publish0 eps ?_ bound hmatch46 observe
    intro j
    exact law32_split pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
      (publish50 g rep ext s store publish0) (fun tc => ¬ poleV s store rep pre index variant tc)
      (env42 s store sigma j) (gates42 s store) ()
      (W42 pivot g rep ext pre index variant queryPoint foldPoint s store)
      (hW42 pivot g base rep ext pre index variant queryPoint foldPoint s store hpre)
      (fun tc hc r o => staged_pt32V pivot base (ConcreteSources.aSource base 10)
        (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
        (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
        (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
        (publish50 g rep ext s store publish0) (fun tc => ¬ poleV s store rep pre index variant tc)
        aTyped degree hbal (env42 s store sigma j) (gates42 s store) ()
        (W42 pivot g rep ext pre index variant queryPoint foldPoint s store)
        (hW42 pivot g base rep ext pre index variant queryPoint foldPoint s store hpre) valid tc hc r o)
  · have hmatch : ∀ t : Fin 8 → Slice38 s store, ¬ BadT38 s store sigma t →
        call31 (attemptF38 s store sigma publish0 ()) retry31 8 0 t =
        call31 (fun j => stagedInst50 pivot g base words rep ext layout tower pre index variant terminal queryPoint
          foldPoint hpre s store sigma publish0 j) retry31 8 0 t := by
      intro t nb
      apply call_congr_reach43 _ _ retry31 8 0 t
      intro i hi hpr
      have := hmatch46 t nb ⟨i, hi⟩ (fun i' hi' => by
        have := hpr i'.val hi'
        simpa only [Nat.zero_add] using this)
      simpa only [Nat.zero_add] using this
    refine approx_tail50 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
      s store sigma publish0 eps ?_ hmatch observe
    cases hv : environment31 (s.data 0).coins (s.data 0).available store with
    | none => exact absurd hv hent
    | some tag =>
      have heps : 0 ≤ eps := by
        have h0 := bound 0
        have hz : 0 ≤ mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
            (fun t => ¬ BadT38 s store sigma t ∧ ExecStopV s store sigma publish0 rep pre index variant 0 t) :=
          mass_nonneg _ (fun _ => by unfold uniform; positivity) _
        linarith
      have he0 : (env42 s store sigma 0).prelude () = some tag := by rw [env0_50]; exact hv
      have hcst := call_env_const50 pivot g base words rep ext layout tower pre index variant terminal queryPoint
        foldPoint hpre s store sigma publish0 tag hv
      let gP : Nat → Slice38 s store → Outcome31 Pi := fun j =>
        publicStagedAttempt32 pivot base (ConcreteSources.aSource base 10)
          (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
          (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
          (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
          (publish50 g rep ext s store publish0) (env42 s store sigma j) (gates42 s store) ()
          (W42 pivot g rep ext pre index variant queryPoint foldPoint s store)
          (hW42 pivot g base rep ext pre index variant queryPoint foldPoint s store hpre)
      let v : Nat → Outcome31 Pi → ℚ := fun j => attemptLaw32 pivot base (ConcreteSources.aSource base 10)
          (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
          (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
          (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
          (publish50 g rep ext s store publish0) (env42 s store sigma j) (gates42 s store) ()
      have hg0 : ∀ x : Slice38 s store, gP 0 x = Sum.inl tag := by
        intro x
        show publicStagedAttempt32 pivot base (ConcreteSources.aSource base 10)
          (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
          (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
          (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
          (publish50 g rep ext s store publish0) (env42 s store sigma 0) (gates42 s store) ()
          (W42 pivot g rep ext pre index variant queryPoint foldPoint s store)
          (hW42 pivot g base rep ext pre index variant queryPoint foldPoint s store hpre) x = Sum.inl tag
        simp [publicStagedAttempt32, render32, he0]
      have hs0 : SplitLaw (fun x : Slice38 s store => ¬ poleV s store rep pre index variant x.1) (gP 0) (v 0) :=
        law32_split pivot base (ConcreteSources.aSource base 10)
          (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
          (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
          (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
          (publish50 g rep ext s store publish0) (fun tc => ¬ poleV s store rep pre index variant tc)
          (env42 s store sigma 0) (gates42 s store) ()
          (W42 pivot g rep ext pre index variant queryPoint foldPoint s store)
          (hW42 pivot g base rep ext pre index variant queryPoint foldPoint s store hpre)
          (fun tc hc r o => staged_pt_env32V pivot base (ConcreteSources.aSource base 10)
            (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
            (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
            (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
            (publish50 g rep ext s store publish0) (fun tc => ¬ poleV s store rep pre index variant tc)
            aTyped degree (env42 s store sigma 0) (gates42 s store) () tag he0
            (W42 pivot g rep ext pre index variant queryPoint foldPoint s store)
            (hW42 pivot g base rep ext pre index variant queryPoint foldPoint s store hpre) valid tc hc r o)
      have hv0 : ∀ k o, 0 ≤ v k o := fun k o => attemptLaw32_nonneg pivot base (ConcreteSources.aSource base 10)
        (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
        (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
        (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
        (publish50 g rep ext s store publish0) (env42 s store sigma k) (gates42 s store) () o
      have hv1 : ∀ k, ∑ o, v k o ≤ 1 := fun k => attemptLaw32_sum_le pivot base (ConcreteSources.aSource base 10)
        (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
        (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
        (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
        (publish50 g rep ext s store publish0) (env42 s store sigma k) (gates42 s store) ()
      intro e'
      have hLHS : mass (push (uniform : (Fin 8 → Slice38 s store) → ℚ)
          (instCall50 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
            s store sigma publish0)) e' = if e' (some (0, Sum.inl tag)) then 1 else 0 := by
        rw [push_event, mass_uniform_average]
        by_cases he : e' (some (0, Sum.inl tag))
        · simp [hcst, he, average_const]
        · simp [hcst, he, average_const]
      have hn := near_env31V gP retry31 (fun x : Slice38 s store => ¬ poleV s store rep pre index variant x.1) v
        (Sum.inl tag) (by simp [retry31]) hg0 hs0 hv0 hv1 7 e'
      have hmeq : mass (uniform : Slice38 s store → ℚ) (fun x => ¬ ¬ poleV s store rep pre index variant x.1) =
          mass (uniform : Slice38 s store → ℚ) (fun x => poleV s store rep pre index variant x.1) := by
        simp only [not_not]
      rw [hmeq] at hn
      rw [hLHS]
      show |(if e' (some (0, Sum.inl tag)) then (1:ℚ) else 0) - mass (callLaw31 v retry31 (7+1) 0) e'| ≤ ((8:Nat):ℚ) * eps
      refine hn.trans ?_
      push_cast
      linarith

#print axioms approx_modelV

end ModelV

end PTOP.ComposeModelV
end
