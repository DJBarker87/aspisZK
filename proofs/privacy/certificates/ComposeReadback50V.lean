import ComposeReadback50eP
import ComposeStopV
import CallNearV
/- Pass 37: consumer statements of the composition without validity at pole challenges.  NEW file, suffix V; no existing file edited. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeReadback50V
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
open PTOP.ComposeReadback50P PTOP.ComposeStopV PTOP.CallNearV PTOP.ComposeFinal52P PTOP.CallLaw31V PTOP.ComposeStaged32V PTOP.CausalWitness20V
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

section Consumer50V
open ComposeArithmetic24P ComposeArithmetic25P ComposeArithmetic27P

/-- approx_core50 with the exact public-law identity (which needed valid20 at every challenge) replaced by the split law
`hsplit`, and the executed stop event enlarged by the pole event (ExecStopV).  Same conclusion, same eps. -/
theorem approx_coreV {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (words : CanonicalWords18 base) (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E) (hpre : pre ∈ typedColumns base)
    {C D : Type} (s : CallInputs21 C D) (store : Store)
    (sigma : ↥(sourceShared35 s store) → State) {Pi : Type} [Fintype Pi]
    (publish0 : PVSim.Causal.Publication → Pi)
    (eps : ℚ)
    (hsplit : ∀ j : Nat, SplitLaw (fun x : Slice38 s store => ¬ poleV s store rep pre index variant x.1)
      (publicStagedAttempt32 pivot base (ConcreteSources.aSource base 10)
        (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
        (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
        (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
        (publish50 g rep ext s store publish0) (env42 s store sigma j) (gates42 s store) ()
        (W42 pivot g rep ext pre index variant queryPoint foldPoint s store)
        (hW42 pivot g base rep ext pre index variant queryPoint foldPoint s store hpre))
      (attemptLaw32 pivot base (ConcreteSources.aSource base 10)
        (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
        (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
        (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
        (publish50 g rep ext s store publish0) (env42 s store sigma j) (gates42 s store) ()))
    (bound : StopBoundExecV s store sigma publish0 rep pre index variant eps)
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
  let f : Nat → Slice38 s store → Outcome31 Pi := fun j =>
    stagedInst50 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
      s store sigma publish0 j
  let gP : Nat → Slice38 s store → Outcome31 Pi := fun j =>
    publicStagedAttempt32 pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
      (publish50 g rep ext s store publish0) (env42 s store sigma j) (gates42 s store) ()
      (W42 pivot g rep ext pre index variant queryPoint foldPoint s store)
      (hW42 pivot g base rep ext pre index variant queryPoint foldPoint s store hpre)
  let fN : Nat → Slice38 s store → Outcome31 Pi := fun j => attemptF38 s store sigma publish0 () j
  let v : Nat → Outcome31 Pi → ℚ := fun j => attemptLaw32 pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
      (publish50 g rep ext s store publish0) (env42 s store sigma j) (gates42 s store) ()
  let good : Slice38 s store → Prop := fun x => ¬ poleV s store rep pre index variant x.1
  have hw : ∀ t, 0 ≤ (uniform : (Fin 8 → Slice38 s store) → ℚ) t := fun _ => by unfold uniform; positivity
  have hK : (CallLawPivot.K : ℚ) = 8 := by norm_num [CallLawPivot.K]
  -- (A) retries transfer from the staged attempts to the native ones, off BadT38
  have trans : ∀ t : Fin 8 → Slice38 s store, ¬ BadT38 s store sigma t → ∀ i : Nat, ∀ hi8 : i ≤ 8,
      (∀ i' (hi' : i' < i), retry31 (f i' (t ⟨i', by omega⟩))) →
      ∀ i' (hi' : i' < i), retry31 (fN i' (t ⟨i', by omega⟩)) := by
    intro t nb i
    induction i with
    | zero => intro _ _ i' hi'; omega
    | succ i ih =>
      intro hi8 hpr i' hi'
      have ih' := ih (by omega) (fun i' hi' => hpr i' (by omega))
      have heq : fN i (t ⟨i, by omega⟩) = f i (t ⟨i, by omega⟩) :=
        hmatch46 t nb ⟨i, by omega⟩ (fun i'' hi'' => ih' i''.val hi'')
      by_cases h : i' = i
      · subst h
        exact Eq.mpr (congrArg retry31 heq) (hpr i' (by omega))
      · exact ih' i' (by omega)
  -- (B) native call = staged call off BadT38
  have hnat : ∀ t : Fin 8 → Slice38 s store, ¬ BadT38 s store sigma t →
      call31 fN retry31 8 0 t = call31 f retry31 8 0 t := by
    intro t nb
    apply call_congr_reach43 fN f retry31 8 0 t
    intro i hi hpr
    have := hmatch46 t nb ⟨i, hi⟩ (fun i' hi' => by
      have := hpr i'.val hi'
      simpa only [Nat.zero_add] using this)
    simpa only [Nat.zero_add] using this
  -- (C) staged call = public call off BadT38 and off the enlarged executed stop event
  have hpub : ∀ t : Fin 8 → Slice38 s store, ¬ BadT38 s store sigma t →
      (¬ ∃ j : Fin 8, ExecStopV s store sigma publish0 rep pre index variant j t) →
      call31 f retry31 8 0 t = call31 gP retry31 8 0 t := by
    intro t nb nE
    apply call_congr_reach43 f gP retry31 8 0 t
    intro i hi hpr
    have hpr' : ∀ i' (hi' : i' < i), retry31 (f i' (t ⟨i', by omega⟩)) := fun i' hi' => by
      have := hpr i' hi'
      simpa only [Nat.zero_add] using this
    have hn := trans t nb i (by omega) hpr'
    have hnot : ¬ StopCut43 s store sigma i (t ⟨i, hi⟩) := fun hs =>
      nE ⟨⟨i, hi⟩, fun i2 hi2 => hn i2.val hi2, Or.inl hs⟩
    have := staged_off_stop50 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
      s store sigma publish0 i (t ⟨i, hi⟩) hnot
    simpa only [Nat.zero_add] using this
  have hEq : ∀ t : Fin 8 → Slice38 s store, ¬ BadT38 s store sigma t →
      (¬ ∃ j : Fin 8, ExecStopV s store sigma publish0 rep pre index variant j t) →
      call31 fN retry31 8 0 t = call31 gP retry31 8 0 t := fun t nb nE =>
    (hnat t nb).trans (hpub t nb nE)
  -- (E) the enlarged executed stop event off BadT38 has mass at most 8 eps
  have hE : mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
      (fun t => ¬ BadT38 s store sigma t ∧ ∃ j : Fin 8, ExecStopV s store sigma publish0 rep pre index variant j t) ≤ 8 * eps := by
    calc _ ≤ mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
          (fun t => ∃ j : Fin 8, ¬ BadT38 s store sigma t ∧ ExecStopV s store sigma publish0 rep pre index variant j t) :=
          mass_mono _ hw (fun t ht => by obtain ⟨hb, j, hj⟩ := ht; exact ⟨j, hb, hj⟩)
      _ ≤ ∑ j : Fin 8, mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
          (fun t => ¬ BadT38 s store sigma t ∧ ExecStopV s store sigma publish0 rep pre index variant j t) :=
          mass_exists_le _ hw _
      _ ≤ ∑ _j : Fin 8, eps := Finset.sum_le_sum (fun j _ => bound j)
      _ = 8 * eps := by simp
  have hN : ∀ t, modelOutput31 (stagedCall32 (attemptF38 s store sigma publish0) () CallLawPivot.K 0 t) =
      modelOutput31 (call31 fN retry31 8 0 t) := fun t => rfl
  -- (K1) off BadT38, an executed not-good attempt of the public call forces an enlarged executed stop
  have K1 : ∀ t : Fin 8 → Slice38 s store, ¬ BadT38 s store sigma t →
      ¬ GE gP retry31 good 8 0 t → ∃ j : Fin 8, ExecStopV s store sigma publish0 rep pre index variant j t := by
    intro t nb hnGE
    unfold GE at hnGE
    push_neg at hnGE
    obtain ⟨i, hpre', hbad⟩ := hnGE
    have hpole : poleV s store rep pre index variant (t i).1 := by
      by_contra hc
      exact hbad hc
    by_contra h
    push_neg at h
    have key : ∀ m : ℕ, m ≤ i.val → ∀ i' : Fin 8, i'.val < m → retry31 (f i'.val (t i')) := by
      intro m
      induction m with
      | zero => intro _ i' hi'; exact absurd hi' (Nat.not_lt_zero _)
      | succ m ih =>
        intro hm i' hi'
        have ih' := ih (by omega)
        by_cases hlt : i'.val < m
        · exact ih' i' hlt
        · have him : i'.val = m := by omega
          have hm8 : m < 8 := by omega
          have hn := trans t nb m (by omega) (fun i2 hi2 => ih' ⟨i2, by omega⟩ hi2)
          have hnot : ¬ (StopCut43 s store sigma m (t ⟨m, hm8⟩) ∨ poleV s store rep pre index variant (t ⟨m, hm8⟩).1) :=
            fun hs => h ⟨m, hm8⟩ ⟨fun i2 hi2 => hn i2.val hi2, hs⟩
          have hoff := staged_off_stop50 pivot g base words rep ext layout tower pre index variant terminal queryPoint
            foldPoint hpre s store sigma publish0 m (t ⟨m, hm8⟩) (fun hsc => hnot (Or.inl hsc))
          have hr := hpre' ⟨m, hm8⟩ (by simp only; omega)
          have hr' : retry31 (gP m (t ⟨m, hm8⟩)) := by simpa only [Nat.zero_add] using hr
          have hfi : i' = ⟨m, hm8⟩ := Fin.ext him
          subst hfi
          show retry31 (stagedInst50 pivot g base words rep ext layout tower pre index variant terminal queryPoint
            foldPoint hpre s store sigma publish0 m (t ⟨m, hm8⟩))
          rw [hoff]
          exact hr'
    have hn := trans t nb i.val (by omega) (fun i2 hi2 => key i.val le_rfl ⟨i2, by have := i.isLt; omega⟩ hi2)
    exact h i ⟨fun i2 hi2 => hn i2.val hi2, Or.inr hpole⟩
  have hsp : ∀ k, SplitLaw good (gP k) (v k) := hsplit
  have hM : mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
      (fun t => GE gP retry31 good 8 0 t ∧ observe (modelOutput31 (call31 gP retry31 8 0 t))) ≤ baseline :=
    call_mass_ge31V gP retry31 good v hsp 8 0 (fun z => observe (modelOutput31 z))
  have hU : baseline ≤ mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
      (fun t => ¬ GE gP retry31 good 8 0 t ∨ observe (modelOutput31 (call31 gP retry31 8 0 t))) :=
    call_mass_le31V gP retry31 good v hsp 8 0 (fun z => observe (modelOutput31 z))
  rw [hK]
  constructor
  · calc _ ≤ mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
          (fun t => (GE gP retry31 good 8 0 t ∧ observe (modelOutput31 (call31 gP retry31 8 0 t))) ∨
            (¬ BadT38 s store sigma t ∧ ∃ j : Fin 8, ExecStopV s store sigma publish0 rep pre index variant j t)) := by
          refine mass_mono _ hw (fun t ht => ?_)
          by_cases hE' : ∃ j : Fin 8, ExecStopV s store sigma publish0 rep pre index variant j t
          · exact Or.inr ⟨ht.2, hE'⟩
          · left
            have hEq' := hEq t ht.2 hE'
            have hobs : observe (modelOutput31 (call31 gP retry31 8 0 t)) := by
              have h1 := ht.1
              rw [hN t, hEq'] at h1
              exact h1
            refine ⟨?_, hobs⟩
            by_contra hnGE
            exact hE' (K1 t ht.2 hnGE)
      _ ≤ _ + _ := mass_union _ hw _ _
      _ ≤ _ := by linarith
  · refine hU.trans ?_
    have h2 : mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
        (fun t => ¬ GE gP retry31 good 8 0 t ∨ observe (modelOutput31 (call31 gP retry31 8 0 t))) ≤
        mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
          (fun t => (observe (modelOutput31 (stagedCall32 (attemptF38 s store sigma publish0) () CallLawPivot.K 0 t)) ∧
            ¬ BadT38 s store sigma t) ∨ BadT38 s store sigma t ∨
            (¬ BadT38 s store sigma t ∧ ∃ j : Fin 8, ExecStopV s store sigma publish0 rep pre index variant j t)) := by
      refine mass_mono _ hw (fun t ht => ?_)
      by_cases hb : BadT38 s store sigma t
      · exact Or.inr (Or.inl hb)
      · by_cases hE' : ∃ j : Fin 8, ExecStopV s store sigma publish0 rep pre index variant j t
        · exact Or.inr (Or.inr ⟨hb, hE'⟩)
        · left
          refine ⟨?_, hb⟩
          have hEq' := hEq t hb hE'
          have hobs : observe (modelOutput31 (call31 gP retry31 8 0 t)) := by
            rcases ht with hng | hob
            · exact absurd (K1 t hb hng) hE'
            · exact hob
          rw [hN t, hEq']
          exact hobs
    have h3 := mass_union (uniform : (Fin 8 → Slice38 s store) → ℚ) hw
      (fun t => observe (modelOutput31 (stagedCall32 (attemptF38 s store sigma publish0) () CallLawPivot.K 0 t)) ∧
        ¬ BadT38 s store sigma t)
      (fun t => BadT38 s store sigma t ∨
        (¬ BadT38 s store sigma t ∧ ∃ j : Fin 8, ExecStopV s store sigma publish0 rep pre index variant j t))
    have h4 := mass_union (uniform : (Fin 8 → Slice38 s store) → ℚ) hw
      (fun t => BadT38 s store sigma t)
      (fun t => ¬ BadT38 s store sigma t ∧ ∃ j : Fin 8, ExecStopV s store sigma publish0 rep pre index variant j t)
    linarith

#print axioms approx_coreV

end Consumer50V

end PTOP.ComposeReadback50V
end
