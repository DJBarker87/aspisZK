import AspisPrivacyCertificate57cP
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate57d.lean (sha256 1984382d0de9a500): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Certificate pass 10, part d (suffix 57): the transfer of the game's fresh reads to the labelled log of the guarded call. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate57dP
variable (pivot : Fin 10 → Bool)
open PTOP.AspisPrivacyInstance48P PTOP.ComposeFactor39P PTOP.ComposeCollision30P PTOP.ComposeTerminal31P
open PTOP.AspisPrivacyCertificate48P PTOP.AspisPrivacyCertificate39P PTOP.AspisPrivacyCertificate49P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate51P
open PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56dP PTOP.AspisPrivacyCertificate56eP
open PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57bP PTOP.AspisPrivacyCertificate57cP ComposeArithmetic25P
open PTOP.AspisPrivacyCertificate56iP PTOP.AspisPrivacyCertificate56jP
open PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot CausalWitness20P LinkModel LinkModelPivot SpecAttemptPivot
open PTOP.LateRows hiding Endpoints Full Late Originals RepeatEquations Tail URecord aProject bProject balance_a balance_b baseOriginalBatch basePreparedParts baseSevenPrepared batch_functional batch_functional_lift batched batchedLift chartP circleL coefficient columnDot columnDotLift columnRecord column_complete complete_record earlyP endpoints equation_pack extraCoefficients extractU extract_full extract_inject fibreL fibre_lift foldResidual foldResidual_apply fullE fullL fullM fullN fullOffset fullRecord fullRhs fullU fullVP full_complete full_end_count full_end_support full_split functional_expansion functionals hom_two inactiveP injectLane injectU lateMap liftVec lineBasis_lift opened_compensation original_batch originals own_u_zero preparedParts queryOriginals queryOriginals_repeated rawVector raw_mle repeatV repeat_record restV restrict_inject row28_lift row28_zero seven_prepared slotsMap sourceColumns source_u source_value specified_slots transport_equation
open PTOP.SpecAttempt hiding Output V boundaryValid geo law mem_support obs pubLaw pubLaw_none publish sE sL sM sN sOffset sRhs sU sVP specPass specPass_public specValid spec_complete spec_count spec_field_privacy spec_public_sampler support terminalDegree uniform_support value weights
open ComposeWidths35P ComposeSeparation34P ComposeFactor33P ComposeCollision30P
open ComposeMemo29P ComposeTerminal31P ComposeStaged32P ComposeObligations26P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.Round23.Provenance
open PrivacyGame PrivacyGame.Chain
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false





section Transfer
variable {C0 D0 : Type} (s0 : CallInputs21 C0 D0) (store : Store)

/-- Every non-shared read of the game's fresh run of the real call is the encoding of a (non-statement) read of the
labelled log of the guarded call, run with the hash `sourceHash35` of the same tape and shared answer. -/
theorem fresh_reads_labelled57 {Pi : Type} (publish : CallResult21 → Pi) (pc : PC50)
    (h : ↥(AD57 s0 store) → State) (u : Fin 28427056 → State) (a : ↥(AD57 s0 store))
    (ha : a ∈ (fresh (S57 s0 store) (gameTree57 s0 store publish pc) (fun _ => none) u
      (sharedContext (S57 s0 store) h)).reads) :
    ∃ e ∈ (eval (nativeLabelHash36s (sourceHash35 (withCoins50 s0 pc) store ⟨store, .exhausted, []⟩ u
        (fun _ => h (anchor57 s0 store)))) (guarded33 (withCoins50 s0 pc) store)).1,
      e.1.2 = a.val ∧ e.1.2 ≠ s0.publicInput.pubBytes := by
  have f1 : fresh (S57 s0 store) (gameTree57 s0 store publish pc) (fun _ => none) u
      (sharedContext (S57 s0 store) h) =
      tapeEval29 (S57 s0 store) (enc57 s0 store) publish (publish ⟨store, .exhausted, []⟩) 28427056
        (honestCallGuarded21 (withCoins50 s0 pc) store) (fun _ => none) u (sharedContext (S57 s0 store) h) :=
    toTree_fresh29 _ _ _ _ _ _ _ _ _
  rw [f1] at ha
  have ha' : a ∈ (tapeEval29 (S57 s0 store) (enc57 s0 store) id (⟨store, .exhausted, []⟩ : CallResult21) 28427056
      (honestCallGuarded21 (withCoins50 s0 pc) store) (fun _ => none) u (sharedContext (S57 s0 store) h)).reads := by
    rw [← (tapeEval_obs57 (S57 s0 store) (enc57 s0 store) publish (publish ⟨store, .exhausted, []⟩)
      id (⟨store, .exhausted, []⟩ : CallResult21) 28427056 (honestCallGuarded21 (withCoins50 s0 pc) store)
      (fun _ => none) u (sharedContext (S57 s0 store) h)).2]
    exact ha
  have notS : a ∉ S57 s0 store :=
    tapeEval_reads_notS57 _ _ _ _ 28427056 _ _ _ _ a ha'
  -- the consistent oracle of the game side
  let s := withCoins50 s0 pc
  let H57 := firstTouchHash29 (S57 s0 store) (enc57 s0 store) 28427056 (honestCallGuarded21 s store)
    (⟨store, .exhausted, []⟩ : CallResult21) u (sharedContext (S57 s0 store) h)
  have props := firstTouch_props57 (S57 s0 store) (enc57 s0 store) 28427056 (honestCallGuarded21 s store)
    (⟨store, .exhausted, []⟩ : CallResult21) u (sharedContext (S57 s0 store) h)
  have bound : (eval (fun b => H57 (enc57 s0 store b)) (honestCallGuarded21 s store)).1.length ≤ 28427056 :=
    (read_counts21 (fun b => H57 (enc57 s0 store b)) s store).2
  obtain ⟨q, hq, hqa⟩ := tapeEval_reads57 (S57 s0 store) (enc57 s0 store) (⟨store, .exhausted, []⟩ : CallResult21)
    28427056 (honestCallGuarded21 s store) (fun _ => none) u (sharedContext (S57 s0 store) h) H57
    (by intro x _ y hy; cases hy) props.1 props.2 bound a ha'
  let D := sourceAddresses35 s store
  let e2 : Bytes → ↥D := ComposeP.recode D (sourceAnchor35 s store)
  let cutR : CallResult21 := ⟨store, .exhausted, []⟩
  let sigS : ↥(sourceShared35 s store) → State := fun _ => h (anchor57 s0 store)
  have hDsub : D ⊆ AD57 s0 store := sourceAddresses_sub57 s0 store pc
  have memD : ∀ q' ∈ (eval (fun b => H57 (enc57 s0 store b)) (honestCallGuarded21 s store)).1, q'.1 ∈ D := by
    intro q' hq'
    have := eval_reads_addresses57 (fun b => H57 (enc57 s0 store b)) 28427056 (honestCallGuarded21 s store)
      bound q' hq'
    simp only [D, sourceAddresses35, Finset.mem_insert]
    exact Or.inr this
  have inj1 : ∀ b ∈ D, ∀ b' ∈ D, enc57 s0 store b = enc57 s0 store b' → b = b' := by
    intro b hb b' hb' he
    have := congrArg Subtype.val he
    rwa [enc57_val s0 store b (hDsub hb), enc57_val s0 store b' (hDsub hb')] at this
  have inj2 : ∀ b ∈ D, ∀ b' ∈ D, e2 b = e2 b' → b = b' := by
    intro b hb b' hb' he
    have := congrArg Subtype.val he
    rwa [recode_val57 D _ b hb, recode_val57 D _ b' hb'] at this
  have mem1 : ∀ b ∈ D, (enc57 s0 store b ∈ S57 s0 store ↔ b = s0.publicInput.pubBytes) :=
    fun b hb => enc57_mem_S s0 store b (hDsub hb)
  have mem2 : ∀ b ∈ D, (e2 b ∈ sourceShared35 s store ↔ b = s0.publicInput.pubBytes) := by
    intro b hb
    unfold sourceShared35
    rw [Finset.mem_singleton, Subtype.ext_iff, recode_val57 D _ b hb]
    rfl
  have sig : ∀ b ∈ D, ∀ (h1 : enc57 s0 store b ∈ S57 s0 store) (h2 : e2 b ∈ sourceShared35 s store),
      sharedContext (S57 s0 store) h ⟨enc57 s0 store b, h1⟩ = sigS ⟨e2 b, h2⟩ := by
    intro b hb h1 h2
    have e1 : enc57 s0 store b = anchor57 s0 store := by
      unfold S57 at h1
      exact Finset.mem_singleton.mp h1
    show h (enc57 s0 store b) = h (anchor57 s0 store)
    rw [e1]
  have cacheEq := tapeEval_couple57 (S57 s0 store) (sourceShared35 s store) (enc57 s0 store) e2 D
    s0.publicInput.pubBytes cutR cutR inj1 inj2 mem1 mem2 (sharedContext (S57 s0 store) h) sigS sig
    28427056 (honestCallGuarded21 s store) (fun _ => none) (fun _ => none) u (source_cover35 s store)
    (fun _ _ => rfl)
  have agree : ∀ q' ∈ (eval (fun b => H57 (enc57 s0 store b)) (honestCallGuarded21 s store)).1,
      H57 (enc57 s0 store q'.1) = sourceHash35 s store cutR u sigS q'.1 := by
    intro q' hq'
    have hb := memD q' hq'
    show H57 (enc57 s0 store q'.1) = firstTouchHash29 (sourceShared35 s store) e2 28427056
      (honestCallGuarded21 s store) cutR u sigS (e2 q'.1)
    simp only [H57, firstTouchHash29, PrivacyGame.Chain.complete]
    rw [cacheEq q'.1 hb]
    congr 1
    by_cases hp : q'.1 = s0.publicInput.pubBytes
    · have h1 := (mem1 q'.1 hb).2 hp
      have h2 := (mem2 q'.1 hb).2 hp
      rw [dif_pos h1, dif_pos h2]
      exact sig q'.1 hb h1 h2
    · have h1 : ¬ enc57 s0 store q'.1 ∈ S57 s0 store := fun x => hp ((mem1 q'.1 hb).1 x)
      have h2 : ¬ e2 q'.1 ∈ sourceShared35 s store := fun x => hp ((mem2 q'.1 hb).1 x)
      rw [dif_neg h1, dif_neg h2]
  have hEq := eval_congr57 (fun b => H57 (enc57 s0 store b)) (sourceHash35 s store cutR u sigS)
    (honestCallGuarded21 s store) agree
  have hq2 : q ∈ (eval (sourceHash35 s store cutR u sigS) (honestCallGuarded21 s store)).1 := by
    rw [← hEq]; exact hq
  have lab := labelled_guarded_native36s (sourceHash35 s store cutR u sigS) s store
  rw [lab] at hq2
  obtain ⟨e, he, hee⟩ := List.mem_map.mp hq2
  have eq1 : e.1.2 = q.1 := congrArg Prod.fst hee
  have hqD := memD q hq
  have eqa : a.val = q.1 := by
    rw [← hqa]; exact enc57_val s0 store q.1 (hDsub hqD)
  refine ⟨e, he, eq1.trans eqa.symm, ?_⟩
  intro hpub
  apply notS
  rw [← hqa]
  exact (mem1 q.1 hqD).2 (eq1.symm.trans hpub)

end Transfer

end PTOP.AspisPrivacyCertificate57dP

#print axioms PTOP.AspisPrivacyCertificate57dP.fresh_reads_labelled57
