import AspisPrivacyCertificate56kP
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate57a.lean (sha256 32cc91cf7a49f375): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Certificate pass 10, part a (suffix 57): the whole-call classification of the labelled log into read classes. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate57aP
variable (pivot : Fin 10 → Bool)
open PTOP.AspisPrivacyInstance48P PTOP.ComposeFactor39P PTOP.ComposeCollision30P PTOP.ComposeTerminal31P
open PTOP.AspisPrivacyCertificate48P PTOP.AspisPrivacyCertificate39P PTOP.AspisPrivacyCertificate49P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate51P
open PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56dP PTOP.AspisPrivacyCertificate56eP
open PTOP.AspisPrivacyCertificate56fP PTOP.AspisPrivacyCertificate56gP PTOP.AspisPrivacyCertificate56hP PTOP.AspisPrivacyCertificate56kP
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


section Classify
variable {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
  (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)

/-- The opening block's site map never produces a prelude site other than the binding / salt reads. -/
theorem opening_site_prelude57 (i : Nat) :
    openingSite33 i ≠ .statement ∧ openingSite33 i ≠ .precommit ∧ openingSite33 i ≠ .maskSeed ∧
    (∀ j, openingSite33 i ≠ .maskBlock j) ∧ openingSite33 i ≠ .sourceSeed ∧ openingSite33 i ≠ .dSeed ∧
    (∀ j, openingSite33 i ≠ .dBlock j) := by
  unfold openingSite33 saltSite33 treeSite33
  split_ifs <;> simp

/-- The binding read of the opening's salt derivation: its window is the attempt's nonce, a coin. -/
theorem binding_point_cover57 {H : Hash} (guard : sourcePublicCheck s.publicInput = true)
    (e : SourceEntry36s H s store) :
    CoverAt56 s u (preludePointFrame36s (PreludePoint36s.poolBinding e)).address := by
  have hpub := prelude_point_operands36s H s store (PreludePoint36s.poolBinding e)
  unfold CoverAt56
  rw [windows56_frame s.publicInput guard _ hpub]
  refine ⟨e.entry.sec.nonce, ?_, Or.inr ⟨e.attempt, e.entry.sec, e.entry.secrets, Or.inl rfl⟩⟩
  simp [preludePointFrame36s, designated50, bindingFrame]
  rfl

/-- The class of pass 9 plus the binding read of the opening's salt derivation. -/
inductive ReadClass57 (a : Bytes) : Prop
  | base (h : ReadClass56 s store cut u sigma a)
  | openBinding (e : SourceEntry36s (sourceHash35 s store cut u sigma) s store)
      (h : (preludePointFrame36s (PreludePoint36s.poolBinding e)).address = a)

theorem read_class_cover57 (guard : sourcePublicCheck s.publicInput = true)
    (precheck : publicPrecheck21 s = true) (a : Bytes) (cls : ReadClass57 s store cut u sigma a) :
    CoverAt56 s u a := by
  cases cls with
  | base h => exact read_class_cover56 s store cut u sigma guard precheck a h
  | openBinding e h => subst h; exact binding_point_cover57 s store u guard e


/-- A non-statement read of a prelude log has a (non-empty) window. -/
theorem prelude_windows_nonempty57 (H : Hash) (d : AttemptData) (x : AspisRR.Public)
    (guard : sourcePublicCheck x = true) (a : Bytes) (v : State)
    (hr : (a, v) ∈ (eval H (preludeProgram14m d x)).1) (hne : a ≠ x.pubBytes) :
    windows56 x.pubBytes.length a ≠ [] := by
  obtain ⟨f, hfT, hfa, _⟩ := prelude_log_mem50 H d x a v hr
  have hpub : PublicOperands35 x f :=
    prelude_trace_public50 ⟨x, d.variant⟩ _ _ _ _ _ _ f hfT
  subst hfa
  rw [windows56_frame x guard f hpub]
  cases f with
  | statement p =>
    exfalso
    simp only [PublicOperands35] at hpub
    exact hne (by simp [ExtraFrame.address, hpub])
  | precommit p v' dg n => simp [designated50]
  | maskSeed b dg n r => simp [designated50]
  | sourceSeed b dg n r => simp [designated50]
  | attemptBinding b dg n => simp [designated50]
  | dSeed b sd => simp [designated50]
  | expand src sd c => simp [designated50]
  | salt b n tag i sd => simp [designated50]

/-- WHOLE-CALL CLASSIFICATION.  Every read of the labelled log of the guarded call (every attempt, refused or
executed, every block) is the statement read (the shared address) or lies in `ReadClass57`.  Hypotheses: the public
check, the precheck is derived, `c2width` (the C2 encoder width, ComposeFinal52aP.c2width52 for the instance). -/
theorem labelled_read_class57 (guard : sourcePublicCheck s.publicInput = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (e : (Occurrence33 × Bytes) × State)
    (member : e ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut u sigma)) (guarded33 s store)).1) :
    e.1.2 = s.publicInput.pubBytes ∨ ReadClass57 s store cut u sigma e.1.2 := by
  obtain ⟨precheck, target, reached, seen⟩ := labelled_guarded_read_attempt36s _ s store e member
  rw [labelled_attempt_reads36s, List.mem_append] at seen
  rcases seen with pre | aft
  · by_cases hne : e.1.2 = s.publicInput.pubBytes
    · exact Or.inl hne
    · right
      have hlog : (e.1.2, e.2) ∈ (eval (sourceHash35 s store cut u sigma)
          (preludeProgram14m (attemptData7 (backbone21 s).data e.1.1.1 target) s.publicInput)).1 := by
        have native := erase_eval36s (sourceHash35 s store cut u sigma)
          (labelledPrelude36s s e.1.1.1 target)
        have h := congrArg Prod.fst native
        simp only at h
        have erase : erase33 (labelledPrelude36s s e.1.1.1 target) =
            preludeProgram14m (attemptData7 (backbone21 s).data e.1.1.1 target) s.publicInput := by
          simp only [labelledPrelude36s, preludeProgram14m, erase_prelude33]
        rw [erase] at h
        rw [h]
        exact List.mem_map.mpr ⟨e, pre, rfl⟩
      exact .base (.prelude e.1.1.1 target e.2 reached hlog
        (prelude_windows_nonempty57 _ _ _ guard e.1.2 e.2 hlog hne))
  · right
    rcases labelled_after_block36s _ s e.1.1.1 target e aft with bx | bx | bx
    · obtain ⟨p, _, addr⟩ := labelled_after_prefix_point36s s store cut u sigma guard precheck c2width
        e.1.1.1 target reached e aft bx
      exact .base (.prefixPt p addr)
    · obtain ⟨p, _, addr⟩ := labelled_after_arith_point36s s store cut u sigma e.1.1.1 target reached e aft bx
      exact .base (.arith p addr)
    · obtain ⟨p, site, addr⟩ := labelled_after_opening_point36s s store cut u sigma guard precheck
        e.1.1.1 target reached e aft bx
      have site' : openingSlotSite36s p = (e.1.1.1, openingSite33 e.1.1.2.2) := by
        rw [site]
        simp only [callSite36s, bx, site33]
      cases p with
      | start q => exact .base (.openStart q addr)
      | tree q => exact .base (.openTree q addr)
      | tail q =>
        cases q with
        | row r => exact .base (.openRow r addr)
        | query r => exact .base (.openQuery r addr)
        | rho r =>
          exact .base (.openRho r addr (fun _ =>
            source_rho_absorb_domain36s s store cut u sigma precheck r.source r.positions r.state r.accepted))
      | salt q =>
        have ns := opening_site_prelude57 e.1.1.2.2
        cases q with
        | statement k => exact (ns.1 (congrArg Prod.snd site').symm).elim
        | precommit k t r sec hs => exact (ns.2.1 (congrArg Prod.snd site').symm).elim
        | maskSeed q => exact (ns.2.2.1 (congrArg Prod.snd site').symm).elim
        | maskBlock q j b => exact (ns.2.2.2.1 j (congrArg Prod.snd site').symm).elim
        | sourceSeed q => exact (ns.2.2.2.2.1 (congrArg Prod.snd site').symm).elim
        | poolBinding q => exact .openBinding q addr
        | dSeed q => exact (ns.2.2.2.2.2.1 (congrArg Prod.snd site').symm).elim
        | dBlock q j b => exact (ns.2.2.2.2.2.2 j (congrArg Prod.snd site').symm).elim
        | salt q tree j b => exact .base (.openSalt q tree j b addr)

theorem labelled_read_cover57 (guard : sourcePublicCheck s.publicInput = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (e : (Occurrence33 × Bytes) × State)
    (member : e ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut u sigma)) (guarded33 s store)).1)
    (hne : e.1.2 ≠ s.publicInput.pubBytes) : CoverAt56 s u e.1.2 := by
  have precheck := (labelled_guarded_read_attempt36s _ s store e member).1
  rcases labelled_read_class57 s store cut u sigma guard c2width e member with h | h
  · exact (hne h).elim
  · exact read_class_cover57 s store cut u sigma guard precheck _ h

end Classify

end PTOP.AspisPrivacyCertificate57aP

#print axioms PTOP.AspisPrivacyCertificate57aP.opening_site_prelude57
#print axioms PTOP.AspisPrivacyCertificate57aP.read_class_cover57
#print axioms PTOP.AspisPrivacyCertificate57aP.labelled_read_class57
#print axioms PTOP.AspisPrivacyCertificate57aP.labelled_read_cover57
#print axioms PTOP.AspisPrivacyCertificate57aP.binding_point_cover57
