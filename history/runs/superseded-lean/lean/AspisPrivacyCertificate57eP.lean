import AspisPrivacyCertificate57dP
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate57e.lean (sha256 0e1a3a86cb34c7b2): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Certificate pass 10, part e (suffix 57): the cover with bounded coins (attempt < 8) and preCover of privacy_final56 for the real call. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate57eP
variable (pivot : Fin 10 → Bool)
open PTOP.AspisPrivacyInstance48P PTOP.ComposeFactor39P PTOP.ComposeCollision30P PTOP.ComposeTerminal31P
open PTOP.AspisPrivacyCertificate48P PTOP.AspisPrivacyCertificate39P PTOP.AspisPrivacyCertificate49P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate51P
open PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56dP PTOP.AspisPrivacyCertificate56eP
open PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57bP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57dP ComposeArithmetic25P
open PTOP.AspisPrivacyCertificate56fP PTOP.AspisPrivacyCertificate56gP PTOP.AspisPrivacyCertificate56hP PTOP.AspisPrivacyCertificate56iP PTOP.AspisPrivacyCertificate56jP PTOP.AspisPrivacyCertificate56kP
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






section Cover
variable {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
  (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)

/-- A coin of one of the first eight attempts. -/
def IsCoin57 (w : State) : Prop :=
  ∃ k, k < 8 ∧ ∃ sec, getSecrets (s.data k).coins (s.data k).available = .ok sec ∧
    (w = sec.nonce ∨ w = sec.root ∨ w = sec.saltSeed)

/-- The cover of one read address: a window element is a tape cell or a coin of an attempt below 8. -/
def CoverAt57 (a : Bytes) : Prop :=
  ∃ w ∈ windows56 s.publicInput.pubBytes.length a, (∃ i : Fin 28427056, u i = w) ∨ IsCoin57 s w

theorem coverAt57_of_tape (a : Bytes) (h : TapeCover56 s u a) : CoverAt57 s u a := by
  obtain ⟨w, hw, i, hi⟩ := h
  exact ⟨w, hw, Or.inl ⟨i, hi⟩⟩

theorem salt_point_cover57 {H : Hash} (guard : sourcePublicCheck s.publicInput = true)
    (e : SourceEntry36s H s store) (tree : TreeFlavour36s) (i : Nat) (b : i < 2^32) :
    CoverAt57 s u (preludePointFrame36s (PreludePoint36s.salt e tree i b)).address := by
  have hk : e.attempt < 8 := by
    have := reached_range50 _ _ 8 0 store e.attempt e.target e.reached
    omega
  have hpub := prelude_point_operands36s H s store (PreludePoint36s.salt e tree i b)
  unfold CoverAt57
  rw [windows56_frame s.publicInput guard _ hpub]
  refine ⟨e.entry.sec.saltSeed, ?_, Or.inr ⟨e.attempt, hk, e.entry.sec, e.entry.secrets, Or.inr (Or.inr rfl)⟩⟩
  simp [preludePointFrame36s, designated50]

theorem binding_point_cover57' {H : Hash} (guard : sourcePublicCheck s.publicInput = true)
    (e : SourceEntry36s H s store) :
    CoverAt57 s u (preludePointFrame36s (PreludePoint36s.poolBinding e)).address := by
  have hk : e.attempt < 8 := by
    have := reached_range50 _ _ 8 0 store e.attempt e.target e.reached
    omega
  have hpub := prelude_point_operands36s H s store (PreludePoint36s.poolBinding e)
  unfold CoverAt57
  rw [windows56_frame s.publicInput guard _ hpub]
  refine ⟨e.entry.sec.nonce, ?_, Or.inr ⟨e.attempt, hk, e.entry.sec, e.entry.secrets, Or.inl rfl⟩⟩
  simp [preludePointFrame36s, designated50, bindingFrame]
  rfl

theorem read_class_cover57' (guard : sourcePublicCheck s.publicInput = true)
    (precheck : publicPrecheck21 s = true) (a : Bytes) (cls : ReadClass57 s store cut u sigma a) :
    CoverAt57 s u a := by
  cases cls with
  | openBinding e h => subst h; exact binding_point_cover57' s store u guard e
  | base cls =>
    cases cls with
    | prelude k target v reached hr nonShared =>
      have hk8 : k < 8 := by
        have := reached_range50 _ _ 8 0 store k target reached
        omega
      obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ nonShared
      refine ⟨w, hw, ?_⟩
      rcases prelude_cover56 s store cut u sigma guard precheck k target reached a v hr w hw with
        ⟨sec, hs, hc⟩ | ⟨i, hi⟩
      · exact Or.inr ⟨k, hk8, sec, hs, hc⟩
      · exact Or.inl ⟨i, hi⟩
    | prefixPt p h => subst h; exact coverAt57_of_tape s u _ (prefix_point_cover56 s store cut u sigma guard precheck p)
    | arith p h => subst h; exact coverAt57_of_tape s u _ (arith_point_cover56' s store cut u sigma guard precheck p)
    | openStart p h => subst h; exact coverAt57_of_tape s u _ (open_start_cover56 s store cut u sigma guard precheck p)
    | openSalt e tree i b h => subst h; exact salt_point_cover57 s store u guard e tree i b
    | openTree p h => subst h; exact coverAt57_of_tape s u _ (forest_point_cover56 s store cut u sigma guard p)
    | openRow p h => subst h; exact coverAt57_of_tape s u _ (opening_row_cover56 s store cut u sigma guard p)
    | openQuery p h => subst h; exact coverAt57_of_tape s u _ (query_point_cover56 s store cut u sigma guard precheck p)
    | openRho p h hmem =>
      subst h; exact coverAt57_of_tape s u _ (rho_point_cover56 s store cut u sigma guard precheck p hmem)

/-- Every non-statement read of the labelled log of the guarded call is covered (bounded coins). -/
theorem labelled_read_cover57' (guard : sourcePublicCheck s.publicInput = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (e : (Occurrence33 × Bytes) × State)
    (member : e ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut u sigma)) (guarded33 s store)).1)
    (hne : e.1.2 ≠ s.publicInput.pubBytes) : CoverAt57 s u e.1.2 := by
  have precheck := (labelled_guarded_read_attempt36s _ s store e member).1
  rcases labelled_read_class57 s store cut u sigma guard c2width e member with h | h
  · exact (hne h).elim
  · exact read_class_cover57' s store cut u sigma guard precheck _ h

end Cover

section PreCover
variable {C0 D0 : Type} (s0 : CallInputs21 C0 D0) (store : Store)

/-- PRECOVER of `privacy_final56` for the real call, with every coin coordinate in NK or NR (the full coordinate set):
every fresh read of the game's run has a window element that is a tape cell or a coin coordinate of `pc`. -/
theorem preCover57 {Pi : Type} (publish : CallResult21 → Pi)
    (guard : sourcePublicCheck s0.publicInput = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s0).encodeC2 r hs i).length = 128)
    (x : Space ↥(AD57 s0 store) State PC50 28427056) :
    ∀ a ∈ (freshRun (S57 s0 store) (gameTree57 s0 store publish) x).reads,
      ∃ w ∈ windows56 s0.publicInput.pubBytes.length a.val,
        (∃ i : Fin 28427056, x.2.2 i = w) ∨ ∃ cn : CoinCoord50, x.2.1 cn = w := by
  intro a ha
  obtain ⟨e, he, e1, e2⟩ := fresh_reads_labelled57 s0 store publish x.2.1 x.1 x.2.2 a ha
  have cov := labelled_read_cover57' (withCoins50 s0 x.2.1) store ⟨store, .exhausted, []⟩ x.2.2
    (fun _ => x.1 (anchor57 s0 store)) guard c2width e he e2
  obtain ⟨w, hw, hc⟩ := cov
  rw [e1] at hw
  refine ⟨w, hw, ?_⟩
  rcases hc with ⟨i, hi⟩ | ⟨k, hk8, sec, hs, hw'⟩
  · exact Or.inl ⟨i, hi⟩
  · right
    rw [withCoins_coins_nat50 s0 x.2.1 k hk8] at hs
    obtain ⟨hn, i, hr', hsd⟩ := get_secrets_fields50 _ _ sec hs
    rcases hw' with h | h | h
    · exact ⟨(⟨k, hk8⟩, .nonce), by simp [coinsOf50, h, hn]⟩
    · exact ⟨(⟨k, hk8⟩, .root i), by simp [coinsOf50, h, hr']⟩
    · exact ⟨(⟨k, hk8⟩, .saltSeed i), by simp [coinsOf50, h, hsd]⟩

end PreCover

end PTOP.AspisPrivacyCertificate57eP

#print axioms PTOP.AspisPrivacyCertificate57eP.read_class_cover57'
#print axioms PTOP.AspisPrivacyCertificate57eP.labelled_read_cover57'
#print axioms PTOP.AspisPrivacyCertificate57eP.preCover57
