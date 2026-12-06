import AspisPrivacyCertificate56fP
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate56g.lean (sha256 ba3055de438e4081): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Certificate pass 9, part g (suffix 56): the byte-layout window `windows56` AGREES with the prelude's
`windows50` on every frame address, so the prelude cover of pass 6 (`prelude_cover50`) is stated for the
common window map.  This is the "one common address carrier" step for the prelude kinds: one function of the
address bytes (`windows56`) serves the prelude frames, the forest points, the rails and the opening tail. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate56gP
variable (pivot : Fin 10 → Bool)
open PTOP.AspisPrivacyInstance48P PTOP.ComposeFactor39P PTOP.ComposeCollision30P PTOP.ComposeTerminal31P
open PTOP.AspisPrivacyCertificate48P PTOP.AspisPrivacyCertificate39P PTOP.AspisPrivacyCertificate49P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate51P
open PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56dP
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

theorem windows56_frame (x : AspisRR.Public) (guard : sourcePublicCheck x = true) (f : ExtraFrame)
    (hf : PublicOperands35 x f) : windows56 x.pubBytes.length f.address = (designated50 f).toList := by
  have pw := (public_guard35 x guard).1
  have sh := extra_shape35 x guard f hf
  rw [windows_of_kind56 _ _ _ pw sh]
  cases f with
  | statement p => rfl
  | precommit p v d n =>
    simp only [PublicOperands35] at hf
    subst hf
    simp [extraKind35, winOff56, designated50, precommit_nonce_read56]
  | maskSeed b d n r => simp [extraKind35, winOff56, designated50, mask_root_read56]
  | sourceSeed b d n r => simp [extraKind35, winOff56, designated50, source_root_read56]
  | attemptBinding b d n => simp [extraKind35, winOff56, designated50, binding_nonce_read56]
  | dSeed a sd => simp [extraKind35, winOff56, designated50, dseed_source_read56]
  | expand src sd c =>
    cases src
    · simp [extraKind35, winOff56, designated50, mask_expand_seed_read56]
    · simp [extraKind35, winOff56, designated50, source_expand_seed_read56]
  | salt b n t i sd => simp [extraKind35, winOff56, designated50, salt_seed_read56]

theorem windows56_iff_windows50 (x : AspisRR.Public) (guard : sourcePublicCheck x = true) (f : ExtraFrame)
    (hf : PublicOperands35 x f) (w : State) :
    w ∈ windows56 x.pubBytes.length f.address ↔ w ∈ windows50 x f.address := by
  rw [windows56_frame x guard f hf]
  constructor
  · intro h
    cases hd : designated50 f with
    | none => simp [hd] at h
    | some v =>
      simp [hd] at h
      subst h
      exact windows_intro50 x guard f hf _ hd
  · intro h
    rw [windows_elim50 x guard f hf w h]
    simp

/-- The prelude cover of pass 6 for the common window map. -/
theorem prelude_cover56 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (k : Nat) (target : Store)
    (reached : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (a : Bytes) (v : State)
    (hr : (a, v) ∈ (eval (sourceHash35 s store cut u sigma)
      (preludeProgram14m (attemptData7 (backbone21 s).data k target) s.publicInput)).1)
    (w : State) (hw : w ∈ windows56 s.publicInput.pubBytes.length a) :
    (∃ sec, getSecrets (s.data k).coins (s.data k).available = .ok sec ∧
        (w = sec.nonce ∨ w = sec.root ∨ w = sec.saltSeed)) ∨
      ∃ i : Fin 28423216, u i = w := by
  obtain ⟨f, hfT, hfa, _⟩ := prelude_log_mem50 (sourceHash35 s store cut u sigma)
    (attemptData7 (backbone21 s).data k target) s.publicInput a v hr
  have hpub : PublicOperands35 s.publicInput f :=
    prelude_trace_public50 ⟨s.publicInput, (attemptData7 (backbone21 s).data k target).variant⟩ _ _ _ _ _ _ f hfT
  subst hfa
  exact prelude_cover50 s store cut u sigma guard precheck k target reached f.address v hr w
    ((windows56_iff_windows50 s.publicInput guard f hpub w).mp hw)

end PTOP.AspisPrivacyCertificate56gP

#print axioms PTOP.AspisPrivacyCertificate56gP.windows56_frame
#print axioms PTOP.AspisPrivacyCertificate56gP.windows56_iff_windows50
#print axioms PTOP.AspisPrivacyCertificate56gP.prelude_cover56
