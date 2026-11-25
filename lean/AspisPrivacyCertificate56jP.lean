import AspisPrivacyCertificate56iP
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate56j.lean (sha256 de29647aac0ce8fd): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Certificate pass 9, part j (suffix 56): the cover with COIN alternatives (`CoverAt56`, the form of
`prelude_cover50`) and the cover of the salt-derivation reads of the opening block (`PreludePoint36s.salt`):
the window is the attempt's salt seed, a coin of the attempt. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate56jP
variable (pivot : Fin 10 → Bool)
open PTOP.AspisPrivacyInstance48P PTOP.ComposeFactor39P PTOP.ComposeCollision30P PTOP.ComposeTerminal31P
open PTOP.AspisPrivacyCertificate48P PTOP.AspisPrivacyCertificate39P PTOP.AspisPrivacyCertificate49P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate51P
open PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56dP PTOP.AspisPrivacyCertificate56gP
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
variable {C D : Type} (s : CallInputs21 C D) (u : Fin 28427056 → State)

/-- A coin of some attempt of the call: nonce, root or salt seed of the selected secrets. -/
def IsCoin56 (w : State) : Prop :=
  ∃ k sec, getSecrets (s.data k).coins (s.data k).available = .ok sec ∧
    (w = sec.nonce ∨ w = sec.root ∨ w = sec.saltSeed)

/-- The cover of one read address: a window element is a tape cell or a coin. -/
def CoverAt56 (a : Bytes) : Prop :=
  ∃ w ∈ windows56 s.publicInput.pubBytes.length a, (∃ i : Fin 28427056, u i = w) ∨ IsCoin56 s w

theorem coverAt_of_tape56 (a : Bytes) (h : TapeCover56 s u a) : CoverAt56 s u a := by
  obtain ⟨w, hw, i, hi⟩ := h
  exact ⟨w, hw, Or.inl ⟨i, hi⟩⟩

/-- The salt-derivation reads (any tree, any index): window = the attempt's salt seed. -/
theorem salt_point_cover56 {H : Hash} {store : Store} (guard : sourcePublicCheck s.publicInput = true)
    (e : SourceEntry36s H s store) (tree : TreeFlavour36s) (i : Nat) (b : i < 2^32) :
    CoverAt56 s u (preludePointFrame36s (PreludePoint36s.salt e tree i b)).address := by
  have hpub := prelude_point_operands36s H s store (PreludePoint36s.salt e tree i b)
  unfold CoverAt56
  rw [windows56_frame s.publicInput guard _ hpub]
  refine ⟨e.entry.sec.saltSeed, ?_, Or.inr ⟨e.attempt, e.entry.sec, e.entry.secrets, Or.inr (Or.inr rfl)⟩⟩
  simp [preludePointFrame36s, designated50]

end Cover

end PTOP.AspisPrivacyCertificate56jP

#print axioms PTOP.AspisPrivacyCertificate56jP.salt_point_cover56
