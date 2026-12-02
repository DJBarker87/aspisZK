import AspisPrivacyCertificate63_65v2

noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyInstance48P PTOP.ComposeFactor39P PTOP.ComposeCollision30P PTOP.ComposeTerminal31P
open PTOP.AspisPrivacyCertificate48P PTOP.AspisPrivacyCertificate39P PTOP.AspisPrivacyCertificate49P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate51P
open PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56dP PTOP.AspisPrivacyCertificate56eP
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

open PTOP.AspisPrivacyCertificate56dP PTOP.AspisPrivacyCertificate56eP
open PTOP.AspisPrivacyCertificate56fP PTOP.AspisPrivacyCertificate56hP PTOP.AspisPrivacyCertificate56iP

section Points
variable {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
  (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)

theorem query_point_source65 (guard : sourcePublicCheck s.publicInput = true)
    (precheck : publicPrecheck21 s = true)
    (p : QueryPoint36s (sourceHash35 s store cut u sigma) s store) :
    WholeAnswerCover65 s store cut u sigma (queryPointAddress36s p) := by
  have pw := (public_guard35 s.publicInput guard).1
  have sh := query_point_shape36s (sourceHash35 s store cut u sigma) s store p
  unfold WholeAnswerCover65
  rw [windows_of_kind56 _ _ _ pw sh]
  cases p with
  | root q =>
    have wk : winOff56 s.publicInput.pubBytes.length (queryPointKind36s (QueryPoint36s.root q)) = some 0 := rfl
    rw [wk]
    obtain ⟨b, hb, e⟩ := rail_before_dom_le56 (sourceHash35 s store cut u sigma) _ _ _ 4
      (source_scanner_rail_domain36s s store cut u sigma precheck q) 4 le_rfl
    obtain ⟨j, hj⟩ := answer_source65 s store cut u sigma guard b hb
    refine ⟨_, ?_, j, hj⟩
    simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton]
    have st : stateAt56 (queryPointAddress36s (QueryPoint36s.root q)) 0 =
        (scannerQuery36s (sourceHash35 s store cut u sigma) s store q).1 :=
      source_opening_state_read56 _ _ _
    rw [st, ← scanner_before36s, e]
  | pair q i ib phase =>
    have wk : winOff56 s.publicInput.pubBytes.length (queryPointKind36s (QueryPoint36s.pair q i ib phase)) = some 0 := by
      cases phase <;> rfl
    rw [wk]
    obtain ⟨b, hb, e⟩ := orbit_dom56 (sourceHash35 s store cut u sigma) _ _ 8
      (source_scanner_orbit_domain36s s store cut u sigma precheck q) i (by omega)
    obtain ⟨j, hj⟩ := answer_source65 s store cut u sigma guard b hb
    refine ⟨_, ?_, j, hj⟩
    simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton]
    cases phase
    · have : stateAt56 (queryPointAddress36s (QueryPoint36s.pair q i ib false)) 0 =
          advanceOrbit35 (sourceHash35 s store cut u sigma) (sourceHash35 s store cut u sigma
            (scannerRoot36s (sourceHash35 s store cut u sigma) s store q)) i := squeeze_state_read56 _
      rw [this, e]
    · have : stateAt56 (queryPointAddress36s (QueryPoint36s.pair q i ib true)) 0 =
          advanceOrbit35 (sourceHash35 s store cut u sigma) (sourceHash35 s store cut u sigma
            (scannerRoot36s (sourceHash35 s store cut u sigma) s store q)) i := advance_state_read56 _
      rw [this, e]

/-- RHO POINTS.  Phase 0: the selected state is an orbit state.  Phases 1 and 2 additionally need the rho absorb
address in the whole domain (`hmem`, named premise). -/
theorem rho_point_source65 (guard : sourcePublicCheck s.publicInput = true)
    (precheck : publicPrecheck21 s = true)
    (p : RhoPoint36s (sourceHash35 s store cut u sigma) s store)
    (hmem : p.phase.val ≠ 0 → (OpeningFrame5.absorb p.state 32 []).address ∈ sourceWhole35 s store cut u sigma) :
    WholeAnswerCover65 s store cut u sigma (rhoPointAddress36s p) := by
  have pw := (public_guard35 s.publicInput guard).1
  have sh := rho_point_shape36s (sourceHash35 s store cut u sigma) s store p
  unfold WholeAnswerCover65
  rw [windows_of_kind56 _ _ _ pw sh, winOff_rawPhase56 _ _ (winOff_open_kinds56 _).2.1 p.phase]
  by_cases h0 : p.phase.val = 0
  · obtain ⟨i, hi, hsel⟩ := query_selected_orbit36s (sourceHash35 s store cut u sigma) s store p.source
      p.positions p.state p.accepted
    obtain ⟨b, hb, e⟩ := orbit_dom56 (sourceHash35 s store cut u sigma) _ _ 8
      (source_scanner_orbit_domain36s s store cut u sigma precheck p.source) i hi
    obtain ⟨j, hj⟩ := answer_source65 s store cut u sigma guard b hb
    refine ⟨_, ?_, j, hj⟩
    simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton]
    have : stateAt56 (rhoPointAddress36s p) 0 = p.state := by
      unfold rhoPointAddress36s rawPhase36s
      rw [if_pos h0]
      exact source_opening_state_read56 _ _ _
    rw [this, hsel, e]
  · obtain ⟨j, hj⟩ := answer_source65 s store cut u sigma guard _ (hmem h0)
    refine ⟨_, ?_, j, hj⟩
    simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton]
    unfold rhoPointAddress36s rawPhase36s
    rw [if_neg h0]
    by_cases h2 : p.phase.val = 2
    · simp only [h2, decide_true, phaseInput35, if_true]
      exact (advance_state_read56 _).symm
    · simp only [h2, decide_false, phaseInput35]
      exact (squeeze_state_read56 _).symm


end Points

#print axioms query_point_source65
#print axioms rho_point_source65
end PTOP.AspisPrivacyCertificate62
