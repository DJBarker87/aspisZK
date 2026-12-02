import AspisPrivacyCertificate63_65v1

noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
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

/- The state before row `i` of a rail is the answer of a read in the rail's domain (the root for row 0, the
previous row's advance read otherwise). -/
open PTOP.AspisPrivacyCertificate56dP PTOP.AspisPrivacyCertificate56eP
open PTOP.AspisPrivacyCertificate56fP PTOP.AspisPrivacyCertificate56hP PTOP.AspisPrivacyCertificate56iP

section Points
variable {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
  (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)

theorem semantic_row_source65 (guard : sourcePublicCheck s.publicInput = true)
    (p : SemanticRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (i : Nat) (ib : i < p.cap) (phase : Fin 3) :
    WholeAnswerCover65 s store cut u sigma (rawPhase36s (sourceHash35 s store cut u sigma) (semanticAbsorb36s p i) phase) := by
  have pw := (public_guard35 s.publicInput guard).1
  have sh := prefix_point_shape36s (sourceHash35 s store cut u sigma) s store _ (.row p i ib phase)
  have sh' : Shape35 s.publicInput.pubBytes.length (rawPhaseKind36s (semanticKind35 i) phase)
      (rawPhase36s (sourceHash35 s store cut u sigma) (semanticAbsorb36s p i) phase) := sh
  unfold WholeAnswerCover65
  rw [windows_of_kind56 _ _ _ pw sh', winOff_rawPhase56 _ _ (winOff_semanticKind56 _ i) phase]
  obtain ⟨b, hb, e⟩ := rail_phase_operand56 (sourceHash35 s store cut u sigma) _ _ _ p.cap p.reads
    (semantic_hstate56 p.messages) i ib phase
  obtain ⟨j, hj⟩ := answer_source65 s store cut u sigma guard b hb
  refine ⟨_, ?_, j, hj⟩
  simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton]
  exact e.symm

/-- OPENING RAIL ROWS. -/
theorem opening_row_source65 (guard : sourcePublicCheck s.publicInput = true)
    (p : OpeningRowPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma)) :
    WholeAnswerCover65 s store cut u sigma (openingPointAddress36s p) := by
  have pw := (public_guard35 s.publicInput guard).1
  have sh := opening_point_shape36s (sourceHash35 s store cut u sigma) s store _ p
  unfold WholeAnswerCover65
  rw [windows_of_kind56 _ _ _ pw sh]
  unfold openingPointKind36s
  rw [winOff_rawPhase56 _ _ (winOff_openingKind56 _ _) p.phase]
  obtain ⟨b, hb, e⟩ := rail_phase_operand56 (sourceHash35 s store cut u sigma) _ _ _ p.rail.cap p.rail.reads
    (opening_hstate56 p.rail.messages) p.row p.bound p.phase
  obtain ⟨j, hj⟩ := answer_source65 s store cut u sigma guard b hb
  refine ⟨_, ?_, j, hj⟩
  simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton]
  exact e.symm

/-- SEMANTIC START: the window is the C1 forest root's answer. -/
theorem semantic_start_source65 (guard : sourcePublicCheck s.publicInput = true)
    (precheck : publicPrecheck21 s = true)
    (p : SemanticRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma)) :
    WholeAnswerCover65 s store cut u sigma (semanticRoot36s p) := by
  have pw := (public_guard35 s.publicInput guard).1
  have sh := semantic_start_shape35 s.publicInput
    (sourceHash35 s store cut u sigma (forestAddress35 (sourceHash35 s store cut u sigma)
      (preludeForest35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data p.attempt p.target)
        s.publicInput p.ready p.source 0x71 p.ready.payload) 18 0))
  have dom := source_c1_domain35 s store cut u sigma guard precheck p.attempt p.target p.reached p.ready
    p.source p.accepted
  obtain ⟨j, hj⟩ := answer_source65 s store cut u sigma guard _ (dom.2 18 le_rfl 0 (by simp [PModel.width]))
  unfold WholeAnswerCover65
  have e : semanticRoot36s p = semanticStartAddress s.publicInput
    (sourceHash35 s store cut u sigma (forestAddress35 (sourceHash35 s store cut u sigma)
      (preludeForest35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data p.attempt p.target)
        s.publicInput p.ready p.source 0x71 p.ready.payload) 18 0)) := rfl
  rw [e, windows_of_kind56 _ _ _ pw sh]
  refine ⟨_, ?_, j, hj⟩
  simp only [winOff56, Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton]
  exact (semantic_root_read56 s.publicInput _).symm

/-- ALL PREFIX POINTS (forest, semantic start, semantic rows). -/
theorem prefix_point_source65 (guard : sourcePublicCheck s.publicInput = true)
    (precheck : publicPrecheck21 s = true)
    (p : PrefixPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma)) :
    WholeAnswerCover65 s store cut u sigma (prefixPointAddress36s p) := by
  cases p with
  | forest f => exact forest_point_source65 s store cut u sigma guard f
  | start r => exact semantic_start_source65 s store cut u sigma guard precheck r
  | row r i ib phase => exact semantic_row_source65 s store cut u sigma guard r i ib phase


end Points

#print axioms semantic_row_source65
#print axioms opening_row_source65
#print axioms semantic_start_source65
#print axioms prefix_point_source65
end PTOP.AspisPrivacyCertificate62
