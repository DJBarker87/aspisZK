import AspisPrivacyCertificate56dP
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate56e.lean (sha256 e0bc6fc6cd091e6e): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Certificate pass 9, part e (suffix 56): operand cover of the RAIL points: the semantic rail of the prefix
(start, rows, squeeze, advance) and the opening rail (rows).  A generic lemma on `RailDomain35` (the lane's own
rail domain: the root, every absorb address and every advance address of the first `cap` rows are in the whole
domain) gives, for every row and phase, a window element `H b` with `b` in the domain; `answer_tape56` turns it
into a tape cell. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate56eP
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

/-- The state before row `i` of a rail is the answer of a read in the rail's domain (the root for row 0, the
previous row's advance read otherwise). -/
theorem rail_before_dom56 (H : Hash) (D : Set Bytes) (root : Bytes) (absorb : Nat → State → Bytes) (cap : Nat)
    (dom : RailDomain35 H D root absorb cap) (i : Nat) (hi : i < cap) :
    ∃ b ∈ D, railBefore35 H root absorb i = H b := by
  cases i with
  | zero => exact ⟨root, dom.1, rfl⟩
  | succ n => exact ⟨_, (dom.2 n (by omega)).2, rfl⟩

/-- Generic rail operand: the running state at byte 0 of the address of row `i`, phase `ph`, is the answer of a
read in the domain.  `hstate` says the rail's absorb constructor carries its `before` state at byte 0. -/
theorem rail_phase_operand56 (H : Hash) (D : Set Bytes) (root : Bytes) (absorb : Nat → State → Bytes) (cap : Nat)
    (dom : RailDomain35 H D root absorb cap) (hstate : ∀ i st, stateAt56 (absorb i st) 0 = st)
    (i : Nat) (hi : i < cap) (phase : Fin 3) :
    ∃ b ∈ D, stateAt56 (rawPhase36s H (absorb i (railBefore35 H root absorb i)) phase) 0 = H b := by
  by_cases h0 : phase.val = 0
  · obtain ⟨b, hb, e⟩ := rail_before_dom56 H D root absorb cap dom i hi
    refine ⟨b, hb, ?_⟩
    unfold rawPhase36s
    rw [if_pos h0, hstate, e]
  · refine ⟨_, (dom.2 i hi).1, ?_⟩
    unfold rawPhase36s
    rw [if_neg h0]
    by_cases h2 : phase.val = 2
    · simp only [h2, decide_true, phaseInput35, if_true]
      exact advance_state_read56 _
    · simp only [h2, decide_false, phaseInput35]
      exact squeeze_state_read56 _

section Points
variable {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
  (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)

theorem semantic_hstate56 (m : Nat → Fin 256 × Bytes) : ∀ i st, stateAt56 (semanticRail35 m i st) 0 = st :=
  fun i st => semantic_state_read56 st i _ _

theorem opening_hstate56 (m : Nat → Bytes) : ∀ i st, stateAt56 (openingRail35 m i st) 0 = st :=
  fun i st => source_opening_state_read56 st (27 + i) _

/-- SEMANTIC RAIL ROWS (all three phases of every row of every reached attempt's first/second rail). -/
theorem semantic_row_cover56 (guard : sourcePublicCheck s.publicInput = true)
    (p : SemanticRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (i : Nat) (ib : i < p.cap) (phase : Fin 3) :
    TapeCover56 s u (rawPhase36s (sourceHash35 s store cut u sigma) (semanticAbsorb36s p i) phase) := by
  have pw := (public_guard35 s.publicInput guard).1
  have sh := prefix_point_shape36s (sourceHash35 s store cut u sigma) s store _ (.row p i ib phase)
  have sh' : Shape35 s.publicInput.pubBytes.length (rawPhaseKind36s (semanticKind35 i) phase)
      (rawPhase36s (sourceHash35 s store cut u sigma) (semanticAbsorb36s p i) phase) := sh
  unfold TapeCover56
  rw [windows_of_kind56 _ _ _ pw sh', winOff_rawPhase56 _ _ (winOff_semanticKind56 _ i) phase]
  obtain ⟨b, hb, e⟩ := rail_phase_operand56 (sourceHash35 s store cut u sigma) _ _ _ p.cap p.reads
    (semantic_hstate56 p.messages) i ib phase
  obtain ⟨j, hj⟩ := answer_tape56 s store cut u sigma guard b hb
  refine ⟨_, ?_, j, hj⟩
  simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton]
  exact e.symm

/-- OPENING RAIL ROWS. -/
theorem opening_row_cover56 (guard : sourcePublicCheck s.publicInput = true)
    (p : OpeningRowPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma)) :
    TapeCover56 s u (openingPointAddress36s p) := by
  have pw := (public_guard35 s.publicInput guard).1
  have sh := opening_point_shape36s (sourceHash35 s store cut u sigma) s store _ p
  unfold TapeCover56
  rw [windows_of_kind56 _ _ _ pw sh]
  unfold openingPointKind36s
  rw [winOff_rawPhase56 _ _ (winOff_openingKind56 _ _) p.phase]
  obtain ⟨b, hb, e⟩ := rail_phase_operand56 (sourceHash35 s store cut u sigma) _ _ _ p.rail.cap p.rail.reads
    (opening_hstate56 p.rail.messages) p.row p.bound p.phase
  obtain ⟨j, hj⟩ := answer_tape56 s store cut u sigma guard b hb
  refine ⟨_, ?_, j, hj⟩
  simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton]
  exact e.symm

/-- SEMANTIC START: the window is the C1 forest root's answer. -/
theorem semantic_start_cover56 (guard : sourcePublicCheck s.publicInput = true)
    (precheck : publicPrecheck21 s = true)
    (p : SemanticRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma)) :
    TapeCover56 s u (semanticRoot36s p) := by
  have pw := (public_guard35 s.publicInput guard).1
  have sh := semantic_start_shape35 s.publicInput
    (sourceHash35 s store cut u sigma (forestAddress35 (sourceHash35 s store cut u sigma)
      (preludeForest35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data p.attempt p.target)
        s.publicInput p.ready p.source 0x71 p.ready.payload) 18 0))
  have dom := source_c1_domain35 s store cut u sigma guard precheck p.attempt p.target p.reached p.ready
    p.source p.accepted
  obtain ⟨j, hj⟩ := answer_tape56 s store cut u sigma guard _ (dom.2 18 le_rfl 0 (by simp [PModel.width]))
  unfold TapeCover56
  have e : semanticRoot36s p = semanticStartAddress s.publicInput
    (sourceHash35 s store cut u sigma (forestAddress35 (sourceHash35 s store cut u sigma)
      (preludeForest35 (sourceHash35 s store cut u sigma) (attemptData7 (backbone21 s).data p.attempt p.target)
        s.publicInput p.ready p.source 0x71 p.ready.payload) 18 0)) := rfl
  rw [e, windows_of_kind56 _ _ _ pw sh]
  refine ⟨_, ?_, j, hj⟩
  simp only [winOff56, Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton]
  exact (semantic_root_read56 s.publicInput _).symm

/-- ALL PREFIX POINTS (forest, semantic start, semantic rows). -/
theorem prefix_point_cover56 (guard : sourcePublicCheck s.publicInput = true)
    (precheck : publicPrecheck21 s = true)
    (p : PrefixPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma)) :
    TapeCover56 s u (prefixPointAddress36s p) := by
  cases p with
  | forest f => exact forest_point_cover56 s store cut u sigma guard f
  | start r => exact semantic_start_cover56 s store cut u sigma guard precheck r
  | row r i ib phase => exact semantic_row_cover56 s store cut u sigma guard r i ib phase

end Points

end PTOP.AspisPrivacyCertificate56eP

#print axioms PTOP.AspisPrivacyCertificate56eP.rail_phase_operand56
#print axioms PTOP.AspisPrivacyCertificate56eP.semantic_row_cover56
#print axioms PTOP.AspisPrivacyCertificate56eP.opening_row_cover56
#print axioms PTOP.AspisPrivacyCertificate56eP.semantic_start_cover56
#print axioms PTOP.AspisPrivacyCertificate56eP.prefix_point_cover56
