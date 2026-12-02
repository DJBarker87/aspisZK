import AspisPrivacyCertificate56eP
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate56f.lean (sha256 1a1907e5d6873068): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Certificate pass 9, part f (suffix 56): operand cover of the QUERY and RHO points (opening tail), from the
lane's scanner rail domain (cap 4) and scanner orbit domain (cap 8): the query root's state is the rail state
after row 4, a query pair's state is the orbit state at `i < 8`, and the rho absorb's state is the selected
orbit state (`query_selected_orbit36s`).  The squeeze / advance phases of the rho block need the membership of
the rho absorb read in the whole domain, which the point structure does not carry; it is a NAMED premise
(`hmem`), derivable from the slot (the read is in the log: finish_query_rho_reads36s). -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate56fP
variable (pivot : Fin 10 → Bool)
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

theorem rail_before_dom_le56 (H : Hash) (D : Set Bytes) (root : Bytes) (absorb : Nat → State → Bytes) (cap : Nat)
    (dom : RailDomain35 H D root absorb cap) (i : Nat) (hi : i ≤ cap) :
    ∃ b ∈ D, railBefore35 H root absorb i = H b := by
  cases i with
  | zero => exact ⟨root, dom.1, rfl⟩
  | succ n => exact ⟨_, (dom.2 n (by omega)).2, rfl⟩

theorem orbit_dom56 (H : Hash) (D : Set Bytes) (root : Bytes) (cap : Nat) (dom : OrbitDomain35 H D root cap)
    (i : Nat) (hi : i ≤ cap) : ∃ b ∈ D, advanceOrbit35 H (H root) i = H b := by
  cases i with
  | zero => exact ⟨root, dom.1, rfl⟩
  | succ n => exact ⟨_, dom.2 n (by omega), rfl⟩

section Points
variable {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
  (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)

theorem winOff_open_kinds56 (P : Nat) :
    winOff56 P .open31 = some 0 ∧ winOff56 P .open32 = some 0 ∧ winOff56 P .advance = some 0 ∧
      winOff56 P .squeeze = some 0 := ⟨rfl, rfl, rfl, rfl⟩

/-- QUERY POINTS (root and the eight pairs). -/
theorem query_point_cover56 (guard : sourcePublicCheck s.publicInput = true)
    (precheck : publicPrecheck21 s = true)
    (p : QueryPoint36s (sourceHash35 s store cut u sigma) s store) :
    TapeCover56 s u (queryPointAddress36s p) := by
  have pw := (public_guard35 s.publicInput guard).1
  have sh := query_point_shape36s (sourceHash35 s store cut u sigma) s store p
  unfold TapeCover56
  rw [windows_of_kind56 _ _ _ pw sh]
  cases p with
  | root q =>
    have wk : winOff56 s.publicInput.pubBytes.length (queryPointKind36s (QueryPoint36s.root q)) = some 0 := rfl
    rw [wk]
    obtain ⟨b, hb, e⟩ := rail_before_dom_le56 (sourceHash35 s store cut u sigma) _ _ _ 4
      (source_scanner_rail_domain36s s store cut u sigma precheck q) 4 le_rfl
    obtain ⟨j, hj⟩ := answer_tape56 s store cut u sigma guard b hb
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
    obtain ⟨j, hj⟩ := answer_tape56 s store cut u sigma guard b hb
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
theorem rho_point_cover56 (guard : sourcePublicCheck s.publicInput = true)
    (precheck : publicPrecheck21 s = true)
    (p : RhoPoint36s (sourceHash35 s store cut u sigma) s store)
    (hmem : p.phase.val ≠ 0 → (OpeningFrame5.absorb p.state 32 []).address ∈ sourceWhole35 s store cut u sigma) :
    TapeCover56 s u (rhoPointAddress36s p) := by
  have pw := (public_guard35 s.publicInput guard).1
  have sh := rho_point_shape36s (sourceHash35 s store cut u sigma) s store p
  unfold TapeCover56
  rw [windows_of_kind56 _ _ _ pw sh, winOff_rawPhase56 _ _ (winOff_open_kinds56 _).2.1 p.phase]
  by_cases h0 : p.phase.val = 0
  · obtain ⟨i, hi, hsel⟩ := query_selected_orbit36s (sourceHash35 s store cut u sigma) s store p.source
      p.positions p.state p.accepted
    obtain ⟨b, hb, e⟩ := orbit_dom56 (sourceHash35 s store cut u sigma) _ _ 8
      (source_scanner_orbit_domain36s s store cut u sigma precheck p.source) i hi
    obtain ⟨j, hj⟩ := answer_tape56 s store cut u sigma guard b hb
    refine ⟨_, ?_, j, hj⟩
    simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton]
    have : stateAt56 (rhoPointAddress36s p) 0 = p.state := by
      unfold rhoPointAddress36s rawPhase36s
      rw [if_pos h0]
      exact source_opening_state_read56 _ _ _
    rw [this, hsel, e]
  · obtain ⟨j, hj⟩ := answer_tape56 s store cut u sigma guard _ (hmem h0)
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

end PTOP.AspisPrivacyCertificate56fP

#print axioms PTOP.AspisPrivacyCertificate56fP.query_point_cover56
#print axioms PTOP.AspisPrivacyCertificate56fP.rho_point_cover56
