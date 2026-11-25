import AspisPrivacyCertificate56hP
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate56i.lean (sha256 85d656571801ad83): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Certificate pass 9, part i (suffix 56): the two state links of the arithmetic block, and the cover of the
opening start.  (1) The first arithmetic row's `before` state is the end state of the semantic rail, hence the
answer of a domain read (`arith_first_state56`): the premise `hfirst` of 56h is DISCHARGED
(`arith_point_cover56'`).  (2) The opening start's operand is the end state of the arithmetic rows, i.e. the
last row's advance answer (`open_start_cover56`). -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate56iP
variable (pivot : Fin 10 → Bool)
open PTOP.AspisPrivacyInstance48P PTOP.ComposeFactor39P PTOP.ComposeCollision30P PTOP.ComposeTerminal31P
open PTOP.AspisPrivacyCertificate48P PTOP.AspisPrivacyCertificate39P PTOP.AspisPrivacyCertificate49P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate51P
open PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56dP PTOP.AspisPrivacyCertificate56eP
open PTOP.AspisPrivacyCertificate56fP PTOP.AspisPrivacyCertificate56gP PTOP.AspisPrivacyCertificate56hP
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

theorem row_end_dom56 (x : AspisRR.Public) (H : Hash) (D : Set Bytes) :
    ∀ (row : Nat) (state : State) (rows : List Row4), RowChain35 x H row state rows →
      RowDomain35 x D rows → (∃ b ∈ D, state = H b) → ∃ b ∈ D, rowEnd35 state rows = H b := by
  intro row state rows chain
  induction chain with
  | nil row state => intro _ h; exact h
  | cons row state tag payload tail next ih =>
    intro dom hstate
    have d0 := dom (rowAnswers4 x H state row tag payload) (List.mem_cons_self ..)
    exact ih (fun z' hz'' => dom z' (List.mem_cons_of_mem _ hz'')) ⟨_, d0.2, rfl⟩

section Links
variable {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
  (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)

theorem arith_first_state56 (precheck : publicPrecheck21 s = true) (a : Nat) (sa : Store)
    (ra : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store a sa)
    (qa : ArithmeticPrefix35 (sourceHash35 s store cut u sigma) s a sa) :
    ∃ b ∈ sourceWhole35 s store cut u sigma,
      qa.material.semantic.state = sourceHash35 s store cut u sigma b := by
  obtain ⟨va, sema, aa, ha, ma⟩ := arithmetic_material_data35 (sourceHash35 s store cut u sigma) s a sa qa
  obtain ⟨pqa⟩ := prelude_source35 (sourceHash35 s store cut u sigma) _ s.publicInput va aa
  have stateA : qa.material.semantic.state = sema.state :=
    congrArg (fun m : Material4 => m.semantic.state) ma
  have da := source_fixed_semantic_domain35 s store cut u sigma precheck a sa ra va pqa aa sema ha
  obtain ⟨b, hb, e⟩ := rail_before_dom_le56 (sourceHash35 s store cut u sigma) (sourceWhole35 s store cut u sigma) _ _ 15 da.1 15 le_rfl
  exact ⟨b, hb, stateA.trans (da.2.trans e)⟩

/-- ARITHMETIC ROW POINTS with the first-state premise discharged. -/
theorem arith_point_cover56' (guard : sourcePublicCheck s.publicInput = true)
    (precheck : publicPrecheck21 s = true)
    (p : ArithPoint36s (sourceHash35 s store cut u sigma) s store) :
    TapeCover56 s u (arithPointAddress36s p) :=
  arith_point_cover56 s store cut u sigma guard precheck p
    (arith_first_state56 s store cut u sigma precheck p.attempt p.target p.reached p.pre)

/-- The end state of the arithmetic rows (of a complete prefix) is the answer of a domain read. -/
theorem arith_end_state56 (precheck : publicPrecheck21 s = true) (a : Nat) (sa : Store)
    (ra : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store a sa)
    (qa : ArithmeticPrefix35 (sourceHash35 s store cut u sigma) s a sa) :
    ∃ b ∈ sourceWhole35 s store cut u sigma,
      rowEnd35 qa.material.semantic.state (arithmeticRows35 (sourceHash35 s store cut u sigma) s a sa qa) =
        sourceHash35 s store cut u sigma b :=
  row_end_dom56 s.publicInput (sourceHash35 s store cut u sigma) _ 15 _ _
    (arithmetic_rows_chain35 _ s a sa qa)
    (source_arithmetic_rows_domain35 s store cut u sigma precheck a sa ra qa)
    (arith_first_state56 s store cut u sigma precheck a sa ra qa)

/-- OPENING START: the window is the semantic state handed to the opening, the arithmetic end state. -/
theorem open_start_cover56 (guard : sourcePublicCheck s.publicInput = true)
    (precheck : publicPrecheck21 s = true)
    (p : OpenedAttempt36s (sourceHash35 s store cut u sigma) s store) :
    TapeCover56 s u (OpeningFrame5.start s.variant p.semanticState).address := by
  have pw := (public_guard35 s.publicInput guard).1
  have sh := opening_start_shape35 s.publicInput.pubBytes.length p.semanticState s.variant
  obtain ⟨q, complete, st⟩ := opening_arithmetic_state35 (sourceHash35 s store cut u sigma) s p.attempt p.target
    p.material p.context p.seed p.semanticState p.opened
  obtain ⟨b, hb, e⟩ := arith_end_state56 s store cut u sigma precheck p.attempt p.target p.reached q
  rw [arithmetic_rows_complete_end35 _ s p.attempt p.target q complete] at e
  obtain ⟨j, hj⟩ := answer_tape56 s store cut u sigma guard b hb
  unfold TapeCover56
  rw [windows_of_kind56 _ _ _ pw sh]
  refine ⟨_, ?_, j, hj⟩
  simp only [winOff56, Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton]
  rw [opening_start_read56, st, e]

end Links

end PTOP.AspisPrivacyCertificate56iP

#print axioms PTOP.AspisPrivacyCertificate56iP.row_end_dom56
#print axioms PTOP.AspisPrivacyCertificate56iP.arith_first_state56
#print axioms PTOP.AspisPrivacyCertificate56iP.arith_point_cover56'
#print axioms PTOP.AspisPrivacyCertificate56iP.arith_end_state56
#print axioms PTOP.AspisPrivacyCertificate56iP.open_start_cover56
