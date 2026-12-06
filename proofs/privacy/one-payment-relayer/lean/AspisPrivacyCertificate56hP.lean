import AspisPrivacyCertificate56gP
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate56h.lean (sha256 83dc75dc9ce3fea2): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Certificate pass 9, part h (suffix 56): operand cover of the ARITHMETIC row points, with the first row's
state as a NAMED premise, and the exact remaining-obligation structure for the opening slot points.

`row_chain_before56`: in a `RowChain35` whose rows are in a domain, every row after the first has `before` equal to
the answer of the previous row's advance read (a domain address).  The first row's `before` is the chain's
initial state: for the arithmetic rows it is `q.material.semantic.state`, the state at the end of the semantic
rail; that this is the answer of a domain read is NOT proved here (premise `hfirst`). -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate56hP
variable (pivot : Fin 10 → Bool)
open PTOP.AspisPrivacyInstance48P PTOP.ComposeFactor39P PTOP.ComposeCollision30P PTOP.ComposeTerminal31P
open PTOP.AspisPrivacyCertificate48P PTOP.AspisPrivacyCertificate39P PTOP.AspisPrivacyCertificate49P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate51P
open PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56dP PTOP.AspisPrivacyCertificate56eP
open PTOP.AspisPrivacyCertificate56fP PTOP.AspisPrivacyCertificate56gP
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

theorem row_chain_before56 (x : AspisRR.Public) (H : Hash) (D : Set Bytes) :
    ∀ (row : Nat) (state : State) (rows : List Row4), RowChain35 x H row state rows →
      RowDomain35 x D rows → (∃ b ∈ D, state = H b) → ∀ z ∈ rows, ∃ b ∈ D, z.before = H b := by
  intro row state rows chain
  induction chain with
  | nil row state => intro _ _ z hz; simp at hz
  | cons row state tag payload tail next ih =>
    intro dom hstate z hz
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact hstate
    · have d0 := dom (rowAnswers4 x H state row tag payload) (List.mem_cons_self ..)
      exact ih (fun z' hz'' => dom z' (List.mem_cons_of_mem _ hz'')) ⟨_, d0.2, rfl⟩ z hz'

section Points
variable {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
  (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)

/-- ARITHMETIC ROW POINTS.  Premise `hfirst` (named): the arithmetic prefix's initial state (the state at the end
of the semantic rail) is the answer of a domain read. -/
theorem arith_point_cover56 (guard : sourcePublicCheck s.publicInput = true)
    (precheck : publicPrecheck21 s = true)
    (p : ArithPoint36s (sourceHash35 s store cut u sigma) s store)
    (hfirst : ∃ b ∈ sourceWhole35 s store cut u sigma,
      p.pre.material.semantic.state = sourceHash35 s store cut u sigma b) :
    TapeCover56 s u (arithPointAddress36s p) := by
  have pw := (public_guard35 s.publicInput guard).1
  have sh := arith_point_shape36s (sourceHash35 s store cut u sigma) s store p
  have mem := List.mem_of_getElem? p.seen
  have chain := arithmetic_rows_chain35 (sourceHash35 s store cut u sigma) s p.attempt p.target p.pre
  have dom := source_arithmetic_rows_domain35 s store cut u sigma precheck p.attempt p.target p.reached p.pre
  have az := (row_chain_answers35 s.publicInput (sourceHash35 s store cut u sigma) 15 _ _ chain p.z mem)
  unfold TapeCover56
  rw [windows_of_kind56 _ _ _ pw sh]
  unfold arithPointKind36s
  rw [winOff_rawPhase56 _ _ (winOff_semanticKind56 _ _) p.phase]
  by_cases h0 : p.phase.val = 0
  · obtain ⟨b, hb, e⟩ := row_chain_before56 s.publicInput (sourceHash35 s store cut u sigma) _ 15 _ _ chain dom
      hfirst p.z mem
    obtain ⟨j, hj⟩ := answer_tape56 s store cut u sigma guard b hb
    refine ⟨_, ?_, j, hj⟩
    simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton]
    unfold arithPointAddress36s rowSlotRead36s
    rw [if_pos h0]
    rw [semantic_state_read56, e]
  · obtain ⟨j, hj⟩ := answer_tape56 s store cut u sigma guard _ (dom p.z mem).1
    refine ⟨_, ?_, j, hj⟩
    simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton]
    unfold arithPointAddress36s rowSlotRead36s
    rw [if_neg h0]
    by_cases h1 : p.phase.val = 1
    · rw [if_pos h1]
      exact az.1.symm.trans (squeeze_state_read56 _).symm
    · rw [if_neg h1]
      exact az.1.symm.trans (advance_state_read56 _).symm

end Points

end PTOP.AspisPrivacyCertificate56hP

#print axioms PTOP.AspisPrivacyCertificate56hP.row_chain_before56
#print axioms PTOP.AspisPrivacyCertificate56hP.arith_point_cover56
