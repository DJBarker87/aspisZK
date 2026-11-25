import AspisPrivacyCertificate56jP
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate56k.lean (sha256 16e2ff32a0625f7a): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Certificate pass 9, part k (suffix 56): the READ CLASSIFICATION interface and the cover it yields.

`ReadClass56 s store cut u sigma a` lists every way a hidden read address `a` of the real call can arise, in the
terms of the composition lane's point structures (prelude log read of a reached attempt; prefix point; arithmetic
point; opening-block points: start, salt derivation, forest, rail row, query, rho).  `read_class_cover56` proves:
every address of the class has a window element that is a tape cell or a coin, from the point covers of 56d-56j.

THE BLOCKER (one exact statement, NOT proved here): `AllReadsClassified56` -- every non-shared read of the labelled
log of the real call is in `ReadClass56`.  It is the composition of the lane's slot-to-point theorems
(source_first_slot_point36s, semantic_rail_slot_point36s, native_forest_slot36s, opening_rail_slot_point36s,
rho_slot_point36s, source_opening_slot_point36s, labelled_after_arith_point36s) over the blocks of the guarded call,
plus the transfer from the labelled log (Occurrence33-labelled `eval`) to the game's fresh run. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate56kP
variable (pivot : Fin 10 → Bool)
open PTOP.AspisPrivacyInstance48P PTOP.ComposeFactor39P PTOP.ComposeCollision30P PTOP.ComposeTerminal31P
open PTOP.AspisPrivacyCertificate48P PTOP.AspisPrivacyCertificate39P PTOP.AspisPrivacyCertificate49P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate51P
open PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56dP PTOP.AspisPrivacyCertificate56eP
open PTOP.AspisPrivacyCertificate56fP PTOP.AspisPrivacyCertificate56gP PTOP.AspisPrivacyCertificate56hP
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

section Class
variable {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
  (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)

inductive ReadClass56 (a : Bytes) : Prop
  | prelude (k : Nat) (target : Store) (v : State)
      (reached : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
      (hr : (a, v) ∈ (eval (sourceHash35 s store cut u sigma)
        (preludeProgram14m (attemptData7 (backbone21 s).data k target) s.publicInput)).1)
      (nonShared : windows56 s.publicInput.pubBytes.length a ≠ [])
  | prefixPt (p : PrefixPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
      (h : prefixPointAddress36s p = a)
  | arith (p : ArithPoint36s (sourceHash35 s store cut u sigma) s store) (h : arithPointAddress36s p = a)
  | openStart (p : OpenedAttempt36s (sourceHash35 s store cut u sigma) s store)
      (h : (OpeningFrame5.start s.variant p.semanticState).address = a)
  | openSalt (e : SourceEntry36s (sourceHash35 s store cut u sigma) s store) (tree : TreeFlavour36s) (i : Nat)
      (b : i < 2^32)
      (h : (preludePointFrame36s (PreludePoint36s.salt e tree i b)).address = a)
  | openTree (p : ForestPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
      (h : forestPointAddress36s p = a)
  | openRow (p : OpeningRowPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
      (h : openingPointAddress36s p = a)
  | openQuery (p : QueryPoint36s (sourceHash35 s store cut u sigma) s store) (h : queryPointAddress36s p = a)
  | openRho (p : RhoPoint36s (sourceHash35 s store cut u sigma) s store) (h : rhoPointAddress36s p = a)
      (hmem : p.phase.val ≠ 0 → (OpeningFrame5.absorb p.state 32 []).address ∈ sourceWhole35 s store cut u sigma)

theorem read_class_cover56 (guard : sourcePublicCheck s.publicInput = true)
    (precheck : publicPrecheck21 s = true) (a : Bytes) (cls : ReadClass56 s store cut u sigma a) :
    CoverAt56 s u a := by
  cases cls with
  | prelude k target v reached hr nonShared =>
    obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ nonShared
    refine ⟨w, hw, ?_⟩
    rcases prelude_cover56 s store cut u sigma guard precheck k target reached a v hr w hw with ⟨sec, hs, hc⟩ | ⟨i, hi⟩
    · exact Or.inr ⟨k, sec, hs, hc⟩
    · exact Or.inl ⟨i, hi⟩
  | prefixPt p h => subst h; exact coverAt_of_tape56 s u _ (prefix_point_cover56 s store cut u sigma guard precheck p)
  | arith p h => subst h; exact coverAt_of_tape56 s u _ (arith_point_cover56' s store cut u sigma guard precheck p)
  | openStart p h => subst h; exact coverAt_of_tape56 s u _ (open_start_cover56 s store cut u sigma guard precheck p)
  | openSalt e tree i b h => subst h; exact salt_point_cover56 s u guard e tree i b
  | openTree p h => subst h; exact coverAt_of_tape56 s u _ (forest_point_cover56 s store cut u sigma guard p)
  | openRow p h => subst h; exact coverAt_of_tape56 s u _ (opening_row_cover56 s store cut u sigma guard p)
  | openQuery p h => subst h; exact coverAt_of_tape56 s u _ (query_point_cover56 s store cut u sigma guard precheck p)
  | openRho p h hmem => subst h; exact coverAt_of_tape56 s u _ (rho_point_cover56 s store cut u sigma guard precheck p hmem)

end Class

end PTOP.AspisPrivacyCertificate56kP

#print axioms PTOP.AspisPrivacyCertificate56kP.read_class_cover56
