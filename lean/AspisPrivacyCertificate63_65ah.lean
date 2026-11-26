import AspisPrivacyCertificate63_65v5
import AspisPrivacyCertificate63_65ag

noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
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







open PTOP.AspisPrivacyCertificate57eP

section Cover
variable {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
  (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)

/-- Every operand has an actual secret-field or native whole-answer source.
This is a construction predicate, not an adopted protocol row. -/
def SourceCover_role65 (a : Bytes) : Prop :=
  ∃ w ∈ windows56 s.publicInput.pubBytes.length a,
    (∃ b ∈ sourceWhole35 s store cut u sigma, sourceHash35 s store cut u sigma b = w) ∨ ∃ cn, CoinReadOrigin65 (sourceHash35 s store cut u sigma) s store a w cn

theorem sourceCover_of_whole_role65 (a : Bytes)
    (cover_added : WholeAnswerCover65 s store cut u sigma a) : SourceCover_role65 s store cut u sigma a := by
  obtain ⟨w,hw,b,hb,eq⟩ := cover_added
  exact ⟨w,hw,Or.inl ⟨b,hb,eq⟩⟩

/-- The prelude provenance with the common byte-layout windows. Conditions
are exactly those of the existing reached-prelude read theorem. -/
theorem prelude_operand_window_role65 (guard : sourcePublicCheck s.publicInput = true)
    (precheck : publicPrecheck21 s = true) (k : Nat) (target : Store)
    (reached : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (a : Bytes) (v : State)
    (hr : (a,v) ∈ (eval (sourceHash35 s store cut u sigma)
      (preludeProgram14m (attemptData7 (backbone21 s).data k target) s.publicInput)).1)
    (w : State) (hw : w ∈ windows56 s.publicInput.pubBytes.length a) :
    (∃ cn, CoinReadOrigin65 (sourceHash35 s store cut u sigma) s store a w cn) ∨
    ∃ b ∈ sourceWhole35 s store cut u sigma, sourceHash35 s store cut u sigma b = w := by
  obtain ⟨f,hfT,hfa,_⟩ := prelude_log_mem50 (sourceHash35 s store cut u sigma)
    (attemptData7 (backbone21 s).data k target) s.publicInput a v hr
  have hpub : PublicOperands35 s.publicInput f :=
    prelude_trace_public50 ⟨s.publicInput,(attemptData7 (backbone21 s).data k target).variant⟩
      _ _ _ _ _ _ f hfT
  subst hfa
  rcases prelude_operand_role65 s store cut u sigma guard precheck k target reached f.address v hr w
    ((windows56_iff_windows50 s.publicInput guard f hpub w).mp hw) with ⟨cn,source⟩ | source
  · exact Or.inl ⟨cn,CoinReadOrigin65.prelude source⟩
  · exact Or.inr source

theorem salt_point_source_role65 (guard : sourcePublicCheck s.publicInput = true)
    (e : SourceEntry36s (sourceHash35 s store cut u sigma) s store) (tree : TreeFlavour36s) (i : Nat) (b : i < 2^32) :
    SourceCover_role65 s store cut u sigma (preludePointFrame36s (PreludePoint36s.salt e tree i b)).address := by
  have hk : e.attempt < 8 := by
    have := reached_range50 _ _ 8 0 store e.attempt e.target e.reached
    omega
  have hpub := prelude_point_operands36s (sourceHash35 s store cut u sigma) s store (PreludePoint36s.salt e tree i b)
  unfold SourceCover_role65
  rw [windows56_frame s.publicInput guard _ hpub]
  obtain ⟨fill,chosen,_,_,_⟩ := getSecrets_exact_fill65 (s.data e.attempt).coins
    (s.data e.attempt).available e.entry.sec e.entry.secrets
  refine ⟨e.entry.sec.saltSeed, ?_, Or.inr ⟨_,CoinReadOrigin65.salt e hk tree i b fill chosen⟩⟩
  simp [preludePointFrame36s, designated50]

theorem binding_point_source_role65 (guard : sourcePublicCheck s.publicInput = true)
    (e : SourceEntry36s (sourceHash35 s store cut u sigma) s store) :
    SourceCover_role65 s store cut u sigma (preludePointFrame36s (PreludePoint36s.poolBinding e)).address := by
  have hk : e.attempt < 8 := by
    have := reached_range50 _ _ 8 0 store e.attempt e.target e.reached
    omega
  have hpub := prelude_point_operands36s (sourceHash35 s store cut u sigma) s store (PreludePoint36s.poolBinding e)
  unfold SourceCover_role65
  rw [windows56_frame s.publicInput guard _ hpub]
  refine ⟨e.entry.sec.nonce, ?_, Or.inr ⟨_,CoinReadOrigin65.binding e hk⟩⟩
  simp [preludePointFrame36s, designated50, bindingFrame]
  rfl

theorem read_class_source_role65 (guard : sourcePublicCheck s.publicInput = true)
    (precheck : publicPrecheck21 s = true) (a : Bytes) (cls : ReadClass57 s store cut u sigma a) :
    SourceCover_role65 s store cut u sigma a := by
  cases cls with
  | openBinding e h => subst h; exact binding_point_source_role65 s store cut u sigma guard e
  | base cls =>
    cases cls with
    | prelude k target v reached hr nonShared =>
      have hk8 : k < 8 := by
        have := reached_range50 _ _ 8 0 store k target reached
        omega
      obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ nonShared
      refine ⟨w, hw, ?_⟩
      rcases prelude_operand_window_role65 s store cut u sigma guard precheck k target reached a v hr w hw with
        ⟨cn, source⟩ | ⟨i, hi⟩
      · exact Or.inr ⟨cn, source⟩
      · exact Or.inl ⟨i, hi⟩
    | prefixPt p h => subst h; exact sourceCover_of_whole_role65 s store cut u sigma _ (prefix_point_source65 s store cut u sigma guard precheck p)
    | arith p h => subst h; exact sourceCover_of_whole_role65 s store cut u sigma _ (arith_point_source65 s store cut u sigma guard precheck p
      (arith_first_state56 s store cut u sigma precheck p.attempt p.target p.reached p.pre))
    | openStart p h => subst h; exact sourceCover_of_whole_role65 s store cut u sigma _ (open_start_source65 s store cut u sigma guard precheck p)
    | openSalt e tree i b h => subst h; exact salt_point_source_role65 s store cut u sigma guard e tree i b
    | openTree p h => subst h; exact sourceCover_of_whole_role65 s store cut u sigma _ (forest_point_source65 s store cut u sigma guard p)
    | openRow p h => subst h; exact sourceCover_of_whole_role65 s store cut u sigma _ (opening_row_source65 s store cut u sigma guard p)
    | openQuery p h => subst h; exact sourceCover_of_whole_role65 s store cut u sigma _ (query_point_source65 s store cut u sigma guard precheck p)
    | openRho p h hmem =>
      subst h; exact sourceCover_of_whole_role65 s store cut u sigma _ (rho_point_source65 s store cut u sigma guard precheck p hmem)

/-- Every non-statement read of the labelled log of the guarded call is covered (bounded coins). -/
theorem labelled_read_source_role65 (guard : sourcePublicCheck s.publicInput = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (e : (Occurrence33 × Bytes) × State)
    (member : e ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut u sigma)) (guarded33 s store)).1)
    (hne : e.1.2 ≠ s.publicInput.pubBytes) : SourceCover_role65 s store cut u sigma e.1.2 := by
  have precheck := (labelled_guarded_read_attempt36s _ s store e member).1
  rcases labelled_read_class57 s store cut u sigma guard c2width e member with h | h
  · exact (hne h).elim
  · exact read_class_source_role65 s store cut u sigma guard precheck _ h


end Cover

#print axioms sourceCover_of_whole_role65
#print axioms prelude_operand_window_role65
#print axioms salt_point_source_role65
#print axioms binding_point_source_role65
#print axioms read_class_source_role65
#print axioms labelled_read_source_role65
end PTOP.AspisPrivacyCertificate62
