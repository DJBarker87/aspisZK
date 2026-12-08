import R2LGuards2Rows
import R2LGuards2ActiveMasks
import R2LGuards2Transcript
import R2LGuards2PublicWeights
import R2LGuardsCoverage
import R2LGuardsNode
import R2LGuardsRaw
import R2LGuardsCallSites

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31 PVSim.SourceGuard PTOP.R2L
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
attribute [local instance] Classical.propDecidable
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

/-- Unified code-determined public record for all five guards under `GuardLibraryRows2`. -/
def issuedGuardRecord2 {Ch : Type} (R : GuardLibraryRows2)
    (payload : PTOP.GuardModel.Public Ch)
    (alpha : Array K 10#usize)
    (z : Array aspis_core.circle.SecureCirclePoint 2#usize)
    (gamma kappa alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (queries : Array U32 22#usize) :
    PTOP.GuardModel.Public Ch :=
  { issuedTraceRecord payload alpha z queries R.toRevBits with
    gamma := absWide gamma
    kappa := absWide kappa
    alpha0 := absWide alpha0
    alpha1 := absWide alpha1
    queries := fun q => (queries.val[q.val]!).val
    node := lineNodeWide R.toPlatform }

theorem issuedGuardRecord2_early {Ch : Type} (R : GuardLibraryRows2)
    (payload : PTOP.GuardModel.Public Ch)
    (alpha : Array K 10#usize)
    (z : Array aspis_core.circle.SecureCirclePoint 2#usize)
    (gamma kappa alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (queries : Array U32 22#usize) :
    issuedEarlyRecord (issuedGuardRecord2 R payload alpha z gamma kappa alpha0 alpha1 queries) alpha =
      issuedGuardRecord2 R payload alpha z gamma kappa alpha0 alpha1 queries := rfl

theorem issuedGuardRecord2_trace {Ch : Type} (R : GuardLibraryRows2)
    (payload : PTOP.GuardModel.Public Ch)
    (alpha : Array K 10#usize)
    (z : Array aspis_core.circle.SecureCirclePoint 2#usize)
    (gamma kappa alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (queries : Array U32 22#usize) :
    issuedTraceRecord (issuedGuardRecord2 R payload alpha z gamma kappa alpha0 alpha1 queries)
        alpha z queries R.toRevBits =
      issuedGuardRecord2 R payload alpha z gamma kappa alpha0 alpha1 queries := rfl

/-- `B_guard4` result theorem without `reserve72`, `sortTotal`, or `dedupTotal`:
uses the per-execution return condition `ActiveRowMasksReturned` (which discharges
`pool_v1_pair_forest_copy_active_row_masks_v1 = ok (.Ok COPY_ACTIVE_ROW_MASKS)` via
the owner-adopted rows `PlatformWord64`, `StdVecReserveContents`,
`StdSortUnstableU16Adopted16Nov`, `StdVecDedupU16Adopted16Nov`). -/
theorem B_guard4_result_exec {Ch : Type} (R : GuardLibraryRows2)
    (hactive_masks : ActiveRowMasksReturned)
    (c : PTOP.GuardModel.Public Ch)
    (w : weights.Weights) (alpha : Aeneas.Std.Array aspis_core.field.QM31 10#usize)
    (publicWeights : Slice aspis_core.field.wide_exact.WideExact)
    (gamma alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (queries : Aeneas.Std.Array U32 22#usize) (raw raw1 : RawTrace)
    (hw : prover.guard_weight_columns zeroGuardRaw w 7#usize = ok raw)
    (hq : prover.guard_query_columns raw alpha queries = ok (.Ok (), raw1))
    (hcov : CoverageSemanticsMatches c alpha)
    (hact : ActiveMasksMatch c aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS)
    (hgamma_c : CanonWideExact gamma) (hgamma_e : absWide gamma = c.gamma)
    (hagg_in : AggregateInputsMatch R.toPlatform c raw1 w publicWeights alpha0 alpha1 queries) :
    prover.guard4.check w alpha publicWeights gamma alpha0 alpha1 queries =
      ok (decide (PTOP.GuardModel.guard4Fixed c)) := by
  let active := aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS
  have hmasks : aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1 =
      ok (.Ok active) :=
    dynamicActiveMasksMatchPinned_of_rows2 R hactive_masks
  have hrow0 : (active[0]! &&& 1#u16) = 0#u16 := pinned_row0_inactive
  rw [guard4_check_spec]
  simp only [guard4Program, hmasks, bind_ok, hrow0, ite_true, hw, hq]
  dsimp! only
  have hpad : prover.guard4.padding_rank raw1 active =
      ok (decide (PTOP.EndLinkPivot.G4aAt 0 (PTOP.GuardModel.matricesFixed c))) := by
    have hpad_corr := guard4_padding_corr R.toPlatform c raw1 active
      hagg_in.raw_canon hagg_in.raw_match hact
    rw [guard4_padding_rank_spec R.toPlatform]
    obtain ⟨Inv, stepProp, hinv0, hstep, hiff⟩ := hpad_corr
    have hprog : ∀ (k : Usize), k.val < 94 → (Usize.wrapping_add k 1#usize).val = k.val + 1 :=
      fun k hk => indexed_usize_progress R.toPlatform 94 (by decide) k hk
    rw [paddingRankOuterModel_invariant R.toPlatform raw1 active Inv stepProp hstep 94 _ 0#usize hinv0 hprog]
    apply congrArg Result.ok
    apply decide_eq_decide.mpr
    simpa [show (0#usize).val = 0 from rfl] using hiff
  have hagg : prover.guard4.aggregate_rank raw1 active w publicWeights alpha0 alpha1 queries =
      ok (decide (PTOP.EndLink.G4e (PTOP.GuardModel.matricesFixed c))) := by
    have hagg_corr := guard4_agg_corr R.toPlatform R.toOptBranch c raw1 w publicWeights alpha0 alpha1 queries hagg_in
    rw [guard4_aggregate_rank_spec R.toPlatform]
    obtain ⟨fb, w1, a0, a1, table1, Match, hfb, hw1, ha0, ha1, htbl, hm0, hrank, hused, hstep⟩ := hagg_corr
    dsimp only
    rw [hfb, bind_ok]
    change (do
        let w1 ← prover.fold publicWeights alpha0 true
        let a0 ← weights.powers 4#usize alpha0
        let a1 ← weights.powers 4#usize alpha1
        let table0 := Aeneas.Std.Array.repeat 1024#usize
          (Aeneas.Std.Array.repeat 21#usize aspis_core.field.wide_exact.WideExact.ZERO)
        let table1 ← indexedModel 1024 (fun i : Usize => i.val)
          (fun i => Usize.wrapping_add i 1#usize)
          (aggregateRank0Action raw1 w publicWeights w1 a0) 1024 table0 0#usize
        let basis0 : prover.guard4.TailBasis :=
          { columns := Aeneas.Std.Array.repeat 21#usize
              (Aeneas.Std.Array.repeat 21#usize aspis_core.field.wide_exact.WideExact.ZERO),
            used := Aeneas.Std.Array.repeat 21#usize false,
            rank := 0#usize }
        let (result, ok1) ←
          aggregateRankOuterModel queries fb a0 a1 table1 2 basis0 0#usize true
        if ok1 then
          if result.rank = 18#usize then Aeneas.Std.Array.index_usize result.used 0#usize
          else ok false
        else ok false) = _
    simp only [hw1, bind_tc_eq, bind_ok, ha0, ha1]
    simp only [htbl, bind_tc_eq, bind_ok]
    obtain ⟨r', b', ok', houter, hok', hno'⟩ :=
      aggregateRankOuterModel_invariant R.toPlatform (PTOP.GuardModel.matricesFixed c) queries fb a0 a1 table1
        Match hrank hstep _ (PTOP.EndLink.emptyState FieldInstance54.WideE 21) hm0
    rw [houter, bind_ok]; dsimp! only
    cases ok' with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have hne : ¬ PTOP.EndLink.G4e (PTOP.GuardModel.matricesFixed c) := hno' rfl
      simp [hne]
    | true =>
      obtain ⟨hm', hiff⟩ := hok' rfl
      simp only [ite_true]
      by_cases h18 : r'.rank = 18#usize
      · have hb18 : b'.rank = 18 := by rw [← hrank r' b' hm', h18]; rfl
        rw [if_pos h18, hused r' b' hm' h18]
        apply congrArg Result.ok
        change decide (b'.used 0 = true) = decide (PTOP.EndLink.G4e (PTOP.GuardModel.matricesFixed c))
        apply decide_eq_decide.mpr
        rw [PTOP.EndLink.G4e, hiff]
        simp [hb18]
      · have hb18 : b'.rank ≠ 18 := by
          intro heq
          apply h18
          apply UScalar.eq_of_val_eq
          rw [hrank r' b' hm', heq]
          rfl
        rw [if_neg h18]
        have hne : ¬ PTOP.EndLink.G4e (PTOP.GuardModel.matricesFixed c) := by
          rw [PTOP.EndLink.G4e, hiff]
          intro ⟨h, _⟩
          exact hb18 h
        simp [hne]
  have hsem : prover.guard4.semantic_rank raw1 alpha active gamma =
      ok (decide (PTOP.EndLink.G4b (PTOP.GuardModel.matricesFixed c) ∧
        PTOP.EndLink.G4c (PTOP.GuardModel.matricesFixed c) ∧
        PTOP.EndLink.G4d (PTOP.GuardModel.matricesFixed c))) :=
    guard4_semantic_rank_eq R.toPlatform c raw1 alpha active gamma
      hagg_in.raw_canon hagg_in.raw_match hcov hact hgamma_c hgamma_e
  rw [hpad, hagg, hsem, guard4_rank_values]
  apply congrArg Result.ok
  have hrow0m := model_row0Inactive_always_true c
  by_cases ha : PTOP.EndLinkPivot.G4aAt 0 (PTOP.GuardModel.matricesFixed c) <;>
    by_cases he : PTOP.EndLink.G4e (PTOP.GuardModel.matricesFixed c) <;>
    by_cases hbcd : PTOP.EndLink.G4b (PTOP.GuardModel.matricesFixed c) ∧
      PTOP.EndLink.G4c (PTOP.GuardModel.matricesFixed c) ∧
      PTOP.EndLink.G4d (PTOP.GuardModel.matricesFixed c) <;>
    simp [ha, he, hbcd, PTOP.GuardModel.guard4Fixed, PTOP.EndLinkPivot.Guard4PassAt, hrow0m]

/-! ### Call Site 1: `prover.check_extra_mask_challenges` (`B_extra`, `B_early16`, `B_guard3`) -/

theorem check_extra_mask_challenges_decision2 {Ch : Type}
    (R : GuardLibraryRows2) (hAny : StdIteratorAnyRangeUsize) (hPair : StdPairEqUsize)
    (hactive_masks : ActiveRowMasksReturned)
    (payload : PTOP.GuardModel.Public Ch)
    (point : Array K 10#usize) (ca : ValuePointCanonical point) :
    prover.check_extra_mask_challenges 9#u32 point =
      ok (if decide (AspisRefine.CompleteV2Guard.ExtraFullRank
              (iota (absQM31 point.val[8]!)) (iota (absQM31 point.val[9]!)) ∧
            PTOP.GuardModel.early16 (issuedEarlyRecord payload point) ∧
            PTOP.GuardModel.earlySearch (issuedEarlyRecord payload point))
          then core.result.Result.Ok ()
          else core.result.Result.Err r1_wire.Error.ActivePole) := by
  unfold prover.check_extra_mask_challenges
  rw [if_pos rfl]
  have h8 : Array.index_usize point 8#usize = ok point.val[8]! := by
    unfold Array.index_usize
    have hlt : 8 < point.val.length := by rw [point.property]; decide
    simp [Array.getElem?_Usize_eq, List.getElem?_eq_getElem hlt,
      getElem!_pos point.val 8 hlt]
  have h9 : Array.index_usize point 9#usize = ok point.val[9]! := by
    unfold Array.index_usize
    have hlt : 9 < point.val.length := by rw [point.property]; decide
    simp [Array.getElem?_Usize_eq, List.getElem?_eq_getElem hlt,
      getElem!_pos point.val 9 hlt]
  have hextra := B_extra_result R.toPlatform point.val[8]! point.val[9]!
    (ca 8 (by decide)) (ca 9 (by decide))
  have hearly := B_early16_result hAny hPair R.toPlatform payload point ca
  have hguard3 := B_guard3_result R.toPlatform payload point ca
    (dynamicActiveMasksMatchPinned_of_rows2 R hactive_masks)
  rw [h8, bind_ok, h9, bind_ok, hextra, bind_ok]
  by_cases hE : AspisRefine.CompleteV2Guard.ExtraFullRank
      (iota (absQM31 point.val[8]!)) (iota (absQM31 point.val[9]!))
  · simp only [hE, decide_true, ite_true, true_and, hearly, bind_ok]
    by_cases h16 : PTOP.GuardModel.early16 (issuedEarlyRecord payload point)
    · simp only [h16, decide_true, ite_true, true_and, hguard3, bind_ok]
      by_cases h3 : PTOP.GuardModel.earlySearch (issuedEarlyRecord payload point)
      · simp only [h3, decide_true, ite_true]
      · simp only [h3, decide_false, Bool.false_eq_true, ite_false]
    · simp only [h16, decide_false, Bool.false_eq_true, ite_false, false_and]
  · simp only [hE, decide_false, Bool.false_eq_true, ite_false, false_and]

/-! ### Call Site 2: `prover.prove_from_semantics` (`B_trace`, `B_guard4`) -/

theorem B_guard4_at_call_site2 {Ch H : Type}
    (R : GuardLibraryRows2) (hactive_masks : ActiveRowMasksReturned)
    (payload : PTOP.GuardModel.Public Ch)
    (inst : aspis_core.digest.Digest32 H)
    (sem : host_semantic.BuiltSemantics H) (hP3 : Package3SemanticInputsCanonical sem)
    (t t1 t2 t3 t4 t5 : transcript.Transcript H)
    (s2 s5 s9 s19 s22 : Slice U8)
    (gamma kappa alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (w : weights.Weights)
    (val1 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (queries : Array U32 22#usize)
    (hgamma : transcript.Transcript.scalar inst t 27#u8 s2 true = ok (gamma, t1))
    (hw_new : weights.Weights.new .S2 sem.alpha sem.z = ok (.Ok w))
    (hkappa : transcript.Transcript.scalar inst t1 28#u8 s5 false = ok (kappa, t2))
    (hmat : weights.Weights.materialize w kappa = ok (.Ok val1))
    (halpha0 : transcript.Transcript.scalar inst t2 29#u8 s9 false = ok (alpha0, t3))
    (halpha1 : transcript.Transcript.scalar inst t3 30#u8 s19 false = ok (alpha1, t4))
    (hqueries : transcript.Transcript.queries inst t4 31#u8 s22 = ok (.Ok queries, t5)) :
    prover.guard4.check w sem.alpha (alloc.vec.Vec.deref val1) gamma alpha0 alpha1 queries =
      ok (decide (PTOP.GuardModel.guard4Fixed
        (issuedGuardRecord2 R payload sem.alpha sem.z gamma kappa alpha0 alpha1 queries))) := by
  let c := issuedGuardRecord2 R payload sem.alpha sem.z gamma kappa alpha0 alpha1 queries
  have hEarly : issuedEarlyRecord c sem.alpha = c :=
    issuedGuardRecord2_early R payload sem.alpha sem.z gamma kappa alpha0 alpha1 queries
  have hTrace : issuedTraceRecord c sem.alpha sem.z queries R.toRevBits = c :=
    issuedGuardRecord2_trace R payload sem.alpha sem.z gamma kappa alpha0 alpha1 queries
  have hgamma_c : CanonWideExact gamma := transcript_scalar_canon inst t t1 27#u8 s2 true gamma hgamma
  have hkappa_c : CanonWideExact kappa := transcript_scalar_canon inst t1 t2 28#u8 s5 false kappa hkappa
  have halpha0_c : CanonWideExact alpha0 := transcript_scalar_canon inst t2 t3 29#u8 s9 false alpha0 halpha0
  have halpha1_c : CanonWideExact alpha1 := transcript_scalar_canon inst t3 t4 30#u8 s19 false alpha1 halpha1
  have hqr : QueriesInRange queries := transcript_queries_in_range2 R inst t4 t5 31#u8 s22 queries hqueries
  obtain ⟨⟨raw, raw1, hw, hq, hraw_c, hraw_m⟩, hraw_all⟩ :=
    guard4_raw_and_weights R.toPlatform c sem.alpha hP3.1 sem.z hP3.2 w hw_new queries hqr
      R.toRevBits hTrace
  have hcov : CoverageSemanticsMatches c sem.alpha :=
    coverageSemanticsMatches_of_early R.toPlatform c sem.alpha hP3.1 hEarly
  have hact : ActiveMasksMatch c aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS :=
    activeMasksMatch_pinned c (fun r hr => by
      rw [← hTrace]; exact issued_trace_inactive c sem.alpha sem.z queries R.toRevBits r hr)
  obtain ⟨hpubw_len, hpubw_c, hpubw_e⟩ :=
    materialize_public_weights_spec2 R c w kappa hkappa_c rfl val1 hmat hraw_all
  have hagg : AggregateInputsMatch R.toPlatform c raw1 w (alloc.vec.Vec.deref val1) alpha0 alpha1 queries := {
    raw_canon := hraw_c
    raw_match := hraw_m
    queries_lt := fun q => by
      have h := hqr q.val q.isLt
      rw [Array.getElem!_Nat_eq]
      omega
    queries_eq := fun q => by simp only [Array.getElem!_Nat_eq]; rfl
    line_node_eq := fun idx hidx => line_node_eq_of_wide R.toPlatform idx hidx
    pubw_len := hpubw_len
    pubw_canon := hpubw_c
    pubw_eq := hpubw_e
    alpha0_canon := halpha0_c
    alpha0_eq := rfl
    alpha1_canon := halpha1_c
    alpha1_eq := rfl
    row_order := row_order_of_chart R.toPlatform c rfl
    w0_eq := fun j => by
      have h0 := hraw_all j 0
      have h0u : Usize.ofNatCore (0 : Fin 7).val (by scalar_tac) = 0#usize :=
        UScalar.eq_of_val_eq rfl
      rw [h0u] at h0
      exact h0 }
  exact B_guard4_result_exec R hactive_masks
    c w sem.alpha (alloc.vec.Vec.deref val1) gamma alpha0 alpha1 queries raw raw1
    hw hq hcov hact hgamma_c rfl hagg

theorem B_trace_at_call_site2 {Ch H : Type}
    (R : GuardLibraryRows2) (hAny : StdIteratorAnyRangeUsize) (hPair : StdPairEqUsize)
    (payload : PTOP.GuardModel.Public Ch)
    (inst : aspis_core.digest.Digest32 H)
    (sem : host_semantic.BuiltSemantics H) (hP3 : Package3SemanticInputsCanonical sem)
    (t4 t5 : transcript.Transcript H) (s22 : Slice U8)
    (gamma kappa alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (w : weights.Weights) (queries : Array U32 22#usize)
    (hw_new : weights.Weights.new .S2 sem.alpha sem.z = ok (.Ok w))
    (hqueries : transcript.Transcript.queries inst t4 31#u8 s22 = ok (.Ok queries, t5)) :
    prover.trace_guard w sem.alpha queries =
      ok (if decide (PTOP.GuardModel.traceGuard
            (issuedGuardRecord2 R payload sem.alpha sem.z gamma kappa alpha0 alpha1 queries))
          then core.result.Result.Ok ()
          else core.result.Result.Err verifier.Error.Rejected) := by
  let c := issuedGuardRecord2 R payload sem.alpha sem.z gamma kappa alpha0 alpha1 queries
  have hqr : QueriesInRange queries := transcript_queries_in_range2 R inst t4 t5 31#u8 s22 queries hqueries
  have hbt := B_trace_result hAny hPair R.toPlatform c sem.alpha hP3.1 sem.z hP3.2 w hw_new queries hqr R.toRevBits
  have hTrace : issuedTraceRecord c sem.alpha sem.z queries R.toRevBits = c :=
    issuedGuardRecord2_trace R payload sem.alpha sem.z gamma kappa alpha0 alpha1 queries
  rw [hTrace] at hbt
  exact hbt

/-! ### Combined Five-Guard Theorem at the Two Emitted Prover Call Sites -/

/-- Combined five-guard decision theorem with owner-aligned library assumptions:
uses `GuardLibraryRows2` (7 owner-adopted rows + 1 remaining row `StdVecTryReserveExactContents`),
the per-execution allocation/return condition `ActiveRowMasksReturned` (replacing the rejected
`reserve72` row as well as `sortTotal` and `dedupTotal`), and the single package-3 interface
predicate `Package3SemanticInputsCanonical sem`. -/
theorem all_five_guards_decision2 {Ch H : Type}
    (R : GuardLibraryRows2) (hAny : StdIteratorAnyRangeUsize) (hPair : StdPairEqUsize)
    (hactive_masks : ActiveRowMasksReturned)
    (payload : PTOP.GuardModel.Public Ch)
    (inst : aspis_core.digest.Digest32 H)
    (sem : host_semantic.BuiltSemantics H) (hP3 : Package3SemanticInputsCanonical sem)
    (t t1 t2 t3 t4 t5 : transcript.Transcript H)
    (s2 s5 s9 s19 s22 : Slice U8)
    (gamma kappa alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (w : weights.Weights)
    (val1 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (queries : Array U32 22#usize)
    (hgamma : transcript.Transcript.scalar inst t 27#u8 s2 true = ok (gamma, t1))
    (hw_new : weights.Weights.new .S2 sem.alpha sem.z = ok (.Ok w))
    (hkappa : transcript.Transcript.scalar inst t1 28#u8 s5 false = ok (kappa, t2))
    (hmat : weights.Weights.materialize w kappa = ok (.Ok val1))
    (halpha0 : transcript.Transcript.scalar inst t2 29#u8 s9 false = ok (alpha0, t3))
    (halpha1 : transcript.Transcript.scalar inst t3 30#u8 s19 false = ok (alpha1, t4))
    (hqueries : transcript.Transcript.queries inst t4 31#u8 s22 = ok (.Ok queries, t5)) :
    let c := issuedGuardRecord2 R payload sem.alpha sem.z gamma kappa alpha0 alpha1 queries
    (prover.check_extra_mask_challenges 9#u32 sem.alpha =
      ok (if decide (AspisRefine.CompleteV2Guard.ExtraFullRank
              (iota (absQM31 sem.alpha.val[8]!)) (iota (absQM31 sem.alpha.val[9]!)) ∧
            PTOP.GuardModel.early16 c ∧ PTOP.GuardModel.earlySearch c)
          then core.result.Result.Ok ()
          else core.result.Result.Err r1_wire.Error.ActivePole)) ∧
    (lateGuardsGate w sem.alpha (alloc.vec.Vec.deref val1) gamma alpha0 alpha1 queries =
      ok (if decide (PTOP.GuardModel.traceGuard c ∧ PTOP.GuardModel.guard4Fixed c)
          then core.result.Result.Ok ()
          else core.result.Result.Err verifier.Error.Rejected)) := by
  intro c
  have hEarly : issuedEarlyRecord c sem.alpha = c :=
    issuedGuardRecord2_early R payload sem.alpha sem.z gamma kappa alpha0 alpha1 queries
  constructor
  · have h1 := check_extra_mask_challenges_decision2 R hAny hPair hactive_masks c sem.alpha hP3.1
    rw [hEarly] at h1
    exact h1
  · unfold lateGuardsGate
    have htr : prover.trace_guard w sem.alpha queries =
        ok (if decide (PTOP.GuardModel.traceGuard c)
            then core.result.Result.Ok ()
            else core.result.Result.Err verifier.Error.Rejected) :=
      B_trace_at_call_site2 R hAny hPair payload inst sem hP3 t4 t5 s22
        gamma kappa alpha0 alpha1 w queries hw_new hqueries
    have hg4 : prover.guard4.check w sem.alpha (alloc.vec.Vec.deref val1) gamma alpha0 alpha1 queries =
        ok (decide (PTOP.GuardModel.guard4Fixed c)) :=
      B_guard4_at_call_site2 R hactive_masks payload inst sem hP3 t t1 t2 t3 t4 t5
        s2 s5 s9 s19 s22 gamma kappa alpha0 alpha1 w val1 queries
        hgamma hw_new hkappa hmat halpha0 halpha1 hqueries
    rw [htr, bind_ok]
    by_cases hT : PTOP.GuardModel.traceGuard c
    · simp only [hT, decide_true, ite_true, true_and,
        core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok]
      rw [hg4, bind_ok]
      by_cases hG : PTOP.GuardModel.guard4Fixed c
      · simp [hG]
      · simp [hG]
    · simp [hT, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame]

#print axioms B_guard4_result_exec
#print axioms check_extra_mask_challenges_decision2
#print axioms B_trace_at_call_site2
#print axioms B_guard4_at_call_site2
#print axioms all_five_guards_decision2

end PTOP.R2L.C
end
