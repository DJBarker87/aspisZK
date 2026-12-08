import R2LBridgeRow0
import R2LBridge4Padding
import R2LBridge4Semantic
import R2LBridge4Aggregate

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31 PTOP.R2L
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
attribute [local instance] Classical.propDecidable

/-- Unconditional `B_guard4` result theorem: NO `Guard4PaddingCorr`, NO `Guard4AggCorr`,
    NO `Guard4SemCorr`, NO `hmasks`, and NO `hrow0` hypotheses.
    Only the adopted stdlib contracts (from `R2LBridgeRow0` + `OptionTryBranchSome`),
    the raw-trace setup (`hw`, `hq`), and explicit input-binding hypotheses relating the
    Rust arguments to `c : PTOP.GuardModel.Public Ch`. -/
theorem B_guard4_result_uncond {Ch : Type} (platform : I1.PlatformWord64)
    (tryReserveContents : I2.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (sortTotal : StdSortUnstableU16Total)
    (sortRow : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : StdVecDedupU16Total)
    (dedupRow : I3.StdVecDedupU16Adopted16Nov)
    (hbranch : OptionTryBranchSome)
    (c : PTOP.GuardModel.Public Ch)
    (w : weights.Weights) (alpha : Aeneas.Std.Array aspis_core.field.QM31 10#usize)
    (publicWeights : Slice aspis_core.field.wide_exact.WideExact)
    (gamma alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (queries : Aeneas.Std.Array U32 22#usize) (raw raw1 : RawTrace)
    (hw : prover.guard_weight_columns zeroGuardRaw w 7#usize = ok raw)
    (hq : prover.guard_query_columns raw alpha queries = ok (.Ok (), raw1))
    (hcov : CoverageSemanticsMatches c alpha)
    (hact : ActiveMasksMatch c
      (activeRowMasksV1 platform tryReserveContents reserve72 sortTotal sortRow dedupTotal dedupRow))
    (hgamma_c : CanonWideExact gamma) (hgamma_e : absWide gamma = c.gamma)
    (hagg_in : AggregateInputsMatch platform c raw1 w publicWeights alpha0 alpha1 queries) :
    prover.guard4.check w alpha publicWeights gamma alpha0 alpha1 queries =
      ok (decide (PTOP.GuardModel.guard4Fixed c)) := by
  let active := activeRowMasksV1 platform tryReserveContents reserve72 sortTotal sortRow dedupTotal dedupRow
  have hmasks : aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1 =
      ok (.Ok active) :=
    activeRowMasksV1_spec platform tryReserveContents reserve72 sortTotal sortRow dedupTotal dedupRow
  have hrow0 : (active[0]! &&& 1#u16) = 0#u16 :=
    activeRowMasksV1_row0_inactive platform tryReserveContents reserve72 sortTotal sortRow dedupTotal dedupRow
  -- 0. Unfold guard4.check via guard4_check_spec and discharge masks, row0, raw, queries.
  rw [guard4_check_spec]
  simp only [guard4Program, hmasks, bind_ok, hrow0, ite_true, hw, hq]
  dsimp! only
  -- 1. Padding rank (`G4aAt 0`) via `guard4_padding_corr`.
  have hpad : prover.guard4.padding_rank raw1 active =
      ok (decide (PTOP.EndLinkPivot.G4aAt 0 (PTOP.GuardModel.matricesFixed c))) := by
    have hpad_corr := guard4_padding_corr platform c raw1 active
      hagg_in.raw_canon hagg_in.raw_match hact
    rw [guard4_padding_rank_spec platform]
    obtain ⟨Inv, stepProp, hinv0, hstep, hiff⟩ := hpad_corr
    have hprog : ∀ (k : Usize), k.val < 94 → (Usize.wrapping_add k 1#usize).val = k.val + 1 :=
      fun k hk => indexed_usize_progress platform 94 (by decide) k hk
    rw [paddingRankOuterModel_invariant platform raw1 active Inv stepProp hstep 94 _ 0#usize hinv0 hprog]
    apply congrArg Result.ok
    apply decide_eq_decide.mpr
    simpa [show (0#usize).val = 0 from rfl] using hiff
  -- 2. Aggregate rank (`G4e`) via `guard4_agg_corr`.
  have hagg : prover.guard4.aggregate_rank raw1 active w publicWeights alpha0 alpha1 queries =
      ok (decide (PTOP.EndLink.G4e (PTOP.GuardModel.matricesFixed c))) := by
    have hagg_corr := guard4_agg_corr platform hbranch c raw1 w publicWeights alpha0 alpha1 queries hagg_in
    rw [guard4_aggregate_rank_spec platform]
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
      aggregateRankOuterModel_invariant platform (PTOP.GuardModel.matricesFixed c) queries fb a0 a1 table1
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
  -- 3. Semantic rank (`G4b ∧ G4c ∧ G4d`) directly via `guard4_semantic_rank_eq`.
  have hsem : prover.guard4.semantic_rank raw1 alpha active gamma =
      ok (decide (PTOP.EndLink.G4b (PTOP.GuardModel.matricesFixed c) ∧
        PTOP.EndLink.G4c (PTOP.GuardModel.matricesFixed c) ∧
        PTOP.EndLink.G4d (PTOP.GuardModel.matricesFixed c))) :=
    guard4_semantic_rank_eq platform c raw1 alpha active gamma
      hagg_in.raw_canon hagg_in.raw_match hcov hact hgamma_c hgamma_e
  -- 4. Combine via `guard4_rank_values` and `model_row0Inactive_always_true`.
  rw [hpad, hagg, hsem, guard4_rank_values]
  apply congrArg Result.ok
  have hrow0m := model_row0Inactive_always_true c
  by_cases ha : PTOP.EndLinkPivot.G4aAt 0 (PTOP.GuardModel.matricesFixed c) <;>
    by_cases he : PTOP.EndLink.G4e (PTOP.GuardModel.matricesFixed c) <;>
    by_cases hbcd : PTOP.EndLink.G4b (PTOP.GuardModel.matricesFixed c) ∧
      PTOP.EndLink.G4c (PTOP.GuardModel.matricesFixed c) ∧
      PTOP.EndLink.G4d (PTOP.GuardModel.matricesFixed c) <;>
    simp [ha, he, hbcd, PTOP.GuardModel.guard4Fixed, PTOP.EndLinkPivot.Guard4PassAt, hrow0m]

/-- Unconditional `B_guard4` (acceptance iff). -/
theorem B_guard4_uncond {Ch : Type} (platform : I1.PlatformWord64)
    (tryReserveContents : I2.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (sortTotal : StdSortUnstableU16Total)
    (sortRow : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : StdVecDedupU16Total)
    (dedupRow : I3.StdVecDedupU16Adopted16Nov)
    (hbranch : OptionTryBranchSome)
    (c : PTOP.GuardModel.Public Ch)
    (w : weights.Weights) (alpha : Aeneas.Std.Array aspis_core.field.QM31 10#usize)
    (publicWeights : Slice aspis_core.field.wide_exact.WideExact)
    (gamma alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (queries : Aeneas.Std.Array U32 22#usize) (raw raw1 : RawTrace)
    (hw : prover.guard_weight_columns zeroGuardRaw w 7#usize = ok raw)
    (hq : prover.guard_query_columns raw alpha queries = ok (.Ok (), raw1))
    (hcov : CoverageSemanticsMatches c alpha)
    (hact : ActiveMasksMatch c
      (activeRowMasksV1 platform tryReserveContents reserve72 sortTotal sortRow dedupTotal dedupRow))
    (hgamma_c : CanonWideExact gamma) (hgamma_e : absWide gamma = c.gamma)
    (hagg_in : AggregateInputsMatch platform c raw1 w publicWeights alpha0 alpha1 queries) :
    prover.guard4.check w alpha publicWeights gamma alpha0 alpha1 queries = ok true ↔
      PTOP.GuardModel.guard4Fixed c := by
  rw [B_guard4_result_uncond platform tryReserveContents reserve72 sortTotal sortRow dedupTotal dedupRow
    hbranch c w alpha publicWeights gamma alpha0 alpha1 queries raw raw1 hw hq hcov hact
    hgamma_c hgamma_e hagg_in]
  simp

/-- Unconditional `B_guard4_false` (refusal iff). -/
theorem B_guard4_false_uncond {Ch : Type} (platform : I1.PlatformWord64)
    (tryReserveContents : I2.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (sortTotal : StdSortUnstableU16Total)
    (sortRow : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : StdVecDedupU16Total)
    (dedupRow : I3.StdVecDedupU16Adopted16Nov)
    (hbranch : OptionTryBranchSome)
    (c : PTOP.GuardModel.Public Ch)
    (w : weights.Weights) (alpha : Aeneas.Std.Array aspis_core.field.QM31 10#usize)
    (publicWeights : Slice aspis_core.field.wide_exact.WideExact)
    (gamma alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (queries : Aeneas.Std.Array U32 22#usize) (raw raw1 : RawTrace)
    (hw : prover.guard_weight_columns zeroGuardRaw w 7#usize = ok raw)
    (hq : prover.guard_query_columns raw alpha queries = ok (.Ok (), raw1))
    (hcov : CoverageSemanticsMatches c alpha)
    (hact : ActiveMasksMatch c
      (activeRowMasksV1 platform tryReserveContents reserve72 sortTotal sortRow dedupTotal dedupRow))
    (hgamma_c : CanonWideExact gamma) (hgamma_e : absWide gamma = c.gamma)
    (hagg_in : AggregateInputsMatch platform c raw1 w publicWeights alpha0 alpha1 queries) :
    prover.guard4.check w alpha publicWeights gamma alpha0 alpha1 queries = ok false ↔
      ¬ PTOP.GuardModel.guard4Fixed c := by
  rw [B_guard4_result_uncond platform tryReserveContents reserve72 sortTotal sortRow dedupTotal dedupRow
    hbranch c w alpha publicWeights gamma alpha0 alpha1 queries raw raw1 hw hq hcov hact
    hgamma_c hgamma_e hagg_in]
  simp

#print axioms B_guard4_result_uncond
#print axioms B_guard4_uncond
#print axioms B_guard4_false_uncond

end PTOP.R2L.C
end
