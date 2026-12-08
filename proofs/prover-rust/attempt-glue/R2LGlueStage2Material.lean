import R2LGlueStage2Built

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Glue
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate50P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open aspis_statement.pool_v1.pair_forest_hiding
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.Material

/-!
# Full Stage 2 Material Built Theorem (`hmat_built` Discharged)

Combines `R2LGlueStage2Built` (`fillValues_rejectMask_eval_canon`, `sampleColumns_eval_built`,
`sampleG_eval_built`, `samplePadding_eval_built`) into `buildMaskMaterial_eval_stream_built` and
`stage2_mask_success_21345_built`, discharging `hmat_built` (`GlueMaterialBuilt`) and proving
active-row zero padding on `mat.h1_padding`.
-/

theorem buildMaskMaterial_eval_stream_built {A : Type} (platform : I1.PlatformWord64)
    (H : Hash) (ctx : Context) (root : State) (hroot : nonzero root)
    (cellsV : alloc.vec.Vec aspis_statement.trace_v4.TraceCell)
    (hcells_ok : pool_v1_pair_forest_relation_free_mask_cells_v1 = ok (.Ok cellsV))
    (hcells : cellsV.val.length < 100000)
    (active : Aeneas.Std.Array Bool 1024#usize)
    (hact_ok : pool_v1_pair_forest_copy_active_rows = ok (.Ok active))
    (hact0 : active.val[0]! = false) (hfirst : first_inactive_row active = ok 0#usize)
    (hmatch : ∀ r < 1024, active.val[r]! =
      Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[r / 16]!).val (r % 16))
    (ms : List Nat)
    (hm : (stream H false (answer H (maskFrame ctx root))
      (cellsV.val.length + 10 * 1024 + 4 * 1024 + 4 * countInactiveFrom active 0#usize 1024 0)
      initial).value = some ms)
    (next : (core.result.Result StateOnlyMaskMaterial StateOnlyMaskBuildError) × PreReservedNonce →
      Program Bytes State (Result A)) :
    let context := timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce)
    let pre : PreReservedNonce :=
      { statement_digest := context.statement_digest, mask_nonce := context.mask_nonce, consumed := false }
    let preDone : PreReservedNonce :=
      { statement_digest := context.statement_digest, mask_nonce := context.mask_nonce, consumed := true }
    let seedFrame := maskFrame ctx root
    let mseed := answer H seedFrame
    let N := cellsV.val.length + 10 * 1024 + 4 * 1024 + 4 * countInactiveFrom active 0#usize 1024 0
    let st := stream H false mseed N initial
    ∃ mat : StateOnlyMaskMaterial,
      GlueMaterialBuilt cellsV active mat ∧
      (∀ r < 1024, active.val[r]! = true → mat.h1_padding.val[r]! = aspis_core.field.QM31.ZERO) ∧
      eval H (buildMaskMaterialProgram
        PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
        H (sourceState ctx.binding) context (sourceState root) pre (alloc.vec.Vec.deref cellsV) active next) =
        let p := eval H (next (.Ok mat, preDone))
        (reads H (seedFrame :: st.trace) ++ p.1, p.2) := by
  intro context pre preDone seedFrame mseed N st
  let cells := alloc.vec.Vec.deref cellsV
  have hcells_len_eq : cells.val.length = cellsV.val.length := by simp [cells, alloc.vec.Vec.deref]
  have hslice_len : (Slice.len cells).val = cellsV.val.length := by
    simp [Slice.len, hcells_len_eq]
  have hrsv : StateOnlyMaskNonceStore.reserve
      PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
      pre context.statement_digest context.mask_nonce = ok (true, preDone) := by
    simp [PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore,
      PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore.reserve,
      core.array.equality.PartialEqArray.ne, byte_array_eq, pre, preDone]
  have hstart : eval H (buildMaskMaterialProgram
      PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
      H (sourceState ctx.binding) context (sourceState root) pre cells active next) =
      let p := eval H (sampleCellsProgram (maskExpanderOf H mseed initial) (Slice.len cells) fun r1 =>
        match r1.1 with
        | .Err e => next (.Err e, preDone)
        | .Ok val1 =>
          sampleColumnsProgram r1.2 active 0#usize fun r2 =>
            match r2.1 with
            | .Err e => next (.Err e, preDone)
            | .Ok val2 =>
              sampleGProgram r2.2 active 0#usize fun r3 =>
                match r3.1 with
                | .Err e => next (.Err e, preDone)
                | .Ok val3 =>
                  samplePaddingProgram r3.2 active 0#usize fun r4 =>
                    match r4.1 with
                    | .Err e => next (.Err e, preDone)
                    | .Ok val4 =>
                      next (.Ok (StateOnlyMaskMaterial.mk val1 val2 val3 val4 context.mask_nonce), preDone))
      ((seedFrame.address, H seedFrame.address) :: p.1, p.2) := by
    unfold buildMaskMaterialProgram
    erw [hrsv, result_program_ok]
    simp only [↓reduceIte]
    rw [mask_seed_model_program, if_pos hroot]
    simp only [eval, hfirst, result_program_ok]
    have hexp0 : SeedExpander.mk H (sourceState mseed) 0#u64
        (Aeneas.Std.Array.repeat 32#usize 0#u8) 8#usize =
        maskExpanderOf H mseed initial := by
      have hat0 : MaskCursorAt H mseed
          (SeedExpander.mk H (sourceState mseed) 0#u64
            (Aeneas.Std.Array.repeat 32#usize 0#u8) 8#usize) initial :=
        mask_initial_at H mseed _ (mask_expander_new oracleDigest H (sourceState mseed))
      exact mask_expander_eq_of_at H mseed _ initial hat0
    erw [hexp0]; rfl
  let n1 := cellsV.val.length
  let n2 := 10 * 1024
  let n3 := 4 * 1024
  let n4 := 4 * countInactiveFrom active 0#usize 1024 0
  have hadd123_4 := stream_add H false mseed (n1 + n2 + n3) n4 initial
  have hadd12_3 := stream_add H false mseed (n1 + n2) n3 initial
  have hadd1_2 := stream_add H false mseed n1 n2 initial
  dsimp only at hadd123_4 hadd12_3 hadd1_2
  have hstN_some : st.value = some ms := hm
  have hst123_ne : (stream H false mseed (n1 + n2 + n3) initial).value ≠ none := by
    intro hnone; rw [hnone] at hadd123_4; dsimp only at hadd123_4
    change (stream H false mseed (n1 + n2 + n3 + n4) initial).value = some ms at hstN_some
    rw [hadd123_4, hnone] at hstN_some; cases hstN_some
  obtain ⟨xs123, hst123_eq⟩ := Option.ne_none_iff_exists'.mp hst123_ne
  rw [hst123_eq] at hadd123_4; rcases hadd123_4 with ⟨htr4, hval4, hcur4⟩
  have hst4_ne : (stream H false mseed n4 (stream H false mseed (n1 + n2 + n3) initial).cursor).value ≠ none := by
    intro hnone; rw [hnone, Option.map_none] at hval4
    change (stream H false mseed (n1 + n2 + n3 + n4) initial).value = some ms at hstN_some
    rw [hval4] at hstN_some; cases hstN_some
  obtain ⟨xs4, hst4_eq⟩ := Option.ne_none_iff_exists'.mp hst4_ne
  have hst12_ne : (stream H false mseed (n1 + n2) initial).value ≠ none := by
    intro hnone; rw [hnone] at hadd12_3; dsimp only at hadd12_3
    rw [hadd12_3, hnone] at hst123_eq; cases hst123_eq
  obtain ⟨xs12, hst12_eq⟩ := Option.ne_none_iff_exists'.mp hst12_ne
  rw [hst12_eq] at hadd12_3; rcases hadd12_3 with ⟨htr3, hval3, hcur3⟩
  have hst3_ne : (stream H false mseed n3 (stream H false mseed (n1 + n2) initial).cursor).value ≠ none := by
    intro hnone; rw [hnone, Option.map_none] at hval3
    rw [hval3] at hst123_eq; cases hst123_eq
  obtain ⟨xs3, hst3_eq⟩ := Option.ne_none_iff_exists'.mp hst3_ne
  have hst1_ne : (stream H false mseed n1 initial).value ≠ none := by
    intro hnone; rw [hnone] at hadd1_2; dsimp only at hadd1_2
    rw [hadd1_2, hnone] at hst12_eq; cases hst12_eq
  obtain ⟨xs1, hst1_eq⟩ := Option.ne_none_iff_exists'.mp hst1_ne
  rw [hst1_eq] at hadd1_2; rcases hadd1_2 with ⟨htr2, hval2, hcur2⟩
  have hst2_ne : (stream H false mseed n2 (stream H false mseed n1 initial).cursor).value ≠ none := by
    intro hnone; rw [hnone, Option.map_none] at hval2
    rw [hval2] at hst12_eq; cases hst12_eq
  obtain ⟨xs2, hst2_eq⟩ := Option.ne_none_iff_exists'.mp hst2_ne
  have hv0 : CursorValid initial := cursorValid_initial
  have hv1 := cursorValid_stream H false mseed n1 initial hv0
  have hv2 := cursorValid_stream H false mseed (n1 + n2) initial hv0
  have hv3 := cursorValid_stream H false mseed (n1 + n2 + n3) initial hv0
  have hcells_eval := @fillValues_rejectMask_eval_canon A platform H mseed n1 initial hv0
    (alloc.vec.Vec.with_capacity aspis_core.field.M31 (Slice.len cells))
    (by simp [alloc.vec.Vec.with_capacity]; exact hcells)
    (by simp [alloc.vec.Vec.with_capacity])
    (fun triple =>
      match triple.1 with
      | .Ok _ =>
        sampleColumnsProgram triple.2.1 active 0#usize fun r2 =>
          match r2.1 with
          | .Err e => next (.Err e, preDone)
          | .Ok val2 =>
            sampleGProgram r2.2 active 0#usize fun r3 =>
              match r3.1 with
              | .Err e => next (.Err e, preDone)
              | .Ok val3 =>
                samplePaddingProgram r3.2 active 0#usize fun r4 =>
                  match r4.1 with
                  | .Err e => next (.Err e, preDone)
                  | .Ok val4 =>
                    next (.Ok (StateOnlyMaskMaterial.mk triple.2.2 val2 val3 val4 context.mask_nonce), preDone)
      | .Err e => next (.Err e, preDone))
  dsimp only at hcells_eval
  rw [hst1_eq] at hcells_eval
  obtain ⟨val1, hval1_len, hval1_can, hval1_eq⟩ := hcells_eval
  have hcols_eval := @sampleColumns_eval_built A platform H mseed active hact0 hmatch
    (stream H false mseed n1 initial).cursor hv1
    (fun r2 =>
      match r2.1 with
      | .Err e => next (.Err e, preDone)
      | .Ok val2 =>
        sampleGProgram r2.2 active 0#usize fun r3 =>
          match r3.1 with
          | .Err e => next (.Err e, preDone)
          | .Ok val3 =>
            samplePaddingProgram r3.2 active 0#usize fun r4 =>
              match r4.1 with
              | .Err e => next (.Err e, preDone)
              | .Ok val4 =>
                next (.Ok (StateOnlyMaskMaterial.mk val1 val2 val3 val4 context.mask_nonce), preDone))
  dsimp only at hcols_eval
  rw [hst2_eq] at hcols_eval
  obtain ⟨val2, hval2_len, hval2_can, hval2_bal, hval2_eq⟩ := hcols_eval
  have hg_eval := @sampleG_eval_built A platform H mseed active hact0 hmatch
    (stream H false mseed (n1 + n2) initial).cursor hv2
    (fun r3 =>
      match r3.1 with
      | .Err e => next (.Err e, preDone)
      | .Ok val3 =>
        samplePaddingProgram r3.2 active 0#usize fun r4 =>
          match r4.1 with
          | .Err e => next (.Err e, preDone)
          | .Ok val4 =>
            next (.Ok (StateOnlyMaskMaterial.mk val1 val2 val3 val4 context.mask_nonce), preDone))
  dsimp only at hg_eval
  rw [hst3_eq] at hg_eval
  obtain ⟨val3, hval3_len, hval3_can, hval3_bal, hval3_eq⟩ := hg_eval
  have hpad_eval := @samplePadding_eval_built A platform H mseed active hact0 hmatch
    (stream H false mseed (n1 + n2 + n3) initial).cursor hv3
    (fun r4 =>
      match r4.1 with
      | .Err e => next (.Err e, preDone)
      | .Ok val4 =>
        next (.Ok (StateOnlyMaskMaterial.mk val1 val2 val3 val4 context.mask_nonce), preDone))
  dsimp only at hpad_eval
  rw [hst4_eq] at hpad_eval
  obtain ⟨val4, hval4_len, hval4_can, hval4_bal, hval4_actz, hval4_eq⟩ := hpad_eval
  let mat := StateOnlyMaskMaterial.mk val1 val2 val3 val4 context.mask_nonce
  have hbuilt : GlueMaterialBuilt cellsV active mat :=
    { shape :=
        { hcells := hcells_ok
          hact := hact_ok
          hmatch := hmatch
          hc1_len := by simpa [alloc.vec.Vec.with_capacity, n1] using hval1_len
          hc1_can := hval1_can
          hmo_len := hval2_len
          hg_len := hval3_len
          hh1_len := hval4_len }
      mo_can := hval2_can
      mo_bal := hval2_bal
      g_can := hval3_can
      g_bal := hval3_bal
      h1_can := hval4_can
      h1_bal := hval4_bal }
  refine ⟨mat, hbuilt, hval4_actz, ?_⟩
  rw [hstart]
  unfold sampleCellsProgram
  rw [hslice_len]
  dsimp only [n1] at hval1_eq
  erw [hval1_eq]
  erw [hval2_eq]
  rw [← hcur2]
  erw [hval3_eq]
  rw [← hcur3]
  erw [hval4_eq]
  have htr_all : st.trace =
      (stream H false mseed n1 initial).trace ++
      (stream H false mseed n2 (stream H false mseed n1 initial).cursor).trace ++
      (stream H false mseed n3 (stream H false mseed (n1 + n2) initial).cursor).trace ++
      (stream H false mseed n4 (stream H false mseed (n1 + n2 + n3) initial).cursor).trace := by
    change (stream H false mseed (n1 + n2 + n3 + n4) initial).trace = _
    rw [htr4, htr3, htr2]
  rw [htr_all]
  simp only [reads, List.map_cons, List.map_append, List.cons_append, List.append_assoc]
  rfl

/-- Discharges `hmat_built` completely for every accepted Stage 2 run. -/
theorem stage2_mask_success_21345_built
    (platform : I1.PlatformWord64)
    (contents : I2.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortPerm : GlueSortUnstableU16Perm)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupMem : GlueVecDedupU16Mem)
    (st : StateOnlyMaskNonceStore Store)
    (H : Hash) (ctx : Context) (root : State) (hroot : nonzero root)
    (ms : List Nat) (hm : (stream H false (answer H (maskFrame ctx root)) 21345 initial).value = some ms)
    (attempt : StateOnlyAttemptSecrets) (store ns : Store)
    (hnonce : attempt.mask_nonce = sourceState ctx.nonce)
    (hderef : zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      attempt.field_mask_entropy = ok (sourceState root))
    (hasref : zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Aeneas.Std.Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      attempt.field_mask_entropy = ok (Aeneas.Std.Array.to_slice (sourceState root)))
    (srcSeed : zeroize.Zeroizing (Aeneas.Std.Array U8 32#usize))
    (hsrc_new : zeroize.Zeroizing.new
      (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      (sourceState (answer H (sourceFrame ctx root))) = ok srcSeed)
    (z0 : zeroize.Zeroizing (Aeneas.Std.Array U8 32#usize))
    (hzeroize : zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize
      (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      attempt.field_mask_entropy = ok z0)
    (hrsv : st.reserve store (sourceState ctx.digest) (sourceState ctx.nonce) = ok (true, ns)) :
    let context := timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce)
    let reserved : ReservedStateOnlyAttemptSecrets :=
      { mask_nonce := attempt.mask_nonce
        precommit_binding := sourceState ctx.binding
        reserved_context := context
        leaf_salt_seed := attempt.leaf_salt_seed
        source_mask_seed := srcSeed }
    ∃ cellsV active mat,
      pool_v1_pair_forest_relation_free_mask_cells_v1 = ok (.Ok cellsV) ∧
      pool_v1_pair_forest_copy_active_rows = ok (.Ok active) ∧
      GlueMaterialBuilt cellsV active mat ∧
      (∀ r < 1024, active.val[r]! = true → mat.h1_padding.val[r]! = aspis_core.field.QM31.ZERO) ∧
      eval H (reserveAndBuildMaterialProgram st H attempt (sourceState ctx.binding)
        context store (fun out => .done (ok out))) =
        (reads H (maskFrame ctx root ::
            (stream H false (answer H (maskFrame ctx root)) 21345 initial).trace ++
            [sourceFrame ctx root]),
          ok (.Ok (reserved, mat), ns)) := by
  intro context reserved
  obtain ⟨⟨cellsV, hcellsV, hcells_len⟩, ⟨active0, hact0_ok, _, _, hcnt809⟩⟩ :=
    pin3_mask_layout_counts platform contents reserve72 hrange hpair
      sortTotal sortPerm dedupTotal dedupMem
  obtain ⟨active, hact_ok, ha0, hfirst0, _, hmatch⟩ :=
    forest_copy_active_rows_match_pinned platform contents reserve72
      sortTotal sortPerm dedupTotal dedupMem
  have hact_eq : active = active0 := by
    have h := ok.injEq.mp (hact_ok.symm.trans hact0_ok); cases h; rfl
  subst hact_eq
  have hN : cellsV.val.length + 10 * 1024 + 4 * 1024 +
      4 * countInactiveFrom active 0#usize 1024 0 = 21345 := by
    rw [hcells_len, countInactiveFrom_eq_range]
    have hrng : List.range' 0 1024 = List.range 1024 := by simp [List.range_eq_range']
    rw [hrng, hcnt809]
  have hm' : (stream H false (answer H (maskFrame ctx root))
      (cellsV.val.length + 10 * 1024 + 4 * 1024 + 4 * countInactiveFrom active 0#usize 1024 0)
      initial).value = some ms := by rw [hN]; exact hm
  let pre : PreReservedNonce :=
    { statement_digest := context.statement_digest, mask_nonce := context.mask_nonce, consumed := false }
  let preDone : PreReservedNonce :=
    { statement_digest := context.statement_digest, mask_nonce := context.mask_nonce, consumed := true }
  let afterPool :
      (core.result.Result StateOnlyMaskMaterial StateOnlyMaskBuildError) × PreReservedNonce →
      Program Bytes State (Result (core.result.Result
        (ReservedStateOnlyAttemptSecrets × StateOnlyMaskMaterial) StateOnlyMaskBuildError × Store)) :=
    fun mres =>
      match mres.1 with
      | .Err e => .done (ok (.Err e, ns))
      | .Ok val =>
        if mres.2.consumed then
          resultProgram (StateOnlyHidingContext.encode context) fun encoded =>
            resultProgram
              (zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
                (Aeneas.Std.Array.Insts.CoreConvertAsRefSlice U8 32#usize)
                (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
                  (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
                attempt.field_mask_entropy)
              fun s2 =>
                .ask (digestAddress (Gm.sourceSeedParts (sourceState ctx.binding) encoded s2))
                  fun ans =>
                    resultProgram
                      (zeroize.Zeroizing.new
                        (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
                          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
                        (sourceState ans))
                      fun source_mask_seed =>
                        resultProgram
                          (zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize
                            (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
                              (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
                            attempt.field_mask_entropy)
                          fun _ =>
                            .done (ok (.Ok ({
                              mask_nonce := attempt.mask_nonce,
                              precommit_binding := sourceState ctx.binding,
                              reserved_context := context,
                              leaf_salt_seed := attempt.leaf_salt_seed,
                              source_mask_seed := source_mask_seed
                            }, val), ns))
        else
          .done (ok (.Err .ReusedMaskNonce, ns))
  have hunfold : eval H (reserveAndBuildMaterialProgram st H attempt (sourceState ctx.binding)
      context store (fun out => .done (ok out))) =
      eval H (buildPoolV1MaskMaterialProgram
        PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
        H (sourceState ctx.binding) context (sourceState root) pre afterPool) := by
    have hne_false : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
        context.mask_nonce attempt.mask_nonce = ok false := by
      have hcm : context.mask_nonce = sourceState ctx.nonce := rfl
      rw [hcm, hnonce]; simp [core.array.equality.PartialEqArray.ne, byte_array_eq]
    have hfp1 : (context.mask_layout_fingerprint !=
        PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1) = false := by
      simp [context, timedSourceContext]
    have hfp2 : (context.layout_factor_fingerprint !=
        PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1) = false := by
      simp [context, timedSourceContext]
    unfold reserveAndBuildMaterialProgram
    rw [hne_false, result_program_ok]
    simp only [Bool.false_eq_true, ↓reduceIte, hfp1, hfp2]
    have hrsv' : st.reserve store context.statement_digest context.mask_nonce = ok (true, ns) := hrsv
    rw [hrsv', result_program_ok]
    simp only [↓reduceIte, hderef, result_program_ok]
    rfl
  obtain ⟨mat, hbuilt, hactz, hbm⟩ :=
    @buildMaskMaterial_eval_stream_built
      (core.result.Result (ReservedStateOnlyAttemptSecrets × StateOnlyMaskMaterial)
        StateOnlyMaskBuildError × Store)
      platform H ctx root hroot cellsV hcellsV (by omega) active hact_ok ha0 hfirst0 hmatch ms hm'
      afterPool
  have hafter : eval H (afterPool (.Ok mat, preDone)) =
      (reads H [sourceFrame ctx root], ok (.Ok (reserved, mat), ns)) := by
    have hsrc_addr : digestAddress (Gm.sourceSeedParts (sourceState ctx.binding)
        (contextEncoding context)
        (Aeneas.Std.Array.to_slice (sourceState root))) = (sourceFrame ctx root).address :=
      source_source_seed_address ctx.binding ctx.digest ctx.nonce root
    dsimp only [afterPool, preDone]
    simp only [↓reduceIte, context_encode_source, result_program_ok, hasref, hsrc_addr, eval]
    have hans : H (sourceFrame ctx root).address = answer H (sourceFrame ctx root) := rfl
    rw [hans, hsrc_new, result_program_ok, hzeroize, result_program_ok]
    rfl
  refine ⟨cellsV, active, mat, hcellsV, hact_ok, hbuilt, hactz, ?_⟩
  rw [hunfold]
  unfold buildPoolV1MaskMaterialProgram
  have hfp1' : (context.mask_layout_fingerprint !=
      PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1) = false := by
    simp [context, timedSourceContext]
  have hfp2' : (context.layout_factor_fingerprint !=
      PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1) = false := by
    simp [context, timedSourceContext]
  simp only [hfp1', hfp2', Bool.false_eq_true, ↓reduceIte, hcellsV, result_program_ok,
    core.result.Result.map_err, hact_ok]
  dsimp only at hbm
  rw [hN] at hbm
  rw [hbm, hafter]
  simp only [reads, List.map_cons, List.map_append, List.map_nil, List.cons_append,
    List.append_assoc]

#print axioms buildMaskMaterial_eval_stream_built
#print axioms stage2_mask_success_21345_built

end PTOP.R2L.Glue
