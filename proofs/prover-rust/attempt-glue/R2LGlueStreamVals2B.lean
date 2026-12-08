import PlatformWord
import R2LGlueStreamVals2A

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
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
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.Material PTOP.R2L.Stages

theorem stage2_mask_success_21345_vals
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
      MaskMaterialVals active mat ms ∧
      eval H (reserveAndBuildMaterialProgram st H attempt (sourceState ctx.binding)
        context store (fun out => .done (ok out))) =
        (reads H (maskFrame ctx root ::
            (stream H false (answer H (maskFrame ctx root)) 21345 initial).trace ++
            [sourceFrame ctx root]),
          ok (.Ok (reserved, mat), ns)) := by
  intro context reserved
  obtain ⟨⟨cellsV, hcells_ok, hcells_len⟩, ⟨active0, hact0_ok, _, _, hcnt809⟩⟩ :=
    pin3_mask_layout_counts platform contents reserve72 hrange hpair
      sortTotal sortPerm dedupTotal dedupMem
  obtain ⟨active, hact_ok, hact0, hfirst, _, hmatch⟩ :=
    forest_copy_active_rows_match_pinned platform contents reserve72
      sortTotal sortPerm dedupTotal dedupMem
  have hact_eq : active = active0 := by
    have h := ok.injEq.mp (hact_ok.symm.trans hact0_ok); cases h; rfl
  subst hact_eq
  let mseed := answer H (maskFrame ctx root)
  have hcnt : countInactiveFrom active 0#usize 1024 0 = 809 := by
    rw [countInactiveFrom_eq_range]
    have hrng : List.range' 0 1024 = List.range 1024 := by simp [List.range_eq_range']
    rw [hrng, hcnt809]
  have hN : 21345 = (3773 + 10 * 1024 + 4 * 1024) + 4 * countInactiveFrom active 0#usize 1024 0 := by
    rw [hcnt]
  rw [hN] at hm
  obtain ⟨ms123, xs4, hm123, hm4, hms_1234, hlen123, hlen4, htr1234, _⟩ :=
    stream_add_some H false mseed (3773 + 10 * 1024 + 4 * 1024) (4 * countInactiveFrom active 0#usize 1024 0)
      initial ms hm
  obtain ⟨ms12, xs3, hm12, hm3, hms_123, hlen12, hlen3, htr123, hcur123⟩ :=
    stream_add_some H false mseed (3773 + 10 * 1024) (4 * 1024) initial ms123 hm123
  obtain ⟨xs1, xs2, hm1, hm2, hms_12, hlen1, hlen2, htr12, hcur12⟩ :=
    stream_add_some H false mseed 3773 (10 * 1024) initial ms12 hm12
  -- Evaluate the 4 sub-samplers in sequence
  let pre : PreReservedNonce :=
    { statement_digest := context.statement_digest, mask_nonce := context.mask_nonce, consumed := false }
  let preDone : PreReservedNonce :=
    { statement_digest := context.statement_digest, mask_nonce := context.mask_nonce, consumed := true }
  have hcur1_v : CursorValid (stream H false mseed 3773 initial).cursor :=
    cursorValid_stream H false mseed 3773 initial cursorValid_initial
  have hcur2_v : CursorValid (stream H false mseed (3773 + 10 * 1024) initial).cursor :=
    cursorValid_stream H false mseed (3773 + 10 * 1024) initial cursorValid_initial
  have hcur3_v : CursorValid (stream H false mseed (3773 + 10 * 1024 + 4 * 1024) initial).cursor :=
    cursorValid_stream H false mseed (3773 + 10 * 1024 + 4 * 1024) initial cursorValid_initial
  -- 1. sampleCells (3773 M31)
  have hslice_len : (Slice.len (alloc.vec.Vec.deref cellsV)).val = 3773 := by
    simp [Slice.len, alloc.vec.Vec.deref, hcells_len]
  -- 2. sampleColumns (10 * 1024 M31)
  -- 3. sampleG (4 * 1024 M31)
  -- 4. samplePadding (4 * 809 M31)
  let afterPool :
      (core.result.Result StateOnlyMaskMaterial StateOnlyMaskBuildError) × PreReservedNonce →
      Program Bytes State (Result (core.result.Result
        (ReservedStateOnlyAttemptSecrets × StateOnlyMaskMaterial) StateOnlyMaskBuildError × Store)) :=
    fun mres =>
      match mres.1 with
      | .Err e => .done (ok (.Err e, ns))
      | .Ok val =>
        if mres.2.consumed then
          resultProgram (StateOnlyHidingContext.encode context) fun context_bytes =>
            resultProgram
              (zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
                (Aeneas.Std.Array.Insts.CoreConvertAsRefSlice U8 32#usize)
                (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
                  (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
                attempt.field_mask_entropy) fun entropy_slice =>
              .ask (digestAddress (Gm.sourceSeedParts (sourceState ctx.binding) context_bytes entropy_slice))
                fun source_seed =>
                  resultProgram
                    (zeroize.Zeroizing.new
                      (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
                        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
                      (sourceState source_seed)) fun source_mask_seed =>
                    resultProgram
                      (zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize
                        (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
                          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
                        attempt.field_mask_entropy) fun _ =>
                      .done (ok (.Ok ({
                        mask_nonce := attempt.mask_nonce,
                        precommit_binding := sourceState ctx.binding,
                        reserved_context := context,
                        leaf_salt_seed := attempt.leaf_salt_seed,
                        source_mask_seed := source_mask_seed
                      }, val), ns))
        else
          .done (ok (.Err .ReusedMaskNonce, ns))
  obtain ⟨v1, hv1_val, hv1_can, h1_eval⟩ :=
    @fillValues_rejectMask_eval_vals _ platform H mseed 3773 initial cursorValid_initial
      (alloc.vec.Vec.with_capacity aspis_core.field.M31 (Slice.len (alloc.vec.Vec.deref cellsV)))
      (by simp [alloc.vec.Vec.with_capacity])
      (by simp [alloc.vec.Vec.with_capacity])
      xs1 hm1
      (fun triple =>
        match triple.1 with
        | .Ok _ =>
          sampleColumnsProgram triple.2.1 active 0#usize fun r2 =>
            match r2.1 with
            | .Err e => afterPool (.Err e, preDone)
            | .Ok val2 =>
              sampleGProgram r2.2 active 0#usize fun r3 =>
                match r3.1 with
                | .Err e => afterPool (.Err e, preDone)
                | .Ok val3 =>
                  samplePaddingProgram r3.2 active 0#usize fun r4 =>
                    match r4.1 with
                    | .Err e => afterPool (.Err e, preDone)
                    | .Ok val4 =>
                      afterPool (.Ok (StateOnlyMaskMaterial.mk triple.2.2 val2 val3 val4 context.mask_nonce), preDone)
        | .Err e => afterPool (.Err e, preDone))
  obtain ⟨cols, hcols_len, hcols_can, hcols_zero, hcols_vals, h2_eval⟩ :=
    @sampleColumns_eval_vals _ platform H mseed active hact0 hmatch _ hcur1_v xs2 hm2
      (fun r2 =>
        match r2.1 with
        | .Err e => afterPool (.Err e, preDone)
        | .Ok val2 =>
          sampleGProgram r2.2 active 0#usize fun r3 =>
            match r3.1 with
            | .Err e => afterPool (.Err e, preDone)
            | .Ok val3 =>
              samplePaddingProgram r3.2 active 0#usize fun r4 =>
                match r4.1 with
                | .Err e => afterPool (.Err e, preDone)
                | .Ok val4 =>
                  afterPool (.Ok (StateOnlyMaskMaterial.mk v1 val2 val3 val4 context.mask_nonce), preDone))
  obtain ⟨g, hg_len, hg_can, hg_zero, hg_vals, h3_eval⟩ :=
    @sampleG_eval_vals _ platform H mseed active hact0 hmatch _ hcur2_v xs3 hm3
      (fun r3 =>
        match r3.1 with
        | .Err e => afterPool (.Err e, preDone)
        | .Ok val3 =>
          samplePaddingProgram r3.2 active 0#usize fun r4 =>
            match r4.1 with
            | .Err e => afterPool (.Err e, preDone)
            | .Ok val4 =>
              afterPool (.Ok (StateOnlyMaskMaterial.mk v1 cols val3 val4 context.mask_nonce), preDone))
  obtain ⟨pad, hpad_len, hpad_can, hpad_zero, hpad_actz, hpad_vals, h4_eval⟩ :=
    @samplePadding_eval_vals _ platform H mseed active hact0 hmatch _ hcur3_v xs4 hm4
      (fun r4 =>
        match r4.1 with
        | .Err e => afterPool (.Err e, preDone)
        | .Ok val4 =>
          afterPool (.Ok (StateOnlyMaskMaterial.mk v1 cols g val4 context.mask_nonce), preDone))
  let mat : StateOnlyMaskMaterial := StateOnlyMaskMaterial.mk v1 cols g pad context.mask_nonce
  have hv1_list : v1.val = xs1.map m31Of := by simpa [alloc.vec.Vec.with_capacity] using hv1_val
  have hv1_len : v1.val.length = 3773 := by rw [hv1_list, List.length_map, hlen1]
  have hbuilt : GlueMaterialBuilt cellsV active mat :=
    { shape :=
        { hcells := hcells_ok, hact := hact_ok, hmatch := hmatch
          hc1_len := by rw [hv1_len, hcells_len], hc1_can := hv1_can
          hmo_len := hcols_len, hg_len := hg_len, hh1_len := hpad_len }
      mo_can := hcols_can, mo_bal := hcols_zero
      g_can := hg_can, g_bal := hg_zero
      h1_can := hpad_can, h1_bal := hpad_zero }
  have hvals : MaskMaterialVals active mat ms := by
    have hms_full : ms = xs1 ++ xs2 ++ xs3 ++ xs4 := by rw [hms_1234, hms_123, hms_12]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j hj
      change v1.val[j]! = m31Of ms[j]!
      rw [hv1_list, hms_full]
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by omega : j < xs1.length), Option.map_some, Option.getD_some,
        List.append_assoc, List.getElem?_append_left (by omega : j < xs1.length)]
    · intro c hc r hr hne
      change (cols.val[c]!).val[r]! = m31Of ms[3773 + 1024 * c + r]!
      rw [hcols_vals c hc r hr hne, hms_full]
      have hg : (xs1 ++ xs2 ++ xs3 ++ xs4)[3773 + 1024 * c + r]! = xs2[1024 * c + r]! := by
        rw [List.append_assoc, List.append_assoc, List.getElem!_eq_getElem?_getD,
          List.getElem?_append_right (by omega), show 3773 + 1024 * c + r - xs1.length = 1024 * c + r by omega,
          List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]
      rw [hg]
    · intro r hr hne
      change g.val[r]! = qm31Of4 ms[14013 + 4 * r]! ms[14013 + 4 * r + 1]!
        ms[14013 + 4 * r + 2]! ms[14013 + 4 * r + 3]!
      rw [hg_vals r hr hne, hms_full]
      have hg : ∀ k < 4, (xs1 ++ xs2 ++ xs3 ++ xs4)[14013 + 4 * r + k]! = xs3[4 * r + k]! := fun k hk => by
        rw [List.getElem!_eq_getElem?_getD,
          List.getElem?_append_left (by simp [hlen1, hlen2, hlen3]; omega),
          List.getElem?_append_right (by simp [hlen1, hlen2]; omega),
          show 14013 + 4 * r + k - (xs1 ++ xs2).length = 4 * r + k by simp [hlen1, hlen2]; omega,
          ← List.getElem!_eq_getElem?_getD]
      have h0 := hg 0 (by omega)
      simp only [Nat.add_zero] at h0
      rw [h0, hg 1 (by omega), hg 2 (by omega), hg 3 (by omega)]
    · intro r hr hne hact
      change pad.val[r]! = _
      rw [hpad_vals r hr hne hact, hms_full]
      set k := countInactiveFrom active 0#usize r 0
      have hg : ∀ j, (xs1 ++ xs2 ++ xs3 ++ xs4)[18109 + 4 * k + j]! = xs4[4 * k + j]! := fun j => by
        rw [List.getElem!_eq_getElem?_getD,
          List.getElem?_append_right (by simp [hlen1, hlen2, hlen3]; omega),
          show 18109 + 4 * k + j - (xs1 ++ xs2 ++ xs3).length = 4 * k + j by
            simp [hlen1, hlen2, hlen3]; omega,
          ← List.getElem!_eq_getElem?_getD]
      have h0 := hg 0
      simp only [Nat.add_zero] at h0
      rw [h0, hg 1, hg 2, hg 3]
  -- Now evaluate `buildMaskMaterialProgram` and `reserveAndBuildMaterialProgram` directly!
  have hrsv_pre : StateOnlyMaskNonceStore.reserve
      PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
      pre context.statement_digest context.mask_nonce = ok (true, preDone) := by
    simp [PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore,
      PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore.reserve,
      core.array.equality.PartialEqArray.ne, byte_array_eq, pre, preDone]
  have hbuild_eval : eval H (buildMaskMaterialProgram
      PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
      H (sourceState ctx.binding) context (sourceState root) pre (alloc.vec.Vec.deref cellsV) active afterPool) =
      let p := eval H (afterPool (.Ok mat, preDone))
      (reads H (maskFrame ctx root :: (stream H false mseed 21345 initial).trace) ++ p.1, p.2) := by
    have hstart : eval H (buildMaskMaterialProgram
        PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
        H (sourceState ctx.binding) context (sourceState root) pre (alloc.vec.Vec.deref cellsV) active afterPool) =
        let p := eval H (sampleCellsProgram (maskExpanderOf H mseed initial)
          (Slice.len (alloc.vec.Vec.deref cellsV)) fun r1 =>
          match r1.1 with
          | .Err e => afterPool (.Err e, preDone)
          | .Ok val1 =>
            sampleColumnsProgram r1.2 active 0#usize fun r2 =>
              match r2.1 with
              | .Err e => afterPool (.Err e, preDone)
              | .Ok val2 =>
                sampleGProgram r2.2 active 0#usize fun r3 =>
                  match r3.1 with
                  | .Err e => afterPool (.Err e, preDone)
                  | .Ok val3 =>
                    samplePaddingProgram r3.2 active 0#usize fun r4 =>
                      match r4.1 with
                      | .Err e => afterPool (.Err e, preDone)
                      | .Ok val4 =>
                        afterPool (.Ok (StateOnlyMaskMaterial.mk val1 val2 val3 val4 context.mask_nonce), preDone))
        (reads H [maskFrame ctx root] ++ p.1, p.2) := by
      unfold buildMaskMaterialProgram
      erw [hrsv_pre, result_program_ok]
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
    rw [hstart]
    dsimp only [sampleCellsProgram]
    rw [hslice_len]
    erw [h1_eval]; dsimp only
    erw [h2_eval]; dsimp only
    rw [← hcur12]; erw [h3_eval]; dsimp only
    rw [← hcur123]; erw [h4_eval]
    have htr_all : (stream H false mseed 21345 initial).trace =
        (stream H false mseed 3773 initial).trace ++
        (stream H false mseed (10 * 1024) (stream H false mseed 3773 initial).cursor).trace ++
        (stream H false mseed (4 * 1024) (stream H false mseed (3773 + 10 * 1024) initial).cursor).trace ++
        (stream H false mseed (4 * countInactiveFrom active 0#usize 1024 0)
          (stream H false mseed (3773 + 10 * 1024 + 4 * 1024) initial).cursor).trace := by
      rw [hN, htr1234, htr123, htr12]
    rw [htr_all]
    simp [reads, List.append_assoc]
    exact ⟨rfl, rfl⟩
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
  refine ⟨cellsV, active, mat, hcells_ok, hact_ok, hbuilt, hpad_actz, hvals, ?_⟩
  rw [hunfold]
  unfold buildPoolV1MaskMaterialProgram
  have hfp1' : (context.mask_layout_fingerprint !=
      PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1) = false := by
    simp [context, timedSourceContext]
  have hfp2' : (context.layout_factor_fingerprint !=
      PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1) = false := by
    simp [context, timedSourceContext]
  simp only [hfp1', hfp2', Bool.false_eq_true, ↓reduceIte, hcells_ok, result_program_ok,
    core.result.Result.map_err, hact_ok]
  rw [hbuild_eval, hafter]
  simp only [reads, List.map_cons, List.map_append, List.map_nil, List.cons_append]
  rfl

/-! ## 7. Stage 3 (`d_arr`, 4096 words) exact values -/

theorem sourceQM31_eval_vals {A : Type} (platform : I1.PlatformWord64)
    (H : Hash) (seed : State) (self : Profile21SourceExpander Hash) (s : Cursor)
    (hat : SourceCursorAt H seed self s)
    (xs : List Nat) (hxs : (stream H true seed 4 s).value = some xs)
    (next : (core.result.Result aspis_core.field.QM31 StateOnlyMaskBuildError) ×
      Profile21SourceExpander Hash → Program Bytes State (Result A)) :
    let st := stream H true seed 4 s
    let q := qm31Of4 xs[0]! xs[1]! xs[2]! xs[3]!
    ∃ exp' : Profile21SourceExpander Hash,
      CanonQM31 q ∧
      SourceCursorAt H seed exp' st.cursor ∧
      eval H (sourceQM31Program self next) =
        let p := eval H (next (.Ok q, exp'))
        (reads H st.trace ++ p.1, p.2) := by
  dsimp only [sourceQM31Program, stream]
  simp only [stream] at hxs
  cases hv1 : (sample H true seed 16 s).value with
  | none => rw [hv1] at hxs; simp at hxs
  | some a =>
    rw [hv1] at hxs
    cases hv2 : (sample H true seed 16 (sample H true seed 16 s).cursor).value with
    | none => rw [hv2] at hxs; simp at hxs
    | some b =>
      rw [hv2] at hxs
      cases hv3 : (sample H true seed 16 _).value with
      | none => rw [hv3] at hxs; simp at hxs
      | some c =>
        rw [hv3] at hxs
        cases hv4 : (sample H true seed 16 _).value with
        | none => rw [hv4] at hxs; simp at hxs
        | some d =>
          rw [hv4] at hxs; simp only [Option.map_some, Option.some.injEq] at hxs
          subst hxs
          obtain ⟨e1, ha1, h1⟩ := @rejectSource_eval A platform H seed 16 self s hat _
          rw [hv1] at h1; dsimp only at h1 ⊢
          obtain ⟨e2, ha2, h2⟩ := @rejectSource_eval A platform H seed 16 e1 _ ha1 _
          rw [hv2] at h2; dsimp only at h2 ⊢
          obtain ⟨e3, ha3, h3⟩ := @rejectSource_eval A platform H seed 16 e2 _ ha2 _
          rw [hv3] at h3; dsimp only at h3 ⊢
          obtain ⟨e4, ha4, h4⟩ := @rejectSource_eval A platform H seed 16 e3 _ ha3 _
          rw [hv4] at h4; dsimp only at h4 ⊢
          have ha_c := canonM31_m31Of (sample_value_lt_modulus H true seed 16 _ a hv1)
          have hb_c := canonM31_m31Of (sample_value_lt_modulus H true seed 16 _ b hv2)
          have hc_c := canonM31_m31Of (sample_value_lt_modulus H true seed 16 _ c hv3)
          have hd_c := canonM31_m31Of (sample_value_lt_modulus H true seed 16 _ d hv4)
          refine ⟨e4, ⟨ha_c, hb_c, hc_c, hd_c⟩, ha4, ?_⟩
          erw [h1, h2, h3, h4]
          simp [qm31Of4, reads, List.append_assoc]

theorem sampleValues_eval_vals {A : Type} (platform : I1.PlatformWord64)
    (H : Hash) (seed : State) :
    ∀ n (self : Profile21SourceExpander Hash) (s : Cursor),
      SourceCursorAt H seed self s →
      ∀ (values : alloc.vec.Vec aspis_core.field.QM31),
        values.val.length + n < 100000 →
        (∀ q ∈ values.val, CanonQM31 q) →
      ∀ (xs : List Nat),
        (stream H true seed (4 * n) s).value = some xs →
      ∀ (next : (core.result.Result Unit StateOnlyMaskBuildError) ×
          Profile21SourceExpander Hash × alloc.vec.Vec aspis_core.field.QM31 →
          Program Bytes State (Result A)),
        let st := stream H true seed (4 * n) s
        ∃ exp' v', SourceCursorAt H seed exp' st.cursor ∧
          v'.val.length = values.val.length + n ∧
          (∀ q ∈ v'.val, CanonQM31 q) ∧
          (∀ r < values.val.length, v'.val[r]! = values.val[r]!) ∧
          (∀ r < n, v'.val[values.val.length + r]! =
            qm31Of4 xs[4 * r]! xs[4 * r + 1]! xs[4 * r + 2]! xs[4 * r + 3]!) ∧
          eval H (sampleValuesProgram n self values next) =
            let p := eval H (next (.Ok (), exp', v'))
            (reads H st.trace ++ p.1, p.2) := by
  intro n
  induction n with
  | zero =>
    intro self s hat values _ hcan xs hxs next
    simp only [Nat.mul_zero, stream, Option.some.injEq] at hxs
    subst hxs
    exact ⟨self, values, hat, by simp, hcan, fun _ _ => rfl, fun r hr => by omega,
      by simp [sampleValuesProgram, stream, reads]⟩
  | succ m ih =>
    intro self s hat values hlen hcan xs hxs next
    have hmul : 4 * (m + 1) = 4 + 4 * m := by omega
    rw [hmul] at hxs
    obtain ⟨xs1, xs2, h1, h2, hxs_eq, hlen1, _, htr, hcur⟩ :=
      stream_add_some H true seed 4 (4 * m) s xs hxs
    dsimp only [sampleValuesProgram]
    obtain ⟨e1, hq_can, ha1, hq_eval⟩ := @sourceQM31_eval_vals A platform H seed self s hat xs1 h1 _
    set q := qm31Of4 xs1[0]! xs1[1]! xs1[2]! xs1[3]!
    obtain ⟨v1, hpush, hv1_val⟩ := vec_push_ok_val platform values q (by omega)
    have hv1_len : v1.val.length = values.val.length + 1 := by rw [hv1_val]; simp
    have hcan1 : ∀ x ∈ v1.val, CanonQM31 x := by
      intro x hx; rw [hv1_val, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hcan x hx
      · exact hq_can
    obtain ⟨exp', v', ha', hv'_len, hcv', hpre, htail, heq⟩ :=
      ih e1 _ ha1 v1 (by omega) hcan1 xs2 h2 next
    refine ⟨exp', v', by rw [hmul, hcur]; exact ha',
      by omega, hcv', ?_, ?_, ?_⟩
    · intro r hr
      rw [hpre r (by omega), hv1_val, List.getElem!_eq_getElem?_getD,
        List.getElem?_append_left hr, ← List.getElem!_eq_getElem?_getD]
    · intro r hr
      cases r with
      | zero =>
        rw [Nat.add_zero, hpre values.val.length (by omega), hv1_val]
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, hxs_eq]
        have hg : ∀ k < 4, (xs1 ++ xs2)[k]?.getD default = xs1[k]! := fun k hk => by
          rw [List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]
        simp only [Nat.mul_zero, Nat.zero_add]
        rw [hg 0 (by omega), hg 1 (by omega), hg 2 (by omega), hg 3 (by omega)]
      | succ r' =>
        have ht := htail r' (by omega)
        have hidx : values.val.length + (r' + 1) = v1.val.length + r' := by omega
        rw [hidx, ht, hxs_eq]
        have hg : ∀ k, (xs1 ++ xs2)[4 + k]! = xs2[k]! := fun k => by
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega),
            show 4 + k - xs1.length = k by omega, ← List.getElem!_eq_getElem?_getD]
        have h4 : 4 * (r' + 1) = 4 + 4 * r' := by omega
        simp only [h4, show 4 + 4 * r' + 1 = 4 + (4 * r' + 1) by omega,
          show 4 + 4 * r' + 2 = 4 + (4 * r' + 2) by omega,
          show 4 + 4 * r' + 3 = 4 + (4 * r' + 3) by omega, hg]
    · erw [hq_eval]; simp only [hpush, result_program_ok]
      rw [heq,
        show (stream H true seed (4 * (m + 1)) s).trace =
          (stream H true seed 4 s).trace ++
          (stream H true seed (4 * m) (stream H true seed 4 s).cursor).trace by rw [hmul]; exact htr]
      simp [reads, List.append_assoc]

theorem balanceZeroFactorD_preserves_ne (platform : I1.PlatformWord64)
    (sampled d_vec : alloc.vec.Vec aspis_core.field.QM31)
    (hlen : sampled.val.length = 1024)
    (hcanon : ∀ q ∈ sampled.val, CanonQM31 q)
    (htake : ∀ v : alloc.vec.Vec aspis_core.field.QM31,
      ∃ empty, core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault aspis_core.field.QM31) v =
        ok (v, empty))
    (hbal : balanceZeroFactorD aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS sampled = ok (.Ok d_vec)) :
    ∀ r < 1024, r ≠ 0 → d_vec.val[r]! = sampled.val[r]! := by
  let masks := aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS
  have h1024 : (1024#usize).val = 1024 := rfl
  have h0u : (0#usize).val = 0 := rfl
  obtain ⟨active, hexp, hmatch0⟩ := expandActive_spec platform masks 1024
    (Array.repeat 1024#usize false) 0#usize 0#u32 (by simp) (by simp)
  have hmatch : ∀ r < 1024, active.val[r]! = Nat.testBit (masks.val[r / 16]!).val (r % 16) := by
    intro r hr; simpa [h0u] using hmatch0 r hr
  have hbit0 : Nat.testBit (masks.val[0]!).val 0 = false := by
    unfold masks aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS; decide
  have hinact0 : active.val[0]! = false := by rw [hmatch 0 (by omega)]; exact hbit0
  have hfirst_keep : ∀ n (row : Usize), row.val + n = 1024 → firstInactive active n 0#usize row = ok 0#usize := by
    intro n; induction n with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro row hrow
      have hlen_a : active.val.length = 1024 := by rw [active.property, h1024]
      have hget : Array.index_usize active row = ok (active.val[row.val]'(by omega)) := by
        unfold Array.index_usize
        rw [Array.getElem?_Usize_eq, List.getElem?_eq_getElem (by omega)]
      have hrow1 : (Usize.wrapping_add row 1#usize).val = row.val + 1 :=
        PlatformWord.usize_wrapping_add_one row (by omega)
      unfold firstInactive
      simp only [hget, bind_tc_eq, bind_ok]
      have hne_f : ((0#usize : Usize) = 1024#usize) ↔ False :=
        iff_false_intro (by intro h; have := congrArg UScalar.val h; rw [h1024, h0u] at this; omega)
      by_cases hb : (active.val[row.val]'(by omega)) = true
      · simp only [hb, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact ih _ (by omega)
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, hne_f, decide_false, Bool.and_false]
        exact ih _ (by omega)
  have hfirst : firstInactive active 1024 1024#usize 0#usize = ok 0#usize := by
    have hlen_a : active.val.length = 1024 := by rw [active.property, h1024]
    have hget0 : Array.index_usize active 0#usize = ok false := by
      unfold Array.index_usize
      rw [Array.getElem?_Usize_eq, h0u, List.getElem?_eq_getElem (by omega)]
      have : active.val[0]'(by omega) = false := by
        simpa [List.getElem!_eq_getElem?_getD, hlen_a] using hinact0
      rw [this]
    unfold firstInactive
    simp only [hget0, bind_tc_eq, bind_ok, Bool.false_eq_true, ↓reduceIte]
    have h01 : (Usize.wrapping_add 0#usize 1#usize).val = 1 := by
      simpa [h0u] using PlatformWord.usize_wrapping_add_one 0#usize (by rw [h0u]; decide)
    exact hfirst_keep 1023 _ (by omega)
  have hne1024 : (0#usize : Usize) ≠ 1024#usize := by
    intro h; have := congrArg UScalar.val h; rw [h1024, h0u] at this; omega
  have h0_lt : (0#usize).val < sampled.val.length := by rw [h0u, hlen]; omega
  obtain ⟨⟨old, sback⟩, hsimut, hsback_spec⟩ := I2.spec_to_ok29
    (Slice.index_mut_usize_spec sampled.slice 0#usize h0_lt)
  change balanceZeroFactorD masks sampled = ok (.Ok d_vec) at hbal
  unfold balanceZeroFactorD at hbal
  simp only [hexp, bind_tc_eq, bind_ok, hfirst, bne_iff_ne, ne_eq, hne1024, not_false_eq_true, ↓reduceIte] at hbal
  rcases ledger_result_cases (inactiveSum (alloc.vec.Vec.deref sampled) active 0#usize 1024
      aspis_core.field.QM31.ZERO 0#usize) with ⟨sum, hsum⟩ | ⟨e, hsum⟩ | hsum
  · rw [hsum] at hbal; simp only [bind_ok] at hbal
    rcases ledger_result_cases (aspis_core.field.QM31.sub aspis_core.field.QM31.ZERO sum) with
      ⟨repl, hrepl⟩ | ⟨e, hrepl⟩ | hrepl
    · rw [hrepl] at hbal; simp only [bind_ok] at hbal
      obtain ⟨empty, htake_eq⟩ := htake (alloc.vec.Vec.deref_mut sampled |>.2 (sback repl))
      have himut : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice aspis_core.field.QM31)
          sampled 0#usize = ok (old, fun x => (alloc.vec.Vec.deref_mut sampled).2 (sback x)) := by
        unfold alloc.vec.Vec.index_mut core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.index_mut
        cases sampled
        simp only [alloc.vec.Vec.deref_mut, bind_tc_eq, bind_ok] at hsimut ⊢
        rw [hsimut]; simp only [bind_tc_eq, bind_ok]; rfl
      rw [himut] at hbal
      simp only [bind_tc_eq, bind_ok] at hbal
      have hbal' : (do
          let (result, _) ← core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault aspis_core.field.QM31)
            ((alloc.vec.Vec.deref_mut sampled).2 (sback repl))
          ok (core.result.Result.Ok result)) = ok (core.result.Result.Ok d_vec) := hbal
      rw [htake_eq] at hbal'
      simp only [bind_tc_eq, bind_ok] at hbal'
      have hd_eq : (alloc.vec.Vec.deref_mut sampled).2 (sback repl) = d_vec := by
        have h := ok.injEq.mp hbal'; cases h; rfl
      subst hd_eq
      intro r hr hne
      have hset : ((alloc.vec.Vec.deref_mut sampled).2 (sback repl)).val = (sback repl).val := by
        cases sampled; rfl
      rw [hset, hsback_spec.2, Slice.set_val_eq, List.getElem!_eq_getElem?_getD,
        List.getElem?_set_ne (by omega : (0#usize).val ≠ r), ← List.getElem!_eq_getElem?_getD]
      cases sampled; rfl
    · rw [hrepl] at hbal; simp at hbal
    · rw [hrepl] at hbal; simp at hbal
  · rw [hsum] at hbal; simp at hbal
  · rw [hsum] at hbal; simp at hbal

theorem zeroFactorDProgram_4096_vals (platform : I1.PlatformWord64)
    (H : Hash) (ctx : Context) (root : State)
    (reserved : ReservedStateOnlyAttemptSecrets) (masks : Aeneas.Std.Array U16 64#usize)
    (hval : ReservedStateOnlyAttemptSecrets.validate_pool_v1_context reserved
      (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce)) = ok (.Ok ()))
    (hbind : reserved.precommit_binding = sourceState ctx.binding)
    (hsrc : zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Aeneas.Std.Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      reserved.source_mask_seed =
      ok (Aeneas.Std.Array.to_slice (sourceState (answer H (sourceFrame ctx root)))))
    (exp0 : Profile21SourceExpander Hash)
    (hnew : Profile21SourceExpander.new oracleDigest H
      (sourceState (answer H (.dSeed (answer H (bindingFrame ctx)) (answer H (sourceFrame ctx root))))) =
      ok exp0)
    (hderef : zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) exp0.seed =
      ok (sourceState (answer H (.dSeed (answer H (bindingFrame ctx)) (answer H (sourceFrame ctx root))))))
    (ds : List Nat)
    (hds : (stream H true (answer H (.dSeed (answer H (bindingFrame ctx))
      (answer H (sourceFrame ctx root)))) 4096 initial).value = some ds) :
    let af := bindingFrame ctx
    let df := ExtraFrame.dSeed (answer H af) (answer H (sourceFrame ctx root))
    ∃ sampled : alloc.vec.Vec aspis_core.field.QM31,
      sampled.val.length = 1024 ∧
      (∀ q ∈ sampled.val, CanonQM31 q) ∧
      (∀ r < 1024, sampled.val[r]! = qm31Of4 ds[4 * r]! ds[4 * r + 1]! ds[4 * r + 2]! ds[4 * r + 3]!) ∧
      eval H (zeroFactorDProgram H reserved
        (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce))
        PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1 masks
        (fun out => .done (ok out))) =
        (reads H ([af, df] ++ (stream H true (answer H df) 4096 initial).trace),
          balanceZeroFactorD masks sampled) := by
  intro af df
  have hat0 : SourceCursorAt H (answer H df) exp0 initial :=
    source_initial_at H (answer H df) exp0 hnew hderef
  have hfp : ((timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce)).layout_factor_fingerprint !=
      PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1) = false := by
    simp [timedSourceContext]
  have hstart : eval H (zeroFactorDProgram H reserved
      (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce))
      PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1 masks
      (fun out => .done (ok out))) =
      let p := eval H (sampleValuesProgram 1024 exp0
        (alloc.vec.Vec.with_capacity aspis_core.field.QM31 1024#usize) fun sres =>
        match sres.1 with
        | .Err e => .done (ok (.Err e))
        | .Ok _ => resultProgram (balanceZeroFactorD masks sres.2.2) (fun out => .done (ok out)))
      (reads H [af, df] ++ p.1, p.2) := by
    unfold zeroFactorDProgram
    rw [hval, result_program_ok]
    simp only [hfp, Bool.false_eq_true, ↓reduceIte, hbind]
    rw [private_binding_model_program ctx.binding ctx.digest ctx.nonce]
    simp only [eval, hsrc, result_program_ok]
    have hdf_addr : digestAddress (Gm.dSeedParts (sourceState (answer H af))
        (Aeneas.Std.Array.to_slice (sourceState (answer H (sourceFrame ctx root))))) = df.address :=
      source_d_seed_address (answer H af) (answer H (sourceFrame ctx root))
    have hbind_eq : H (ExtraFrame.attemptBinding ctx.binding ctx.digest ctx.nonce).address = answer H af := rfl
    rw [hbind_eq, hdf_addr]
    have hd_eq : H df.address = answer H df := rfl
    have hev_ask : eval H (.ask df.address fun dseed =>
        resultProgram (Profile21SourceExpander.new oracleDigest H (sourceState dseed)) fun expander =>
          sampleValuesProgram 1024 expander
            (alloc.vec.Vec.with_capacity aspis_core.field.QM31 1024#usize) fun sres =>
            match sres.1 with
            | .Err e => .done (ok (.Err e))
            | .Ok _ => resultProgram (balanceZeroFactorD masks sres.2.2) (fun out => .done (ok out))) =
        let p := eval H (sampleValuesProgram 1024 exp0
          (alloc.vec.Vec.with_capacity aspis_core.field.QM31 1024#usize) fun sres =>
          match sres.1 with
          | .Err e => .done (ok (.Err e))
          | .Ok _ => resultProgram (balanceZeroFactorD masks sres.2.2) (fun out => .done (ok out)))
        ((df.address, answer H df) :: p.1, p.2) := by
      conv_lhs => unfold eval
      dsimp only; rw [hd_eq, hnew, result_program_ok]
    exact congrArg (fun p => ((af.address, answer H af) :: p.1, p.2)) hev_ask
  rw [hstart]
  obtain ⟨exp', v', _, hlen', hcan', _, hvals', heq⟩ :=
    @sampleValues_eval_vals _ platform H (answer H df) 1024 exp0 initial hat0
      (alloc.vec.Vec.with_capacity aspis_core.field.QM31 1024#usize)
      (by simp [alloc.vec.Vec.with_capacity])
      (by simp [alloc.vec.Vec.with_capacity])
      ds hds
      (fun sres =>
        match sres.1 with
        | .Err e => .done (ok (.Err e))
        | .Ok _ => resultProgram (balanceZeroFactorD masks sres.2.2) (fun out => .done (ok out)))
  have hwc0 : (alloc.vec.Vec.with_capacity aspis_core.field.QM31 1024#usize).val.length = 0 := by
    simp [alloc.vec.Vec.with_capacity]
  simp only [hwc0, Nat.zero_add] at hlen' hvals'
  refine ⟨v', hlen', hcan', hvals', ?_⟩
  erw [heq]
  have hres_eval : eval H (resultProgram (balanceZeroFactorD masks v') fun out => .done (ok out)) =
      ([], balanceZeroFactorD masks v') := by
    rcases ledger_result_cases (balanceZeroFactorD masks v') with ⟨v, hv⟩ | ⟨e, he⟩ | hd
    · rw [hv, result_program_ok]; rfl
    · rw [he]; simp [resultProgram, eval]
    · rw [hd]; simp [resultProgram, eval]
  rw [hres_eval]
  simp only [List.append_nil, reads, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append]

end PTOP.R2L.Glue
end
