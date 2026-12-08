import R2LGlueStage2Pool

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Glue
open Aeneas Aeneas.Std Result ProverAspis Classical
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Prelude PVSim.Causal
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.Material

private def stage2AfterPool (ctx : Context) (attempt : StateOnlyAttemptSecrets) (store1 : Store) :
    (core.result.Result StateOnlyMaskMaterial StateOnlyMaskBuildError) × PreReservedNonce →
      Program Bytes State (Result (core.result.Result
        (ReservedStateOnlyAttemptSecrets × StateOnlyMaskMaterial) StateOnlyMaskBuildError × Store)) :=
  let context := timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce)
  fun mres =>
    match mres.1 with
    | .Err e => .done (ok (.Err e, store1))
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
                          }, val), store1))
      else
        .done (ok (.Err .ReusedMaskNonce, store1))

private theorem stage2_unfold_base
    (st : StateOnlyMaskNonceStore Store)
    (H : Hash) (ctx : Context) (root : State)
    (attempt : StateOnlyAttemptSecrets) (store : Store)
    (hnonce : attempt.mask_nonce = sourceState ctx.nonce)
    (hderef : zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      attempt.field_mask_entropy = ok (sourceState root))
    (rsvOk : Bool) (store1 : Store)
    (hrsv : st.reserve store (sourceState ctx.digest) (sourceState ctx.nonce) = ok (rsvOk, store1)) :
    let context := timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce)
    eval H (reserveAndBuildMaterialProgram st H attempt (sourceState ctx.binding)
      context store (fun out => .done (ok out))) =
      if rsvOk then
        eval H (buildPoolV1MaskMaterialProgram
          PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
          H (sourceState ctx.binding) context (sourceState root)
          { statement_digest := context.statement_digest, mask_nonce := context.mask_nonce, consumed := false }
          (stage2AfterPool ctx attempt store1))
      else
        ([], ok (.Err .ReusedMaskNonce, store1)) := by
  intro context
  have hne_false : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
      context.mask_nonce attempt.mask_nonce = ok false := by
    have hcm : context.mask_nonce = sourceState ctx.nonce := rfl
    rw [hcm, hnonce]
    simp [core.array.equality.PartialEqArray.ne, byte_array_eq]
  have hfp1 : (context.mask_layout_fingerprint !=
      PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1) = false := by
    simp [context, timedSourceContext]
  have hfp2 : (context.layout_factor_fingerprint !=
      PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1) = false := by
    simp [context, timedSourceContext]
  unfold reserveAndBuildMaterialProgram
  rw [hne_false, result_program_ok]
  simp only [Bool.false_eq_true, ↓reduceIte, hfp1, hfp2]
  have hrsv' : st.reserve store context.statement_digest context.mask_nonce = ok (rsvOk, store1) := hrsv
  rw [hrsv', result_program_ok]
  cases rsvOk
  · simp [eval]
  · simp only [↓reduceIte, hderef, result_program_ok]; rfl

/-- Stage 2 reservation-refusal branch: zero reads, `.Err .ReusedMaskNonce`. -/
theorem stage2_reused_nonce_eq
    (st : StateOnlyMaskNonceStore Store)
    (H : Hash) (ctx : Context) (root : State)
    (attempt : StateOnlyAttemptSecrets) (store store1 : Store)
    (hnonce : attempt.mask_nonce = sourceState ctx.nonce)
    (hderef : zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      attempt.field_mask_entropy = ok (sourceState root))
    (hrsv : st.reserve store (sourceState ctx.digest) (sourceState ctx.nonce) = ok (false, store1)) :
    eval H (reserveAndBuildMaterialProgram st H attempt (sourceState ctx.binding)
      (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce))
      store (fun out => .done (ok out))) =
      ([], ok (.Err .ReusedMaskNonce, store1)) := by
  simpa using stage2_unfold_base st H ctx root attempt store hnonce hderef false store1 hrsv

/-- Stage 2 zero-entropy branch: zero reads, `.Err .ZeroPrivateEntropy`. -/
theorem stage2_zero_entropy_eq
    (platform : I1.PlatformWord64)
    (hcells : ∃ cells : alloc.vec.Vec aspis_statement.trace_v4.TraceCell,
      aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cells_v1 =
        ok (.Ok cells) ∧ cells.val.length = 3773)
    (hactive : ∃ active : Aeneas.Std.Array Bool 1024#usize,
      pool_v1_pair_forest_copy_active_rows = ok (.Ok active) ∧
      active.val[0]! = false ∧
      first_inactive_row active = ok 0#usize ∧
      (List.range 1024).countP (fun r => !active.val[r]! && decide (r ≠ (0#usize).val)) = 809)
    (st : StateOnlyMaskNonceStore Store)
    (H : Hash) (ctx : Context) (root : State) (hzero : ¬ nonzero root)
    (attempt : StateOnlyAttemptSecrets) (store store1 : Store)
    (hnonce : attempt.mask_nonce = sourceState ctx.nonce)
    (hderef : zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      attempt.field_mask_entropy = ok (sourceState root))
    (hrsv : st.reserve store (sourceState ctx.digest) (sourceState ctx.nonce) = ok (true, store1)) :
    eval H (reserveAndBuildMaterialProgram st H attempt (sourceState ctx.binding)
      (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce))
      store (fun out => .done (ok out))) =
      ([], ok (.Err .ZeroPrivateEntropy, store1)) := by
  rw [stage2_unfold_base st H ctx root attempt store hnonce hderef true store1 hrsv]
  simp only [↓reduceIte]
  rw [(buildPoolV1MaskMaterial_21345_eq platform hcells hactive H ctx root
    (stage2AfterPool ctx attempt store1)).1 hzero]
  rfl

/-- Stage 2 mask-exhaustion branch at exact `pin3` count `21345`. -/
theorem stage2_mask_exhausted_21345_eq
    (platform : I1.PlatformWord64)
    (hcells : ∃ cells : alloc.vec.Vec aspis_statement.trace_v4.TraceCell,
      aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cells_v1 =
        ok (.Ok cells) ∧ cells.val.length = 3773)
    (hactive : ∃ active : Aeneas.Std.Array Bool 1024#usize,
      pool_v1_pair_forest_copy_active_rows = ok (.Ok active) ∧
      active.val[0]! = false ∧
      first_inactive_row active = ok 0#usize ∧
      (List.range 1024).countP (fun r => !active.val[r]! && decide (r ≠ (0#usize).val)) = 809)
    (st : StateOnlyMaskNonceStore Store)
    (H : Hash) (ctx : Context) (root : State) (hroot : nonzero root)
    (hnone : (stream H false (answer H (maskFrame ctx root)) 21345 initial).value = none)
    (attempt : StateOnlyAttemptSecrets) (store store1 : Store)
    (hnonce : attempt.mask_nonce = sourceState ctx.nonce)
    (hderef : zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      attempt.field_mask_entropy = ok (sourceState root))
    (hrsv : st.reserve store (sourceState ctx.digest) (sourceState ctx.nonce) = ok (true, store1)) :
    eval H (reserveAndBuildMaterialProgram st H attempt (sourceState ctx.binding)
      (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce))
      store (fun out => .done (ok out))) =
      (reads H (maskFrame ctx root :: (stream H false (answer H (maskFrame ctx root)) 21345 initial).trace),
        ok (.Err .MaskSampleExhausted, store1)) := by
  rw [stage2_unfold_base st H ctx root attempt store hnonce hderef true store1 hrsv]
  simp only [↓reduceIte]
  rw [buildPoolV1MaskMaterial_21345_none platform hcells hactive H ctx root hroot hnone
    (stage2AfterPool ctx attempt store1)]
  simp only [stage2AfterPool, eval, List.append_nil]

/-- Stage 2 success branch at exact `pin3` count `21345`, including the trailing `sourceFrame` read. -/
theorem stage2_mask_success_21345_eq
    (platform : I1.PlatformWord64)
    (hcells : ∃ cells : alloc.vec.Vec aspis_statement.trace_v4.TraceCell,
      aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cells_v1 =
        ok (.Ok cells) ∧ cells.val.length = 3773)
    (hactive : ∃ active : Aeneas.Std.Array Bool 1024#usize,
      pool_v1_pair_forest_copy_active_rows = ok (.Ok active) ∧
      active.val[0]! = false ∧
      first_inactive_row active = ok 0#usize ∧
      (List.range 1024).countP (fun r => !active.val[r]! && decide (r ≠ (0#usize).val)) = 809)
    (st : StateOnlyMaskNonceStore Store)
    (H : Hash) (ctx : Context) (root : State) (hroot : nonzero root)
    (xs : List Nat)
    (hsome : (stream H false (answer H (maskFrame ctx root)) 21345 initial).value = some xs)
    (attempt : StateOnlyAttemptSecrets) (store store1 : Store)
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
    (hnew : zeroize.Zeroizing.new
      (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      (sourceState (answer H (sourceFrame ctx root))) = ok srcSeed)
    (z0 : zeroize.Zeroizing (Aeneas.Std.Array U8 32#usize))
    (hzeroize : zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize
      (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      attempt.field_mask_entropy = ok z0)
    (hrsv : st.reserve store (sourceState ctx.digest) (sourceState ctx.nonce) = ok (true, store1)) :
    ∃ mat : StateOnlyMaskMaterial,
      eval H (reserveAndBuildMaterialProgram st H attempt (sourceState ctx.binding)
        (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce))
        store (fun out => .done (ok out))) =
        (reads H (maskFrame ctx root ::
            (stream H false (answer H (maskFrame ctx root)) 21345 initial).trace ++
            [sourceFrame ctx root]),
          ok (.Ok ({
            mask_nonce := attempt.mask_nonce
            precommit_binding := sourceState ctx.binding
            reserved_context := timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce)
            leaf_salt_seed := attempt.leaf_salt_seed
            source_mask_seed := srcSeed
          }, mat), store1)) := by
  rw [stage2_unfold_base st H ctx root attempt store hnonce hderef true store1 hrsv]
  simp only [↓reduceIte]
  obtain ⟨mat, hmeq⟩ := buildPoolV1MaskMaterial_21345_some platform hcells hactive H ctx root
    hroot xs hsome (stage2AfterPool ctx attempt store1)
  refine ⟨mat, ?_⟩
  rw [hmeq]
  have hsrc_addr : digestAddress (Gm.sourceSeedParts (sourceState ctx.binding)
      (contextEncoding (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce)))
      (Aeneas.Std.Array.to_slice (sourceState root))) =
      (ExtraFrame.sourceSeed ctx.binding ctx.digest ctx.nonce root).address :=
    source_source_seed_address ctx.binding ctx.digest ctx.nonce root
  simp only [stage2AfterPool, ↓reduceIte, context_encode_source, result_program_ok, hasref,
    hsrc_addr, eval]
  have haddr : H (ExtraFrame.sourceSeed ctx.binding ctx.digest ctx.nonce root).address =
      answer H (sourceFrame ctx root) := rfl
  rw [haddr, hnew, result_program_ok, hzeroize, result_program_ok]
  simp only [eval, reads, sourceFrame, List.map_cons, List.map_append, List.map_nil,
    List.cons_append]

#print axioms stage2_reused_nonce_eq
#print axioms stage2_zero_entropy_eq
#print axioms stage2_mask_exhausted_21345_eq
#print axioms stage2_mask_success_21345_eq

end PTOP.R2L.Glue
