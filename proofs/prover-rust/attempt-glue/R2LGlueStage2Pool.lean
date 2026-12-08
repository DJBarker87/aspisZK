import R2LGlueMaskStreamCore
import R2LEffectsGmReserveMaterial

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

/-- Frozen `pin3` `buildPoolV1MaskMaterialProgram` at `timedSourceContext` draws
exactly `21345` M31 mask samples, matching `HonestPrelude.stream H false mseed 21345 initial`.
The cell and active-row hypotheses are discharged by `R2LGlueMaskLayoutCounts.pin3_mask_layout_counts`. -/
theorem buildPoolV1MaskMaterial_21345_eq {A : Type}
    (platform : I1.PlatformWord64)
    (hcells : ∃ cells : alloc.vec.Vec aspis_statement.trace_v4.TraceCell,
      aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cells_v1 =
        ok (.Ok cells) ∧ cells.val.length = 3773)
    (hactive : ∃ active : Aeneas.Std.Array Bool 1024#usize,
      pool_v1_pair_forest_copy_active_rows = ok (.Ok active) ∧
      active.val[0]! = false ∧
      first_inactive_row active = ok 0#usize ∧
      (List.range 1024).countP (fun r => !active.val[r]! && decide (r ≠ (0#usize).val)) = 809)
    (H : Hash) (ctx : Context) (root : State)
    (next : (core.result.Result StateOnlyMaskMaterial StateOnlyMaskBuildError) × PreReservedNonce →
      Program Bytes State (Result A)) :
    let context := timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce)
    let pre : PreReservedNonce :=
      { statement_digest := context.statement_digest, mask_nonce := context.mask_nonce, consumed := false }
    let preDone : PreReservedNonce :=
      { statement_digest := context.statement_digest, mask_nonce := context.mask_nonce, consumed := true }
    let seedFrame := maskFrame ctx root
    let mseed := answer H seedFrame
    let st := stream H false mseed 21345 initial
    (¬ nonzero root →
      eval H (buildPoolV1MaskMaterialProgram
        PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
        H (sourceState ctx.binding) context (sourceState root) pre next) =
        eval H (next (.Err .ZeroPrivateEntropy, preDone))) ∧
    (nonzero root →
      match st.value with
      | none =>
        eval H (buildPoolV1MaskMaterialProgram
          PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
          H (sourceState ctx.binding) context (sourceState root) pre next) =
          let p := eval H (next (.Err .MaskSampleExhausted, preDone))
          (reads H (seedFrame :: st.trace) ++ p.1, p.2)
      | some _ =>
        ∃ mat : StateOnlyMaskMaterial,
          eval H (buildPoolV1MaskMaterialProgram
            PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
            H (sourceState ctx.binding) context (sourceState root) pre next) =
            let p := eval H (next (.Ok mat, preDone))
            (reads H (seedFrame :: st.trace) ++ p.1, p.2)) := by
  intro context pre preDone seedFrame mseed st
  obtain ⟨cells, hcells_ok, hcells_len⟩ := hcells
  obtain ⟨active, hactive_ok, hact0, hfirst, hcount⟩ := hactive
  have hmap : core.result.Result.map_err
      (build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError
        oracleDigest PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore)
      (.Ok cells) () = ok (.Ok cells) := by
    simp [core.result.Result.map_err]
  have hfp1 : (context.mask_layout_fingerprint !=
      PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1) = false := by
    simp [context, timedSourceContext]
  have hfp2 : (context.layout_factor_fingerprint !=
      PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1) = false := by
    simp [context, timedSourceContext]
  have hstep : buildPoolV1MaskMaterialProgram
      PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
      H (sourceState ctx.binding) context (sourceState root) pre next =
      buildMaskMaterialProgram
        PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
        H (sourceState ctx.binding) context (sourceState root) pre (alloc.vec.Vec.deref cells) active next := by
    unfold buildPoolV1MaskMaterialProgram
    simp only [hfp1, hfp2, Bool.false_eq_true, ↓reduceIte, hcells_ok, result_program_ok,
      hmap, hactive_ok]
  rw [hstep]
  constructor
  · intro hzero
    have hrsv : StateOnlyMaskNonceStore.reserve
        PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
        pre context.statement_digest context.mask_nonce = ok (true, preDone) := by
      simp [PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore.reserve,
        core.array.equality.PartialEqArray.ne, byte_array_eq, pre, preDone]
    unfold buildMaskMaterialProgram
    erw [hrsv, result_program_ok]
    simp only [↓reduceIte]
    rw [mask_seed_model_program, if_neg hzero]
  · intro hroot
    have hderef_len : (alloc.vec.Vec.deref cells).val.length = 3773 := by
      simpa [alloc.vec.Vec.deref] using hcells_len
    have hpad_eq : countInactiveFrom active 0#usize 1024 0 = 809 := by
      rw [countInactiveFrom_eq_range, ← List.range_eq_range']
      exact hcount
    have hN : (alloc.vec.Vec.deref cells).val.length + 10 * 1024 + 4 * 1024 +
        4 * countInactiveFrom active 0#usize 1024 0 = 21345 := by
      rw [hderef_len, hpad_eq]
    have hmain := @buildMaskMaterial_eval_stream A platform H ctx root hroot
      (alloc.vec.Vec.deref cells) (by omega) active hact0 hfirst next
    dsimp only at hmain
    let P : StreamResult → Prop := fun st0 =>
      match st0.value with
      | none =>
        eval H (buildMaskMaterialProgram
          PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
          H (sourceState ctx.binding) context (sourceState root) pre (alloc.vec.Vec.deref cells) active next) =
          let p := eval H (next (.Err .MaskSampleExhausted, preDone))
          (reads H (seedFrame :: st0.trace) ++ p.1, p.2)
      | some _ =>
        ∃ mat : StateOnlyMaskMaterial,
          eval H (buildMaskMaterialProgram
            PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
            H (sourceState ctx.binding) context (sourceState root) pre (alloc.vec.Vec.deref cells) active next) =
            let p := eval H (next (.Ok mat, preDone))
            (reads H (seedFrame :: st0.trace) ++ p.1, p.2)
    exact Eq.ndrec (motive := fun n => P (stream H false mseed n initial)) hmain hN

#print axioms buildPoolV1MaskMaterial_21345_eq

/-- Branch-split version of `buildPoolV1MaskMaterial_21345_eq` (no `match st.value with`). -/
theorem buildPoolV1MaskMaterial_21345_none {A : Type}
    (platform : I1.PlatformWord64)
    (hcells : ∃ cells : alloc.vec.Vec aspis_statement.trace_v4.TraceCell,
      aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cells_v1 =
        ok (.Ok cells) ∧ cells.val.length = 3773)
    (hactive : ∃ active : Aeneas.Std.Array Bool 1024#usize,
      pool_v1_pair_forest_copy_active_rows = ok (.Ok active) ∧
      active.val[0]! = false ∧
      first_inactive_row active = ok 0#usize ∧
      (List.range 1024).countP (fun r => !active.val[r]! && decide (r ≠ (0#usize).val)) = 809)
    (H : Hash) (ctx : Context) (root : State) (hroot : nonzero root)
    (hnone : (stream H false (answer H (maskFrame ctx root)) 21345 initial).value = none)
    (next : (core.result.Result StateOnlyMaskMaterial StateOnlyMaskBuildError) × PreReservedNonce →
      Program Bytes State (Result A)) :
    let context := timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce)
    let pre : PreReservedNonce :=
      { statement_digest := context.statement_digest, mask_nonce := context.mask_nonce, consumed := false }
    let preDone : PreReservedNonce :=
      { statement_digest := context.statement_digest, mask_nonce := context.mask_nonce, consumed := true }
    let st := stream H false (answer H (maskFrame ctx root)) 21345 initial
    eval H (buildPoolV1MaskMaterialProgram
      PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
      H (sourceState ctx.binding) context (sourceState root) pre next) =
      let p := eval H (next (.Err .MaskSampleExhausted, preDone))
      (reads H (maskFrame ctx root :: st.trace) ++ p.1, p.2) := by
  have h := (buildPoolV1MaskMaterial_21345_eq platform hcells hactive H ctx root next).2 hroot
  dsimp only at h
  rw [hnone] at h
  exact h

/-- Success-branch version of `buildPoolV1MaskMaterial_21345_eq` (no `match st.value with`). -/
theorem buildPoolV1MaskMaterial_21345_some {A : Type}
    (platform : I1.PlatformWord64)
    (hcells : ∃ cells : alloc.vec.Vec aspis_statement.trace_v4.TraceCell,
      aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cells_v1 =
        ok (.Ok cells) ∧ cells.val.length = 3773)
    (hactive : ∃ active : Aeneas.Std.Array Bool 1024#usize,
      pool_v1_pair_forest_copy_active_rows = ok (.Ok active) ∧
      active.val[0]! = false ∧
      first_inactive_row active = ok 0#usize ∧
      (List.range 1024).countP (fun r => !active.val[r]! && decide (r ≠ (0#usize).val)) = 809)
    (H : Hash) (ctx : Context) (root : State) (hroot : nonzero root)
    (xs : List Nat)
    (hsome : (stream H false (answer H (maskFrame ctx root)) 21345 initial).value = some xs)
    (next : (core.result.Result StateOnlyMaskMaterial StateOnlyMaskBuildError) × PreReservedNonce →
      Program Bytes State (Result A)) :
    let context := timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce)
    let pre : PreReservedNonce :=
      { statement_digest := context.statement_digest, mask_nonce := context.mask_nonce, consumed := false }
    let preDone : PreReservedNonce :=
      { statement_digest := context.statement_digest, mask_nonce := context.mask_nonce, consumed := true }
    let st := stream H false (answer H (maskFrame ctx root)) 21345 initial
    ∃ mat : StateOnlyMaskMaterial,
      eval H (buildPoolV1MaskMaterialProgram
        PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
        H (sourceState ctx.binding) context (sourceState root) pre next) =
        let p := eval H (next (.Ok mat, preDone))
        (reads H (maskFrame ctx root :: st.trace) ++ p.1, p.2) := by
  have h := (buildPoolV1MaskMaterial_21345_eq platform hcells hactive H ctx root next).2 hroot
  dsimp only at h
  rw [hsome] at h
  exact h

end PTOP.R2L.Glue
