import R2LGlueCpsBindStage8

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Glue
open Aeneas Aeneas.Std Result ProverAspis Classical
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PTOP.AspisPrivacyCertificate50P
open PVSim.Causal PVSim.Prelude
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.B3 PTOP.R2L.C PTOP.R2L.Asm PTOP.R2L.Exits PTOP.R2L.Stages

/-! ## `CpsBindLaw` instances for Stages 5–7 (`buildWithMaterialProgram`) -/

theorem commitment_new_salted_bind_law (H : Hash) (domain : host_commitment.EncodingDomain)
    (time : host_commitment.CommitmentTime)
    (messages : Slice (Array aspis_core.field.wide_exact.WideExact 1024#usize))
    (variant : transport.Variant) (salts : host_commitment.PrivateSalts) :
    CpsBindLaw H (fun {_} cont =>
      commitmentNewSaltedProgram domain time messages variant salts cont) := by
  unfold commitmentNewSaltedProgram
  split_ifs
  · exact cps_bind_law_pure H _
  · refine cps_bind_law_result H _ _ fun i1 =>
      cps_bind_law_result H _ _ fun i2 => ?_
    split_ifs
    · refine cps_bind_law_result H _ _ fun r => ?_
      cases r with
      | Err e => exact cps_bind_law_pure H _
      | Ok val =>
        dsimp only
        refine cps_bind_law_result H _ _ fun p1 =>
          cps_bind_law_result H _ _ fun r2 => ?_
        cases r2 with
        | Err e => exact cps_bind_law_pure H _
        | Ok _ =>
          dsimp only
          refine cps_bind_law_result H _ _ fun p2 =>
            cps_bind_law_result H _ _ fun r4 => ?_
          cases r4 with
          | Err e => exact cps_bind_law_pure H _
          | Ok _ =>
            dsimp only
            refine cps_bind_law_result H _ _ fun p3 => ?_
            cases p3.1 with
            | Err e => exact cps_bind_law_pure H _
            | Ok _ =>
              dsimp only
              refine cps_bind_law_result H _ _ fun i3 =>
                cps_bind_law_result H _ _ fun r6 => ?_
              cases r6 with
              | Err e => exact cps_bind_law_pure H _
              | Ok val1 =>
                dsimp only
                refine cps_bind_law_comp H
                  (fun {_} k => saltedLeavesProgram _ _ _ _ _ k)
                  _ (salted_leaves_bind_law H _ _ _ _ _)
                  (fun s4 => cps_bind_law_comp H
                    (fun {_} k => binaryTreeNewProgram _ k)
                    _ (binary_tree_new_bind_law H _)
                    (fun o => cps_bind_law_result H _ _ fun r7 => by
                      cases r7 with
                      | Err e => exact cps_bind_law_pure H _
                      | Ok val2 => exact cps_bind_law_pure H _))
    · exact cps_bind_law_pure H _

theorem backend_commit_c1_bind_law (H : Hash) (self : prover.Backend Hash)
    (columns : Array host_semantic.Column 27#usize) :
    CpsBindLaw H (fun {_} cont => backendCommitC1Program self columns cont) := by
  unfold backendCommitC1Program
  refine cps_bind_law_result H _ _ fun s1 =>
    cps_bind_law_result H _ _ fun r => ?_
  cases r with
  | Err e => exact cps_bind_law_pure H _
  | Ok val =>
    dsimp only
    refine cps_bind_law_comp H
      (fun {_} k => commitmentNewSaltedProgram self.domain host_commitment.CommitmentTime.C1 _ self.variant val k)
      _ (commitment_new_salted_bind_law H _ _ _ _ _)
      (fun r1 => cps_bind_law_result H _ _ fun r2 => by
        cases r2 with
        | Err e => exact cps_bind_law_pure H _
        | Ok val1 =>
          dsimp only
          exact cps_bind_law_result H _ _ fun _ => cps_bind_law_pure H _)

theorem backend_commit_c2_bind_law (H : Hash) (self : prover.Backend Hash)
    (columns : Array (Array aspis_core.field.QM31 1024#usize) 2#usize) :
    CpsBindLaw H (fun {_} cont => backendCommitC2Program self columns cont) := by
  unfold backendCommitC2Program
  refine cps_bind_law_result H _ _ fun p0 =>
    cps_bind_law_result H _ _ fun a1 =>
    cps_bind_law_result H _ _ fun a2 =>
    cps_bind_law_result H _ _ fun p1 =>
    cps_bind_law_result H _ _ fun a4 =>
    cps_bind_law_result H _ _ fun a5 =>
    cps_bind_law_result H _ _ fun r => ?_
  cases r with
  | Err e => exact cps_bind_law_pure H _
  | Ok val =>
    dsimp only
    refine cps_bind_law_comp H
      (fun {_} k => commitmentNewSaltedProgram self.domain host_commitment.CommitmentTime.C2 _ self.variant val k)
      _ (commitment_new_salted_bind_law H _ _ _ _ _)
      (fun r1 => cps_bind_law_result H _ _ fun r2 => by
        cases r2 with
        | Err e => exact cps_bind_law_pure H _
        | Ok val1 =>
          dsimp only
          exact cps_bind_law_result H _ _ fun _ => cps_bind_law_pure H _)

theorem semantic_transcript_new_bind_law (H : Hash) (oracle : Hash)
    (public_bytes : Slice U8) (c1_root : Array U8 32#usize) :
    CpsBindLaw H (fun {_} next => semanticTranscriptNewProgram oracle public_bytes c1_root next) := by
  unfold semanticTranscriptNewProgram
  refine cps_bind_law_result H _ _ fun r =>
    cps_bind_law_result H _ _ fun r1 => ?_
  cases r1 with
  | Err e => exact cps_bind_law_pure H _
  | Ok val =>
    dsimp only
    exact cps_bind_law_ask H _ _ fun _ => cps_bind_law_pure H _

theorem semantic_scalar_bind_law (H : Hash) (bytes : alloc.vec.Vec U8)
    (transcript : r1_wire.SemanticTranscript Hash) (row : U8) (payload : Slice U8) :
    CpsBindLaw H (fun {_} next => semanticScalarProgram bytes transcript row payload next) := by
  unfold semanticScalarProgram
  refine cps_bind_law_result H _ _ fun r => ?_
  cases r with
  | Err e => exact cps_bind_law_pure H _
  | Ok val =>
    dsimp only
    refine cps_bind_law_comp H
      (fun {_} k => semanticTranscriptSemanticProgram transcript row (alloc.vec.Vec.deref val) k)
      _ (semantic_transcript_semantic_bind_law H _ _ _)
      (fun p => by
        cases p.1 with
        | Err e => exact cps_bind_law_pure H _
        | Ok val1 =>
          dsimp only
          exact cps_bind_law_result H _ _ fun _ => cps_bind_law_pure H _)

theorem semantic_scalar_step_bind_law (H : Hash) (bytes : alloc.vec.Vec U8)
    (transcript : r1_wire.SemanticTranscript Hash) (row : U8) (payload : Slice U8)
    (commitments : prover.Backend Hash)
    (cont : aspis_core.field.QM31 → alloc.vec.Vec U8 → r1_wire.SemanticTranscript Hash →
      ∀ {A : Type}, ((core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
        prover.Backend Hash → Program Bytes State (Result A)) → Program Bytes State (Result A))
    (hcont : ∀ val bytes1 t1, CpsBindLaw H (fun {_} next => cont val bytes1 t1 next)) :
    CpsBindLaw H (fun {_} next =>
      semanticScalarStepProgram bytes transcript row payload commitments
        (fun v b t => cont v b t next) next) := by
  unfold semanticScalarStepProgram
  refine cps_bind_law_comp H
    (fun {_} k => semanticScalarProgram bytes transcript row payload k)
    _ (semantic_scalar_bind_law H _ _ _ _)
    (fun p => by
      cases p.1 with
      | Err e => exact cps_bind_law_pure H _
      | Ok val =>
        dsimp only
        exact hcont val p.2.1 p.2.2)

theorem build_helper_sumcheck_bind_law {T1 : Type} (H : Hash)
    (fnOnceInst : core.ops.function.FnOnce T1 (aspis_core.field.QM31 × aspis_core.field.QM31)
      (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) r1_wire.Error))
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (d g : Array aspis_core.field.QM31 1024#usize)
    (variant : transport.Variant) (commitments2 : prover.Backend Hash)
    (val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 :
      aspis_core.field.QM31)
    (val val10 : Array U8 32#usize) (val9 : Array aspis_core.field.QM31 1024#usize)
    (bytes14 : alloc.vec.Vec U8) (val33 : r1_wire.SemanticTranscript Hash) :
    CpsBindLaw H (fun {_} next =>
      buildHelperSumcheckProgram fnOnceInst «public» c1 d g variant commitments2
        val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34
        val val10 val9 bytes14 val33 next) := by
  unfold buildHelperSumcheckProgram
  refine cps_bind_law_result H _ _ fun columns =>
    cps_bind_law_result H _ _ fun dc =>
    cps_bind_law_result H _ _ fun mask_sum =>
    cps_bind_law_result H _ _ fun q =>
    cps_bind_law_result H _ _ fun q1 =>
    cps_bind_law_result H _ _ fun mask_sum1 =>
    cps_bind_law_result H _ _ fun q2 =>
    cps_bind_law_result H _ _ fun q3 =>
    cps_bind_law_result H _ _ fun mask_sum2 =>
    cps_bind_law_result H _ _ fun we =>
    cps_bind_law_result H _ _ fun a => ?_
  apply semantic_scalar_step_bind_law
  intro val36 bytes15 val35
  exact prove_sumcheck_tail_bind_law H _ val35 bytes15 mask_sum2 columns _ variant commitments2
    val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 val36
    val val10

theorem build_helper_scalars_bind_law {T1 : Type} (H : Hash)
    (fnOnceInst : core.ops.function.FnOnce T1 (aspis_core.field.QM31 × aspis_core.field.QM31)
      (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) r1_wire.Error))
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (d g : Array aspis_core.field.QM31 1024#usize)
    (variant : transport.Variant) (commitments2 : prover.Backend Hash)
    (val4 val6 : aspis_core.field.QM31) (val val10 : Array U8 32#usize)
    (val9 : Array aspis_core.field.QM31 1024#usize)
    (bytes2 : alloc.vec.Vec U8) (val5 : r1_wire.SemanticTranscript Hash) :
    CpsBindLaw H (fun {_} next =>
      buildHelperScalarsProgram fnOnceInst «public» c1 d g variant commitments2
        val4 val6 val val10 val9 bytes2 val5 next) := by
  unfold buildHelperScalarsProgram
  apply semantic_scalar_step_bind_law; intro val12 bytes3 val11
  apply semantic_scalar_step_bind_law; intro val14 bytes4 val13
  apply semantic_scalar_step_bind_law; intro val16 bytes5 val15
  apply semantic_scalar_step_bind_law; intro val18 bytes6 val17
  apply semantic_scalar_step_bind_law; intro val20 bytes7 val19
  apply semantic_scalar_step_bind_law; intro val22 bytes8 val21
  apply semantic_scalar_step_bind_law; intro val24 bytes9 val23
  apply semantic_scalar_step_bind_law; intro val26 bytes10 val25
  apply semantic_scalar_step_bind_law; intro val28 bytes11 val27
  apply semantic_scalar_step_bind_law; intro val30 bytes12 val29
  apply semantic_scalar_step_bind_law; intro val32 bytes13 val31
  apply semantic_scalar_step_bind_law; intro val34 bytes14 val33
  exact build_helper_sumcheck_bind_law H fnOnceInst «public» c1 d g variant commitments2
    val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34
    val val10 val9 bytes14 val33

theorem build_with_helper_mode_bind_law {T1 : Type} (H : Hash)
    (fnOnceInst : core.ops.function.FnOnce T1 (aspis_core.field.QM31 × aspis_core.field.QM31)
      (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) r1_wire.Error))
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (d g h1_padding : Array aspis_core.field.QM31 1024#usize) (helper : T1)
    (commitments : prover.Backend Hash) (oracle : Hash) (variant : transport.Variant) :
    CpsBindLaw H (fun {_} next =>
      buildWithHelperModeProgram fnOnceInst «public» c1 d g h1_padding helper
        commitments oracle variant next) := by
  unfold buildWithHelperModeProgram
  refine cps_bind_law_result H _ _ fun b => ?_
  cases b with
  | true => exact cps_bind_law_pure H _
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    refine cps_bind_law_result H _ _ fun first =>
      cps_bind_law_comp H
        (fun {_} k => backendCommitC1Program commitments first k)
        _ (backend_commit_c1_bind_law H commitments first)
        (fun pc1 => by
          cases pc1.1 with
          | Err e => exact cps_bind_law_pure H _
          | Ok val =>
            dsimp only
            refine cps_bind_law_result H _ _ fun r1 =>
              cps_bind_law_result H _ _ fun r2 => ?_
            cases r2 with
            | Err e => exact cps_bind_law_pure H _
            | Ok val1 =>
              dsimp only
              refine cps_bind_law_comp H
                (fun {_} k => semanticTranscriptNewProgram oracle (alloc.vec.Vec.deref val1) val k)
                _ (semantic_transcript_new_bind_law H oracle _ val)
                (fun r3 => by
                  cases r3 with
                  | Err e => exact cps_bind_law_pure H _
                  | Ok val2 =>
                    dsimp only
                    refine cps_bind_law_result H _ _ fun bytes => ?_
                    apply semantic_scalar_step_bind_law; intro val4 bytes1 val3
                    apply semantic_scalar_step_bind_law; intro val6 bytes2 val5
                    refine cps_bind_law_result H _ _ fun r6 => ?_
                    cases r6 with
                    | Err e => exact cps_bind_law_pure H _
                    | Ok val7 =>
                      dsimp only
                      refine cps_bind_law_result H _ _ fun p7 =>
                        cps_bind_law_result H _ _ fun r8 => ?_
                      cases r8 with
                      | Err e => exact cps_bind_law_pure H _
                      | Ok _ =>
                        dsimp only
                        refine cps_bind_law_result H _ _ fun s7 =>
                          cps_bind_law_result H _ _ fun r9 => ?_
                        cases r9 with
                        | Err e => exact cps_bind_law_pure H _
                        | Ok val9 =>
                          dsimp only
                          refine cps_bind_law_result H _ _ fun o =>
                            cps_bind_law_result H _ _ fun h1_zero => ?_
                          cases h1_zero with
                          | false =>
                            simp only [Bool.false_eq_true, ite_false]
                            exact cps_bind_law_pure H _
                          | true =>
                            simp only [ite_true]
                            refine cps_bind_law_comp H
                              (fun {_} k => backendCommitC2Program pc1.2 (Array.make 2#usize [val9, g]) k)
                              _ (backend_commit_c2_bind_law H _ _)
                              (fun pc2 => by
                                cases pc2.1 with
                                | Err e => exact cps_bind_law_pure H _
                                | Ok val10 =>
                                  dsimp only
                                  exact build_helper_scalars_bind_law H fnOnceInst «public» c1 d g
                                    variant pc2.2 val4 val6 val val10 val9 bytes2 val5)))

theorem build_with_material_bind_law (H : Hash)
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (noised_semantic_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d g h1_padding : Array aspis_core.field.QM31 1024#usize)
    (commitments : prover.Backend Hash) (oracle : Hash) (variant : transport.Variant) :
    CpsBindLaw H (fun {_} next =>
      buildWithMaterialProgram «public» compiled noised_semantic_c1 mask_only
        d g h1_padding commitments oracle variant next) := by
  unfold buildWithMaterialProgram
  split_ifs
  · exact cps_bind_law_pure H _
  · exact cps_bind_law_pure H _
  · refine cps_bind_law_result H _ _ fun pvplpsv =>
      cps_bind_law_result H _ _ fun b => ?_
    cases b with
    | true => exact cps_bind_law_pure H _
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      refine cps_bind_law_result H _ _ fun c1 => ?_
      exact build_with_helper_mode_bind_law H _ «public» c1 d g h1_padding
        (compiled, «public») commitments oracle variant

#print axioms build_with_material_bind_law

end PTOP.R2L.Glue
end
