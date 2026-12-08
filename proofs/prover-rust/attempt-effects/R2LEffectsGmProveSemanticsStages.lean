import R2LEffectsGmPrivateSalts
import R2LEffectsGmBinaryTree
import R2LEffectsGmFoldedLeaves
import R2LEffectsGmTranscriptHash

noncomputable section
namespace PTOP.R2L.Gm
open Aeneas Aeneas.Std Result ProverAspis
open aspis_core.state_only_hiding aspis_core.state_only_private_merkle
open aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Prelude PTOP.R2L
set_option autoImplicit false
set_option maxHeartbeats 600000

/-- Stage 3 of `prover.prove_from_semantics`: post-queries `Transcript.scalar_k` (row 32),
trace/guard4/public checks, and `publish_compact`. -/
def proveSemanticsSuffix {C : Type} (AttemptCheckInst : prover.AttemptCheck C)
    (variant : transport.Variant) (backend : prover.Backend Hash)
    (sem : host_semantic.BuiltSemantics Hash) (check : C)
    (scp : aspis_core.circle.SecureCirclePoint)
    (y1 : alloc.vec.Vec U8) (val : weights.Weights)
    (inactive : aspis_core.field.wide_exact.WideExact)
    (val1 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (gamma kappa alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (c0bytes c1bytes fbytes : alloc.vec.Vec U8)
    (root : Array U8 32#usize)
    (val2 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (val3 : host_commitment.PrivateSalts) (val4 : multiproof.BinaryTree)
    (r6 : core.result.Result (Array U32 22#usize) verifier.Error)
    (t5 : transcript.Transcript Hash) :
    Result ((core.result.Result (alloc.vec.Vec U8) verifier.Error) × C) := do
  match r6 with
  | core.result.Result.Ok queries =>
    let s23 ← lift (Array.to_slice (Std.Array.empty U8))
    let _ ← transcript.Transcript.scalar_k oracleDigest t5 32#u8 s23
    let r7 ← prover.trace_guard val sem.alpha queries
    let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r7
    match cf5 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s24 := alloc.vec.Vec.deref val1
      let b1 ← prover.guard4.check val sem.alpha s24 gamma alpha0 alpha1 queries
      if b1 then
        let scp1 ← Array.index_usize sem.z 0#usize
        let s25 ← lift (Array.to_slice queries)
        let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 s25
        let a2 ← Array.index_usize sem.roots 0#usize
        let (r8, check1) ← prover.public_check AttemptCheckInst variant
          { alpha := sem.alpha,
            z := Array.make 2#usize [
              Array.make 2#usize [scp1.x, scp1.y],
              Array.make 2#usize [scp.x, scp.y]
            ],
            gamma, kappa, alpha0, alpha1, queries := v } a2 check
        let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r8
        match cf6 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let s26 := alloc.vec.Vec.deref sem.bytes
          let s27 := alloc.vec.Vec.deref y1
          let s28 := alloc.vec.Vec.deref c0bytes
          let s29 := alloc.vec.Vec.deref c1bytes
          let s30 := alloc.vec.Vec.deref fbytes
          let s31 := alloc.vec.Vec.deref val2
          let r9 ← prover.publish_compact
            { variant, semantic := s26, y1 := s27, inactive, c0bytes := s28, root,
              c1bytes := s29, fbytes := s30, queries, c1 := backend.c1, c2 := backend.c2,
              folded_word := s31, folded_salts := val3, tree := val4 }
          ok (r9, check1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r9 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (alloc.vec.Vec U8) (core.convert.FromSame verifier.Error) residual
          ok (r9, check1)
      else
        let e ← prover.semantic_error r1_wire.Error.ActivePole
        ok (core.result.Result.Err e, check)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r8 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (alloc.vec.Vec U8) (core.convert.FromSame verifier.Error) residual
      ok (r8, check)
  | core.result.Result.Err error =>
    let e ← prover.query_error error
    ok (core.result.Result.Err e, check)

def proveSemanticsSuffixProgram {A C : Type} (AttemptCheckInst : prover.AttemptCheck C)
    (variant : transport.Variant) (backend : prover.Backend Hash)
    (sem : host_semantic.BuiltSemantics Hash) (check : C)
    (scp : aspis_core.circle.SecureCirclePoint)
    (y1 : alloc.vec.Vec U8) (val : weights.Weights)
    (inactive : aspis_core.field.wide_exact.WideExact)
    (val1 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (gamma kappa alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (c0bytes c1bytes fbytes : alloc.vec.Vec U8)
    (root : Array U8 32#usize)
    (val2 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (val3 : host_commitment.PrivateSalts) (val4 : multiproof.BinaryTree)
    (r6 : core.result.Result (Array U32 22#usize) verifier.Error)
    (t5 : transcript.Transcript Hash)
    (next : (core.result.Result (alloc.vec.Vec U8) verifier.Error) × C →
      Program Bytes State (Result A)) :
    Program Bytes State (Result A) :=
  match r6 with
  | .Err error =>
    resultProgram (prover.query_error error) fun e => next (.Err e, check)
  | .Ok queries =>
    transcriptScalarKProgram t5 32#u8 (Array.to_slice (Std.Array.empty U8)) fun _ =>
    resultProgram (prover.trace_guard val sem.alpha queries) fun r7 =>
    match r7 with
    | .Err e => next (.Err e, check)
    | .Ok _ =>
      resultProgram
        (prover.guard4.check val sem.alpha (alloc.vec.Vec.deref val1)
          gamma alpha0 alpha1 queries) fun b1 =>
      if b1 then
        resultProgram (Array.index_usize sem.z 0#usize) fun scp1 =>
        resultProgram
          (alloc.slice.Slice.to_vec core.clone.CloneU32 (Array.to_slice queries)) fun v =>
        resultProgram (Array.index_usize sem.roots 0#usize) fun a2 =>
        resultProgram
          (prover.public_check AttemptCheckInst variant
            { alpha := sem.alpha,
              z := Array.make 2#usize [
                Array.make 2#usize [scp1.x, scp1.y],
                Array.make 2#usize [scp.x, scp.y]
              ],
              gamma, kappa, alpha0, alpha1, queries := v } a2 check) fun p6 =>
        match p6.1 with
        | .Err e => next (.Err e, p6.2)
        | .Ok _ =>
          resultProgram
            (prover.publish_compact
              { variant, semantic := alloc.vec.Vec.deref sem.bytes,
                y1 := alloc.vec.Vec.deref y1, inactive,
                c0bytes := alloc.vec.Vec.deref c0bytes, root,
                c1bytes := alloc.vec.Vec.deref c1bytes,
                fbytes := alloc.vec.Vec.deref fbytes, queries,
                c1 := backend.c1, c2 := backend.c2,
                folded_word := alloc.vec.Vec.deref val2,
                folded_salts := val3, tree := val4 }) fun r9 =>
            next (r9, p6.2)
      else
        resultProgram (prover.semantic_error r1_wire.Error.ActivePole) fun e =>
          next (.Err e, check)

theorem prove_semantics_suffix_source_program {A C : Type}
    (AttemptCheckInst : prover.AttemptCheck C) (oracle : Hash)
    (variant : transport.Variant) (backend : prover.Backend Hash)
    (sem : host_semantic.BuiltSemantics Hash) (check : C)
    (scp : aspis_core.circle.SecureCirclePoint)
    (y1 : alloc.vec.Vec U8) (val : weights.Weights)
    (inactive : aspis_core.field.wide_exact.WideExact)
    (val1 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (gamma kappa alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (c0bytes c1bytes fbytes : alloc.vec.Vec U8)
    (root : Array U8 32#usize)
    (val2 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (val3 : host_commitment.PrivateSalts) (val4 : multiproof.BinaryTree)
    (r6 : core.result.Result (Array U32 22#usize) verifier.Error)
    (t5 : transcript.Transcript Hash) (ht5 : t5.hash = oracle)
    (next : (core.result.Result (alloc.vec.Vec U8) verifier.Error) × C →
      Program Bytes State (Result A)) :
    Aeneas.Std.bind
      (proveSemanticsSuffix AttemptCheckInst variant backend sem check scp y1 val inactive val1
        gamma kappa alpha0 alpha1 c0bytes c1bytes fbytes root val2 val3 val4 r6 t5)
      (fun out => (eval oracle (next out)).2) =
      (eval oracle (proveSemanticsSuffixProgram AttemptCheckInst variant backend sem check scp
        y1 val inactive val1 gamma kappa alpha0 alpha1 c0bytes c1bytes fbytes root val2 val3
        val4 r6 t5 next)).2 := by
  unfold proveSemanticsSuffix proveSemanticsSuffixProgram
  cases r6 with
  | Err error =>
    apply bind_result_program; intro e
    simp only [bind_ok]
  | Ok queries =>
    simp only [lift, bind_ok]
    rw [Std.bind_assoc, ← transcript_scalar_k_source_program oracle t5 ht5 32#u8
      (Array.to_slice (Std.Array.empty U8))]
    apply effect_bind_congr; intro _
    apply bind_result_program; intro r7
    cases r7 with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      apply bind_result_program; intro b1
      cases b1 with
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        apply bind_result_program; intro e
        simp only [bind_ok]
      | true =>
        simp only [ite_true, lift, bind_ok]
        apply bind_result_program; intro scp1
        apply bind_result_program; intro v
        apply bind_result_program; intro a2
        apply bind_result_program; rintro ⟨r8, check1⟩
        refine (Std.bind_assoc _ _ _).trans ?_
        cases r8 with
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq,
            bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
        | Ok _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          apply bind_result_program; intro r9
          simp only [bind_ok]

/-- Stage 2 of `prover.prove_from_semantics`: `derive_private_salts` (tag 114),
`folded_leaves`, `BinaryTree.new`, `Transcript.scalar` (row 30), `Transcript.queries` (row 31),
followed by Stage 3. -/
def proveSemanticsCommit {C : Type} (AttemptCheckInst : prover.AttemptCheck C)
    (oracle : Hash) (variant : transport.Variant) (backend : prover.Backend Hash)
    (sem : host_semantic.BuiltSemantics Hash)
    (reserved : ReservedStateOnlyAttemptSecrets) (context : StateOnlyHidingContext) (check : C)
    (scp : aspis_core.circle.SecureCirclePoint)
    (y1 : alloc.vec.Vec U8) (val : weights.Weights)
    (inactive : aspis_core.field.wide_exact.WideExact)
    (val1 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (gamma kappa alpha0 : aspis_core.field.wide_exact.WideExact)
    (t3 : transcript.Transcript Hash) (c0bytes : alloc.vec.Vec U8)
    (q1 w1 val2 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact) :
    Result ((core.result.Result (alloc.vec.Vec U8) verifier.Error) × C) := do
  let r4 ← prover.derive_private_salts oracleDigest reserved context oracle 114#u8
  let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r4
  match cf3 with
  | core.ops.control_flow.ControlFlow.Continue val3 =>
    let s13 := alloc.vec.Vec.deref val2
    let leaves ← prover.folded_leaves oracleDigest oracle s13 val3
    let o ← multiproof.BinaryTree.new oracleDigest oracle leaves
    let r5 ← prover.some_or o verifier.Error.Allocation
    let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r5
    match cf4 with
    | core.ops.control_flow.ControlFlow.Continue val4 =>
      let root ← multiproof.BinaryTree.root val4
      let s14 := alloc.vec.Vec.deref q1
      let s15 := alloc.vec.Vec.deref w1
      let c1 ← prover.round s14 s15
      let s16 ← lift (Array.to_slice c1)
      let c1bytes ← prover.encoded_slice s16
      let s17 ← lift (Array.to_slice root)
      let payload ← alloc.slice.Slice.to_vec core.clone.CloneU8 s17
      let s18 := alloc.vec.Vec.deref c1bytes
      let payload1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 payload s18
      let s19 := alloc.vec.Vec.deref payload1
      let (alpha1, t4) ← transcript.Transcript.scalar oracleDigest t3 30#u8 s19 false
      let s20 := alloc.vec.Vec.deref q1
      let final_message ← prover.fold s20 alpha1 false
      let s21 := alloc.vec.Vec.deref final_message
      let fbytes ← prover.encoded_slice s21
      let s22 := alloc.vec.Vec.deref fbytes
      let (r6, t5) ← transcript.Transcript.queries oracleDigest t4 31#u8 s22
      proveSemanticsSuffix AttemptCheckInst variant backend sem check scp y1 val inactive val1
        gamma kappa alpha0 alpha1 c0bytes c1bytes fbytes root val2 val3 val4 r6 t5
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r6 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (alloc.vec.Vec U8) (core.convert.FromSame verifier.Error) residual
      ok (r6, check)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r5 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      (alloc.vec.Vec U8) (core.convert.FromSame verifier.Error) residual
    ok (r5, check)

def proveSemanticsCommitProgram {A C : Type} (AttemptCheckInst : prover.AttemptCheck C)
    (variant : transport.Variant) (backend : prover.Backend Hash)
    (sem : host_semantic.BuiltSemantics Hash)
    (reserved : ReservedStateOnlyAttemptSecrets) (context : StateOnlyHidingContext) (check : C)
    (scp : aspis_core.circle.SecureCirclePoint)
    (y1 : alloc.vec.Vec U8) (val : weights.Weights)
    (inactive : aspis_core.field.wide_exact.WideExact)
    (val1 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (gamma kappa alpha0 : aspis_core.field.wide_exact.WideExact)
    (t3 : transcript.Transcript Hash) (c0bytes : alloc.vec.Vec U8)
    (q1 w1 val2 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (next : (core.result.Result (alloc.vec.Vec U8) verifier.Error) × C →
      Program Bytes State (Result A)) :
    Program Bytes State (Result A) :=
  derivePrivateSaltsProgram reserved context 114#u8 fun r4 =>
  match r4 with
  | .Err e => next (.Err e, check)
  | .Ok val3 =>
    foldedLeavesProgram (alloc.vec.Vec.deref val2) val3 fun leaves =>
    binaryTreeNewProgram leaves fun o =>
    resultProgram (prover.some_or o verifier.Error.Allocation) fun r5 =>
    match r5 with
    | .Err e => next (.Err e, check)
    | .Ok val4 =>
      resultProgram (multiproof.BinaryTree.root val4) fun root =>
      resultProgram (prover.round (alloc.vec.Vec.deref q1) (alloc.vec.Vec.deref w1)) fun c1 =>
      resultProgram (prover.encoded_slice (Array.to_slice c1)) fun c1bytes =>
      resultProgram (alloc.slice.Slice.to_vec core.clone.CloneU8 (Array.to_slice root))
        fun payload =>
      resultProgram
        (alloc.vec.Vec.extend_from_slice core.clone.CloneU8 payload
          (alloc.vec.Vec.deref c1bytes)) fun payload1 =>
      transcriptScalarProgram t3 30#u8 (alloc.vec.Vec.deref payload1) false fun p4 =>
      resultProgram (prover.fold (alloc.vec.Vec.deref q1) p4.1 false) fun final_message =>
      resultProgram (prover.encoded_slice (alloc.vec.Vec.deref final_message)) fun fbytes =>
      transcriptQueriesProgram p4.2 31#u8 (alloc.vec.Vec.deref fbytes) fun p5 =>
      proveSemanticsSuffixProgram AttemptCheckInst variant backend sem check scp y1 val inactive
        val1 gamma kappa alpha0 p4.1 c0bytes c1bytes fbytes root val2 val3 val4 p5.1 p5.2 next

theorem prove_semantics_commit_source_program {A C : Type}
    (platform : I1.PlatformWord64)
    (AttemptCheckInst : prover.AttemptCheck C) (oracle : Hash)
    (variant : transport.Variant) (backend : prover.Backend Hash)
    (sem : host_semantic.BuiltSemantics Hash)
    (reserved : ReservedStateOnlyAttemptSecrets) (context : StateOnlyHidingContext) (check : C)
    (scp : aspis_core.circle.SecureCirclePoint)
    (y1 : alloc.vec.Vec U8) (val : weights.Weights)
    (inactive : aspis_core.field.wide_exact.WideExact)
    (val1 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (gamma kappa alpha0 : aspis_core.field.wide_exact.WideExact)
    (t3 : transcript.Transcript Hash) (ht3 : t3.hash = oracle) (c0bytes : alloc.vec.Vec U8)
    (q1 w1 val2 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (next : (core.result.Result (alloc.vec.Vec U8) verifier.Error) × C →
      Program Bytes State (Result A)) :
    Aeneas.Std.bind
      (proveSemanticsCommit AttemptCheckInst oracle variant backend sem reserved context check
        scp y1 val inactive val1 gamma kappa alpha0 t3 c0bytes q1 w1 val2)
      (fun out => (eval oracle (next out)).2) =
      (eval oracle (proveSemanticsCommitProgram AttemptCheckInst variant backend sem reserved
        context check scp y1 val inactive val1 gamma kappa alpha0 t3 c0bytes q1 w1 val2 next)).2 := by
  unfold proveSemanticsCommit proveSemanticsCommitProgram
  rw [Std.bind_assoc, ← derive_private_salts_source_program oracle reserved context 114#u8]
  apply effect_bind_congr; intro r4
  cases r4 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | Ok val3 =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [Std.bind_assoc, ← folded_leaves_source_program oracle (alloc.vec.Vec.deref val2) val3]
    apply effect_bind_congr; intro leaves
    rw [Std.bind_assoc, ← binary_tree_new_source_program platform oracle leaves]
    apply effect_bind_congr; intro o
    apply bind_result_program; intro r5
    cases r5 with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    | Ok val4 =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      apply bind_result_program; intro root
      apply bind_result_program; intro c1
      simp only [lift, bind_ok]
      apply bind_result_program; intro c1bytes
      apply bind_result_program; intro payload
      apply bind_result_program; intro payload1
      rw [Std.bind_assoc, ← transcript_scalar_source_program oracle t3 ht3 30#u8
        (alloc.vec.Vec.deref payload1) false]
      apply effect_bind_returned_congr; rintro ⟨alpha1, t4⟩ ht4
      have ht4_hash : t4.hash = oracle :=
        transcript_scalar_hash oracle t3 ht3 30#u8 (alloc.vec.Vec.deref payload1) false
          alpha1 t4 ht4
      refine (Std.bind_assoc _ _ _).trans ?_
      rw [result_program_eval]
      apply effect_bind_congr; intro final_message
      apply bind_result_program; intro fbytes
      rw [Std.bind_assoc, ← transcript_queries_source_program oracle t4 ht4_hash 31#u8
        (alloc.vec.Vec.deref fbytes)]
      apply effect_bind_returned_congr; rintro ⟨r6, t5⟩ ht5
      have ht5_hash : t5.hash = oracle :=
        transcript_queries_hash oracle t4 ht4_hash 31#u8 (alloc.vec.Vec.deref fbytes)
          r6 t5 ht5
      exact prove_semantics_suffix_source_program AttemptCheckInst oracle variant backend sem
        check scp y1 val inactive val1 gamma kappa alpha0 alpha1 c0bytes c1bytes fbytes root
        val2 val3 val4 r6 t5 ht5_hash next

#print axioms prove_semantics_suffix_source_program
#print axioms prove_semantics_commit_source_program

end PTOP.R2L.Gm
end
