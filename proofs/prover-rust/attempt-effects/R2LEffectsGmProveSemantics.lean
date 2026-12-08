import R2LEffectsGmProveSemanticsStages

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

/-- Staged equivalent of `prover.prove_from_semantics` (definitionally equal to the emitted
function, separating Stage 1 from Stages 2–3). -/
def proveFromSemanticsStaged {C : Type} (AttemptCheckInst : prover.AttemptCheck C)
    (oracle : Hash) (variant : transport.Variant) (backend : prover.Backend Hash)
    (sem : host_semantic.BuiltSemantics Hash)
    (reserved : ReservedStateOnlyAttemptSecrets) (context : StateOnlyHidingContext) (check : C) :
    Result ((core.result.Result (alloc.vec.Vec U8) verifier.Error) × C) := do
  let b ←
    core.cmp.PartialEq.ne.trait_default
      transport.Variant.Insts.CoreCmpPartialEqVariant variant transport.Variant.S2
  if b then ok (core.result.Result.Err verifier.Error.Semantic, check) else
    let s := alloc.vec.Vec.deref backend.messages
    let coefficients ← prover.opening_coefficients variant s
    let scp ← Array.index_usize sem.z 1#usize
    let we ← aspis_core.field.wide_exact.WideExact.from_qm31 scp.x
    let we1 ← aspis_core.field.wide_exact.WideExact.from_qm31 scp.y
    let s1 := alloc.vec.Vec.deref coefficients
    let y1 ← prover.opening_claim_bytes s1 { x := we, y := we1 }
    let a ← r1_wire.SemanticTranscript.impl.state oracleDigest sem.transcript
    let t ← transcript.Transcript.new oracleDigest oracle a variant
    let s2 := alloc.vec.Vec.deref y1
    let (gamma, t1) ← transcript.Transcript.scalar oracleDigest t 27#u8 s2 true
    let gp ← weights.powers 29#usize gamma
    let s3 := alloc.vec.Vec.deref coefficients
    let q ← prover.opening_batch s3 gp
    let r ← weights.Weights.new variant sem.alpha sem.z
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s4 := alloc.vec.Vec.deref q
      let inactive ← prover.opening_inactive s4 val
      let a1 ← aspis_core.field.wide_exact.WideExact.to_le_bytes inactive
      let s5 ← lift (Array.to_slice a1)
      let (kappa, t2) ← transcript.Transcript.scalar oracleDigest t1 28#u8 s5 false
      let r1 ← weights.Weights.materialize val kappa
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let s6 := alloc.vec.Vec.deref q
        let s7 := alloc.vec.Vec.deref val1
        let c0 ← prover.round s6 s7
        let s8 ← lift (Array.to_slice c0)
        let c0bytes ← prover.encoded_slice s8
        let s9 := alloc.vec.Vec.deref c0bytes
        let (alpha0, t3) ← transcript.Transcript.scalar oracleDigest t2 29#u8 s9 false
        let s10 := alloc.vec.Vec.deref q
        let q1 ← prover.fold s10 alpha0 false
        let s11 := alloc.vec.Vec.deref val1
        let w1 ← prover.fold s11 alpha0 true
        let s12 := alloc.vec.Vec.deref q1
        let r2 ←
          host_commitment.EncodingDomain.evaluate
            aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField
            backend.domain s12 0#usize
        let r3 ←
          core.result.Result.map_err
            (prover.prove_from_semantics.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError
              oracleDigest AttemptCheckInst) r2 ()
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          proveSemanticsCommit AttemptCheckInst oracle variant backend sem reserved context check
            scp y1 val inactive val1 gamma kappa alpha0 t3 c0bytes q1 w1 val2
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (alloc.vec.Vec U8) (core.convert.FromSame verifier.Error) residual
          ok (r4, check)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (alloc.vec.Vec U8) (core.convert.FromSame verifier.Error) residual
        ok (r2, check)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (alloc.vec.Vec U8) (core.convert.FromSame verifier.Error) residual
      ok (r1, check)

theorem prove_from_semantics_eq_staged {C : Type} (AttemptCheckInst : prover.AttemptCheck C)
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (oracle : Hash) (variant : transport.Variant) (backend : prover.Backend Hash)
    (sem : host_semantic.BuiltSemantics Hash)
    (reserved : ReservedStateOnlyAttemptSecrets) (context : StateOnlyHidingContext) (check : C) :
    prover.prove_from_semantics oracleDigest AttemptCheckInst «public» variant oracle backend sem
        (reserved, context) check =
      proveFromSemanticsStaged AttemptCheckInst oracle variant backend sem reserved context check :=
  rfl

/-- Complete Program for `prover.prove_from_semantics`, preserving every oracle call in order:
`Transcript.new`, `Transcript.scalar` (rows 27, 28, 29), `derive_private_salts` (tag 114),
`folded_leaves` (tag 114), `BinaryTree.new`, `Transcript.scalar` (row 30),
`Transcript.queries` (row 31), and `Transcript.scalar_k` (row 32). -/
def proveFromSemanticsProgram {A C : Type} (AttemptCheckInst : prover.AttemptCheck C)
    (oracle : Hash) (variant : transport.Variant) (backend : prover.Backend Hash)
    (sem : host_semantic.BuiltSemantics Hash)
    (salts : ReservedStateOnlyAttemptSecrets × StateOnlyHidingContext) (check : C)
    (next : (core.result.Result (alloc.vec.Vec U8) verifier.Error) × C →
      Program Bytes State (Result A)) :
    Program Bytes State (Result A) :=
  let (reserved, context) := salts
  resultProgram
    (core.cmp.PartialEq.ne.trait_default
      transport.Variant.Insts.CoreCmpPartialEqVariant variant transport.Variant.S2) fun b =>
    if b then next (.Err verifier.Error.Semantic, check) else
      resultProgram (prover.opening_coefficients variant (alloc.vec.Vec.deref backend.messages))
        fun coefficients =>
      resultProgram (Array.index_usize sem.z 1#usize) fun scp =>
      resultProgram (aspis_core.field.wide_exact.WideExact.from_qm31 scp.x) fun we =>
      resultProgram (aspis_core.field.wide_exact.WideExact.from_qm31 scp.y) fun we1 =>
      resultProgram (prover.opening_claim_bytes (alloc.vec.Vec.deref coefficients) { x := we, y := we1 })
        fun y1 =>
      resultProgram (r1_wire.SemanticTranscript.impl.state oracleDigest sem.transcript) fun a =>
      transcriptNewProgram oracle a variant fun t =>
      transcriptScalarProgram t 27#u8 (alloc.vec.Vec.deref y1) true fun p1 =>
      resultProgram (weights.powers 29#usize p1.1) fun gp =>
      resultProgram (prover.opening_batch (alloc.vec.Vec.deref coefficients) gp) fun q =>
      resultProgram (weights.Weights.new variant sem.alpha sem.z) fun r =>
      match r with
      | .Err e => next (.Err e, check)
      | .Ok val =>
        resultProgram (prover.opening_inactive (alloc.vec.Vec.deref q) val) fun inactive =>
        resultProgram (aspis_core.field.wide_exact.WideExact.to_le_bytes inactive) fun a1 =>
        transcriptScalarProgram p1.2 28#u8 (Array.to_slice a1) false fun p2 =>
        resultProgram (weights.Weights.materialize val p2.1) fun r1 =>
        match r1 with
        | .Err e => next (.Err e, check)
        | .Ok val1 =>
          resultProgram (prover.round (alloc.vec.Vec.deref q) (alloc.vec.Vec.deref val1)) fun c0 =>
          resultProgram (prover.encoded_slice (Array.to_slice c0)) fun c0bytes =>
          transcriptScalarProgram p2.2 29#u8 (alloc.vec.Vec.deref c0bytes) false fun p3 =>
          resultProgram (prover.fold (alloc.vec.Vec.deref q) p3.1 false) fun q1 =>
          resultProgram (prover.fold (alloc.vec.Vec.deref val1) p3.1 true) fun w1 =>
          resultProgram
            (host_commitment.EncodingDomain.evaluate
              aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField
              backend.domain (alloc.vec.Vec.deref q1) 0#usize) fun r2 =>
          resultProgram
            (core.result.Result.map_err
              (prover.prove_from_semantics.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError
                oracleDigest AttemptCheckInst) r2 ()) fun r3 =>
          match r3 with
          | .Err e => next (.Err e, check)
          | .Ok val2 =>
            proveSemanticsCommitProgram AttemptCheckInst variant backend sem reserved context
              check scp y1 val inactive val1 p1.1 p2.1 p3.1 p3.2 c0bytes q1 w1 val2 next

theorem prove_from_semantics_source_program {A C : Type}
    (platform : I1.PlatformWord64)
    (AttemptCheckInst : prover.AttemptCheck C) (oracle : Hash)
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (variant : transport.Variant) (backend : prover.Backend Hash)
    (sem : host_semantic.BuiltSemantics Hash)
    (salts : ReservedStateOnlyAttemptSecrets × StateOnlyHidingContext) (check : C)
    (next : (core.result.Result (alloc.vec.Vec U8) verifier.Error) × C →
      Program Bytes State (Result A)) :
    Aeneas.Std.bind
      (prover.prove_from_semantics oracleDigest AttemptCheckInst «public» variant oracle
        backend sem salts check)
      (fun out => (eval oracle (next out)).2) =
      (eval oracle (proveFromSemanticsProgram AttemptCheckInst oracle variant backend sem
        salts check next)).2 := by
  rcases salts with ⟨reserved, context⟩
  rw [prove_from_semantics_eq_staged]
  unfold proveFromSemanticsStaged proveFromSemanticsProgram
  apply bind_result_program; intro b
  cases b with
  | true => simp only [ite_true, bind_ok]
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    apply bind_result_program; intro coefficients
    apply bind_result_program; intro scp
    apply bind_result_program; intro we
    apply bind_result_program; intro we1
    apply bind_result_program; intro y1
    apply bind_result_program; intro a
    rw [Std.bind_assoc, ← transcript_new_source_program oracle a variant]
    apply effect_bind_returned_congr; intro t ht
    have ht_hash : t.hash = oracle := transcript_new_hash oracle a variant t ht
    rw [Std.bind_assoc, ← transcript_scalar_source_program oracle t ht_hash 27#u8
      (alloc.vec.Vec.deref y1) true]
    apply effect_bind_returned_congr; rintro ⟨gamma, t1⟩ ht1
    have ht1_hash : t1.hash = oracle :=
      transcript_scalar_hash oracle t ht_hash 27#u8 (alloc.vec.Vec.deref y1) true gamma t1 ht1
    refine (Std.bind_assoc _ _ _).trans ?_
    rw [result_program_eval]
    apply effect_bind_congr; intro gp
    apply bind_result_program; intro q
    apply bind_result_program; intro r
    cases r with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    | Ok val =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      apply bind_result_program; intro inactive
      apply bind_result_program; intro a1
      simp only [lift, bind_ok]
      rw [Std.bind_assoc, ← transcript_scalar_source_program oracle t1 ht1_hash 28#u8
        (Array.to_slice a1) false]
      apply effect_bind_returned_congr; rintro ⟨kappa, t2⟩ ht2
      have ht2_hash : t2.hash = oracle :=
        transcript_scalar_hash oracle t1 ht1_hash 28#u8 (Array.to_slice a1) false kappa t2 ht2
      refine (Std.bind_assoc _ _ _).trans ?_
      rw [result_program_eval]
      apply effect_bind_congr; intro r1
      cases r1 with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      | Ok val1 =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        apply bind_result_program; intro c0
        apply bind_result_program; intro c0bytes
        rw [Std.bind_assoc, ← transcript_scalar_source_program oracle t2 ht2_hash 29#u8
          (alloc.vec.Vec.deref c0bytes) false]
        apply effect_bind_returned_congr; rintro ⟨alpha0, t3⟩ ht3
        have ht3_hash : t3.hash = oracle :=
          transcript_scalar_hash oracle t2 ht2_hash 29#u8 (alloc.vec.Vec.deref c0bytes) false
            alpha0 t3 ht3
        refine (Std.bind_assoc _ _ _).trans ?_
        rw [result_program_eval]
        apply effect_bind_congr; intro q1
        apply bind_result_program; intro w1
        apply bind_result_program; intro r2
        apply bind_result_program; intro r3
        cases r3 with
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq,
            bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
        | Ok val2 =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          exact prove_semantics_commit_source_program platform AttemptCheckInst oracle variant
            backend sem reserved context check scp y1 val inactive val1 gamma kappa alpha0 t3
            ht3_hash c0bytes q1 w1 val2 next

#print axioms prove_from_semantics_eq_staged
#print axioms prove_from_semantics_source_program

end PTOP.R2L.Gm
end
