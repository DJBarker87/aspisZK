import R2LEffectsGmCommitment
import R2LEffectsGmSumcheck

noncomputable section
namespace PTOP.R2L.Gm
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Prelude PTOP.R2L
set_option autoImplicit false
set_option maxHeartbeats 600000

private abbrev backendCommitments : host_semantic.Commitments (prover.Backend Hash) :=
  prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments oracleDigest

private theorem resultProgram_eval_ok {A B : Type} (oracle : Hash) (m : Result A)
    (k : A → Program Bytes State (Result B)) (b : B)
    (h : (eval oracle (resultProgram m k)).2 = ok b) :
    ∃ a, m = ok a ∧ (eval oracle (k a)).2 = ok b := by
  rw [result_program_eval] at h
  exact I1.bind_returns _ _ _ h

theorem backend_commit_c1_hash (self : prover.Backend Hash)
    (columns : Array host_semantic.Column 27#usize)
    (out : (core.result.Result (Array U8 32#usize) r1_wire.Error) × prover.Backend Hash)
    (h : backendCommitments.c1 self columns = ok out) :
    out.2.hash = self.hash := by
  dsimp only [backendCommitments,
    prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments] at h
  unfold prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments.c1 at h
  simp only [lift, bind_ok] at h
  obtain ⟨s1, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf, hcf, h⟩ := I1.bind_returns _ _ _ h
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    simp only [ok.injEq] at h; subst h
    rfl
  | Ok val =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    obtain ⟨r1, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨r2, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨cf1, hcf1, h⟩ := I1.bind_returns _ _ _ h
    cases r2 with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf1
      subst hcf1
      obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
      simp only [ok.injEq] at h; subst h
      rfl
    | Ok val1 =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf1
      subst hcf1
      obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
      simp only [ok.injEq] at h; subst h
      rfl

theorem semantic_scalar_hash (oracle : Hash) (bytes : alloc.vec.Vec U8)
    (transcript : r1_wire.SemanticTranscript Hash) (sameOracle : transcript.hash = oracle)
    (row : U8) (payload : Slice U8)
    (out : (core.result.Result aspis_core.field.QM31 r1_wire.Error) ×
      alloc.vec.Vec U8 × r1_wire.SemanticTranscript Hash)
    (h : host_semantic.semantic_scalar oracleDigest bytes transcript row payload = ok out) :
    out.2.2.hash = oracle := by
  unfold host_semantic.semantic_scalar at h
  obtain ⟨r, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf, hcf, h⟩ := I1.bind_returns _ _ _ h
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    simp only [ok.injEq] at h; subst h
    exact sameOracle
  | Ok val =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    obtain ⟨⟨r1, t1⟩, hsem, h⟩ := I1.bind_returns _ _ _ h
    have ht1 : t1.hash = oracle :=
      semantic_transcript_semantic_hash oracle transcript sameOracle row (alloc.vec.Vec.deref val)
        r1 t1 hsem
    obtain ⟨cf1, hcf1, h⟩ := I1.bind_returns _ _ _ h
    cases r1 with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf1
      subst hcf1
      obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
      simp only [ok.injEq] at h; subst h
      exact ht1
    | Ok val1 =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf1
      subst hcf1
      obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
      simp only [ok.injEq] at h; subst h
      exact ht1

theorem challenge_reference_circle_point_hash (oracle : Hash)
    (self : r1_wire.SemanticTranscript Hash) (sameOracle : self.hash = oracle)
    (row : U8) (framed : Slice U8)
    (out : (core.result.Result aspis_core.circle.SecureCirclePoint r1_wire.Error) ×
      r1_wire.SemanticTranscript Hash)
    (h : r1_wire.SemanticTranscript.challenge_reference_circle_point oracleDigest self row framed =
      ok out) :
    out.2.hash = oracle := by
  unfold r1_wire.SemanticTranscript.challenge_reference_circle_point at h
  split at h
  · obtain ⟨⟨r, self1⟩, hsb, h⟩ := I1.bind_returns _ _ _ h
    have hs1 : self1.hash = oracle :=
      semantic_sample_block_hash oracle self sameOracle 25#u8 framed r self1 hsb
    obtain ⟨cf, hcf, h⟩ := I1.bind_returns _ _ _ h
    cases r with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
      subst hcf
      obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
      simp only [ok.injEq] at h; subst h
      exact hs1
    | Ok val =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
      subst hcf
      obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
      simp only [ok.injEq] at h; subst h
      exact hs1
  · obtain ⟨⟨r, self1⟩, hsb, h⟩ := I1.bind_returns _ _ _ h
    have hs1 : self1.hash = oracle :=
      semantic_sample_block_hash oracle self sameOracle 26#u8 framed r self1 hsb
    obtain ⟨cf, hcf, h⟩ := I1.bind_returns _ _ _ h
    cases r with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
      subst hcf
      obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
      simp only [ok.injEq] at h; subst h
      exact hs1
    | Ok val =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
      subst hcf
      obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
      simp only [ok.injEq] at h; subst h
      exact hs1
  · simp only [ok.injEq] at h; subst h
    exact sameOracle

private theorem eval_proveSumcheckFoldedLoopProgram_hash {F : Type} (oracle : Hash)
    (fnInst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error)) (n : Nat) :
    ∀ (transcript : r1_wire.SemanticTranscript Hash), transcript.hash = oracle →
      ∀ (output : alloc.vec.Vec U8)
        (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
        (compose : F) (tables : host_sumcheck.Folded)
        (point : Array aspis_core.field.QM31 10#usize)
        (running : aspis_core.field.QM31) (round : U32) (h' : Hash),
        (eval oracle (proveSumcheckFoldedLoopProgram fnInst n transcript output columns compose
          tables point running round (fun o => .done (ok o.2.1.hash)))).2 = ok h' →
        h' = oracle := by
  induction n with
  | zero =>
    intro transcript sameOracle output columns compose tables point running round h' hev
    unfold proveSumcheckFoldedLoopProgram at hev
    obtain ⟨r, _, hev⟩ := resultProgram_eval_ok oracle _ _ h' hev
    cases r with
    | Err e =>
      simp only [eval, ok.injEq] at hev
      exact hev.symm.trans sameOracle
    | Ok val =>
      obtain ⟨p, _, hev⟩ := resultProgram_eval_ok oracle _ _ h' hev
      cases hp : p.1 with
      | Err e =>
        rw [hp] at hev
        simp only [eval, ok.injEq] at hev
        exact hev.symm.trans sameOracle
      | Ok val1 =>
        rw [hp] at hev
        obtain ⟨b, _, hev⟩ := resultProgram_eval_ok oracle _ _ h' hev
        cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false, eval, ok.injEq] at hev <;>
          exact hev.symm.trans sameOracle
  | succ n ih =>
    intro transcript sameOracle output columns compose tables point running round h' hev
    unfold proveSumcheckFoldedLoopProgram at hev
    rw [← prove_folded_round_source_program oracle fnInst transcript sameOracle output tables
      columns point running round compose] at hev
    obtain ⟨p, hp, hev⟩ := I1.bind_returns _ _ _ hev
    have hp_hash : p.2.1.hash = oracle :=
      prove_folded_round_hash oracle fnInst transcript sameOracle output tables columns point
        running round compose p hp
    cases hp1 : p.1 with
    | Err e =>
      rw [hp1] at hev
      simp only [eval, ok.injEq] at hev
      exact hev.symm.trans hp_hash
    | Ok val =>
      rw [hp1] at hev
      exact ih p.2.1 hp_hash p.2.2.1 columns p.2.2.2.2.2 p.2.2.2.1 p.2.2.2.2.1 val
        (U32.wrapping_add round 1#u32) h' hev

/-- Hash preservation for `host_sumcheck.prove_sumcheck_folded`, derived solely from its interface
lemma `prove_sumcheck_source_program` without unfolding `host_sumcheck.prove_sumcheck_folded`. -/
theorem prove_sumcheck_hash {F : Type} (oracle : Hash)
    (fnInst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (transcript : r1_wire.SemanticTranscript Hash) (sameOracle : transcript.hash = oracle)
    (output : alloc.vec.Vec U8) (initial_claim : aspis_core.field.QM31)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize) (compose : F)
    (out : (core.result.Result ((Array aspis_core.field.QM31 10#usize) × aspis_core.field.QM31)
      r1_wire.Error) × r1_wire.SemanticTranscript Hash × alloc.vec.Vec U8)
    (h : host_sumcheck.prove_sumcheck_folded oracleDigest fnInst transcript output initial_claim
      columns compose = ok out) :
    out.2.1.hash = oracle := by
  have hprog := prove_sumcheck_source_program oracle fnInst transcript sameOracle output
    initial_claim columns compose (fun o => .done (ok o.2.1.hash))
  rw [h, bind_ok] at hprog
  simp only [eval] at hprog
  unfold proveSumcheckProgram at hprog
  obtain ⟨b, _, hev⟩ := resultProgram_eval_ok oracle _ _ out.2.1.hash hprog.symm
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ite_false, eval, ok.injEq] at hev
    exact hev.symm.trans sameOracle
  | true =>
    simp only [ite_true] at hev
    obtain ⟨tables, _, hev⟩ := resultProgram_eval_ok oracle _ _ out.2.1.hash hev
    exact eval_proveSumcheckFoldedLoopProgram_hash oracle fnInst 10 transcript sameOracle output
      columns compose tables (Array.repeat 10#usize aspis_core.field.QM31.ZERO) initial_claim
      0#u32 out.2.1.hash hev

/-! ### Reusable `semantic_scalar` step combinator -/

def semanticScalarStep
    (bytes : alloc.vec.Vec U8) (transcript : r1_wire.SemanticTranscript Hash)
    (row : U8) (payload : Slice U8) (commitments : prover.Backend Hash)
    (cont : aspis_core.field.QM31 → alloc.vec.Vec U8 → r1_wire.SemanticTranscript Hash →
      Result ((core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
        prover.Backend Hash)) :
    Result ((core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
      prover.Backend Hash) := do
  let (r, bytes1, t1) ← host_semantic.semantic_scalar oracleDigest bytes transcript row payload
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val => cont val bytes1 t1
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r' ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      (host_semantic.BuiltSemantics Hash) (core.convert.FromSame r1_wire.Error) residual
    ok (r', commitments)

def semanticScalarStepProgram {A : Type}
    (bytes : alloc.vec.Vec U8) (transcript : r1_wire.SemanticTranscript Hash)
    (row : U8) (payload : Slice U8) (commitments : prover.Backend Hash)
    (cont : aspis_core.field.QM31 → alloc.vec.Vec U8 → r1_wire.SemanticTranscript Hash →
      Program Bytes State (Result A))
    (next : (core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
      prover.Backend Hash → Program Bytes State (Result A)) :
    Program Bytes State (Result A) :=
  semanticScalarProgram bytes transcript row payload fun p =>
    match p.1 with
    | .Err e => next (.Err e, commitments)
    | .Ok val => cont val p.2.1 p.2.2

theorem semantic_scalar_step_source_program {A : Type} (oracle : Hash)
    (bytes : alloc.vec.Vec U8) (transcript : r1_wire.SemanticTranscript Hash)
    (sameOracle : transcript.hash = oracle) (row : U8) (payload : Slice U8)
    (commitments : prover.Backend Hash)
    (cont : aspis_core.field.QM31 → alloc.vec.Vec U8 → r1_wire.SemanticTranscript Hash →
      Result ((core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
        prover.Backend Hash))
    (contProg : aspis_core.field.QM31 → alloc.vec.Vec U8 → r1_wire.SemanticTranscript Hash →
      Program Bytes State (Result A))
    (next : (core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
      prover.Backend Hash → Program Bytes State (Result A))
    (hcont : ∀ val bytes1 t1, t1.hash = oracle →
      Aeneas.Std.bind (cont val bytes1 t1) (fun out => (eval oracle (next out)).2) =
        (eval oracle (contProg val bytes1 t1)).2) :
    Aeneas.Std.bind (semanticScalarStep bytes transcript row payload commitments cont)
      (fun out => (eval oracle (next out)).2) =
      (eval oracle (semanticScalarStepProgram bytes transcript row payload commitments
        contProg next)).2 := by
  unfold semanticScalarStep semanticScalarStepProgram
  rw [Std.bind_assoc, ← semantic_scalar_source_program oracle bytes transcript sameOracle row
    payload]
  apply effect_bind_returned_congr; rintro ⟨r, bytes1, t1⟩ hret
  have ht1 : t1.hash = oracle :=
    semantic_scalar_hash oracle bytes transcript sameOracle row payload (r, bytes1, t1) hret
  refine (Std.bind_assoc _ _ _).trans ?_
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | Ok val =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    exact hcont val bytes1 t1 ht1

/-! ### Stage 4: post-sumcheck circle points and `BuiltSemantics` assembly -/

def buildHelperTail
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (variant : transport.Variant) (commitments2 : prover.Backend Hash)
    (val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 val36 :
      aspis_core.field.QM31)
    (val val10 : Array U8 32#usize)
    (val37 : r1_wire.SemanticTranscript Hash) (bytes16 : alloc.vec.Vec U8)
    (val38 : (Array aspis_core.field.QM31 10#usize) × aspis_core.field.QM31) :
    Result ((core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
      prover.Backend Hash) := do
  let (alpha, _) := val38
  let r26 ← host_semantic.point_claims columns alpha
  let cf23 ← core.result.Result.Insts.CoreOpsTry.branch r26
  match cf23 with
  | core.ops.control_flow.ControlFlow.Continue val39 =>
    let state_before_z0 ← r1_wire.SemanticTranscript.impl.state oracleDigest val37
    let q4 ← Array.index_usize alpha 8#usize
    let q5 ← Array.index_usize alpha 9#usize
    let extras ← host_semantic.column_extras columns variant q4 q5
    let a1 ← host_semantic.before_z0_values val39 extras
    let s22 ← lift (Array.to_slice a1)
    let v ← r1_wire.encode_value_slice s22
    let s23 := alloc.vec.Vec.deref v
    let r27 ← r1_wire.record 25#u8 s23
    let cf24 ← core.result.Result.Insts.CoreOpsTry.branch r27
    match cf24 with
    | core.ops.control_flow.ControlFlow.Continue val40 =>
      let s24 := alloc.vec.Vec.deref val40
      let (r28, val41) ←
        r1_wire.SemanticTranscript.challenge_reference_circle_point oracleDigest val37 25#u8 s24
      let cf25 ← core.result.Result.Insts.CoreOpsTry.branch r28
      match cf25 with
      | core.ops.control_flow.ControlFlow.Continue val42 =>
        let s25 := alloc.vec.Vec.deref val40
        let bytes17 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes16 s25
        let endpoint ← host_semantic.endpoint_values columns variant { x := val42.x, y := val42.y }
        let s26 ← lift (Array.to_slice endpoint)
        let v1 ← r1_wire.encode_value_slice s26
        let s27 := alloc.vec.Vec.deref v1
        let r29 ← r1_wire.record 26#u8 s27
        let cf26 ← core.result.Result.Insts.CoreOpsTry.branch r29
        match cf26 with
        | core.ops.control_flow.ControlFlow.Continue val43 =>
          let s28 := alloc.vec.Vec.deref val43
          let (r30, val44) ←
            r1_wire.SemanticTranscript.challenge_reference_circle_point oracleDigest val41 26#u8 s28
          let cf27 ← core.result.Result.Insts.CoreOpsTry.branch r30
          match cf27 with
          | core.ops.control_flow.ControlFlow.Continue val45 =>
            let s29 := alloc.vec.Vec.deref val43
            let bytes18 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes17 s29
            let b2 ←
              aspis_core.circle.SecureCirclePoint.Insts.CoreCmpPartialEqSecureCirclePoint.eq
                val42 val45
            if b2 then
              ok (core.result.Result.Err r1_wire.Error.EqualCirclePoints, commitments2)
            else
              ok (core.result.Result.Ok
                {
                  bytes := bytes18,
                  transcript := val44,
                  challenges :=
                    {
                      lambda := val4,
                      chi := val6,
                      theta := val12,
                      zc := Array.make 10#usize
                        [val14, val16, val18, val20, val22, val24, val26, val28, val30, val32],
                      mu := val34,
                      eta := val36
                    },
                  alpha,
                  state_before_z0,
                  roots := Array.make 2#usize [val, val10],
                  columns,
                  z := Array.make 2#usize [val42, val45]
                }, commitments2)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r31 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (host_semantic.BuiltSemantics Hash) (core.convert.FromSame r1_wire.Error) residual
            ok (r31, commitments2)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r30 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (host_semantic.BuiltSemantics Hash) (core.convert.FromSame r1_wire.Error) residual
          ok (r30, commitments2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r29 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (host_semantic.BuiltSemantics Hash) (core.convert.FromSame r1_wire.Error) residual
        ok (r29, commitments2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r28 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (host_semantic.BuiltSemantics Hash) (core.convert.FromSame r1_wire.Error) residual
      ok (r28, commitments2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r27 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      (host_semantic.BuiltSemantics Hash) (core.convert.FromSame r1_wire.Error) residual
    ok (r27, commitments2)

def buildHelperTailProgram {A : Type}
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (variant : transport.Variant) (commitments2 : prover.Backend Hash)
    (val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 val36 :
      aspis_core.field.QM31)
    (val val10 : Array U8 32#usize)
    (val37 : r1_wire.SemanticTranscript Hash) (bytes16 : alloc.vec.Vec U8)
    (val38 : (Array aspis_core.field.QM31 10#usize) × aspis_core.field.QM31)
    (next : (core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
      prover.Backend Hash → Program Bytes State (Result A)) :
    Program Bytes State (Result A) :=
  let (alpha, _) := val38
  resultProgram (host_semantic.point_claims columns alpha) fun r26 =>
  match r26 with
  | .Err e => next (.Err e, commitments2)
  | .Ok val39 =>
    resultProgram (r1_wire.SemanticTranscript.impl.state oracleDigest val37) fun state_before_z0 =>
    resultProgram (Array.index_usize alpha 8#usize) fun q4 =>
    resultProgram (Array.index_usize alpha 9#usize) fun q5 =>
    resultProgram (host_semantic.column_extras columns variant q4 q5) fun extras =>
    resultProgram (host_semantic.before_z0_values val39 extras) fun a1 =>
    resultProgram (r1_wire.encode_value_slice (Array.to_slice a1)) fun v =>
    resultProgram (r1_wire.record 25#u8 (alloc.vec.Vec.deref v)) fun r27 =>
    match r27 with
    | .Err e => next (.Err e, commitments2)
    | .Ok val40 =>
      challengeReferenceCirclePointProgram val37 25#u8 (alloc.vec.Vec.deref val40) fun p25 =>
      match p25.1 with
      | .Err e => next (.Err e, commitments2)
      | .Ok val42 =>
        resultProgram
          (alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes16 (alloc.vec.Vec.deref val40))
          fun bytes17 =>
        resultProgram (host_semantic.endpoint_values columns variant { x := val42.x, y := val42.y })
          fun endpoint =>
        resultProgram (r1_wire.encode_value_slice (Array.to_slice endpoint)) fun v1 =>
        resultProgram (r1_wire.record 26#u8 (alloc.vec.Vec.deref v1)) fun r29 =>
        match r29 with
        | .Err e => next (.Err e, commitments2)
        | .Ok val43 =>
          challengeReferenceCirclePointProgram p25.2 26#u8 (alloc.vec.Vec.deref val43) fun p26 =>
          match p26.1 with
          | .Err e => next (.Err e, commitments2)
          | .Ok val45 =>
            resultProgram
              (alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes17
                (alloc.vec.Vec.deref val43)) fun bytes18 =>
            resultProgram
              (aspis_core.circle.SecureCirclePoint.Insts.CoreCmpPartialEqSecureCirclePoint.eq
                val42 val45) fun b2 =>
            if b2 then
              next (.Err r1_wire.Error.EqualCirclePoints, commitments2)
            else
              next (.Ok
                {
                  bytes := bytes18,
                  transcript := p26.2,
                  challenges :=
                    {
                      lambda := val4,
                      chi := val6,
                      theta := val12,
                      zc := Array.make 10#usize
                        [val14, val16, val18, val20, val22, val24, val26, val28, val30, val32],
                      mu := val34,
                      eta := val36
                    },
                  alpha,
                  state_before_z0,
                  roots := Array.make 2#usize [val, val10],
                  columns,
                  z := Array.make 2#usize [val42, val45]
                }, commitments2)

theorem build_helper_tail_source_program {A : Type} (oracle : Hash)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (variant : transport.Variant) (commitments2 : prover.Backend Hash)
    (val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 val36 :
      aspis_core.field.QM31)
    (val val10 : Array U8 32#usize)
    (val37 : r1_wire.SemanticTranscript Hash) (h37 : val37.hash = oracle)
    (bytes16 : alloc.vec.Vec U8)
    (val38 : (Array aspis_core.field.QM31 10#usize) × aspis_core.field.QM31)
    (next : (core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
      prover.Backend Hash → Program Bytes State (Result A)) :
    Aeneas.Std.bind
      (buildHelperTail columns variant commitments2 val4 val6 val12 val14 val16 val18 val20 val22
        val24 val26 val28 val30 val32 val34 val36 val val10 val37 bytes16 val38)
      (fun out => (eval oracle (next out)).2) =
      (eval oracle (buildHelperTailProgram columns variant commitments2 val4 val6 val12 val14 val16
        val18 val20 val22 val24 val26 val28 val30 val32 val34 val36 val val10 val37 bytes16 val38
        next)).2 := by
  rcases val38 with ⟨alpha, claimed⟩
  unfold buildHelperTail buildHelperTailProgram
  apply bind_result_program; intro r26
  cases r26 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | Ok val39 =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply bind_result_program; intro state_before_z0
    apply bind_result_program; intro q4
    apply bind_result_program; intro q5
    apply bind_result_program; intro extras
    apply bind_result_program; intro a1
    simp only [lift, bind_ok]
    apply bind_result_program; intro v
    apply bind_result_program; intro r27
    cases r27 with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    | Ok val40 =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      rw [Std.bind_assoc, ← challenge_reference_circle_point_source_program oracle val37 h37 25#u8
        (alloc.vec.Vec.deref val40)]
      apply effect_bind_returned_congr; rintro ⟨r28, val41⟩ h28
      have h41 : val41.hash = oracle :=
        challenge_reference_circle_point_hash oracle val37 h37 25#u8 (alloc.vec.Vec.deref val40)
          (r28, val41) h28
      refine (Std.bind_assoc _ _ _).trans ?_
      cases r28 with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      | Ok val42 =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        apply bind_result_program; intro bytes17
        apply bind_result_program; intro endpoint
        apply bind_result_program; intro v1
        apply bind_result_program; intro r29
        cases r29 with
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq,
            bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
        | Ok val43 =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          rw [Std.bind_assoc, ← challenge_reference_circle_point_source_program oracle val41 h41
            26#u8 (alloc.vec.Vec.deref val43)]
          apply effect_bind_congr; rintro ⟨r30, val44⟩
          refine (Std.bind_assoc _ _ _).trans ?_
          cases r30 with
          | Err e =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq,
              bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from]
          | Ok val45 =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
            apply bind_result_program; intro bytes18
            apply bind_result_program; intro b2
            cases b2 <;> simp only [Bool.false_eq_true, ite_true, ite_false, bind_ok]

/-! ### Stage 3: columns, `mask_sum`, scalar 14 (`eta`), and `prove_sumcheck` -/

def buildHelperSumcheck {T1 : Type}
    (fnOnceInst : core.ops.function.FnOnce T1 (aspis_core.field.QM31 × aspis_core.field.QM31)
      (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) r1_wire.Error))
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (d : Array aspis_core.field.QM31 1024#usize)
    (g : Array aspis_core.field.QM31 1024#usize)
    (variant : transport.Variant) (commitments2 : prover.Backend Hash)
    (val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 :
      aspis_core.field.QM31)
    (val val10 : Array U8 32#usize) (val9 : Array aspis_core.field.QM31 1024#usize)
    (bytes14 : alloc.vec.Vec U8) (val33 : r1_wire.SemanticTranscript Hash) :
    Result ((core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
      prover.Backend Hash) := do
  let columns ← host_semantic.semantic_columns c1 val9 g d
  let dc ← transport.Variant.coefficients aspis_core.field.QM31.Insts.CoreMarkerCopy variant d
  let mask_sum ← host_semantic.rows_mask_sum columns
  let q ← host_semantic.side_fold dc 0#usize
  let q1 ← aspis_core.field.QM31.mul_m31 q 512#u32
  let mask_sum1 ← aspis_core.field.QM31.add mask_sum q1
  let q2 ← host_semantic.side_fold dc 1#usize
  let q3 ← aspis_core.field.QM31.mul_m31 q2 512#u32
  let mask_sum2 ← aspis_core.field.QM31.add mask_sum1 q3
  let we ← aspis_core.field.wide_exact.WideExact.from_qm31 mask_sum2
  let a ← aspis_core.field.wide_exact.WideExact.to_le_bytes we
  let s21 ← lift (Array.to_slice a)
  semanticScalarStep bytes14 val33 14#u8 s21 commitments2 fun val36 bytes15 val35 => do
    let (r25, val37, bytes16) ←
      host_sumcheck.prove_sumcheck_folded oracleDigest
        (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutPairShared5ArrayArrayQM31293Shared6ArrayQM3110ResultQM31Error
          oracleDigest fnOnceInst backendCommitments)
        val35 bytes15 mask_sum2 columns
        («public»,
          {
            lambda := val4,
            chi := val6,
            theta := val12,
            zc := Array.make 10#usize
              [val14, val16, val18, val20, val22, val24, val26, val28, val30, val32],
            mu := val34,
            eta := val36
          }, val36, dc)
    let cf22 ← core.result.Result.Insts.CoreOpsTry.branch r25
    match cf22 with
    | core.ops.control_flow.ControlFlow.Continue val38 =>
      buildHelperTail columns variant commitments2 val4 val6 val12 val14 val16 val18 val20 val22
        val24 val26 val28 val30 val32 val34 val36 val val10 val37 bytes16 val38
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r26 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (host_semantic.BuiltSemantics Hash) (core.convert.FromSame r1_wire.Error) residual
      ok (r26, commitments2)

def buildHelperSumcheckProgram {A T1 : Type}
    (fnOnceInst : core.ops.function.FnOnce T1 (aspis_core.field.QM31 × aspis_core.field.QM31)
      (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) r1_wire.Error))
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (d : Array aspis_core.field.QM31 1024#usize)
    (g : Array aspis_core.field.QM31 1024#usize)
    (variant : transport.Variant) (commitments2 : prover.Backend Hash)
    (val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 :
      aspis_core.field.QM31)
    (val val10 : Array U8 32#usize) (val9 : Array aspis_core.field.QM31 1024#usize)
    (bytes14 : alloc.vec.Vec U8) (val33 : r1_wire.SemanticTranscript Hash)
    (next : (core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
      prover.Backend Hash → Program Bytes State (Result A)) :
    Program Bytes State (Result A) :=
  resultProgram (host_semantic.semantic_columns c1 val9 g d) fun columns =>
  resultProgram
    (transport.Variant.coefficients aspis_core.field.QM31.Insts.CoreMarkerCopy variant d) fun dc =>
  resultProgram (host_semantic.rows_mask_sum columns) fun mask_sum =>
  resultProgram (host_semantic.side_fold dc 0#usize) fun q =>
  resultProgram (aspis_core.field.QM31.mul_m31 q 512#u32) fun q1 =>
  resultProgram (aspis_core.field.QM31.add mask_sum q1) fun mask_sum1 =>
  resultProgram (host_semantic.side_fold dc 1#usize) fun q2 =>
  resultProgram (aspis_core.field.QM31.mul_m31 q2 512#u32) fun q3 =>
  resultProgram (aspis_core.field.QM31.add mask_sum1 q3) fun mask_sum2 =>
  resultProgram (aspis_core.field.wide_exact.WideExact.from_qm31 mask_sum2) fun we =>
  resultProgram (aspis_core.field.wide_exact.WideExact.to_le_bytes we) fun a =>
  semanticScalarStepProgram bytes14 val33 14#u8 (Array.to_slice a) commitments2
    (fun val36 bytes15 val35 =>
      let compose : host_semantic.build_with_helper_mode.closure_3 Hash T1 (prover.Backend Hash) :=
        («public»,
          {
            lambda := val4,
            chi := val6,
            theta := val12,
            zc := Array.make 10#usize
              [val14, val16, val18, val20, val22, val24, val26, val28, val30, val32],
            mu := val34,
            eta := val36
          }, val36, dc)
      proveSumcheckProgram
        (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutPairShared5ArrayArrayQM31293Shared6ArrayQM3110ResultQM31Error
          oracleDigest fnOnceInst backendCommitments)
        val35 bytes15 mask_sum2 columns compose
        fun p =>
          match p.1 with
          | .Err e => next (.Err e, commitments2)
          | .Ok val38 =>
            buildHelperTailProgram columns variant commitments2 val4 val6 val12 val14 val16 val18
              val20 val22 val24 val26 val28 val30 val32 val34 val36 val val10 p.2.1 p.2.2 val38
              next)
    next

theorem build_helper_sumcheck_source_program {A T1 : Type} (oracle : Hash)
    (fnOnceInst : core.ops.function.FnOnce T1 (aspis_core.field.QM31 × aspis_core.field.QM31)
      (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) r1_wire.Error))
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (d : Array aspis_core.field.QM31 1024#usize)
    (g : Array aspis_core.field.QM31 1024#usize)
    (variant : transport.Variant) (commitments2 : prover.Backend Hash)
    (val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 :
      aspis_core.field.QM31)
    (val val10 : Array U8 32#usize) (val9 : Array aspis_core.field.QM31 1024#usize)
    (bytes14 : alloc.vec.Vec U8) (val33 : r1_wire.SemanticTranscript Hash)
    (h33 : val33.hash = oracle)
    (next : (core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
      prover.Backend Hash → Program Bytes State (Result A)) :
    Aeneas.Std.bind
      (buildHelperSumcheck fnOnceInst «public» c1 d g variant commitments2 val4 val6 val12 val14
        val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 val val10 val9 bytes14 val33)
      (fun out => (eval oracle (next out)).2) =
      (eval oracle (buildHelperSumcheckProgram fnOnceInst «public» c1 d g variant commitments2 val4
        val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 val val10
        val9 bytes14 val33 next)).2 := by
  unfold buildHelperSumcheck buildHelperSumcheckProgram
  apply bind_result_program; intro columns
  apply bind_result_program; intro dc
  apply bind_result_program; intro mask_sum
  apply bind_result_program; intro q
  apply bind_result_program; intro q1
  apply bind_result_program; intro mask_sum1
  apply bind_result_program; intro q2
  apply bind_result_program; intro q3
  apply bind_result_program; intro mask_sum2
  apply bind_result_program; intro we
  apply bind_result_program; intro a
  simp only [lift, bind_ok]
  apply semantic_scalar_step_source_program oracle bytes14 val33 h33 14#u8 (Array.to_slice a)
    commitments2
  intro val36 bytes15 val35 h35
  refine (Std.bind_assoc _ _ _).trans ?_
  refine Eq.trans ?_
    (prove_sumcheck_source_program oracle
      (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutPairShared5ArrayArrayQM31293Shared6ArrayQM3110ResultQM31Error
        oracleDigest fnOnceInst backendCommitments)
      val35 h35 bytes15 mask_sum2 columns _ _)
  apply effect_bind_returned_congr; rintro ⟨r25, val37, bytes16⟩ hsc
  have h37 : val37.hash = oracle :=
    prove_sumcheck_hash oracle _ val35 h35 bytes15 mask_sum2 columns _ (r25, val37, bytes16) hsc
  refine (Std.bind_assoc _ _ _).trans ?_
  cases r25 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | Ok val38 =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    exact build_helper_tail_source_program oracle columns variant commitments2 val4 val6 val12 val14
      val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 val36 val val10 val37 h37
      bytes16 val38 next

/-! ### Stage 2: semantic scalars 2..13 (`theta`, `zc[0..9]`, `mu`) -/

def buildHelperScalars {T1 : Type}
    (fnOnceInst : core.ops.function.FnOnce T1 (aspis_core.field.QM31 × aspis_core.field.QM31)
      (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) r1_wire.Error))
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (d : Array aspis_core.field.QM31 1024#usize)
    (g : Array aspis_core.field.QM31 1024#usize)
    (variant : transport.Variant) (commitments2 : prover.Backend Hash)
    (val4 val6 : aspis_core.field.QM31) (val val10 : Array U8 32#usize)
    (val9 : Array aspis_core.field.QM31 1024#usize)
    (bytes2 : alloc.vec.Vec U8) (val5 : r1_wire.SemanticTranscript Hash) :
    Result ((core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
      prover.Backend Hash) := do
  let s9 ← lift (Array.to_slice val10)
  semanticScalarStep bytes2 val5 2#u8 s9 commitments2 fun val12 bytes3 val11 => do
    let s10 ← lift (Array.to_slice (Std.Array.empty Std.U8))
    semanticScalarStep bytes3 val11 3#u8 s10 commitments2 fun val14 bytes4 val13 => do
      let s11 ← lift (Array.to_slice (Std.Array.empty Std.U8))
      semanticScalarStep bytes4 val13 4#u8 s11 commitments2 fun val16 bytes5 val15 => do
        let s12 ← lift (Array.to_slice (Std.Array.empty Std.U8))
        semanticScalarStep bytes5 val15 5#u8 s12 commitments2 fun val18 bytes6 val17 => do
          let s13 ← lift (Array.to_slice (Std.Array.empty Std.U8))
          semanticScalarStep bytes6 val17 6#u8 s13 commitments2 fun val20 bytes7 val19 => do
            let s14 ← lift (Array.to_slice (Std.Array.empty Std.U8))
            semanticScalarStep bytes7 val19 7#u8 s14 commitments2 fun val22 bytes8 val21 => do
              let s15 ← lift (Array.to_slice (Std.Array.empty Std.U8))
              semanticScalarStep bytes8 val21 8#u8 s15 commitments2 fun val24 bytes9 val23 => do
                let s16 ← lift (Array.to_slice (Std.Array.empty Std.U8))
                semanticScalarStep bytes9 val23 9#u8 s16 commitments2 fun val26 bytes10 val25 => do
                  let s17 ← lift (Array.to_slice (Std.Array.empty Std.U8))
                  semanticScalarStep bytes10 val25 10#u8 s17 commitments2 fun val28 bytes11 val27 => do
                    let s18 ← lift (Array.to_slice (Std.Array.empty Std.U8))
                    semanticScalarStep bytes11 val27 11#u8 s18 commitments2 fun val30 bytes12 val29 => do
                      let s19 ← lift (Array.to_slice (Std.Array.empty Std.U8))
                      semanticScalarStep bytes12 val29 12#u8 s19 commitments2 fun val32 bytes13 val31 => do
                        let s20 ← lift (Array.to_slice (Std.Array.empty Std.U8))
                        semanticScalarStep bytes13 val31 13#u8 s20 commitments2 fun val34 bytes14 val33 =>
                          buildHelperSumcheck fnOnceInst «public» c1 d g variant commitments2 val4
                            val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32
                            val34 val val10 val9 bytes14 val33

def buildHelperScalarsProgram {A T1 : Type}
    (fnOnceInst : core.ops.function.FnOnce T1 (aspis_core.field.QM31 × aspis_core.field.QM31)
      (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) r1_wire.Error))
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (d : Array aspis_core.field.QM31 1024#usize)
    (g : Array aspis_core.field.QM31 1024#usize)
    (variant : transport.Variant) (commitments2 : prover.Backend Hash)
    (val4 val6 : aspis_core.field.QM31) (val val10 : Array U8 32#usize)
    (val9 : Array aspis_core.field.QM31 1024#usize)
    (bytes2 : alloc.vec.Vec U8) (val5 : r1_wire.SemanticTranscript Hash)
    (next : (core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
      prover.Backend Hash → Program Bytes State (Result A)) :
    Program Bytes State (Result A) :=
  let empty := Array.to_slice (Std.Array.empty Std.U8)
  semanticScalarStepProgram bytes2 val5 2#u8 (Array.to_slice val10) commitments2
    (fun val12 bytes3 val11 =>
    semanticScalarStepProgram bytes3 val11 3#u8 empty commitments2 (fun val14 bytes4 val13 =>
    semanticScalarStepProgram bytes4 val13 4#u8 empty commitments2 (fun val16 bytes5 val15 =>
    semanticScalarStepProgram bytes5 val15 5#u8 empty commitments2 (fun val18 bytes6 val17 =>
    semanticScalarStepProgram bytes6 val17 6#u8 empty commitments2 (fun val20 bytes7 val19 =>
    semanticScalarStepProgram bytes7 val19 7#u8 empty commitments2 (fun val22 bytes8 val21 =>
    semanticScalarStepProgram bytes8 val21 8#u8 empty commitments2 (fun val24 bytes9 val23 =>
    semanticScalarStepProgram bytes9 val23 9#u8 empty commitments2 (fun val26 bytes10 val25 =>
    semanticScalarStepProgram bytes10 val25 10#u8 empty commitments2 (fun val28 bytes11 val27 =>
    semanticScalarStepProgram bytes11 val27 11#u8 empty commitments2 (fun val30 bytes12 val29 =>
    semanticScalarStepProgram bytes12 val29 12#u8 empty commitments2 (fun val32 bytes13 val31 =>
    semanticScalarStepProgram bytes13 val31 13#u8 empty commitments2 (fun val34 bytes14 val33 =>
      buildHelperSumcheckProgram fnOnceInst «public» c1 d g variant commitments2 val4 val6 val12
        val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 val val10 val9 bytes14
        val33 next) next) next) next) next) next) next) next) next) next) next) next) next

theorem build_helper_scalars_source_program {A T1 : Type} (oracle : Hash)
    (fnOnceInst : core.ops.function.FnOnce T1 (aspis_core.field.QM31 × aspis_core.field.QM31)
      (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) r1_wire.Error))
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (d : Array aspis_core.field.QM31 1024#usize)
    (g : Array aspis_core.field.QM31 1024#usize)
    (variant : transport.Variant) (commitments2 : prover.Backend Hash)
    (val4 val6 : aspis_core.field.QM31) (val val10 : Array U8 32#usize)
    (val9 : Array aspis_core.field.QM31 1024#usize)
    (bytes2 : alloc.vec.Vec U8) (val5 : r1_wire.SemanticTranscript Hash)
    (h5 : val5.hash = oracle)
    (next : (core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
      prover.Backend Hash → Program Bytes State (Result A)) :
    Aeneas.Std.bind
      (buildHelperScalars fnOnceInst «public» c1 d g variant commitments2 val4 val6 val val10 val9
        bytes2 val5)
      (fun out => (eval oracle (next out)).2) =
      (eval oracle (buildHelperScalarsProgram fnOnceInst «public» c1 d g variant commitments2 val4
        val6 val val10 val9 bytes2 val5 next)).2 := by
  unfold buildHelperScalars buildHelperScalarsProgram
  simp only [lift, bind_ok]
  apply semantic_scalar_step_source_program oracle bytes2 val5 h5 2#u8 _ commitments2; intro val12 bytes3 val11 h11
  apply semantic_scalar_step_source_program oracle bytes3 val11 h11 3#u8 _ commitments2; intro val14 bytes4 val13 h13
  apply semantic_scalar_step_source_program oracle bytes4 val13 h13 4#u8 _ commitments2; intro val16 bytes5 val15 h15
  apply semantic_scalar_step_source_program oracle bytes5 val15 h15 5#u8 _ commitments2; intro val18 bytes6 val17 h17
  apply semantic_scalar_step_source_program oracle bytes6 val17 h17 6#u8 _ commitments2; intro val20 bytes7 val19 h19
  apply semantic_scalar_step_source_program oracle bytes7 val19 h19 7#u8 _ commitments2; intro val22 bytes8 val21 h21
  apply semantic_scalar_step_source_program oracle bytes8 val21 h21 8#u8 _ commitments2; intro val24 bytes9 val23 h23
  apply semantic_scalar_step_source_program oracle bytes9 val23 h23 9#u8 _ commitments2; intro val26 bytes10 val25 h25
  apply semantic_scalar_step_source_program oracle bytes10 val25 h25 10#u8 _ commitments2; intro val28 bytes11 val27 h27
  apply semantic_scalar_step_source_program oracle bytes11 val27 h27 11#u8 _ commitments2; intro val30 bytes12 val29 h29
  apply semantic_scalar_step_source_program oracle bytes12 val29 h29 12#u8 _ commitments2; intro val32 bytes13 val31 h31
  apply semantic_scalar_step_source_program oracle bytes13 val31 h31 13#u8 _ commitments2; intro val34 bytes14 val33 h33
  exact build_helper_sumcheck_source_program oracle fnOnceInst «public» c1 d g variant commitments2
    val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 val val10
    val9 bytes14 val33 h33 next

/-! ### Stage 1: `build_with_helper_mode` full `rfl`-staged wrapper -/

def buildWithHelperModeStaged {T1 : Type}
    (fnOnceInst : core.ops.function.FnOnce T1 (aspis_core.field.QM31 × aspis_core.field.QM31)
      (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) r1_wire.Error))
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (d : Array aspis_core.field.QM31 1024#usize)
    (g : Array aspis_core.field.QM31 1024#usize)
    (h1_padding : Array aspis_core.field.QM31 1024#usize) (helper : T1)
    (commitments : prover.Backend Hash) (oracle : Hash) (variant : transport.Variant) :
    Result ((core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
      prover.Backend Hash) := do
  let b ← host_semantic.noncanonical_inputs c1 d g
  if b then
    ok (core.result.Result.Err r1_wire.Error.Public, commitments)
  else
    let first ← host_semantic.first_columns c1 d
    let (r, commitments1) ← backendCommitments.c1 commitments first
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let r1 ← aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes «public»
      let r2 ←
        core.result.Result.map_err
          (host_semantic.build_with_helper_mode.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError
            oracleDigest fnOnceInst backendCommitments) r1 ()
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let s := alloc.vec.Vec.deref val1
        let r3 ← r1_wire.SemanticTranscript.new oracleDigest oracle s val
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let s1 ← lift (Array.to_slice val)
          let bytes ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
          let s2 ← lift (Array.to_slice (Std.Array.empty Std.U8))
          semanticScalarStep bytes val2 0#u8 s2 commitments1 fun val4 bytes1 val3 => do
            let s3 ← lift (Array.to_slice (Std.Array.empty Std.U8))
            semanticScalarStep bytes1 val3 1#u8 s3 commitments1 fun val6 bytes2 val5 => do
              let r6 ← fnOnceInst.call_once helper (val4, val6)
              let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r6
              match cf5 with
              | core.ops.control_flow.ControlFlow.Continue val7 =>
                let (s4, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut val7)
                let s5 ← lift (Array.to_slice h1_padding)
                let (r7, s6) ←
                  aspis_prover.state_only_hiding.apply_pool_v1_pair_forest_h1_padding_mask_v1 s4 s5
                let r8 ←
                  core.result.Result.map_err
                    (host_semantic.build_with_helper_mode.closure_1.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError
                      oracleDigest fnOnceInst backendCommitments) r7 ()
                let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r8
                match cf6 with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  let val8 := deref_mut_back s6
                  let h1_slice := alloc.vec.Vec.deref val8
                  let r9 ← core.array.TryFromSharedArraySlice.try_from 1024#usize h1_slice
                  let r10 ←
                    core.result.Result.map_err
                      (host_semantic.build_with_helper_mode.closure_2.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError
                        oracleDigest fnOnceInst backendCommitments) r9 ()
                  let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r10
                  match cf7 with
                  | core.ops.control_flow.ControlFlow.Continue val9 =>
                    let s7 ← lift (Array.to_slice val9)
                    let o ← aspis_statement.state_only_semantic.state_only_copy_helper_sum s7
                    let h1_zero ←
                      match o with
                      | none => ok false
                      | some sum =>
                        aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq sum
                          aspis_core.field.QM31.ZERO
                    if h1_zero then
                      let (r11, commitments2) ←
                        backendCommitments.c2 commitments1 (Array.make 2#usize [val9, g])
                      let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r11
                      match cf8 with
                      | core.ops.control_flow.ControlFlow.Continue val10 =>
                        buildHelperScalars fnOnceInst «public» c1 d g variant commitments2 val4 val6
                          val val10 val9 bytes2 val5
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        let r12 ←
                          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                            (host_semantic.BuiltSemantics Hash) (core.convert.FromSame r1_wire.Error)
                            residual
                        ok (r12, commitments2)
                    else
                      ok (core.result.Result.Err r1_wire.Error.Public, commitments1)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r11 ←
                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                        (host_semantic.BuiltSemantics Hash) (core.convert.FromSame r1_wire.Error)
                        residual
                    ok (r11, commitments1)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r9 ←
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                      (host_semantic.BuiltSemantics Hash) (core.convert.FromSame r1_wire.Error)
                      residual
                  ok (r9, commitments1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r7 ←
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    (host_semantic.BuiltSemantics Hash) (core.convert.FromSame r1_wire.Error)
                    residual
                ok (r7, commitments1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (host_semantic.BuiltSemantics Hash) (core.convert.FromSame r1_wire.Error) residual
          ok (r4, commitments1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (host_semantic.BuiltSemantics Hash) (core.convert.FromSame r1_wire.Error) residual
        ok (r3, commitments1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (host_semantic.BuiltSemantics Hash) (core.convert.FromSame r1_wire.Error) residual
      ok (r1, commitments1)

set_option maxRecDepth 4000 in
theorem build_with_helper_mode_eq_staged {T1 : Type}
    (fnOnceInst : core.ops.function.FnOnce T1 (aspis_core.field.QM31 × aspis_core.field.QM31)
      (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) r1_wire.Error))
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (d : Array aspis_core.field.QM31 1024#usize)
    (g : Array aspis_core.field.QM31 1024#usize)
    (h1_padding : Array aspis_core.field.QM31 1024#usize) (helper : T1)
    (commitments : prover.Backend Hash) (oracle : Hash) (variant : transport.Variant) :
    host_semantic.build_with_helper_mode oracleDigest fnOnceInst backendCommitments «public» c1 d g
        h1_padding helper commitments oracle variant =
      buildWithHelperModeStaged fnOnceInst «public» c1 d g h1_padding helper commitments oracle
        variant := by
  unfold host_semantic.build_with_helper_mode buildWithHelperModeStaged buildHelperScalars
    buildHelperSumcheck buildHelperTail semanticScalarStep
  repeat (first
    | rfl
    | (congr 1; funext _)
    | split
    | (dsimp only []; congr 1; funext _))

/-- Complete `Program` for `host_semantic.build_with_helper_mode`, preserving every oracle call
in order: `Backend.c1`, `SemanticTranscript.new`, `semantic_scalar` (rows 0..1), `Backend.c2`,
`semantic_scalar` (rows 2..14), `prove_sumcheck` (opaque behind `proveSumcheckProgram`), and
`SemanticTranscript.challenge_reference_circle_point` (rows 25..26). -/
def buildWithHelperModeProgram {A T1 : Type}
    (fnOnceInst : core.ops.function.FnOnce T1 (aspis_core.field.QM31 × aspis_core.field.QM31)
      (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) r1_wire.Error))
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (d : Array aspis_core.field.QM31 1024#usize)
    (g : Array aspis_core.field.QM31 1024#usize)
    (h1_padding : Array aspis_core.field.QM31 1024#usize) (helper : T1)
    (commitments : prover.Backend Hash) (oracle : Hash) (variant : transport.Variant)
    (next : (core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
      prover.Backend Hash → Program Bytes State (Result A)) :
    Program Bytes State (Result A) :=
  resultProgram (host_semantic.noncanonical_inputs c1 d g) fun b =>
  if b then next (.Err r1_wire.Error.Public, commitments) else
    resultProgram (host_semantic.first_columns c1 d) fun first =>
    backendCommitC1Program commitments first fun pc1 =>
    match pc1.1 with
    | .Err e => next (.Err e, pc1.2)
    | .Ok val =>
      resultProgram
        (aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes «public»)
        fun r1 =>
      resultProgram
        (core.result.Result.map_err
          (host_semantic.build_with_helper_mode.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError
            oracleDigest fnOnceInst backendCommitments) r1 ()) fun r2 =>
      match r2 with
      | .Err e => next (.Err e, pc1.2)
      | .Ok val1 =>
        semanticTranscriptNewProgram oracle (alloc.vec.Vec.deref val1) val fun r3 =>
        match r3 with
        | .Err e => next (.Err e, pc1.2)
        | .Ok val2 =>
          resultProgram (alloc.slice.Slice.to_vec core.clone.CloneU8 (Array.to_slice val)) fun bytes =>
          semanticScalarStepProgram bytes val2 0#u8 (Array.to_slice (Std.Array.empty Std.U8)) pc1.2
            (fun val4 bytes1 val3 =>
              semanticScalarStepProgram bytes1 val3 1#u8 (Array.to_slice (Std.Array.empty Std.U8))
                pc1.2
                (fun val6 bytes2 val5 =>
                  resultProgram (fnOnceInst.call_once helper (val4, val6)) fun r6 =>
                  match r6 with
                  | .Err e => next (.Err e, pc1.2)
                  | .Ok val7 =>
                    let dm := alloc.vec.Vec.deref_mut val7
                    resultProgram
                      (aspis_prover.state_only_hiding.apply_pool_v1_pair_forest_h1_padding_mask_v1
                        dm.1 (Array.to_slice h1_padding)) fun p7 =>
                    resultProgram
                      (core.result.Result.map_err
                        (host_semantic.build_with_helper_mode.closure_1.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError
                          oracleDigest fnOnceInst backendCommitments) p7.1 ()) fun r8 =>
                    match r8 with
                    | .Err e => next (.Err e, pc1.2)
                    | .Ok _ =>
                      let h1_slice := alloc.vec.Vec.deref (dm.2 p7.2)
                      resultProgram
                        (core.array.TryFromSharedArraySlice.try_from 1024#usize h1_slice :
                          Result (core.result.Result (Array aspis_core.field.QM31 1024#usize)
                            core.array.TryFromSliceError)) fun r9 =>
                      resultProgram
                        (core.result.Result.map_err
                          (host_semantic.build_with_helper_mode.closure_2.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError
                            oracleDigest fnOnceInst backendCommitments) r9 ())
                        fun (r10 : core.result.Result (Array aspis_core.field.QM31 1024#usize) r1_wire.Error) =>
                      core.result.Result.casesOn r10
                        (fun val9 =>
                        resultProgram
                          (aspis_statement.state_only_semantic.state_only_copy_helper_sum
                            (Array.to_slice val9)) fun o =>
                        resultProgram
                          (match o with
                          | none => ok false
                          | some sum =>
                            aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq sum
                              aspis_core.field.QM31.ZERO) fun h1_zero =>
                        if h1_zero then
                          backendCommitC2Program pc1.2 (Array.make 2#usize [val9, g]) fun pc2 =>
                          match pc2.1 with
                          | .Err e => next (.Err e, pc2.2)
                          | .Ok val10 =>
                            buildHelperScalarsProgram fnOnceInst «public» c1 d g variant pc2.2 val4
                              val6 val val10 val9 bytes2 val5 next
                        else next (.Err r1_wire.Error.Public, pc1.2))
                        (fun e => next (.Err e, pc1.2)))
                next)
            next

theorem build_with_helper_mode_source_program {A T1 : Type} (platform : I1.PlatformWord64)
    (oracle : Hash)
    (fnOnceInst : core.ops.function.FnOnce T1 (aspis_core.field.QM31 × aspis_core.field.QM31)
      (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) r1_wire.Error))
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (d : Array aspis_core.field.QM31 1024#usize)
    (g : Array aspis_core.field.QM31 1024#usize)
    (h1_padding : Array aspis_core.field.QM31 1024#usize) (helper : T1)
    (commitments : prover.Backend Hash) (sameOracle : commitments.hash = oracle)
    (variant : transport.Variant)
    (next : (core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
      prover.Backend Hash → Program Bytes State (Result A)) :
    Aeneas.Std.bind
      (host_semantic.build_with_helper_mode oracleDigest fnOnceInst backendCommitments «public» c1
        d g h1_padding helper commitments oracle variant)
      (fun out => (eval oracle (next out)).2) =
      (eval oracle (buildWithHelperModeProgram fnOnceInst «public» c1 d g h1_padding helper
        commitments oracle variant next)).2 := by
  rw [build_with_helper_mode_eq_staged]
  unfold buildWithHelperModeStaged buildWithHelperModeProgram
  apply bind_result_program; intro b
  cases b with
  | true => simp only [ite_true, bind_ok]
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    apply bind_result_program; intro first
    rw [Std.bind_assoc, ← backend_commit_c1_source_program platform oracle commitments sameOracle
      first]
    apply effect_bind_returned_congr; rintro ⟨r, commitments1⟩ hc1
    have hc1_hash : commitments1.hash = oracle :=
      (backend_commit_c1_hash commitments first (r, commitments1) hc1).trans sameOracle
    refine (Std.bind_assoc _ _ _).trans ?_
    cases r with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    | Ok val =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      apply bind_result_program; intro r1
      apply bind_result_program; intro r2
      cases r2 with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      | Ok val1 =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        rw [Std.bind_assoc, ← semantic_transcript_new_source_program oracle
          (alloc.vec.Vec.deref val1) val]
        apply effect_bind_returned_congr; intro r3 hr3
        refine (Std.bind_assoc _ _ _).trans ?_
        cases r3 with
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq,
            bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
        | Ok val2 =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          have h2 : val2.hash = oracle :=
            semantic_transcript_new_hash oracle (alloc.vec.Vec.deref val1) val val2 hr3
          simp only [lift, bind_ok]
          apply bind_result_program; intro bytes
          apply semantic_scalar_step_source_program oracle bytes val2 h2 0#u8 _ commitments1
          intro val4 bytes1 val3 h3
          apply semantic_scalar_step_source_program oracle bytes1 val3 h3 1#u8 _ commitments1
          intro val6 bytes2 val5 h5
          apply bind_result_program; intro r6
          cases r6 with
          | Err e =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq,
              bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from]
          | Ok val7 =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, lift, bind_ok]
            apply bind_result_program; rintro ⟨r7, s6⟩
            apply bind_result_program; intro r8
            cases r8 with
            | Err e =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq,
                bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from]
            | Ok _ =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
              apply bind_result_program; intro r9
              apply bind_result_program; intro r10
              cases r10 with
              | Err e =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq,
                  bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame.from]
              | Ok val9 =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch, lift, bind_ok]
                apply bind_result_program; intro o
                apply bind_result_program; intro h1_zero
                cases h1_zero with
                | false => simp only [Bool.false_eq_true, ite_false, bind_ok]
                | true =>
                  simp only [ite_true]
                  rw [Std.bind_assoc, ← backend_commit_c2_source_program platform oracle commitments1
                    hc1_hash (Array.make 2#usize [val9, g])]
                  apply effect_bind_congr; rintro ⟨r11, commitments2⟩
                  refine (Std.bind_assoc _ _ _).trans ?_
                  cases r11 with
                  | Err e =>
                    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc,
                      bind_tc_eq, bind_ok,
                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                      core.convert.FromSame.from]
                  | Ok val10 =>
                    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                    exact build_helper_scalars_source_program oracle fnOnceInst «public» c1 d g
                      variant commitments2 val4 val6 val val10 val9 bytes2 val5 h5 next

/-! ### `host_semantic.build_with_material` -/

def buildWithMaterialProgram {A : Type}
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (noised_semantic_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d : Array aspis_core.field.QM31 1024#usize)
    (g : Array aspis_core.field.QM31 1024#usize)
    (h1_padding : Array aspis_core.field.QM31 1024#usize)
    (commitments : prover.Backend Hash) (oracle : Hash) (variant : transport.Variant)
    (next : (core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
      prover.Backend Hash → Program Bytes State (Result A)) :
    Program Bytes State (Result A) :=
  if Slice.len (Array.to_slice noised_semantic_c1.c1) != 16#usize then
    next (.Err r1_wire.Error.Public, commitments)
  else if Slice.len (Array.to_slice compiled.semantic_c1.c1) != 16#usize then
    next (.Err r1_wire.Error.Public, commitments)
  else
    resultProgram
      (aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.transition «public»)
      fun pvplpsv =>
    resultProgram
      (core.cmp.impls.PartialEqShared.ne
        aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLatePublicStatementV1.Insts.CoreCmpPartialEqPoolV1PairLatePublicStatementV1
        compiled.public_statement pvplpsv) fun b =>
    if b then next (.Err r1_wire.Error.Public, commitments) else
      resultProgram
        (core.array.from_fn 26#usize
          (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31
            oracleDigest backendCommitments)
          (noised_semantic_c1, mask_only)) fun c1 =>
      buildWithHelperModeProgram
        (host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error
          oracleDigest backendCommitments)
        «public» c1 d g h1_padding (compiled, «public») commitments oracle variant next

theorem build_with_material_source_program {A : Type} (platform : I1.PlatformWord64)
    (oracle : Hash)
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (noised_semantic_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d : Array aspis_core.field.QM31 1024#usize)
    (g : Array aspis_core.field.QM31 1024#usize)
    (h1_padding : Array aspis_core.field.QM31 1024#usize)
    (commitments : prover.Backend Hash) (sameOracle : commitments.hash = oracle)
    (variant : transport.Variant)
    (next : (core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
      prover.Backend Hash → Program Bytes State (Result A)) :
    Aeneas.Std.bind
      (host_semantic.build_with_material oracleDigest backendCommitments «public» compiled
        noised_semantic_c1 mask_only d g h1_padding commitments oracle variant)
      (fun out => (eval oracle (next out)).2) =
      (eval oracle (buildWithMaterialProgram «public» compiled noised_semantic_c1 mask_only d g
        h1_padding commitments oracle variant next)).2 := by
  unfold host_semantic.build_with_material buildWithMaterialProgram
  simp only [lift, bind_ok]
  split_ifs with h1 h2
  · simp only [bind_ok]
  · simp only [bind_ok]
  · apply bind_result_program; intro pvplpsv
    apply bind_result_program; intro b
    cases b with
    | true => simp only [ite_true, bind_ok]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      apply bind_result_program; intro c1
      exact build_with_helper_mode_source_program platform oracle
        (host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error
          oracleDigest backendCommitments)
        «public» c1 d g h1_padding (compiled, «public») commitments sameOracle variant next

#print axioms prove_sumcheck_hash
#print axioms build_with_helper_mode_eq_staged
#print axioms build_with_helper_mode_source_program
#print axioms build_with_material_source_program

end PTOP.R2L.Gm
end
