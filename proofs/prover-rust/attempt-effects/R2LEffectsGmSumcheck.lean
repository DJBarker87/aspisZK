import R2LEffectsGmSemanticTranscript

noncomputable section
namespace PTOP.R2L.Gm
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Prelude PTOP.R2L
set_option autoImplicit false
set_option maxHeartbeats 600000

private theorem u32_wrapping_add_one_lt_10 (round : U32) (h : round.val < 10) :
    (U32.wrapping_add round 1#u32).val = round.val + 1 := by
  simp [U32.wrapping_add_val_eq, U32.size, U32.numBits]
  omega

/-- 1. Complete Program for `host_sumcheck.finish_round` (1 `SemanticTranscript.semantic` call =
3 duplex oracle reads). -/
def finishRoundProgram {A : Type}
    (transcript : r1_wire.SemanticTranscript Hash) (output : alloc.vec.Vec U8)
    (point : Array aspis_core.field.QM31 10#usize)
    (running : aspis_core.field.QM31) (round : U32)
    (values : Array aspis_core.field.QM31 28#usize)
    (next : (core.result.Result aspis_core.field.QM31 r1_wire.Error) ×
      r1_wire.SemanticTranscript Hash × alloc.vec.Vec U8 ×
      Array aspis_core.field.QM31 10#usize → Program Bytes State (Result A)) :
    Program Bytes State (Result A) :=
  resultProgram (host_sumcheck.interpolate values) fun polynomial =>
  resultProgram (aspis_core.state_only_sumcheck.state_only_boundary_sum polynomial) fun q =>
  resultProgram
    (core.cmp.PartialEq.ne.trait_default
      aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31 q running) fun b =>
  if b then
    next (.Err (r1_wire.Error.Boundary (UScalar.cast .Usize round)),
      transcript, output, point)
  else
    let row := U8.wrapping_add 15#u8 (UScalar.cast .U8 round)
    resultProgram (host_sumcheck.wide_values polynomial) fun a =>
    resultProgram (r1_wire.encode_value_slice (Array.to_slice a)) fun v =>
    resultProgram (r1_wire.record row (alloc.vec.Vec.deref v)) fun r1 =>
    match r1 with
    | .Err e => next (.Err e, transcript, output, point)
    | .Ok val1 =>
      semanticTranscriptSemanticProgram transcript row (alloc.vec.Vec.deref val1) fun p2 =>
      match p2.1 with
      | .Err e => next (.Err e, p2.2, output, point)
      | .Ok val2 =>
        resultProgram (Array.update point (UScalar.cast .Usize round) val2) fun point1 =>
        resultProgram (prover.check_extra_mask_challenges round point1) fun r3 =>
        match r3 with
        | .Err e => next (.Err e, p2.2, output, point1)
        | .Ok _ =>
          resultProgram
            (alloc.vec.Vec.extend_from_slice core.clone.CloneU8 output
              (alloc.vec.Vec.deref val1)) fun output1 =>
          resultProgram (Array.index_usize point1 (UScalar.cast .Usize round)) fun q1 =>
          resultProgram
            (aspis_core.state_only_sumcheck.evaluate_state_only_polynomial polynomial q1) fun q2 =>
            next (.Ok q2, p2.2, output1, point1)

theorem finish_round_source_program {A : Type} (oracle : Hash)
    (transcript : r1_wire.SemanticTranscript Hash) (sameOracle : transcript.hash = oracle)
    (output : alloc.vec.Vec U8) (point : Array aspis_core.field.QM31 10#usize)
    (running : aspis_core.field.QM31) (round : U32)
    (values : Array aspis_core.field.QM31 28#usize)
    (next : (core.result.Result aspis_core.field.QM31 r1_wire.Error) ×
      r1_wire.SemanticTranscript Hash × alloc.vec.Vec U8 ×
      Array aspis_core.field.QM31 10#usize → Program Bytes State (Result A)) :
    Aeneas.Std.bind
      (host_sumcheck.finish_round oracleDigest transcript output point running round values)
      (fun out => (eval oracle (next out)).2) =
      (eval oracle (finishRoundProgram transcript output point running round values next)).2 := by
  unfold host_sumcheck.finish_round finishRoundProgram
  apply bind_result_program; intro polynomial
  apply bind_result_program; intro q
  apply bind_result_program; intro b
  cases b with
  | true =>
    simp only [ite_true, lift, bind_ok]
  | false =>
    simp only [Bool.false_eq_true, ite_false, lift, bind_ok]
    apply bind_result_program; intro a
    apply bind_result_program; intro v
    apply bind_result_program; intro r1
    cases r1 with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    | Ok val1 =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, lift, bind_ok]
      rw [Std.bind_assoc, ← semantic_transcript_semantic_source_program oracle transcript
        sameOracle (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)) (alloc.vec.Vec.deref val1)]
      apply effect_bind_congr; rintro ⟨r2, t2⟩
      refine (Std.bind_assoc _ _ _).trans ?_
      cases r2 with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq,
          bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      | Ok val2 =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, lift, bind_ok]
        apply bind_result_program; intro point1
        apply bind_result_program; intro r3
        cases r3 with
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq,
            bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
        | Ok _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, lift, bind_ok]
          apply bind_result_program; intro output1
          apply bind_result_program; intro q1
          apply bind_result_program; intro q2
          simp only [bind_ok]

theorem finish_round_hash (oracle : Hash)
    (transcript : r1_wire.SemanticTranscript Hash) (sameOracle : transcript.hash = oracle)
    (output : alloc.vec.Vec U8) (point : Array aspis_core.field.QM31 10#usize)
    (running : aspis_core.field.QM31) (round : U32)
    (values : Array aspis_core.field.QM31 28#usize)
    (out : (core.result.Result aspis_core.field.QM31 r1_wire.Error) ×
      r1_wire.SemanticTranscript Hash × alloc.vec.Vec U8 × Array aspis_core.field.QM31 10#usize)
    (h : host_sumcheck.finish_round oracleDigest transcript output point running round values = ok out) :
    out.2.1.hash = oracle := by
  rcases out with ⟨rOut, tOut, oOut, pOut⟩
  dsimp only
  unfold host_sumcheck.finish_round at h
  obtain ⟨polynomial, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨q, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b, _, h⟩ := I1.bind_returns _ _ _ h
  cases b with
  | true =>
    simp only [ite_true, lift, bind_ok] at h
    cases Result.ok_injective h
    exact sameOracle
  | false =>
    simp only [Bool.false_eq_true, ite_false, lift, bind_ok] at h
    obtain ⟨a, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨v, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨r1, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨cf, _, h⟩ := I1.bind_returns _ _ _ h
    cases cf with
    | Break residual =>
      obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
      cases Result.ok_injective h
      exact sameOracle
    | Continue val1 =>
      obtain ⟨⟨r2, t2⟩, ht2, h⟩ := I1.bind_returns _ _ _ h
      have hhash := semantic_transcript_semantic_hash oracle transcript sameOracle _ _ r2 t2 ht2
      obtain ⟨cf1, _, h⟩ := I1.bind_returns _ _ _ h
      cases cf1 with
      | Break residual =>
        obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
        cases Result.ok_injective h
        exact hhash
      | Continue val2 =>
        obtain ⟨point1, _, h⟩ := I1.bind_returns _ _ _ h
        obtain ⟨r3, _, h⟩ := I1.bind_returns _ _ _ h
        obtain ⟨cf2, _, h⟩ := I1.bind_returns _ _ _ h
        cases cf2 with
        | Break residual =>
          obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
          cases Result.ok_injective h
          exact hhash
        | Continue _ =>
          obtain ⟨output1, _, h⟩ := I1.bind_returns _ _ _ h
          obtain ⟨q1, _, h⟩ := I1.bind_returns _ _ _ h
          obtain ⟨q2, _, h⟩ := I1.bind_returns _ _ _ h
          cases Result.ok_injective h
          exact hhash

/-- 2. Complete Program for `host_sumcheck.prove_folded_round`. -/
def proveFoldedRoundProgram {A F : Type}
    (fnInst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (transcript : r1_wire.SemanticTranscript Hash) (output : alloc.vec.Vec U8)
    (tables : host_sumcheck.Folded)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (point : Array aspis_core.field.QM31 10#usize)
    (running : aspis_core.field.QM31) (round : U32) (compose : F)
    (next : (core.result.Result aspis_core.field.QM31 r1_wire.Error) ×
      r1_wire.SemanticTranscript Hash × alloc.vec.Vec U8 × host_sumcheck.Folded ×
      Array aspis_core.field.QM31 10#usize × F → Program Bytes State (Result A)) :
    Program Bytes State (Result A) :=
  resultProgram (host_sumcheck.folded_round_values fnInst tables columns point round compose) fun p0 =>
  match p0.1 with
  | .Err e => next (.Err e, transcript, output, tables, p0.2.1, p0.2.2)
  | .Ok val =>
    finishRoundProgram transcript output p0.2.1 running round val fun p1 =>
    match p1.1 with
    | .Err e => next (.Err e, p1.2.1, p1.2.2.1, tables, p1.2.2.2, p0.2.2)
    | .Ok val1 =>
      if round < 9#u32 then
        resultProgram (Array.index_usize p1.2.2.2 (UScalar.cast .Usize round)) fun q =>
        resultProgram (host_sumcheck.Folded.fold tables round q) fun tables1 =>
        next (.Ok val1, p1.2.1, p1.2.2.1, tables1, p1.2.2.2, p0.2.2)
      else
        next (.Ok val1, p1.2.1, p1.2.2.1, tables, p1.2.2.2, p0.2.2)

theorem prove_folded_round_source_program {A F : Type} (oracle : Hash)
    (fnInst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (transcript : r1_wire.SemanticTranscript Hash) (sameOracle : transcript.hash = oracle)
    (output : alloc.vec.Vec U8) (tables : host_sumcheck.Folded)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (point : Array aspis_core.field.QM31 10#usize)
    (running : aspis_core.field.QM31) (round : U32) (compose : F)
    (next : (core.result.Result aspis_core.field.QM31 r1_wire.Error) ×
      r1_wire.SemanticTranscript Hash × alloc.vec.Vec U8 × host_sumcheck.Folded ×
      Array aspis_core.field.QM31 10#usize × F → Program Bytes State (Result A)) :
    Aeneas.Std.bind
      (host_sumcheck.prove_folded_round oracleDigest fnInst transcript output tables columns
        point running round compose)
      (fun out => (eval oracle (next out)).2) =
      (eval oracle (proveFoldedRoundProgram fnInst transcript output tables columns
        point running round compose next)).2 := by
  unfold host_sumcheck.prove_folded_round proveFoldedRoundProgram
  apply bind_result_program; rintro ⟨r, point1, compose1⟩
  refine (Std.bind_assoc _ _ _).trans ?_
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | Ok val =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [Std.bind_assoc, ← finish_round_source_program oracle transcript sameOracle output point1
      running round val]
    apply effect_bind_congr; rintro ⟨r1, transcript1, output1, point2⟩
    refine (Std.bind_assoc _ _ _).trans ?_
    cases r1 with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    | Ok val1 =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      by_cases hlt : round < 9#u32
      · simp only [if_pos hlt, lift, bind_ok]
        apply bind_result_program; intro q
        apply bind_result_program; intro tables1
        simp only [bind_ok]
      · simp only [if_neg hlt, bind_ok]

theorem prove_folded_round_hash {F : Type} (oracle : Hash)
    (fnInst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (transcript : r1_wire.SemanticTranscript Hash) (sameOracle : transcript.hash = oracle)
    (output : alloc.vec.Vec U8) (tables : host_sumcheck.Folded)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (point : Array aspis_core.field.QM31 10#usize)
    (running : aspis_core.field.QM31) (round : U32) (compose : F)
    (out : (core.result.Result aspis_core.field.QM31 r1_wire.Error) ×
      r1_wire.SemanticTranscript Hash × alloc.vec.Vec U8 × host_sumcheck.Folded ×
      Array aspis_core.field.QM31 10#usize × F)
    (h : host_sumcheck.prove_folded_round oracleDigest fnInst transcript output tables columns
      point running round compose = ok out) :
    out.2.1.hash = oracle := by
  rcases out with ⟨rOut, tOut, oOut, tabOut, pOut, cOut⟩
  dsimp only
  unfold host_sumcheck.prove_folded_round at h
  obtain ⟨⟨r, point1, compose1⟩, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf, _, h⟩ := I1.bind_returns _ _ _ h
  cases cf with
  | Break residual =>
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    cases Result.ok_injective h
    exact sameOracle
  | Continue val =>
    obtain ⟨p1, hp1, h⟩ := I1.bind_returns _ _ _ h
    have hhash := finish_round_hash oracle transcript sameOracle output point1 running round val p1 hp1
    rcases p1 with ⟨r1, transcript1, output1, point2⟩
    dsimp only at hhash
    obtain ⟨cf1, _, h⟩ := I1.bind_returns _ _ _ h
    cases cf1 with
    | Break residual =>
      obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
      cases Result.ok_injective h
      exact hhash
    | Continue val1 =>
      by_cases hlt : round < 9#u32
      · simp only [if_pos hlt, lift, bind_ok] at h
        obtain ⟨q, _, h⟩ := I1.bind_returns _ _ _ h
        obtain ⟨tables1, _, h⟩ := I1.bind_returns _ _ _ h
        cases Result.ok_injective h
        exact hhash
      · simp only [if_neg hlt] at h
        cases Result.ok_injective h
        exact hhash

/-- 3. Fuel-indexed Program for `host_sumcheck.prove_sumcheck_folded_full_loop`
(`n` remaining rounds before the terminal check at `round = 10`). -/
def proveSumcheckFoldedLoopProgram {A F : Type}
    (fnInst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error)) :
    Nat → r1_wire.SemanticTranscript Hash → alloc.vec.Vec U8 →
    Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize → F →
    host_sumcheck.Folded → Array aspis_core.field.QM31 10#usize →
    aspis_core.field.QM31 → U32 →
    ((core.result.Result ((Array aspis_core.field.QM31 10#usize) × aspis_core.field.QM31)
        r1_wire.Error) × r1_wire.SemanticTranscript Hash × alloc.vec.Vec U8 × F →
      Program Bytes State (Result A)) →
    Program Bytes State (Result A)
  | 0, transcript, output, columns, compose, _, point, running, _, next =>
    resultProgram (host_semantic.point_claims columns point) fun r =>
    match r with
    | .Err e => next (.Err e, transcript, output, compose)
    | .Ok val =>
      resultProgram (fnInst.call_mut compose (val, point)) fun p =>
      match p.1 with
      | .Err e => next (.Err e, transcript, output, p.2)
      | .Ok val1 =>
        resultProgram
          (core.cmp.PartialEq.ne.trait_default
            aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31 val1 running) fun b =>
        if b then next (.Err r1_wire.Error.Terminal, transcript, output, p.2)
        else next (.Ok (point, running), transcript, output, p.2)
  | n + 1, transcript, output, columns, compose, tables, point, running, round, next =>
    proveFoldedRoundProgram fnInst transcript output tables columns point running round compose fun p =>
    match p.1 with
    | .Err e => next (.Err e, p.2.1, p.2.2.1, p.2.2.2.2.2)
    | .Ok val =>
      proveSumcheckFoldedLoopProgram fnInst n p.2.1 p.2.2.1 columns p.2.2.2.2.2
        p.2.2.2.1 p.2.2.2.2.1 val (U32.wrapping_add round 1#u32) next

theorem prove_sumcheck_folded_loop_source_program {A F : Type} (oracle : Hash)
    (fnInst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error)) (n : Nat) :
    ∀ (transcript : r1_wire.SemanticTranscript Hash), transcript.hash = oracle →
    ∀ (output : alloc.vec.Vec U8)
      (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
      (compose : F) (tables : host_sumcheck.Folded)
      (point : Array aspis_core.field.QM31 10#usize)
      (running : aspis_core.field.QM31) (round : U32)
      (next : (core.result.Result ((Array aspis_core.field.QM31 10#usize) × aspis_core.field.QM31)
          r1_wire.Error) × r1_wire.SemanticTranscript Hash × alloc.vec.Vec U8 × F →
        Program Bytes State (Result A)),
      round.val + n = 10 →
      Aeneas.Std.bind
        (host_sumcheck.prove_sumcheck_folded_full_loop oracleDigest fnInst transcript output
          columns compose tables point running round)
        (fun out => (eval oracle (next out)).2) =
        (eval oracle (proveSumcheckFoldedLoopProgram fnInst n transcript output
          columns compose tables point running round next)).2 := by
  induction n with
  | zero =>
    intro transcript _ output columns compose tables point running round next hn
    have hnot : ¬(round < 10#u32) := by
      change ¬round.val < 10
      omega
    unfold host_sumcheck.prove_sumcheck_folded_full_loop proveSumcheckFoldedLoopProgram
    rw [loop]
    dsimp only
    rw [show host_sumcheck.prove_sumcheck_folded_full_loop.body oracleDigest fnInst columns
        transcript output compose tables point running round =
        (do
          let r ← host_semantic.point_claims columns point
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let (r1, compose1) ← fnInst.call_mut compose (val, point)
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              let b ← core.cmp.PartialEq.ne.trait_default
                aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31 val1 running
              if b then ok (ControlFlow.done (.Err r1_wire.Error.Terminal, transcript, output, compose1))
              else ok (ControlFlow.done (.Ok (point, running), transcript, output, compose1))
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                ((Array aspis_core.field.QM31 10#usize) × aspis_core.field.QM31)
                (core.convert.FromSame r1_wire.Error) residual
              ok (ControlFlow.done (r2, transcript, output, compose1))
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              ((Array aspis_core.field.QM31 10#usize) × aspis_core.field.QM31)
              (core.convert.FromSame r1_wire.Error) residual
            ok (ControlFlow.done (r1, transcript, output, compose))) by
      unfold host_sumcheck.prove_sumcheck_folded_full_loop.body
      simp only [if_neg hnot]
      rfl]
    rw [Std.bind_assoc, Std.bind_assoc, result_program_eval]
    apply effect_bind_congr; intro r
    refine (Std.bind_assoc _ _ _).trans ?_
    cases r with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    | Ok val =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq, bind_ok,
        result_program_eval]
      apply effect_bind_congr; rintro ⟨r1, compose1⟩
      refine (Std.bind_assoc _ _ _).trans ?_
      cases r1 with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      | Ok val1 =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq, bind_ok,
          result_program_eval]
        apply effect_bind_congr; intro b
        cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false, bind_tc_eq, bind_ok]
  | succ n ih =>
    intro transcript sameOracle output columns compose tables point running round next hn
    have hlt : round < 10#u32 := by
      change round.val < 10
      omega
    have hnxt := u32_wrapping_add_one_lt_10 round (by omega)
    unfold host_sumcheck.prove_sumcheck_folded_full_loop
    rw [loop]
    dsimp only
    rw [show host_sumcheck.prove_sumcheck_folded_full_loop.body oracleDigest fnInst columns
        transcript output compose tables point running round =
        (do
          let (r, transcript1, output1, tables1, point1, compose1) ←
            host_sumcheck.prove_folded_round oracleDigest fnInst transcript output tables columns
              point running round compose
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let round1 ← lift (U32.wrapping_add round 1#u32)
            ok (ControlFlow.cont (transcript1, output1, compose1, tables1, point1, val, round1))
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              ((Array aspis_core.field.QM31 10#usize) × aspis_core.field.QM31)
              (core.convert.FromSame r1_wire.Error) residual
            ok (ControlFlow.done (r1, transcript1, output1, compose1))) by
      unfold host_sumcheck.prove_sumcheck_folded_full_loop.body
      simp only [if_pos hlt]
      rfl]
    unfold proveSumcheckFoldedLoopProgram
    rw [Std.bind_assoc, Std.bind_assoc, ← prove_folded_round_source_program oracle fnInst
      transcript sameOracle output tables columns point running round compose]
    apply effect_bind_returned_congr; rintro ⟨r, transcript1, output1, tables1, point1, compose1⟩ hround
    have hhash := prove_folded_round_hash oracle fnInst transcript sameOracle output tables columns
      point running round compose (r, transcript1, output1, tables1, point1, compose1) hround
    refine (Std.bind_assoc _ _ _).trans ?_
    cases r with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    | Ok val =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, lift, bind_ok]
      exact ih transcript1 hhash output1 columns compose1 tables1 point1 val
        (U32.wrapping_add round 1#u32) next (by rw [hnxt]; omega)

/-- 4. Complete Program for `host_sumcheck.prove_sumcheck_folded` (keeps interface name
`proveSumcheckProgram`). -/
def proveSumcheckProgram {A F : Type}
    (fnInst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (transcript : r1_wire.SemanticTranscript Hash) (output : alloc.vec.Vec U8)
    (initial_claim : aspis_core.field.QM31)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize) (compose : F)
    (next : (core.result.Result ((Array aspis_core.field.QM31 10#usize) × aspis_core.field.QM31)
        r1_wire.Error) × r1_wire.SemanticTranscript Hash × alloc.vec.Vec U8 →
      Program Bytes State (Result A)) :
    Program Bytes State (Result A) :=
  resultProgram (host_sumcheck.full_columns columns) fun b =>
  if b then
    resultProgram (host_sumcheck.Folded.new columns) fun tables =>
    proveSumcheckFoldedLoopProgram fnInst 10 transcript output columns compose tables
      (Array.repeat 10#usize aspis_core.field.QM31.ZERO) initial_claim 0#u32
      (fun out => next (out.1, out.2.1, out.2.2.1))
  else
    next (.Err r1_wire.Error.Public, transcript, output)

theorem prove_sumcheck_source_program {A F : Type} (oracle : Hash)
    (fnInst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (transcript : r1_wire.SemanticTranscript Hash) (sameOracle : transcript.hash = oracle)
    (output : alloc.vec.Vec U8) (initial_claim : aspis_core.field.QM31)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize) (compose : F)
    (next : (core.result.Result ((Array aspis_core.field.QM31 10#usize) × aspis_core.field.QM31)
        r1_wire.Error) × r1_wire.SemanticTranscript Hash × alloc.vec.Vec U8 →
      Program Bytes State (Result A)) :
    Aeneas.Std.bind
      (host_sumcheck.prove_sumcheck_folded oracleDigest fnInst transcript output initial_claim
        columns compose)
      (fun out => (eval oracle (next out)).2) =
      (eval oracle (proveSumcheckProgram fnInst transcript output initial_claim
        columns compose next)).2 := by
  unfold host_sumcheck.prove_sumcheck_folded host_sumcheck.prove_sumcheck_folded_full
    proveSumcheckProgram
  apply bind_result_program; intro b
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ite_false, bind_ok]
  | true =>
    simp only [ite_true, bind_ok]
    rw [Std.bind_assoc, Std.bind_assoc, result_program_eval]
    apply effect_bind_congr; intro tables
    have hloop := prove_sumcheck_folded_loop_source_program oracle fnInst 10 transcript sameOracle
      output columns compose tables (Array.repeat 10#usize aspis_core.field.QM31.ZERO)
      initial_claim 0#u32 (fun out => next (out.1, out.2.1, out.2.2.1)) (by simp)
    rw [← hloop]
    apply effect_bind_congr; rintro ⟨r, t1, o1, _⟩
    exact bind_ok (r, t1, o1) (fun b => (eval oracle (next b)).2)

#print axioms finish_round_source_program
#print axioms finish_round_hash
#print axioms prove_folded_round_source_program
#print axioms prove_folded_round_hash
#print axioms prove_sumcheck_folded_loop_source_program
#print axioms prove_sumcheck_source_program

end PTOP.R2L.Gm
end
