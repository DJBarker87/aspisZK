import R2LAttemptCRecords
import R2LAttemptExtraSwapCell

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

/-- Preserve every scalar conversion even though the following trace hook is inert. -/
def queryTrace (q : Array U32 22#usize) : Result Unit := do
  let _ ← aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 q[0]!
  let _ ← aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 q[1]!
  let _ ← aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 q[2]!
  let _ ← aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 q[3]!
  let _ ← aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 q[4]!
  let _ ← aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 q[5]!
  let _ ← aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 q[6]!
  let _ ← aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 q[7]!
  let _ ← aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 q[8]!
  let _ ← aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 q[9]!
  let _ ← aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 q[10]!
  let _ ← aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 q[11]!
  let _ ← aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 q[12]!
  let _ ← aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 q[13]!
  let _ ← aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 q[14]!
  let _ ← aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 q[15]!
  let _ ← aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 q[16]!
  let _ ← aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 q[17]!
  let _ ← aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 q[18]!
  let _ ← aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 q[19]!
  let _ ← aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 q[20]!
  let _ ← aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 q[21]!
  ok ()

/-- Rust query refusal maps to Transcript and returns the absorbed state.
A successful query sample returns its selected ratchet, after all conversions. -/
def queryResult {H : Type} (self1 : transcript.Transcript H)
    (r : core.result.Result ((Array U32 22#usize) × (Array U8 32#usize))
      aspis_core.transcript.QuerySampleError) :
    Result ((core.result.Result (Array U32 22#usize) verifier.Error) × transcript.Transcript H) :=
  match r with
  | .Err _ => ok (.Err .Transcript, self1)
  | .Ok (q, state) => do
    let _ ← queryTrace q
    ok (.Ok q, { self1 with state })

theorem transcript_query_error_spec {H : Type} (dg : aspis_core.digest.Digest32 H)
    (c : transcript.Transcript.queries.closure H) (e : aspis_core.transcript.QuerySampleError) :
    transcript.Transcript.queries.closure.Insts.CoreOpsFunctionFnOnceTupleQuerySampleErrorError.call_once
      dg c e = ok verifier.Error.Transcript := by rfl

theorem transcript_query_error_instance_spec {H : Type} (dg : aspis_core.digest.Digest32 H) :
    (transcript.Transcript.queries.closure.Insts.CoreOpsFunctionFnOnceTupleQuerySampleErrorError dg).call_once =
      fun _ _ => ok verifier.Error.Transcript := by rfl

/-- Isolate the exact emitted continuation before reasoning about read frames. -/
theorem transcript_query_continue {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self1 : transcript.Transcript H)
    (r : core.result.Result ((Array U32 22#usize) × (Array U8 32#usize))
      aspis_core.transcript.QuerySampleError) :
    (do
  let r1 ←
    core.result.Result.map_err
      (transcript.Transcript.queries.closure.Insts.CoreOpsFunctionFnOnceTupleQuerySampleErrorError
      dg) r ()
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (q, state7) := val
    let u ← Array.index_usize q 0#usize
    let we ←
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
        u
    trace.value 5#u16 0#usize we
    let u1 ← Array.index_usize q 1#usize
    let we1 ←
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
        u1
    trace.value 5#u16 1#usize we1
    let u2 ← Array.index_usize q 2#usize
    let we2 ←
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
        u2
    trace.value 5#u16 2#usize we2
    let u3 ← Array.index_usize q 3#usize
    let we3 ←
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
        u3
    trace.value 5#u16 3#usize we3
    let u4 ← Array.index_usize q 4#usize
    let we4 ←
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
        u4
    trace.value 5#u16 4#usize we4
    let u5 ← Array.index_usize q 5#usize
    let we5 ←
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
        u5
    trace.value 5#u16 5#usize we5
    let u6 ← Array.index_usize q 6#usize
    let we6 ←
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
        u6
    trace.value 5#u16 6#usize we6
    let u7 ← Array.index_usize q 7#usize
    let we7 ←
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
        u7
    trace.value 5#u16 7#usize we7
    let u8 ← Array.index_usize q 8#usize
    let we8 ←
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
        u8
    trace.value 5#u16 8#usize we8
    let u9 ← Array.index_usize q 9#usize
    let we9 ←
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
        u9
    trace.value 5#u16 9#usize we9
    let u10 ← Array.index_usize q 10#usize
    let we10 ←
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
        u10
    trace.value 5#u16 10#usize we10
    let u11 ← Array.index_usize q 11#usize
    let we11 ←
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
        u11
    trace.value 5#u16 11#usize we11
    let u12 ← Array.index_usize q 12#usize
    let we12 ←
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
        u12
    trace.value 5#u16 12#usize we12
    let u13 ← Array.index_usize q 13#usize
    let we13 ←
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
        u13
    trace.value 5#u16 13#usize we13
    let u14 ← Array.index_usize q 14#usize
    let we14 ←
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
        u14
    trace.value 5#u16 14#usize we14
    let u15 ← Array.index_usize q 15#usize
    let we15 ←
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
        u15
    trace.value 5#u16 15#usize we15
    let u16 ← Array.index_usize q 16#usize
    let we16 ←
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
        u16
    trace.value 5#u16 16#usize we16
    let u17 ← Array.index_usize q 17#usize
    let we17 ←
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
        u17
    trace.value 5#u16 17#usize we17
    let u18 ← Array.index_usize q 18#usize
    let we18 ←
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
        u18
    trace.value 5#u16 18#usize we18
    let u19 ← Array.index_usize q 19#usize
    let we19 ←
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
        u19
    trace.value 5#u16 19#usize we19
    let u20 ← Array.index_usize q 20#usize
    let we20 ←
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
        u20
    trace.value 5#u16 20#usize we20
    let u21 ← Array.index_usize q 21#usize
    let we21 ←
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
        u21
    trace.value 5#u16 21#usize we21
    ok (core.result.Result.Ok q, { self1 with state := state7 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Array Std.U32 22#usize) (core.convert.FromSame verifier.Error)
        residual
    ok (r2, self1)

    ) = queryResult self1 r := by
  cases r with
  | Err e =>
    simp only [queryResult, core.result.Result.map_err,
      transcript.Transcript.queries.closure.Insts.CoreOpsFunctionFnOnceTupleQuerySampleErrorError,
      transcript_query_error_spec, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_eq, bind_ok]
  | Ok pair =>
    rcases pair with ⟨q, state⟩
    simp! only [queryResult, queryTrace, core.result.Result.map_err,
      core.result.Result.Insts.CoreOpsTry.branch, trace.value, bind_tc_eq, bind_ok, Std.bind_assoc,
      I2.idx_ok29 q 0#usize (by decide),
      I2.idx_ok29 q 1#usize (by decide),
      I2.idx_ok29 q 2#usize (by decide),
      I2.idx_ok29 q 3#usize (by decide),
      I2.idx_ok29 q 4#usize (by decide),
      I2.idx_ok29 q 5#usize (by decide),
      I2.idx_ok29 q 6#usize (by decide),
      I2.idx_ok29 q 7#usize (by decide),
      I2.idx_ok29 q 8#usize (by decide),
      I2.idx_ok29 q 9#usize (by decide),
      I2.idx_ok29 q 10#usize (by decide),
      I2.idx_ok29 q 11#usize (by decide),
      I2.idx_ok29 q 12#usize (by decide),
      I2.idx_ok29 q 13#usize (by decide),
      I2.idx_ok29 q 14#usize (by decide),
      I2.idx_ok29 q 15#usize (by decide),
      I2.idx_ok29 q 16#usize (by decide),
      I2.idx_ok29 q 17#usize (by decide),
      I2.idx_ok29 q 18#usize (by decide),
      I2.idx_ok29 q 19#usize (by decide),
      I2.idx_ok29 q 20#usize (by decide),
      I2.idx_ok29 q 21#usize (by decide)]
    rfl

#print axioms transcript_query_error_spec
#print axioms transcript_query_error_instance_spec
#print axioms transcript_query_continue
end PTOP.R2L.C
end
