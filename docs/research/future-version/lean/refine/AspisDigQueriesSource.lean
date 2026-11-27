import AspisDigSamplingSource

/-! Bind-by-bind reification of all seventeen digest calls in Transcript.queries.
The final pure sampler remains emitted queries_from_pairs, including its
clean bounded-draw error. This file does not claim its rank-model refinement. -/
set_option autoImplicit false
-- The pinned function has 17 call binds and its straight-line array setup.
set_option maxRecDepth 2048
noncomputable section
namespace AspisRefine.Transcript
open Aeneas Aeneas.Std AspisX1
open Result
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
local instance : Monad DigCode where
  pure := .done
  bind := DigCode.bind
abbrev QOut := core.result.Result (Aeneas.Std.Array U32 22#usize)
  aspis_r1_cost_probe.verifier.Error × T

def queryError : core.ops.function.FnOnce Unit aspis_core.transcript.QuerySampleError
    aspis_r1_cost_probe.verifier.Error := { call_once := fun _ _ => .ok .Transcript }

def queriesFinish (self1 : T)
    (blocks15 blocks16 : Aeneas.Std.Array DigestBytes 8#usize) : Result QOut := do
  let r ← aspis_core.r0_transcript.queries_from_pairs blocks15 blocks16
  let r1 ←
    core.result.Result.map_err
      queryError r ()
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (q, state7) := val
    let u ← Array.index_usize q 0#usize
    let we ←
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
        u
    aspis_r1_cost_probe.trace.value 5#u16 0#usize we
    let u1 ← Array.index_usize q 1#usize
    let we1 ←
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
        u1
    aspis_r1_cost_probe.trace.value 5#u16 1#usize we1
    let u2 ← Array.index_usize q 2#usize
    let we2 ←
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
        u2
    aspis_r1_cost_probe.trace.value 5#u16 2#usize we2
    let u3 ← Array.index_usize q 3#usize
    let we3 ←
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
        u3
    aspis_r1_cost_probe.trace.value 5#u16 3#usize we3
    let u4 ← Array.index_usize q 4#usize
    let we4 ←
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
        u4
    aspis_r1_cost_probe.trace.value 5#u16 4#usize we4
    let u5 ← Array.index_usize q 5#usize
    let we5 ←
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
        u5
    aspis_r1_cost_probe.trace.value 5#u16 5#usize we5
    let u6 ← Array.index_usize q 6#usize
    let we6 ←
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
        u6
    aspis_r1_cost_probe.trace.value 5#u16 6#usize we6
    let u7 ← Array.index_usize q 7#usize
    let we7 ←
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
        u7
    aspis_r1_cost_probe.trace.value 5#u16 7#usize we7
    let u8 ← Array.index_usize q 8#usize
    let we8 ←
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
        u8
    aspis_r1_cost_probe.trace.value 5#u16 8#usize we8
    let u9 ← Array.index_usize q 9#usize
    let we9 ←
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
        u9
    aspis_r1_cost_probe.trace.value 5#u16 9#usize we9
    let u10 ← Array.index_usize q 10#usize
    let we10 ←
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
        u10
    aspis_r1_cost_probe.trace.value 5#u16 10#usize we10
    let u11 ← Array.index_usize q 11#usize
    let we11 ←
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
        u11
    aspis_r1_cost_probe.trace.value 5#u16 11#usize we11
    let u12 ← Array.index_usize q 12#usize
    let we12 ←
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
        u12
    aspis_r1_cost_probe.trace.value 5#u16 12#usize we12
    let u13 ← Array.index_usize q 13#usize
    let we13 ←
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
        u13
    aspis_r1_cost_probe.trace.value 5#u16 13#usize we13
    let u14 ← Array.index_usize q 14#usize
    let we14 ←
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
        u14
    aspis_r1_cost_probe.trace.value 5#u16 14#usize we14
    let u15 ← Array.index_usize q 15#usize
    let we15 ←
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
        u15
    aspis_r1_cost_probe.trace.value 5#u16 15#usize we15
    let u16 ← Array.index_usize q 16#usize
    let we16 ←
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
        u16
    aspis_r1_cost_probe.trace.value 5#u16 16#usize we16
    let u17 ← Array.index_usize q 17#usize
    let we17 ←
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
        u17
    aspis_r1_cost_probe.trace.value 5#u16 17#usize we17
    let u18 ← Array.index_usize q 18#usize
    let we18 ←
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
        u18
    aspis_r1_cost_probe.trace.value 5#u16 18#usize we18
    let u19 ← Array.index_usize q 19#usize
    let we19 ←
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
        u19
    aspis_r1_cost_probe.trace.value 5#u16 19#usize we19
    let u20 ← Array.index_usize q 20#usize
    let we20 ←
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
        u20
    aspis_r1_cost_probe.trace.value 5#u16 20#usize we20
    let u21 ← Array.index_usize q 21#usize
    let we21 ←
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
        u21
    aspis_r1_cost_probe.trace.value 5#u16 21#usize we21
    ok (core.result.Result.Ok q, { self1 with state := state7 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Array Std.U32 22#usize) (core.convert.FromSame
        aspis_r1_cost_probe.verifier.Error) residual
    ok (r2, self1)

def queries (self : T) (row : U8) (payload : Slice U8) : DigCode QOut := do
  let self1 ← absorb self row payload
  let a := Array.repeat 32#usize 0#u8
  let blocks := Array.repeat 8#usize a
  let s ← .ofResult (lift (Array.to_slice self1.state))
  let s1 ← .ofResult (lift (Array.to_slice (Array.make 1#usize [ 1#u8 ])))
  let s2 ← .ofResult (lift (Array.to_slice (Array.make 2#usize [ s, s1 ])))
  let a1 ← .call s2 .done
  let (_, index_mut_back) ← .ofResult (Array.index_mut_usize blocks 0#usize)
  let s3 ← .ofResult (lift (Array.to_slice self1.state))
  let s4 ← .ofResult (lift (Array.to_slice (Array.make 1#usize [ 2#u8 ])))
  let s5 ← .ofResult (lift (Array.to_slice (Array.make 2#usize [ s3, s4 ])))
  let a2 ← .call s5 .done
  let blocks1 := index_mut_back a2
  let state ← .ofResult (Array.index_usize blocks1 0#usize)
  let s6 ← .ofResult (lift (Array.to_slice state))
  let s7 ← .ofResult (lift (Array.to_slice (Array.make 1#usize [ 1#u8 ])))
  let s8 ← .ofResult (lift (Array.to_slice (Array.make 2#usize [ s6, s7 ])))
  let a3 ← .call s8 .done
  let blocks2 := index_mut_back a1
  let blocks3 ← .ofResult (Array.update blocks2 1#usize a3)
  let s9 ← .ofResult (lift (Array.to_slice state))
  let s10 ← .ofResult (lift (Array.to_slice (Array.make 1#usize [ 2#u8 ])))
  let s11 ← .ofResult (lift (Array.to_slice (Array.make 2#usize [ s9, s10 ])))
  let a4 ← .call s11 .done
  let blocks4 ← .ofResult (Array.update blocks1 1#usize a4)
  let state1 ← .ofResult (Array.index_usize blocks4 1#usize)
  let s12 ← .ofResult (lift (Array.to_slice state1))
  let s13 ← .ofResult (lift (Array.to_slice (Array.make 1#usize [ 1#u8 ])))
  let s14 ← .ofResult (lift (Array.to_slice (Array.make 2#usize [ s12, s13 ])))
  let a5 ← .call s14 .done
  let blocks5 ← .ofResult (Array.update blocks3 2#usize a5)
  let s15 ← .ofResult (lift (Array.to_slice state1))
  let s16 ← .ofResult (lift (Array.to_slice (Array.make 1#usize [ 2#u8 ])))
  let s17 ← .ofResult (lift (Array.to_slice (Array.make 2#usize [ s15, s16 ])))
  let a6 ← .call s17 .done
  let blocks6 ← .ofResult (Array.update blocks4 2#usize a6)
  let state2 ← .ofResult (Array.index_usize blocks6 2#usize)
  let s18 ← .ofResult (lift (Array.to_slice state2))
  let s19 ← .ofResult (lift (Array.to_slice (Array.make 1#usize [ 1#u8 ])))
  let s20 ← .ofResult (lift (Array.to_slice (Array.make 2#usize [ s18, s19 ])))
  let a7 ← .call s20 .done
  let blocks7 ← .ofResult (Array.update blocks5 3#usize a7)
  let s21 ← .ofResult (lift (Array.to_slice state2))
  let s22 ← .ofResult (lift (Array.to_slice (Array.make 1#usize [ 2#u8 ])))
  let s23 ← .ofResult (lift (Array.to_slice (Array.make 2#usize [ s21, s22 ])))
  let a8 ← .call s23 .done
  let blocks8 ← .ofResult (Array.update blocks6 3#usize a8)
  let state3 ← .ofResult (Array.index_usize blocks8 3#usize)
  let s24 ← .ofResult (lift (Array.to_slice state3))
  let s25 ← .ofResult (lift (Array.to_slice (Array.make 1#usize [ 1#u8 ])))
  let s26 ← .ofResult (lift (Array.to_slice (Array.make 2#usize [ s24, s25 ])))
  let a9 ← .call s26 .done
  let blocks9 ← .ofResult (Array.update blocks7 4#usize a9)
  let s27 ← .ofResult (lift (Array.to_slice state3))
  let s28 ← .ofResult (lift (Array.to_slice (Array.make 1#usize [ 2#u8 ])))
  let s29 ← .ofResult (lift (Array.to_slice (Array.make 2#usize [ s27, s28 ])))
  let a10 ← .call s29 .done
  let blocks10 ← .ofResult (Array.update blocks8 4#usize a10)
  let state4 ← .ofResult (Array.index_usize blocks10 4#usize)
  let s30 ← .ofResult (lift (Array.to_slice state4))
  let s31 ← .ofResult (lift (Array.to_slice (Array.make 1#usize [ 1#u8 ])))
  let s32 ← .ofResult (lift (Array.to_slice (Array.make 2#usize [ s30, s31 ])))
  let a11 ← .call s32 .done
  let blocks11 ← .ofResult (Array.update blocks9 5#usize a11)
  let s33 ← .ofResult (lift (Array.to_slice state4))
  let s34 ← .ofResult (lift (Array.to_slice (Array.make 1#usize [ 2#u8 ])))
  let s35 ← .ofResult (lift (Array.to_slice (Array.make 2#usize [ s33, s34 ])))
  let a12 ← .call s35 .done
  let blocks12 ← .ofResult (Array.update blocks10 5#usize a12)
  let state5 ← .ofResult (Array.index_usize blocks12 5#usize)
  let s36 ← .ofResult (lift (Array.to_slice state5))
  let s37 ← .ofResult (lift (Array.to_slice (Array.make 1#usize [ 1#u8 ])))
  let s38 ← .ofResult (lift (Array.to_slice (Array.make 2#usize [ s36, s37 ])))
  let a13 ← .call s38 .done
  let blocks13 ← .ofResult (Array.update blocks11 6#usize a13)
  let s39 ← .ofResult (lift (Array.to_slice state5))
  let s40 ← .ofResult (lift (Array.to_slice (Array.make 1#usize [ 2#u8 ])))
  let s41 ← .ofResult (lift (Array.to_slice (Array.make 2#usize [ s39, s40 ])))
  let a14 ← .call s41 .done
  let blocks14 ← .ofResult (Array.update blocks12 6#usize a14)
  let state6 ← .ofResult (Array.index_usize blocks14 6#usize)
  let s42 ← .ofResult (lift (Array.to_slice state6))
  let s43 ← .ofResult (lift (Array.to_slice (Array.make 1#usize [ 1#u8 ])))
  let s44 ← .ofResult (lift (Array.to_slice (Array.make 2#usize [ s42, s43 ])))
  let a15 ← .call s44 .done
  let blocks15 ← .ofResult (Array.update blocks13 7#usize a15)
  let s45 ← .ofResult (lift (Array.to_slice state6))
  let s46 ← .ofResult (lift (Array.to_slice (Array.make 1#usize [ 2#u8 ])))
  let s47 ← .ofResult (lift (Array.to_slice (Array.make 2#usize [ s45, s46 ])))
  let a16 ← .call s47 .done
  let blocks16 ← .ofResult (Array.update blocks14 7#usize a16)
  let _ ← .ofResult (Array.index_usize blocks16 7#usize)
  .ofResult (queriesFinish self1 blocks15 blocks16)

theorem queries_source (D : aspis_core.digest.Digest32 Unit)
    (self : T) (row : U8) (payload : Slice U8) :
    (queries self row payload).run D =
      aspis_r1_cost_probe.transcript.Transcript.queries D self row payload := by
  have hu (u : Unit) : u = () := Subsingleton.elim _ _
  have he : aspis_r1_cost_probe.transcript.Transcript.queries.closure.Insts.CoreOpsFunctionFnOnceTupleQuerySampleErrorError D = queryError := by rfl
  simp only [queries, Bind.bind, DigCode.run_bind, DigCode.run_ofResult, DigCode.run,
    absorb_source, aspis_r1_cost_probe.transcript.Transcript.queries,
    queriesFinish, he, hu, Aeneas.Std.bind_pure]
  rfl

/-- The exact straight-line call spine, leaving only the pure final sampler. -/
def queriesChain (self : T) (row : U8) (payload : Slice U8) : DigCode QOut :=
  (absorb self row payload).bind fun self1 =>
  .call (taggedParts self1.state 1#u8) fun b0 =>
  .call (taggedParts self1.state 2#u8) fun a0 =>
  .call (taggedParts a0 1#u8) fun b1 =>
  .call (taggedParts a0 2#u8) fun a1 =>
  .call (taggedParts a1 1#u8) fun b2 =>
  .call (taggedParts a1 2#u8) fun a2 =>
  .call (taggedParts a2 1#u8) fun b3 =>
  .call (taggedParts a2 2#u8) fun a3 =>
  .call (taggedParts a3 1#u8) fun b4 =>
  .call (taggedParts a3 2#u8) fun a4 =>
  .call (taggedParts a4 1#u8) fun b5 =>
  .call (taggedParts a4 2#u8) fun a5 =>
  .call (taggedParts a5 1#u8) fun b6 =>
  .call (taggedParts a5 2#u8) fun a6 =>
  .call (taggedParts a6 1#u8) fun b7 =>
  .call (taggedParts a6 2#u8) fun a7 =>
  .ofResult (queriesFinish self1
    (Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7])
    (Array.make 8#usize [a0, a1, a2, a3, a4, a5, a6, a7]))

private theorem ofResult_ok {α : Type} (a : α) :
    DigCode.ofResult (.ok a) = .done a := by simp [DigCode.ofResult]

theorem queries_eq_chain (self : T) (row : U8) (payload : Slice U8) :
    queries self row payload = queriesChain self row payload := by
  simp [queries, queriesChain, Bind.bind, DigCode.bind, ofResult_ok, lift,
    Array.index_usize, Array.index_mut_usize, Array.update, Array.set, taggedParts]
  rfl


/-- The actual query method eagerly issues all eight pairs, even if the pure
bounded scanner later returns a clean Transcript error. -/
def queryInputs (H : Oracle) : Nat → State → List Bytes
  | 0, _ => []
  | n+1, a => squeeze (bytes a) :: AspisV8R19.DuplexFrames.advance (bytes a) ::
      queryInputs H n (step H a).2

def queryStates (H : Oracle) (a : State) : Nat → State
  | 0 => a
  | n+1 => (step H (queryStates H a n)).2

theorem queries_byte_behavior (H : Oracle) (s : State) (row : U8)
    (bounded : row.val < 96) (payload : Slice U8) :
    let q := AspisR1.RawTranscriptFrameBytes.absorb s row.val
      (AspisR1.RawTranscriptFrameBytes.lengthBytes payload.val.length ++ payload.val.map byteOf)
    let a := H q
    let st := queryStates H a
    let bs := Array.make 8#usize [
      bytesOf (step H (st 0)).1, bytesOf (step H (st 1)).1,
      bytesOf (step H (st 2)).1, bytesOf (step H (st 3)).1,
      bytesOf (step H (st 4)).1, bytesOf (step H (st 5)).1,
      bytesOf (step H (st 6)).1, bytesOf (step H (st 7)).1]
    let xs := Array.make 8#usize [
      bytesOf (st 1), bytesOf (st 2), bytesOf (st 3), bytesOf (st 4),
      bytesOf (st 5), bytesOf (st 6), bytesOf (st 7), bytesOf (st 8)]
    aspis_r1_cost_probe.transcript.Transcript.queries (dig H) ⟨bytesOf s, ()⟩ row payload =
        queriesFinish ⟨bytesOf a, ()⟩ bs xs ∧
      DigCode.trace H (queries ⟨bytesOf s, ()⟩ row payload) = q :: queryInputs H 8 a ∧
      (U8.wrapping_add 160#u8 row).val = 160 + row.val := by
  dsimp only
  have h1 : byteOf 1#u8 = (1 : AspisV8R19.DuplexFrames.Byte) := rfl
  have h2 : byteOf 2#u8 = (2 : AspisV8R19.DuplexFrames.Byte) := rfl
  refine ⟨?_, ?_, absorb_no_wrap row bounded⟩
  · rw [← queries_source, queries_eq_chain]
    simp [queriesChain, absorb, DigCode.bind, DigCode.run, DigCode.run_ofResult,
      dig, absorb_frame, tagged_frame, bytesOf_bytes, step, squeeze,
      AspisV8R19.DuplexFrames.advance, h1, h2, queryStates]
  · rw [queries_eq_chain]
    simp [queriesChain, absorb, DigCode.bind, DigCode.trace_call, DigCode.trace_ofResult,
      absorb_frame, tagged_frame, bytesOf_bytes, step, squeeze,
      AspisV8R19.DuplexFrames.advance, h1, h2, queryInputs]


#print axioms queries_source
#print axioms queries_byte_behavior
#print axioms queries_eq_chain
end AspisRefine.Transcript
