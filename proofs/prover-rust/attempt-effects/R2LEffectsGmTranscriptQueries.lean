import R2LEffectsGmProofPrimitives

noncomputable section
namespace PTOP.R2L.Gm
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Prelude PTOP.R2L
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

def duplexSqueezeAddr (state : Array U8 32#usize) : Bytes :=
  state.val.map sourceByte ++ [1]

def duplexAdvanceAddr (state : Array U8 32#usize) : Bytes :=
  state.val.map sourceByte ++ [2]

theorem duplex_squeeze_parts_addr (state : Array U8 32#usize) :
    digestAddress (Array.to_slice (Array.make 2#usize [
      Array.to_slice state,
      Array.to_slice (Array.make 1#usize [1#u8])
    ])) = duplexSqueezeAddr state := by
  simp only [digestAddress, duplexSqueezeAddr, Array.to_slice, Array.make_val, Slice.from_val,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil]
  rfl

theorem duplex_advance_parts_addr (state : Array U8 32#usize) :
    digestAddress (Array.to_slice (Array.make 2#usize [
      Array.to_slice state,
      Array.to_slice (Array.make 1#usize [2#u8])
    ])) = duplexAdvanceAddr state := by
  simp only [digestAddress, duplexAdvanceAddr, Array.to_slice, Array.make_val, Slice.from_val,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil]
  rfl

theorem duplex_squeeze_addr_model (s : State) :
    duplexSqueezeAddr (sourceState s) = AspisV8R19.DuplexFrames.squeeze (bytes s) := by
  simp only [duplexSqueezeAddr, AspisV8R19.DuplexFrames.squeeze, sourceState_bytes]

theorem duplex_advance_addr_model (s : State) :
    duplexAdvanceAddr (sourceState s) = AspisV8R19.DuplexFrames.advance (bytes s) := by
  simp only [duplexAdvanceAddr, AspisV8R19.DuplexFrames.advance, sourceState_bytes]

/-- Pure post-squeeze query extraction and trace emission from the 8 (block, state) pairs. -/
def queriesPostStep (self1 : transcript.Transcript Hash)
    (blocks15 blocks16 : Array (Array U8 32#usize) 8#usize) :
    Result ((core.result.Result (Array U32 22#usize) verifier.Error) × transcript.Transcript Hash) := do
  let _ ← Array.index_usize blocks16 7#usize
  let r ← aspis_core.r0_transcript.queries_from_pairs blocks15 blocks16
  let r1 ←
    core.result.Result.map_err
      (transcript.Transcript.queries.closure.Insts.CoreOpsFunctionFnOnceTupleQuerySampleErrorError
        oracleDigest) r ()
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (q, state7) := val
    let u ← Array.index_usize q 0#usize
    let we ← aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 u
    trace.value 5#u16 0#usize we
    let u1 ← Array.index_usize q 1#usize
    let we1 ← aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 u1
    trace.value 5#u16 1#usize we1
    let u2 ← Array.index_usize q 2#usize
    let we2 ← aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 u2
    trace.value 5#u16 2#usize we2
    let u3 ← Array.index_usize q 3#usize
    let we3 ← aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 u3
    trace.value 5#u16 3#usize we3
    let u4 ← Array.index_usize q 4#usize
    let we4 ← aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 u4
    trace.value 5#u16 4#usize we4
    let u5 ← Array.index_usize q 5#usize
    let we5 ← aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 u5
    trace.value 5#u16 5#usize we5
    let u6 ← Array.index_usize q 6#usize
    let we6 ← aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 u6
    trace.value 5#u16 6#usize we6
    let u7 ← Array.index_usize q 7#usize
    let we7 ← aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 u7
    trace.value 5#u16 7#usize we7
    let u8 ← Array.index_usize q 8#usize
    let we8 ← aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 u8
    trace.value 5#u16 8#usize we8
    let u9 ← Array.index_usize q 9#usize
    let we9 ← aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 u9
    trace.value 5#u16 9#usize we9
    let u10 ← Array.index_usize q 10#usize
    let we10 ← aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 u10
    trace.value 5#u16 10#usize we10
    let u11 ← Array.index_usize q 11#usize
    let we11 ← aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 u11
    trace.value 5#u16 11#usize we11
    let u12 ← Array.index_usize q 12#usize
    let we12 ← aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 u12
    trace.value 5#u16 12#usize we12
    let u13 ← Array.index_usize q 13#usize
    let we13 ← aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 u13
    trace.value 5#u16 13#usize we13
    let u14 ← Array.index_usize q 14#usize
    let we14 ← aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 u14
    trace.value 5#u16 14#usize we14
    let u15 ← Array.index_usize q 15#usize
    let we15 ← aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 u15
    trace.value 5#u16 15#usize we15
    let u16 ← Array.index_usize q 16#usize
    let we16 ← aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 u16
    trace.value 5#u16 16#usize we16
    let u17 ← Array.index_usize q 17#usize
    let we17 ← aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 u17
    trace.value 5#u16 17#usize we17
    let u18 ← Array.index_usize q 18#usize
    let we18 ← aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 u18
    trace.value 5#u16 18#usize we18
    let u19 ← Array.index_usize q 19#usize
    let we19 ← aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 u19
    trace.value 5#u16 19#usize we19
    let u20 ← Array.index_usize q 20#usize
    let we20 ← aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 u20
    trace.value 5#u16 20#usize we20
    let u21 ← Array.index_usize q 21#usize
    let we21 ← aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 u21
    trace.value 5#u16 21#usize we21
    ok (core.result.Result.Ok q, { self1 with state := state7 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Array U32 22#usize) (core.convert.FromSame verifier.Error) residual
    ok (r2, self1)

/-- Body of Transcript.queries after the first squeeze and Array.index_mut_usize. -/
def queriesBody (self1 : transcript.Transcript Hash) (a1 : Array U8 32#usize)
    (index_mut_back : Array U8 32#usize → Array (Array U8 32#usize) 8#usize) :
    Result ((core.result.Result (Array U32 22#usize) verifier.Error) × transcript.Transcript Hash) := do
  let s3 ← lift (Array.to_slice self1.state)
  let s4 ← lift (Array.to_slice (Array.make 1#usize [2#u8]))
  let s5 ← lift (Array.to_slice (Array.make 2#usize [s3, s4]))
  let a2 ← oracleDigest.digest self1.hash s5
  let blocks1 := index_mut_back a2
  let state ← Array.index_usize blocks1 0#usize
  let s6 ← lift (Array.to_slice state)
  let s7 ← lift (Array.to_slice (Array.make 1#usize [1#u8]))
  let s8 ← lift (Array.to_slice (Array.make 2#usize [s6, s7]))
  let a3 ← oracleDigest.digest self1.hash s8
  let blocks2 := index_mut_back a1
  let blocks3 ← Array.update blocks2 1#usize a3
  let s9 ← lift (Array.to_slice state)
  let s10 ← lift (Array.to_slice (Array.make 1#usize [2#u8]))
  let s11 ← lift (Array.to_slice (Array.make 2#usize [s9, s10]))
  let a4 ← oracleDigest.digest self1.hash s11
  let blocks4 ← Array.update blocks1 1#usize a4
  let state1 ← Array.index_usize blocks4 1#usize
  let s12 ← lift (Array.to_slice state1)
  let s13 ← lift (Array.to_slice (Array.make 1#usize [1#u8]))
  let s14 ← lift (Array.to_slice (Array.make 2#usize [s12, s13]))
  let a5 ← oracleDigest.digest self1.hash s14
  let blocks5 ← Array.update blocks3 2#usize a5
  let s15 ← lift (Array.to_slice state1)
  let s16 ← lift (Array.to_slice (Array.make 1#usize [2#u8]))
  let s17 ← lift (Array.to_slice (Array.make 2#usize [s15, s16]))
  let a6 ← oracleDigest.digest self1.hash s17
  let blocks6 ← Array.update blocks4 2#usize a6
  let state2 ← Array.index_usize blocks6 2#usize
  let s18 ← lift (Array.to_slice state2)
  let s19 ← lift (Array.to_slice (Array.make 1#usize [1#u8]))
  let s20 ← lift (Array.to_slice (Array.make 2#usize [s18, s19]))
  let a7 ← oracleDigest.digest self1.hash s20
  let blocks7 ← Array.update blocks5 3#usize a7
  let s21 ← lift (Array.to_slice state2)
  let s22 ← lift (Array.to_slice (Array.make 1#usize [2#u8]))
  let s23 ← lift (Array.to_slice (Array.make 2#usize [s21, s22]))
  let a8 ← oracleDigest.digest self1.hash s23
  let blocks8 ← Array.update blocks6 3#usize a8
  let state3 ← Array.index_usize blocks8 3#usize
  let s24 ← lift (Array.to_slice state3)
  let s25 ← lift (Array.to_slice (Array.make 1#usize [1#u8]))
  let s26 ← lift (Array.to_slice (Array.make 2#usize [s24, s25]))
  let a9 ← oracleDigest.digest self1.hash s26
  let blocks9 ← Array.update blocks7 4#usize a9
  let s27 ← lift (Array.to_slice state3)
  let s28 ← lift (Array.to_slice (Array.make 1#usize [2#u8]))
  let s29 ← lift (Array.to_slice (Array.make 2#usize [s27, s28]))
  let a10 ← oracleDigest.digest self1.hash s29
  let blocks10 ← Array.update blocks8 4#usize a10
  let state4 ← Array.index_usize blocks10 4#usize
  let s30 ← lift (Array.to_slice state4)
  let s31 ← lift (Array.to_slice (Array.make 1#usize [1#u8]))
  let s32 ← lift (Array.to_slice (Array.make 2#usize [s30, s31]))
  let a11 ← oracleDigest.digest self1.hash s32
  let blocks11 ← Array.update blocks9 5#usize a11
  let s33 ← lift (Array.to_slice state4)
  let s34 ← lift (Array.to_slice (Array.make 1#usize [2#u8]))
  let s35 ← lift (Array.to_slice (Array.make 2#usize [s33, s34]))
  let a12 ← oracleDigest.digest self1.hash s35
  let blocks12 ← Array.update blocks10 5#usize a12
  let state5 ← Array.index_usize blocks12 5#usize
  let s36 ← lift (Array.to_slice state5)
  let s37 ← lift (Array.to_slice (Array.make 1#usize [1#u8]))
  let s38 ← lift (Array.to_slice (Array.make 2#usize [s36, s37]))
  let a13 ← oracleDigest.digest self1.hash s38
  let blocks13 ← Array.update blocks11 6#usize a13
  let s39 ← lift (Array.to_slice state5)
  let s40 ← lift (Array.to_slice (Array.make 1#usize [2#u8]))
  let s41 ← lift (Array.to_slice (Array.make 2#usize [s39, s40]))
  let a14 ← oracleDigest.digest self1.hash s41
  let blocks14 ← Array.update blocks12 6#usize a14
  let state6 ← Array.index_usize blocks14 6#usize
  let s42 ← lift (Array.to_slice state6)
  let s43 ← lift (Array.to_slice (Array.make 1#usize [1#u8]))
  let s44 ← lift (Array.to_slice (Array.make 2#usize [s42, s43]))
  let a15 ← oracleDigest.digest self1.hash s44
  let blocks15 ← Array.update blocks13 7#usize a15
  let s45 ← lift (Array.to_slice state6)
  let s46 ← lift (Array.to_slice (Array.make 1#usize [2#u8]))
  let s47 ← lift (Array.to_slice (Array.make 2#usize [s45, s46]))
  let a16 ← oracleDigest.digest self1.hash s47
  let blocks16 ← Array.update blocks14 7#usize a16
  queriesPostStep self1 blocks15 blocks16

def queriesBodyProgram {A : Type} (self1 : transcript.Transcript Hash) (a1 : Array U8 32#usize)
    (index_mut_back : Array U8 32#usize → Array (Array U8 32#usize) 8#usize)
    (next : (core.result.Result (Array U32 22#usize) verifier.Error) × transcript.Transcript Hash →
      Program Bytes State (Result A)) : Program Bytes State (Result A) :=
  .ask (duplexAdvanceAddr self1.state) fun a2 =>
    let blocks1 := index_mut_back (sourceState a2)
    resultProgram (Array.index_usize blocks1 0#usize) fun state =>
      .ask (duplexSqueezeAddr state) fun a3 =>
        let blocks2 := index_mut_back a1
        resultProgram (Array.update blocks2 1#usize (sourceState a3)) fun blocks3 =>
          .ask (duplexAdvanceAddr state) fun a4 =>
            resultProgram (Array.update blocks1 1#usize (sourceState a4)) fun blocks4 =>
              resultProgram (Array.index_usize blocks4 1#usize) fun state1 =>
                .ask (duplexSqueezeAddr state1) fun a5 =>
                  resultProgram (Array.update blocks3 2#usize (sourceState a5)) fun blocks5 =>
                    .ask (duplexAdvanceAddr state1) fun a6 =>
                      resultProgram (Array.update blocks4 2#usize (sourceState a6)) fun blocks6 =>
                        resultProgram (Array.index_usize blocks6 2#usize) fun state2 =>
                          .ask (duplexSqueezeAddr state2) fun a7 =>
                            resultProgram (Array.update blocks5 3#usize (sourceState a7)) fun blocks7 =>
                              .ask (duplexAdvanceAddr state2) fun a8 =>
                                resultProgram (Array.update blocks6 3#usize (sourceState a8)) fun blocks8 =>
                                  resultProgram (Array.index_usize blocks8 3#usize) fun state3 =>
                                    .ask (duplexSqueezeAddr state3) fun a9 =>
                                      resultProgram (Array.update blocks7 4#usize (sourceState a9)) fun blocks9 =>
                                        .ask (duplexAdvanceAddr state3) fun a10 =>
                                          resultProgram (Array.update blocks8 4#usize (sourceState a10)) fun blocks10 =>
                                            resultProgram (Array.index_usize blocks10 4#usize) fun state4 =>
                                              .ask (duplexSqueezeAddr state4) fun a11 =>
                                                resultProgram (Array.update blocks9 5#usize (sourceState a11)) fun blocks11 =>
                                                  .ask (duplexAdvanceAddr state4) fun a12 =>
                                                    resultProgram (Array.update blocks10 5#usize (sourceState a12)) fun blocks12 =>
                                                      resultProgram (Array.index_usize blocks12 5#usize) fun state5 =>
                                                        .ask (duplexSqueezeAddr state5) fun a13 =>
                                                          resultProgram (Array.update blocks11 6#usize (sourceState a13)) fun blocks13 =>
                                                            .ask (duplexAdvanceAddr state5) fun a14 =>
                                                              resultProgram (Array.update blocks12 6#usize (sourceState a14)) fun blocks14 =>
                                                                resultProgram (Array.index_usize blocks14 6#usize) fun state6 =>
                                                                  .ask (duplexSqueezeAddr state6) fun a15 =>
                                                                    resultProgram (Array.update blocks13 7#usize (sourceState a15)) fun blocks15 =>
                                                                      .ask (duplexAdvanceAddr state6) fun a16 =>
                                                                        resultProgram (Array.update blocks14 7#usize (sourceState a16)) fun blocks16 =>
                                                                          resultProgram (queriesPostStep self1 blocks15 blocks16) next

theorem queries_body_source_program {A : Type} (oracle : Hash)
    (self1 : transcript.Transcript Hash) (sameOracle : self1.hash = oracle)
    (a1 : Array U8 32#usize)
    (index_mut_back : Array U8 32#usize → Array (Array U8 32#usize) 8#usize)
    (next : (core.result.Result (Array U32 22#usize) verifier.Error) × transcript.Transcript Hash →
      Program Bytes State (Result A)) :
    Aeneas.Std.bind (queriesBody self1 a1 index_mut_back)
      (fun out => (eval oracle (next out)).2) =
      (eval oracle (queriesBodyProgram self1 a1 index_mut_back next)).2 := by
  unfold queriesBody queriesBodyProgram
  simp only [lift, sameOracle, oracleDigest, duplex_squeeze_parts_addr, duplex_advance_parts_addr,
    bind_tc_eq, bind_ok, Std.bind_assoc, eval, result_program_eval]

/-- Complete 17-read Program for transcript.Transcript.queries:
1 absorb + 8 sequential (duplexSqueeze, duplexAdvance) pairs + pure query extraction. -/
def transcriptQueriesProgram {A : Type} (self : transcript.Transcript Hash)
    (row : U8) (payload : Slice U8)
    (next : (core.result.Result (Array U32 22#usize) verifier.Error) × transcript.Transcript Hash →
      Program Bytes State (Result A)) : Program Bytes State (Result A) :=
  .ask (digestAddress (transcriptAbsorbParts self.state row payload)) fun s0 =>
    let self1 := { self with state := sourceState s0 }
    let blocks := Array.repeat 8#usize (Array.repeat 32#usize 0#u8)
    .ask (duplexSqueezeAddr self1.state) fun a1 =>
      resultProgram (Array.index_mut_usize blocks 0#usize) fun im =>
        queriesBodyProgram self1 (sourceState a1) im.2 next

theorem transcript_queries_eq_body (self : transcript.Transcript Hash) (row : U8) (payload : Slice U8) :
    transcript.Transcript.queries oracleDigest self row payload = (do
      let self1 ← transcript.Transcript.absorb oracleDigest self row payload
      let a := Array.repeat 32#usize 0#u8
      let blocks := Array.repeat 8#usize a
      let s ← lift (Array.to_slice self1.state)
      let s1 ← lift (Array.to_slice (Array.make 1#usize [1#u8]))
      let s2 ← lift (Array.to_slice (Array.make 2#usize [s, s1]))
      let a1 ← oracleDigest.digest self1.hash s2
      let im ← Array.index_mut_usize blocks 0#usize
      queriesBody self1 a1 im.2) := by
  unfold transcript.Transcript.queries
  apply effect_bind_congr; intro self1
  apply effect_bind_congr; intro s
  apply effect_bind_congr; intro s1
  apply effect_bind_congr; intro s2
  apply effect_bind_congr; intro a1
  apply effect_bind_congr; rintro ⟨_, index_mut_back⟩
  rfl

theorem transcript_queries_source_program {A : Type} (oracle : Hash)
    (self : transcript.Transcript Hash) (sameOracle : self.hash = oracle)
    (row : U8) (payload : Slice U8)
    (next : (core.result.Result (Array U32 22#usize) verifier.Error) × transcript.Transcript Hash →
      Program Bytes State (Result A)) :
    Aeneas.Std.bind (transcript.Transcript.queries oracleDigest self row payload)
      (fun out => (eval oracle (next out)).2) =
      (eval oracle (transcriptQueriesProgram self row payload next)).2 := by
  rw [transcript_queries_eq_body]
  unfold transcript.Transcript.absorb transcriptQueriesProgram
  simp only [lift, sameOracle, oracleDigest, transcriptAbsorbParts, duplex_squeeze_parts_addr,
    bind_tc_eq, bind_ok, Std.bind_assoc, eval, result_program_eval]
  apply effect_bind_congr
  intro im
  let self1 : transcript.Transcript Hash :=
    { state := sourceState (oracle (digestAddress (transcriptAbsorbParts self.state row payload))),
      hash := oracle }
  exact queries_body_source_program oracle self1 rfl
    (sourceState (oracle (duplexSqueezeAddr self1.state))) im.2 next

#print axioms duplex_squeeze_addr_model
#print axioms duplex_advance_addr_model
#print axioms transcript_queries_source_program
end PTOP.R2L.Gm
end
