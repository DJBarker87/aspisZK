import Explicit

namespace V2.Refine.Explicit
open Aeneas Aeneas.Std AspisV2 Result ControlFlow Error
noncomputable section
set_option maxRecDepth 4096

def TranscriptF5_absorb

  (self : aspis_r1_cost_probe.f5w24_verify.TranscriptF5 SolanaDigest) (row : Std.U8)
  (payload : Slice Std.U8) :
  Program (aspis_r1_cost_probe.f5w24_verify.TranscriptF5 SolanaDigest)
  := do
  let hdr := Array.repeat 38#usize 0#u8
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) hdr
      { «end» := 32#usize }
  let s1 ← lift (Array.to_slice self.state)
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let hdr1 := index_mut_back s2
  let hdr2 ← Array.update hdr1 32#usize 0#u8
  let i ← lift (Std.U8.wrapping_add 160#u8 row)
  let hdr3 ← Array.update hdr2 33#usize i
  let (s3, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) hdr3
      { start := 34#usize, «end» := 38#usize }
  let i1 := Slice.len payload
  let i2 ← lift (UScalar.cast .U32 i1)
  let a ← lift (core.num.U32.to_le_bytes i2)
  let s4 ← lift (Array.to_slice a)
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
  let next := Array.repeat 32#usize 0#u8
  let b ← core.slice.Slice.is_empty payload
  if b
  then
    let hdr4 := index_mut_back1 s5
    let s6 ← lift (Array.to_slice hdr4)
    let s7 ← lift (Array.to_slice (Array.make 1#usize [ s6 ]))
    let next1 ← hostInto self.hash s7 next
    pure { self with state := next1 }
  else
    let hdr4 := index_mut_back1 s5
    let s6 ← lift (Array.to_slice hdr4)
    let s7 ← lift (Array.to_slice (Array.make 2#usize [ s6, payload ]))
    let next1 ← hostInto self.hash s7 next
    pure { self with state := next1 }

theorem exact_TranscriptF5_absorb : ∀ self row payload,
    TranscriptF5_absorb self row payload = Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.absorb self row payload := by
  intro self row payload
  rfl

#print axioms exact_TranscriptF5_absorb

def TranscriptF5_block

  (self : aspis_r1_cost_probe.f5w24_verify.TranscriptF5 SolanaDigest) (row : Std.U8)
  (payload : Slice Std.U8) :
  Program ((Array Std.U8 32#usize) ×
    (aspis_r1_cost_probe.f5w24_verify.TranscriptF5 SolanaDigest))
  := do
  let self1 ←
    TranscriptF5_absorb
       self row payload
  let buf := Array.repeat 33#usize 0#u8
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) buf
      { «end» := 32#usize }
  let s1 ← lift (Array.to_slice self1.state)
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let block := Array.repeat 32#usize 0#u8
  let buf1 := index_mut_back s2
  let buf2 ← Array.update buf1 32#usize 1#u8
  let s3 ← lift (Array.to_slice buf2)
  let s4 ← lift (Array.to_slice (Array.make 1#usize [ s3 ]))
  let block1 ← hostInto self1.hash s4 block
  let buf3 ← Array.update buf2 32#usize 2#u8
  let s5 ← lift (Array.to_slice buf3)
  let s6 ← lift (Array.to_slice (Array.make 1#usize [ s5 ]))
  let a ← hostInto self1.hash s6 self1.state
  pure (block1, { self1 with state := a })

theorem exact_TranscriptF5_block : ∀ self row payload,
    TranscriptF5_block self row payload = Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.block self row payload := by
  intro self row payload
  rfl

#print axioms exact_TranscriptF5_block

def TranscriptF5_scalar_f

  (self : aspis_r1_cost_probe.f5w24_verify.TranscriptF5 SolanaDigest) (row : Std.U8)
  (payload : Slice Std.U8) (nonzero : Bool) :
  Program (aspis_core.field.quintic.Quintic ×
    (aspis_r1_cost_probe.f5w24_verify.TranscriptF5 SolanaDigest))
  := do
  let (block, self1) ←
    TranscriptF5_block
       self row payload
  if nonzero
  then let q ← aspis_core.field.quintic.gamma_sample_f block
       pure (q, self1)
  else let q ← aspis_core.field.quintic.ordinary_sample_f block
       pure (q, self1)

theorem exact_TranscriptF5_scalar_f : ∀ self row payload nonzero,
    TranscriptF5_scalar_f self row payload nonzero = Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.scalar_f self row payload nonzero := by
  intro self row payload nonzero
  rfl

#print axioms exact_TranscriptF5_scalar_f

def final_rounds_g_loop_body

  (certificate : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (t : aspis_r1_cost_probe.f5w24_verify.TranscriptF5 SolanaDigest)
  (current : aspis_core.field.decic.Decic)
  (r : Array aspis_core.field.quintic.Quintic 6#usize) :
  Program (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (aspis_r1_cost_probe.f5w24_verify.TranscriptF5 SolanaDigest) ×
    aspis_core.field.decic.Decic × (Array aspis_core.field.quintic.Quintic
    6#usize)) ((core.result.Result (aspis_core.field.decic.Decic × (Array
    aspis_core.field.quintic.Quintic 6#usize))
    aspis_r1_cost_probe.verifier.Error) ×
    (aspis_r1_cost_probe.f5w24_verify.TranscriptF5 SolanaDigest)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => pure (done (core.result.Result.Ok (current, r), t))
  | some b =>
    let i ← lift (Std.Usize.wrapping_mul 80#usize b)
    let i1 ← lift (Std.Usize.wrapping_mul 80#usize b)
    let i2 ← lift (Std.Usize.wrapping_add i1 80#usize)
    let bytes ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) certificate { start := i, «end» := i2 }
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
        { «end» := 40#usize }
    let o1 ← aspis_core.field.decic.Decic.from_le_bytes s
    match o1 with
    | none =>
      pure (done (core.result.Result.Err
        aspis_r1_cost_probe.verifier.Error.Parse, t))
    | some v =>
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
          { start := 40#usize, «end» := 80#usize }
      let o2 ← aspis_core.field.decic.Decic.from_le_bytes s1
      match o2 with
      | none =>
        pure (done (core.result.Result.Err
          aspis_r1_cost_probe.verifier.Error.Parse, t))
      | some v1 =>
        let i3 ← lift (UScalar.cast .U8 b)
        let i4 ←
          lift (Std.U8.wrapping_add aspis_r1_cost_probe.f5w24_one_tx.ROW_ROUND
            i3)
        let (q, t1) ←
          TranscriptF5_scalar_f
             t i4 bytes false
        let r1 ← Array.update r b q
        let d ← aspis_core.field.decic.Decic.sub current v
        let d1 ← aspis_core.field.decic.Decic.sub d v
        let c1 ← aspis_core.field.decic.Decic.sub d1 v1
        let q1 ← Array.index_usize r1 b
        let d2 ← aspis_core.field.decic.Decic.mul_f_add v1 q1 c1
        let current1 ← aspis_core.field.decic.Decic.mul_f_add d2 q1 v
        pure (cont (iter1, t1, current1, r1))

theorem exact_final_rounds_g_loop_body : ∀ certificate iter t current r,
    final_rounds_g_loop_body certificate iter t current r = Code.aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g_loop.body certificate iter t current r := by
  intro certificate iter t current r
  rfl

#print axioms exact_final_rounds_g_loop_body

def final_rounds_g_loop

  (iter : core.ops.range.Range Std.Usize)
  (t : aspis_r1_cost_probe.f5w24_verify.TranscriptF5 SolanaDigest)
  (certificate : Slice Std.U8) (current : aspis_core.field.decic.Decic)
  (r : Array aspis_core.field.quintic.Quintic 6#usize) :
  Program ((core.result.Result (aspis_core.field.decic.Decic × (Array
    aspis_core.field.quintic.Quintic 6#usize))
    aspis_r1_cost_probe.verifier.Error) ×
    (aspis_r1_cost_probe.f5w24_verify.TranscriptF5 SolanaDigest))
  := do
  Program.iter
    (fun (iter1, t1, current1, r1) =>
      final_rounds_g_loop_body
       certificate iter1 t1 current1 r1)
    (iter, t, current, r)

theorem exact_final_rounds_g_loop : ∀ iter t certificate current r,
    final_rounds_g_loop iter t certificate current r = Code.aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g_loop iter t certificate current r := by
  intro iter t certificate current r
  rfl

#print axioms exact_final_rounds_g_loop

def final_rounds_g

  (t : aspis_r1_cost_probe.f5w24_verify.TranscriptF5 SolanaDigest)
  (certificate : Slice Std.U8) (start : aspis_core.field.decic.Decic) :
  Program ((core.result.Result (aspis_core.field.decic.Decic × (Array
    aspis_core.field.quintic.Quintic 6#usize))
    aspis_r1_cost_probe.verifier.Error) ×
    (aspis_r1_cost_probe.f5w24_verify.TranscriptF5 SolanaDigest))
  := do
  let r := Array.repeat 6#usize aspis_core.field.quintic.Quintic.ZERO
  final_rounds_g_loop
     { start := 0#usize, «end» := 6#usize } t
    certificate start r

theorem exact_final_rounds_g : ∀ t certificate start,
    final_rounds_g t certificate start = Code.aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g t certificate start := by
  intro t certificate start
  rfl

#print axioms exact_final_rounds_g

def TranscriptF5_resume

  (hash : SolanaDigest) (state : Array Std.U8 32#usize) :
  Program (aspis_r1_cost_probe.f5w24_verify.TranscriptF5 SolanaDigest)
  := do
  pure { state, hash }

theorem exact_TranscriptF5_resume : ∀ hash state,
    TranscriptF5_resume hash state = Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.resume hash state := by
  intro hash state
  rfl

#print axioms exact_TranscriptF5_resume

def final_sumcheck_checks_f5

  (p : aspis_r1_cost_probe.f5w24_verify.PreparedF5W24)
  (final_message : Slice Std.U8) (claim : aspis_core.field.decic.Decic)
  (rhs2 : aspis_core.field.decic.Decic)
  (geo : aspis_r1_cost_probe.f5w24_one_tx.QueryGeometryF5)
  (certificate : Slice Std.U8) (hash : SolanaDigest)
  (powers : Array aspis_core.field.quintic.Quintic 21#usize) :
  Program (core.result.Result Unit aspis_r1_cost_probe.verifier.Error)
  := do
  let t ←
    TranscriptF5_resume
       hash p.state
  let a ← aspis_r1_cost_probe.f5w24_one_tx.claims_bytes_g claim rhs2
  let s ← lift (Array.to_slice a)
  let (lambda, t1) ←
    TranscriptF5_scalar_f
       t
      aspis_r1_cost_probe.f5w24_one_tx.ROW_CLAIMS s false
  let d ← aspis_core.field.decic.Decic.mul_f rhs2 lambda
  let d1 ← aspis_core.field.decic.Decic.add claim d
  let (r, _) ←
    final_rounds_g
       t1 certificate d1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (current, r1) := val
    let r2 ← aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5 r1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (eq_buf, digits) := val1
      let s1 ← alloc.vec.Vec.as_slice alloc.alloc.Global eq_buf
      let r3 ← core.array.TryFromSharedArraySlice.try_from 64#usize s1
      let r4 ←
        core.result.Result.map_err
          (aspis_r1_cost_probe.f5w24_one_tx.final_sumcheck_checks_f5.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError
          sha) r3 ()
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let f_at ←
          aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g final_message
            val2
        let r5 ←
          aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new p.point_alpha
            p.z
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let w_at ←
            aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g val3
              p.alpha p.kappa r1 val2 digits
          let q_at ←
            aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5 geo r1
              digits powers
          let q ← aspis_core.field.quintic.Quintic.mul q_at lambda
          let combined ← aspis_core.field.decic.Decic.add_f w_at q
          let d2 ← aspis_core.field.decic.Decic.mul f_at combined
          let b ←
            core.cmp.PartialEq.ne.trait_default
              aspis_core.field.decic.Decic.Insts.CoreCmpPartialEqDecic d2
              current
          if b
          then
            pure (core.result.Result.Err
              aspis_r1_cost_probe.verifier.Error.Relation)
          else pure (core.result.Result.Ok ())
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame aspis_r1_cost_probe.verifier.Error)
            residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame aspis_r1_cost_probe.verifier.Error)
          residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame aspis_r1_cost_probe.verifier.Error)
        residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame aspis_r1_cost_probe.verifier.Error) residual

theorem exact_final_sumcheck_checks_f5 : ∀ p final_message claim rhs2 geo certificate hash powers,
    final_sumcheck_checks_f5 p final_message claim rhs2 geo certificate hash powers = Code.aspis_r1_cost_probe.f5w24_one_tx.final_sumcheck_checks_f5 p final_message claim rhs2 geo certificate hash powers := by
  intro p final_message claim rhs2 geo certificate hash powers
  rfl

#print axioms exact_final_sumcheck_checks_f5

end
end V2.Refine.Explicit
