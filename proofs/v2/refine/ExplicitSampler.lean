import ExplicitState

namespace V2.Refine.Explicit
open Aeneas Aeneas.Std AspisV2 Result ControlFlow Error
noncomputable section
set_option maxRecDepth 4096

def sample_ood_f_simul_loop0_loop0_body

  (hash : SolanaDigest) (pts : Array aspis_core.field.quintic.QuinticCirclePoint 3#usize)
  (counters : Array Std.U8 3#usize) (draw : Std.U8)
  (buf : Array Std.U8 36#usize) (block : Array Std.U8 32#usize) (c : Std.U8) :
  Program (ControlFlow ((Array Std.U8 36#usize) × (Array Std.U8 32#usize) ×
    Std.U8) ((Array Std.U8 36#usize) × (Array Std.U8 32#usize) × (Array
    aspis_core.field.quintic.QuinticCirclePoint 3#usize) × (Array Std.U8
    3#usize) × Bool))
  := do
  if c < aspis_r1_cost_probe.f5w24_verify.OOD_MAX_ATTEMPTS
  then
    let buf1 ← Array.update buf 34#usize c
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) buf1
        { «end» := 35#usize }
    let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
    let block1 ← hostInto hash s1 block
    let t ← aspis_core.field.quintic.ordinary_sample_f block1
    let o ← aspis_core.field.quintic.circle_point_from_param_f t
    match o with
    | none =>
      let c1 ← lift (Std.U8.wrapping_add c 1#u8)
      pure (cont (buf1, block1, c1))
    | some pt =>
      let i ← lift (UScalar.cast .Usize draw)
      let a ← Array.update pts i pt
      let i1 ← lift (UScalar.cast .Usize draw)
      let a1 ← Array.update counters i1 c
      pure (done (buf1, block1, a, a1, true))
  else pure (done (buf, block, pts, counters, false))

theorem exact_sample_ood_f_simul_loop0_loop0_body : ∀ hash pts counters draw buf block c,
    sample_ood_f_simul_loop0_loop0_body hash pts counters draw buf block c = Code.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0_loop0.body hash pts counters draw buf block c := by
  intro hash pts counters draw buf block c
  rfl

#print axioms exact_sample_ood_f_simul_loop0_loop0_body

def sample_ood_f_simul_loop0_loop0

  (hash : SolanaDigest) (buf : Array Std.U8 36#usize) (block : Array Std.U8 32#usize)
  (pts : Array aspis_core.field.quintic.QuinticCirclePoint 3#usize)
  (counters : Array Std.U8 3#usize) (draw : Std.U8) (c : Std.U8) :
  Program ((Array Std.U8 36#usize) × (Array Std.U8 32#usize) × (Array
    aspis_core.field.quintic.QuinticCirclePoint 3#usize) × (Array Std.U8
    3#usize) × Bool)
  := do
  Program.iter
    (fun (buf1, block1, c1) =>
      sample_ood_f_simul_loop0_loop0_body
       hash pts counters draw buf1 block1 c1)
    (buf, block, c)

theorem exact_sample_ood_f_simul_loop0_loop0 : ∀ hash buf block pts counters draw c,
    sample_ood_f_simul_loop0_loop0 hash buf block pts counters draw c = Code.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0_loop0 hash buf block pts counters draw c := by
  intro hash buf block pts counters draw c
  rfl

#print axioms exact_sample_ood_f_simul_loop0_loop0

def sample_ood_f_simul_loop0_body

  (hash : SolanaDigest) (buf : Array Std.U8 36#usize) (block : Array Std.U8 32#usize)
  (pts : Array aspis_core.field.quintic.QuinticCirclePoint 3#usize)
  (counters : Array Std.U8 3#usize) (draw : Std.U8) :
  Program (ControlFlow ((Array Std.U8 36#usize) × (Array Std.U8 32#usize) ×
    (Array aspis_core.field.quintic.QuinticCirclePoint 3#usize) × (Array
    Std.U8 3#usize) × Std.U8) (Option ((Array
    aspis_core.field.quintic.QuinticCirclePoint 3#usize) × (Array Std.U8
    32#usize))))
  := do
  if draw < 3#u8
  then
    let a ← Array.update buf 33#usize draw
    let (buf1, block1, pts1, counters1, found) ←
      sample_ood_f_simul_loop0_loop0
         hash a block pts counters draw 0#u8
    if found
    then
      let draw1 ← lift (Std.U8.wrapping_add draw 1#u8)
      pure (cont (buf1, block1, pts1, counters1, draw1))
    else pure (done none)
  else
    let qcp ← Array.index_usize pts 0#usize
    let qcp1 ← Array.index_usize pts 1#usize
    let b ←
      aspis_core.field.quintic.QuinticCirclePoint.Insts.CoreCmpPartialEqQuinticCirclePoint.eq
        qcp qcp1
    if b
    then pure (done none)
    else
      let qcp2 ← Array.index_usize pts 2#usize
      let b1 ←
        aspis_core.field.quintic.QuinticCirclePoint.Insts.CoreCmpPartialEqQuinticCirclePoint.eq
          qcp qcp2
      if b1
      then pure (done none)
      else
        let b2 ←
          aspis_core.field.quintic.QuinticCirclePoint.Insts.CoreCmpPartialEqQuinticCirclePoint.eq
            qcp1 qcp2
        if b2
        then pure (done none)
        else
          let buf1 ← Array.update buf 32#usize 2#u8
          let i ← Array.index_usize counters 0#usize
          let buf2 ← Array.update buf1 33#usize i
          let i1 ← Array.index_usize counters 1#usize
          let buf3 ← Array.update buf2 34#usize i1
          let i2 ← Array.index_usize counters 2#usize
          let buf4 ← Array.update buf3 35#usize i2
          let next := Array.repeat 32#usize 0#u8
          let s ← lift (Array.to_slice buf4)
          let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
          let next1 ← hostInto hash s1 next
          pure (done (some (pts, next1)))

theorem exact_sample_ood_f_simul_loop0_body : ∀ hash buf block pts counters draw,
    sample_ood_f_simul_loop0_body hash buf block pts counters draw = Code.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0.body hash buf block pts counters draw := by
  intro hash buf block pts counters draw
  rfl

#print axioms exact_sample_ood_f_simul_loop0_body

def sample_ood_f_simul_loop0

  (hash : SolanaDigest) (buf : Array Std.U8 36#usize) (block : Array Std.U8 32#usize)
  (pts : Array aspis_core.field.quintic.QuinticCirclePoint 3#usize)
  (counters : Array Std.U8 3#usize) (draw : Std.U8) :
  Program (Option ((Array aspis_core.field.quintic.QuinticCirclePoint 3#usize)
    × (Array Std.U8 32#usize)))
  := do
  Program.iter
    (fun (buf1, block1, pts1, counters1, draw1) =>
      sample_ood_f_simul_loop0_body
       hash buf1 block1 pts1 counters1 draw1)
    (buf, block, pts, counters, draw)

theorem exact_sample_ood_f_simul_loop0 : ∀ hash buf block pts counters draw,
    sample_ood_f_simul_loop0 hash buf block pts counters draw = Code.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul_loop0 hash buf block pts counters draw := by
  intro hash buf block pts counters draw
  rfl

#print axioms exact_sample_ood_f_simul_loop0

def sample_ood_f_simul

  (state : Array Std.U8 32#usize) (r27 : Slice Std.U8) (hash : SolanaDigest) :
  Program (Option ((Array aspis_core.field.quintic.QuinticCirclePoint 3#usize)
    × (Array Std.U8 32#usize)))
  := do
  let hdr := Array.repeat 34#usize 0#u8
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) hdr
      { «end» := 32#usize }
  let s1 ← lift (Array.to_slice state)
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let hdr1 := index_mut_back s2
  let hdr2 ← Array.update hdr1 32#usize 0#u8
  let i ← lift (Std.U8.wrapping_add 160#u8 27#u8)
  let hdr3 ← Array.update hdr2 33#usize i
  let buf := Array.repeat 36#usize 0#u8
  let (s3, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) buf
      { «end» := 32#usize }
  let (r, try_from_back) ←
    core.array.TryFromMutArraySlice.try_from 32#usize s3
  let (absorbed_out, unwrap_back) ←
    core.result.Result.unwrap.mut core.fmt.DebugTryFromSliceError r
  let s4 ← lift (Array.to_slice hdr3)
  let s5 ← lift (Array.to_slice (Array.make 2#usize [ s4, r27 ]))
  let absorbed_out1 ←
    hostInto hash s5 absorbed_out
  let r1 := unwrap_back absorbed_out1
  let s6 := try_from_back r1
  let buf1 := index_mut_back1 s6
  let a ← Array.update buf1 32#usize 1#u8
  let block := Array.repeat 32#usize 0#u8
  let pts : Array aspis_core.field.quintic.QuinticCirclePoint 3#usize :=
    Array.repeat 3#usize
      {
        x := aspis_core.field.quintic.Quintic.ZERO,
        y := aspis_core.field.quintic.Quintic.ZERO
      }
  let counters := Array.repeat 3#usize 0#u8
  sample_ood_f_simul_loop0
     hash a block pts counters 0#u8

theorem exact_sample_ood_f_simul : ∀ state r27 hash,
    sample_ood_f_simul state r27 hash = Code.aspis_r1_cost_probe.f5w24_verify.sample_ood_f_simul state r27 hash := by
  intro state r27 hash
  rfl

#print axioms exact_sample_ood_f_simul

def TranscriptF5_queries_loop0_body

  (t : SolanaDigest) (accepted : Array Std.U32 21#usize) (accepted_len : Std.Usize)
  (draws : Std.Usize) (buf : Array Std.U8 33#usize)
  (block : Array Std.U8 32#usize) (state : Array Std.U8 32#usize)
  (iter : Std.Usize) :
  Program (ControlFlow ((Array Std.U32 21#usize) × Std.Usize × Std.Usize ×
    (Array Std.U8 33#usize) × (Array Std.U8 32#usize) × (Array Std.U8
    32#usize) × Std.Usize) ((Array Std.U32 21#usize) × Std.Usize × (Array
    Std.U8 32#usize)))
  := do
  if iter < 8#usize
  then
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) buf
        { «end» := 32#usize }
    let s1 ← lift (Array.to_slice state)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let buf1 := index_mut_back s2
    let buf2 ← Array.update buf1 32#usize 1#u8
    let s3 ← lift (Array.to_slice buf2)
    let s4 ← lift (Array.to_slice (Array.make 1#usize [ s3 ]))
    let block1 ← hostInto t s4 block
    let buf3 ← Array.update buf2 32#usize 2#u8
    let s5 ← lift (Array.to_slice buf3)
    let s6 ← lift (Array.to_slice (Array.make 1#usize [ s5 ]))
    let state1 ← hostInto t s6 state
    let (accepted1, accepted_len1, draws1, done1) ←
      aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries_loop0_loop0
        accepted accepted_len draws block1 0#usize
    if done1
    then pure (done (accepted1, accepted_len1, state1))
    else
      let iter1 ← lift (Std.Usize.wrapping_add iter 1#usize)
      pure (cont (accepted1, accepted_len1, draws1, buf3, block1, state1, iter1))
  else pure (done (accepted, accepted_len, state))

theorem exact_TranscriptF5_queries_loop0_body : ∀ t accepted accepted_len draws buf block state iter,
    TranscriptF5_queries_loop0_body t accepted accepted_len draws buf block state iter = Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries_loop0.body t accepted accepted_len draws buf block state iter := by
  intro t accepted accepted_len draws buf block state iter
  rfl

#print axioms exact_TranscriptF5_queries_loop0_body

def TranscriptF5_queries_loop0

  (t : SolanaDigest) (accepted : Array Std.U32 21#usize) (accepted_len : Std.Usize)
  (draws : Std.Usize) (buf : Array Std.U8 33#usize)
  (block : Array Std.U8 32#usize) (state : Array Std.U8 32#usize)
  (iter : Std.Usize) :
  Program ((Array Std.U32 21#usize) × Std.Usize × (Array Std.U8 32#usize))
  := do
  Program.iter
    (fun (accepted1, accepted_len1, draws1, buf1, block1, state1, iter1) =>
      TranscriptF5_queries_loop0_body
       t accepted1 accepted_len1 draws1 buf1 block1
      state1 iter1)
    (accepted, accepted_len, draws, buf, block, state, iter)

theorem exact_TranscriptF5_queries_loop0 : ∀ t accepted accepted_len draws buf block state iter,
    TranscriptF5_queries_loop0 t accepted accepted_len draws buf block state iter = Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries_loop0 t accepted accepted_len draws buf block state iter := by
  intro t accepted accepted_len draws buf block state iter
  rfl

#print axioms exact_TranscriptF5_queries_loop0

def TranscriptF5_queries

  (self : aspis_r1_cost_probe.f5w24_verify.TranscriptF5 SolanaDigest) (row : Std.U8)
  (payload : Slice Std.U8) :
  Program ((core.result.Result (Array Std.U32 21#usize)
    aspis_r1_cost_probe.verifier.Error) ×
    (aspis_r1_cost_probe.f5w24_verify.TranscriptF5 SolanaDigest))
  := do
  let self1 ←
    TranscriptF5_absorb
       self row payload
  let accepted := Array.repeat 21#usize 0#u32
  let buf := Array.repeat 33#usize 0#u8
  let block := Array.repeat 32#usize 0#u8
  let (accepted1, accepted_len, state) ←
    TranscriptF5_queries_loop0
       self1.hash accepted 0#usize 0#usize buf
      block self1.state 0#usize
  if accepted_len = aspis_r1_cost_probe.f5w24_format.QUERIES
  then pure (core.result.Result.Ok accepted1, { self1 with state })
  else
    pure (core.result.Result.Err aspis_r1_cost_probe.verifier.Error.Transcript,
      { self1 with state })

theorem exact_TranscriptF5_queries : ∀ self row payload,
    TranscriptF5_queries self row payload = Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.queries self row payload := by
  intro self row payload
  rfl

#print axioms exact_TranscriptF5_queries

def TranscriptF5_sample_affine_g_loop_body

  (t : SolanaDigest) (buf : Array Std.U8 35#usize) (b0 : Array Std.U8 32#usize)
  (b1 : Array Std.U8 32#usize)
  (out : Array aspis_core.field.decic.Decic 30#usize) (j : Std.Usize) :
  Program (ControlFlow ((Array Std.U8 35#usize) × (Array Std.U8 32#usize) ×
    (Array Std.U8 32#usize) × (Array aspis_core.field.decic.Decic 30#usize) ×
    Std.Usize) ((Array Std.U8 35#usize) × (Array aspis_core.field.decic.Decic
    30#usize)))
  := do
  if j < aspis_r1_cost_probe.f5w24_format.COLS
  then
    let i ← lift (UScalar.cast .U8 j)
    let buf1 ← Array.update buf 33#usize i
    let buf2 ← Array.update buf1 34#usize 0#u8
    let s ← lift (Array.to_slice buf2)
    let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
    let b01 ← hostInto t s1 b0
    let buf3 ← Array.update buf2 34#usize 1#u8
    let s2 ← lift (Array.to_slice buf3)
    let s3 ← lift (Array.to_slice (Array.make 1#usize [ s2 ]))
    let b11 ← hostInto t s3 b1
    let d ← aspis_core.field.decic.ordinary_sample_g b01 b11
    let a ← Array.update out j d
    let j1 ← lift (Std.Usize.wrapping_add j 1#usize)
    pure (cont (buf3, b01, b11, a, j1))
  else pure (done (buf, out))

theorem exact_TranscriptF5_sample_affine_g_loop_body : ∀ t buf b0 b1 out j,
    TranscriptF5_sample_affine_g_loop_body t buf b0 b1 out j = Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.sample_affine_g_loop.body t buf b0 b1 out j := by
  intro t buf b0 b1 out j
  rfl

#print axioms exact_TranscriptF5_sample_affine_g_loop_body

def TranscriptF5_sample_affine_g_loop

  (t : SolanaDigest) (buf : Array Std.U8 35#usize) (b0 : Array Std.U8 32#usize)
  (b1 : Array Std.U8 32#usize)
  (out : Array aspis_core.field.decic.Decic 30#usize) (j : Std.Usize) :
  Program ((Array Std.U8 35#usize) × (Array aspis_core.field.decic.Decic
    30#usize))
  := do
  Program.iter
    (fun (buf1, b01, b11, out1, j1) =>
      TranscriptF5_sample_affine_g_loop_body
       t buf1 b01 b11 out1 j1)
    (buf, b0, b1, out, j)

theorem exact_TranscriptF5_sample_affine_g_loop : ∀ t buf b0 b1 out j,
    TranscriptF5_sample_affine_g_loop t buf b0 b1 out j = Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.sample_affine_g_loop t buf b0 b1 out j := by
  intro t buf b0 b1 out j
  rfl

#print axioms exact_TranscriptF5_sample_affine_g_loop

def TranscriptF5_sample_affine_g

  (self : aspis_r1_cost_probe.f5w24_verify.TranscriptF5 SolanaDigest) (row : Std.U8)
  (payload : Slice Std.U8) :
  Program ((Array aspis_core.field.decic.Decic 30#usize) ×
    (aspis_r1_cost_probe.f5w24_verify.TranscriptF5 SolanaDigest))
  := do
  let self1 ←
    TranscriptF5_absorb
       self row payload
  let buf := Array.repeat 35#usize 0#u8
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) buf
      { «end» := 32#usize }
  let s1 ← lift (Array.to_slice self1.state)
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let buf1 := index_mut_back s2
  let a ← Array.update buf1 32#usize 1#u8
  let b0 := Array.repeat 32#usize 0#u8
  let b1 := Array.repeat 32#usize 0#u8
  let out := Array.repeat 30#usize aspis_core.field.decic.Decic.ZERO
  let a1 ← Array.update out 0#usize aspis_core.field.decic.Decic.ONE
  let (buf2, out1) ←
    TranscriptF5_sample_affine_g_loop
       self1.hash a b0 b1 a1 1#usize
  let buf3 ← Array.update buf2 32#usize 2#u8
  let s3 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) buf3
      { «end» := 33#usize }
  let s4 ← lift (Array.to_slice (Array.make 1#usize [ s3 ]))
  let a2 ← hostInto self1.hash s4 self1.state
  pure (out1, { self1 with state := a2 })

theorem exact_TranscriptF5_sample_affine_g : ∀ self row payload,
    TranscriptF5_sample_affine_g self row payload = Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.sample_affine_g self row payload := by
  intro self row payload
  rfl

#print axioms exact_TranscriptF5_sample_affine_g

def TranscriptF5_scalar_g

  (self : aspis_r1_cost_probe.f5w24_verify.TranscriptF5 SolanaDigest) (row : Std.U8)
  (payload : Slice Std.U8) (nonzero : Bool) :
  Program (aspis_core.field.decic.Decic ×
    (aspis_r1_cost_probe.f5w24_verify.TranscriptF5 SolanaDigest))
  := do
  let self1 ←
    TranscriptF5_absorb
       self row payload
  let buf := Array.repeat 34#usize 0#u8
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) buf
      { «end» := 32#usize }
  let s1 ← lift (Array.to_slice self1.state)
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let buf1 := index_mut_back s2
  let buf2 ← Array.update buf1 32#usize 1#u8
  let b0 := Array.repeat 32#usize 0#u8
  let b1 := Array.repeat 32#usize 0#u8
  let buf3 ← Array.update buf2 33#usize 0#u8
  let s3 ← lift (Array.to_slice buf3)
  let s4 ← lift (Array.to_slice (Array.make 1#usize [ s3 ]))
  let b01 ← hostInto self1.hash s4 b0
  let buf4 ← Array.update buf3 33#usize 1#u8
  let s5 ← lift (Array.to_slice buf4)
  let s6 ← lift (Array.to_slice (Array.make 1#usize [ s5 ]))
  let b11 ← hostInto self1.hash s6 b1
  let buf5 ← Array.update buf4 32#usize 2#u8
  let s7 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) buf5
      { «end» := 33#usize }
  let s8 ← lift (Array.to_slice (Array.make 1#usize [ s7 ]))
  let a ← hostInto self1.hash s8 self1.state
  if nonzero
  then
    let d ← aspis_core.field.decic.gamma_sample_g b01 b11
    pure (d, { self1 with state := a })
  else
    let d ← aspis_core.field.decic.ordinary_sample_g b01 b11
    pure (d, { self1 with state := a })

theorem exact_TranscriptF5_scalar_g : ∀ self row payload nonzero,
    TranscriptF5_scalar_g self row payload nonzero = Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.scalar_g self row payload nonzero := by
  intro self row payload nonzero
  rfl

#print axioms exact_TranscriptF5_scalar_g

def TranscriptF5_new

  (hash : SolanaDigest) (semantic_state : Array Std.U8 32#usize)
  (variant : aspis_r1_cost_probe.transport.Variant) :
  Program (aspis_r1_cost_probe.f5w24_verify.TranscriptF5 SolanaDigest)
  := do
  let domain ←
    lift (Array.to_slice
      (Array.make 33#usize [
        85#u8, 78#u8, 80#u8, 82#u8, 79#u8, 86#u8, 69#u8, 68#u8, 58#u8, 86#u8,
        50#u8, 58#u8, 70#u8, 53#u8, 71#u8, 58#u8, 80#u8, 82#u8, 73#u8, 86#u8,
        65#u8, 84#u8, 69#u8, 45#u8, 83#u8, 65#u8, 76#u8, 84#u8, 69#u8, 68#u8,
        58#u8, 80#u8, 51#u8
        ]))
  let i ← aspis_r1_cost_probe.transport.Variant.tag variant
  let s ← lift (Array.to_slice (Array.make 1#usize [ i ]))
  let s1 ← lift (Array.to_slice semantic_state)
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ domain, s, s1 ]))
  let a ← hostDigest hash s2
  pure { state := a, hash }

theorem exact_TranscriptF5_new : ∀ hash semantic_state variant,
    TranscriptF5_new hash semantic_state variant = Code.aspis_r1_cost_probe.f5w24_verify.TranscriptF5.new hash semantic_state variant := by
  intro hash semantic_state variant
  rfl

#print axioms exact_TranscriptF5_new

end
end V2.Refine.Explicit
