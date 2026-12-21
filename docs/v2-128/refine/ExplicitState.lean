import ExplicitPair

namespace V2.Refine.Explicit
open Aeneas Aeneas.Std AspisV2 Result ControlFlow Error
noncomputable section
set_option maxRecDepth 4096

set_option maxHeartbeats 1500000 in
def read_row

  (row : Std.U8) (sem_prefix : Slice Std.U8) («at» : Std.Usize) (hash : SolanaDigest)
  (state : Array Std.U8 32#usize) (running : aspis_core.field.quintic.Quintic)
  :
  Program (core.result.Result (Std.Usize × (Array Std.U8 32#usize) ×
    aspis_core.field.quintic.Quintic × aspis_core.field.quintic.Quintic)
    aspis_r1_cost_probe.verifier.Error)
  := do
  if row < 17#u8
  then
    let o ← aspis_r1_cost_probe.f5w24_format.row_shape_f5 row
    match o with
    | none =>
      pure (core.result.Result.Err aspis_r1_cost_probe.verifier.Error.Semantic)
    | some v =>
      let (_, size) := v
      let i ← lift (Std.Usize.wrapping_add «at» 5#usize)
      let «end» ← lift (Std.Usize.wrapping_add i size)
      let o1 ←
        core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U8) sem_prefix { start := «at», «end» }
      match o1 with
      | none =>
        pure (core.result.Result.Err aspis_r1_cost_probe.verifier.Error.Semantic)
      | some v1 =>
        let r ← aspis_r1_cost_probe.f5w24_format.parse_record_f5 row v1
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let hdr := Array.repeat 39#usize 0#u8
          let sbuf := Array.repeat 33#usize 0#u8
          let block := Array.repeat 32#usize 0#u8
          let (s, index_mut_back) ←
            core.array.Array.index_mut (core.ops.index.IndexMutSlice
              (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) hdr
              { «end» := 32#usize }
          let s1 ← lift (Array.to_slice state)
          let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
          let hdr1 := index_mut_back s2
          let hdr2 ← Array.update hdr1 32#usize 0#u8
          let (_, index_mut_back1) ← Array.index_mut_usize hdr2 33#usize
          let i1 ← lift (Std.U8.wrapping_add 160#u8 row)
          let (s3, index_mut_back2) ←
            core.array.Array.index_mut (core.ops.index.IndexMutSlice
              (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) sbuf
              { «end» := 32#usize }
          let (r1, try_from_back) ←
            core.array.TryFromMutArraySlice.try_from 32#usize s3
          let (absorbed_out, unwrap_back) ←
            core.result.Result.unwrap.mut core.fmt.DebugTryFromSliceError r1
          let absorbed_out1 ←
            (if size = 0#usize
            then
              do
              let hdr3 := index_mut_back1 i1
              let (s4, index_mut_back3) ←
                core.array.Array.index_mut (core.ops.index.IndexMutSlice
                  (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) hdr3
                  { start := 34#usize, «end» := 39#usize }
              let s5 ←
                core.slice.Slice.copy_from_slice core.marker.CopyU8 s4 v1
              let hdr4 := index_mut_back3 s5
              let s6 ← lift (Array.to_slice hdr4)
              let s7 ← lift (Array.to_slice (Array.make 1#usize [ s6 ]))
              hostInto hash s7 absorbed_out
            else
              do
              let hdr3 := index_mut_back1 i1
              let s4 ←
                core.array.Array.index (core.ops.index.IndexSlice
                  (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) hdr3
                  { «end» := 34#usize }
              let s5 ← lift (Array.to_slice (Array.make 2#usize [ s4, v1 ]))
              hostInto hash s5 absorbed_out)
          let r2 := unwrap_back absorbed_out1
          let s4 := try_from_back r2
          let sbuf1 := index_mut_back2 s4
          let sbuf2 ← Array.update sbuf1 32#usize 1#u8
          let s5 ← lift (Array.to_slice sbuf2)
          let s6 ← lift (Array.to_slice (Array.make 1#usize [ s5 ]))
          let block1 ← hostInto hash s6 block
          let sample ← aspis_core.field.quintic.ordinary_sample_f block1
          let sbuf3 ← Array.update sbuf2 32#usize 2#u8
          let s7 ← lift (Array.to_slice sbuf3)
          let s8 ← lift (Array.to_slice (Array.make 1#usize [ s7 ]))
          let state1 ← hostInto hash s8 state
          if row < 16#u8
          then pure (core.result.Result.Ok («end», state1, sample, running))
          else
            if row = 16#u8
            then
              let o2 ← aspis_core.field.quintic.Quintic.from_le_bytes val
              match o2 with
              | none =>
                pure (core.result.Result.Err
                  aspis_r1_cost_probe.verifier.Error.Semantic)
              | some v2 =>
                pure (core.result.Result.Ok («end», state1, sample, v2))
            else
              let r3 ←
                aspis_r1_cost_probe.f5w24_verify.wide_round_f5 val running
                  sample
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
              match cf1 with
              | core.ops.control_flow.ControlFlow.Continue val1 =>
                pure (core.result.Result.Ok («end», state1, sample, val1))
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  (Std.Usize × (Array Std.U8 32#usize) ×
                  aspis_core.field.quintic.Quintic ×
                  aspis_core.field.quintic.Quintic) (core.convert.FromSame
                  aspis_r1_cost_probe.verifier.Error) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (Std.Usize × (Array Std.U8 32#usize) ×
            aspis_core.field.quintic.Quintic ×
            aspis_core.field.quintic.Quintic) (core.convert.FromSame
            aspis_r1_cost_probe.verifier.Error) residual
  else
    let size ←
      lift (Std.Usize.wrapping_mul 27#usize
        aspis_r1_cost_probe.f5w24_format.F_BYTES)
    let i ← lift (Std.Usize.wrapping_add «at» 5#usize)
    let «end» ← lift (Std.Usize.wrapping_add i size)
    let o ←
      core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        sem_prefix { start := «at», «end» }
    match o with
    | none =>
      pure (core.result.Result.Err aspis_r1_cost_probe.verifier.Error.Semantic)
    | some v =>
      let r ← aspis_r1_cost_probe.f5w24_format.parse_record_f5 row v
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let hdr := Array.repeat 39#usize 0#u8
        let sbuf := Array.repeat 33#usize 0#u8
        let block := Array.repeat 32#usize 0#u8
        let (s, index_mut_back) ←
          core.array.Array.index_mut (core.ops.index.IndexMutSlice
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) hdr
            { «end» := 32#usize }
        let s1 ← lift (Array.to_slice state)
        let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
        let hdr1 := index_mut_back s2
        let hdr2 ← Array.update hdr1 32#usize 0#u8
        let (_, index_mut_back1) ← Array.index_mut_usize hdr2 33#usize
        let i1 ← lift (Std.U8.wrapping_add 160#u8 row)
        let (s3, index_mut_back2) ←
          core.array.Array.index_mut (core.ops.index.IndexMutSlice
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) sbuf
            { «end» := 32#usize }
        let (r1, try_from_back) ←
          core.array.TryFromMutArraySlice.try_from 32#usize s3
        let (absorbed_out, unwrap_back) ←
          core.result.Result.unwrap.mut core.fmt.DebugTryFromSliceError r1
        let absorbed_out1 ←
          (if size = 0#usize
          then
            do
            let hdr3 := index_mut_back1 i1
            let (s4, index_mut_back3) ←
              core.array.Array.index_mut (core.ops.index.IndexMutSlice
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) hdr3
                { start := 34#usize, «end» := 39#usize }
            let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s4 v
            let hdr4 := index_mut_back3 s5
            let s6 ← lift (Array.to_slice hdr4)
            let s7 ← lift (Array.to_slice (Array.make 1#usize [ s6 ]))
            hostInto hash s7 absorbed_out
          else
            do
            let hdr3 := index_mut_back1 i1
            let s4 ←
              core.array.Array.index (core.ops.index.IndexSlice
                (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) hdr3
                { «end» := 34#usize }
            let s5 ← lift (Array.to_slice (Array.make 2#usize [ s4, v ]))
            hostInto hash s5 absorbed_out)
        let r2 := unwrap_back absorbed_out1
        let s4 := try_from_back r2
        let sbuf1 := index_mut_back2 s4
        let sbuf2 ← Array.update sbuf1 32#usize 1#u8
        let s5 ← lift (Array.to_slice sbuf2)
        let s6 ← lift (Array.to_slice (Array.make 1#usize [ s5 ]))
        let block1 ← hostInto hash s6 block
        let sample ← aspis_core.field.quintic.ordinary_sample_f block1
        let sbuf3 ← Array.update sbuf2 32#usize 2#u8
        let s7 ← lift (Array.to_slice sbuf3)
        let s8 ← lift (Array.to_slice (Array.make 1#usize [ s7 ]))
        let state1 ← hostInto hash s8 state
        if row < 16#u8
        then pure (core.result.Result.Ok («end», state1, sample, running))
        else
          if row = 16#u8
          then
            let o1 ← aspis_core.field.quintic.Quintic.from_le_bytes val
            match o1 with
            | none =>
              pure (core.result.Result.Err
                aspis_r1_cost_probe.verifier.Error.Semantic)
            | some v1 =>
              pure (core.result.Result.Ok («end», state1, sample, v1))
          else
            let r3 ←
              aspis_r1_cost_probe.f5w24_verify.wide_round_f5 val running sample
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              pure (core.result.Result.Ok («end», state1, sample, val1))
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                (Std.Usize × (Array Std.U8 32#usize) ×
                aspis_core.field.quintic.Quintic ×
                aspis_core.field.quintic.Quintic) (core.convert.FromSame
                aspis_r1_cost_probe.verifier.Error) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Std.Usize × (Array Std.U8 32#usize) ×
          aspis_core.field.quintic.Quintic × aspis_core.field.quintic.Quintic)
          (core.convert.FromSame aspis_r1_cost_probe.verifier.Error) residual

theorem exact_read_row : ∀ row sem_prefix «at» hash state running,
    read_row row sem_prefix «at» hash state running = Code.aspis_r1_cost_probe.f5w24_verify.read_row row sem_prefix «at» hash state running := by
  intro row sem_prefix «at» hash state running
  rfl

#print axioms exact_read_row

def read_rows_loop_body

  (sem_prefix : Slice Std.U8) (hash : SolanaDigest) (iter : core.ops.range.Range Std.U8)
  (state : Array Std.U8 32#usize)
  (wide : Array aspis_core.field.quintic.Quintic 17#usize)
  (alpha : Array aspis_core.field.quintic.Quintic 10#usize)
  (running : aspis_core.field.quintic.Quintic) («at» : Std.Usize) :
  Program (ControlFlow ((core.ops.range.Range Std.U8) × (Array Std.U8 32#usize)
    × (Array aspis_core.field.quintic.Quintic 17#usize) × (Array
    aspis_core.field.quintic.Quintic 10#usize) ×
    aspis_core.field.quintic.Quintic × Std.Usize) ((Array Std.U8 32#usize) ×
    (Array aspis_core.field.quintic.Quintic 17#usize) × (Array
    aspis_core.field.quintic.Quintic 10#usize) ×
    aspis_core.field.quintic.Quintic × Std.Usize × (Option
    aspis_r1_cost_probe.verifier.Error)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU8 iter
  match o with
  | none => pure (done (state, wide, alpha, running, «at», none))
  | some row =>
    let r ←
      read_row
        row sem_prefix «at» hash state running
    match r with
    | core.result.Result.Ok t =>
      let («end», next, sample, sum) := t
      if 0#u8 <= row
      then
        if row <= 3#u8
        then
          let i ← lift (UScalar.cast .Usize row)
          let i1 ← lift (Std.Usize.wrapping_add 13#usize i)
          let a ← Array.update wide i1 sample
          pure (cont (iter1, next, a, alpha, sum, «end»))
        else
          match row with
          | 4#uscalar =>
            let a ← Array.update wide 12#usize sample
            pure (cont (iter1, next, a, alpha, sum, «end»))
          | _ =>
            if 5#u8 <= row
            then
              if row <= 16#u8
              then
                let i ← lift (Std.U8.wrapping_sub row 5#u8)
                let i1 ← lift (UScalar.cast .Usize i)
                let a ← Array.update wide i1 sample
                pure (cont (iter1, next, a, alpha, sum, «end»))
              else
                let i ← lift (Std.U8.wrapping_sub row 17#u8)
                let i1 ← lift (UScalar.cast .Usize i)
                let a ← Array.update alpha i1 sample
                pure (cont (iter1, next, wide, a, sum, «end»))
            else
              let i ← lift (Std.U8.wrapping_sub row 17#u8)
              let i1 ← lift (UScalar.cast .Usize i)
              let a ← Array.update alpha i1 sample
              pure (cont (iter1, next, wide, a, sum, «end»))
      else
        match row with
        | 4#uscalar =>
          let a ← Array.update wide 12#usize sample
          pure (cont (iter1, next, a, alpha, sum, «end»))
        | _ =>
          if 5#u8 <= row
          then
            if row <= 16#u8
            then
              let i ← lift (Std.U8.wrapping_sub row 5#u8)
              let i1 ← lift (UScalar.cast .Usize i)
              let a ← Array.update wide i1 sample
              pure (cont (iter1, next, a, alpha, sum, «end»))
            else
              let i ← lift (Std.U8.wrapping_sub row 17#u8)
              let i1 ← lift (UScalar.cast .Usize i)
              let a ← Array.update alpha i1 sample
              pure (cont (iter1, next, wide, a, sum, «end»))
          else
            let i ← lift (Std.U8.wrapping_sub row 17#u8)
            let i1 ← lift (UScalar.cast .Usize i)
            let a ← Array.update alpha i1 sample
            pure (cont (iter1, next, wide, a, sum, «end»))
    | core.result.Result.Err e =>
      pure (done (state, wide, alpha, running, «at», some e))

theorem exact_read_rows_loop_body : ∀ sem_prefix hash iter state wide alpha running «at»,
    read_rows_loop_body sem_prefix hash iter state wide alpha running «at» = Code.aspis_r1_cost_probe.f5w24_verify.read_rows_loop.body sem_prefix hash iter state wide alpha running «at» := by
  intro sem_prefix hash iter state wide alpha running «at»
  rfl

#print axioms exact_read_rows_loop_body

def read_rows_loop

  (iter : core.ops.range.Range Std.U8) (sem_prefix : Slice Std.U8) (hash : SolanaDigest)
  (state : Array Std.U8 32#usize)
  (wide : Array aspis_core.field.quintic.Quintic 17#usize)
  (alpha : Array aspis_core.field.quintic.Quintic 10#usize)
  (running : aspis_core.field.quintic.Quintic) («at» : Std.Usize) :
  Program ((Array Std.U8 32#usize) × (Array aspis_core.field.quintic.Quintic
    17#usize) × (Array aspis_core.field.quintic.Quintic 10#usize) ×
    aspis_core.field.quintic.Quintic × Std.Usize × (Option
    aspis_r1_cost_probe.verifier.Error))
  := do
  Program.iter
    (fun (iter1, state1, wide1, alpha1, running1, at1) =>
      read_rows_loop_body
       sem_prefix hash iter1 state1 wide1 alpha1
      running1 at1)
    (iter, state, wide, alpha, running, «at»)

theorem exact_read_rows_loop : ∀ iter sem_prefix hash state wide alpha running «at»,
    read_rows_loop iter sem_prefix hash state wide alpha running «at» = Code.aspis_r1_cost_probe.f5w24_verify.read_rows_loop iter sem_prefix hash state wide alpha running «at» := by
  intro iter sem_prefix hash state wide alpha running «at»
  rfl

#print axioms exact_read_rows_loop

def read_rows

  (sem_prefix : Slice Std.U8) (hash : SolanaDigest) (state : Array Std.U8 32#usize)
  (wide : Array aspis_core.field.quintic.Quintic 17#usize)
  (alpha : Array aspis_core.field.quintic.Quintic 10#usize) :
  Program ((core.result.Result (Std.Usize × (Array Std.U8 32#usize) ×
    aspis_core.field.quintic.Quintic) aspis_r1_cost_probe.verifier.Error) ×
    (Array aspis_core.field.quintic.Quintic 17#usize) × (Array
    aspis_core.field.quintic.Quintic 10#usize))
  := do
  let (state1, wide1, alpha1, running, «at», failure) ←
    read_rows_loop
       { start := 0#u8, «end» := 27#u8 }
      sem_prefix hash state wide alpha aspis_core.field.quintic.Quintic.ZERO
      32#usize
  match failure with
  | none => pure (core.result.Result.Ok («at», state1, running), wide1, alpha1)
  | some e => pure (core.result.Result.Err e, wide1, alpha1)

theorem exact_read_rows : ∀ sem_prefix hash state wide alpha,
    read_rows sem_prefix hash state wide alpha = Code.aspis_r1_cost_probe.f5w24_verify.read_rows sem_prefix hash state wide alpha := by
  intro sem_prefix hash state wide alpha
  rfl

#print axioms exact_read_rows

set_option maxHeartbeats 1500000 in
def read_state_f5_with_slices

  («public» :
  aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
  (slices : Option aspis_r1_cost_probe.f5w24_verify.CanonicalPublicSlices)
  (sem_prefix : Slice Std.U8) (hash : SolanaDigest) :
  Program (core.result.Result ((Array aspis_core.field.quintic.Quintic 10#usize)
    × (alloc.vec.Vec aspis_core.field.quintic.Quintic) × (Array Std.U8
    32#usize)) aspis_r1_cost_probe.verifier.Error)
  := do
  let i := Slice.len sem_prefix
  let i1 ← aspis_r1_cost_probe.f5w24_format.SEMANTIC_PREFIX_BYTES
  if i != i1
  then pure (core.result.Result.Err aspis_r1_cost_probe.verifier.Error.Semantic)
  else
    let root ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) sem_prefix
        { «end» := 32#usize }
    match slices with
    | none =>
      let r ←
        aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24.encode_public_bytes
          «public»
      let r1 ←
        core.result.Result.map_err
          (aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError
          sha) r ()
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s ← lift (Array.to_slice (Array.make 1#usize [ 0#u8 ]))
        let i2 := alloc.vec.Vec.len val
        let i3 ← lift (UScalar.cast .U32 i2)
        let a ← lift (core.num.U32.to_le_bytes i3)
        let s1 ← lift (Array.to_slice a)
        let s2 := alloc.vec.Vec.deref val
        let s3 ←
          lift (Array.to_slice
            (Array.make 6#usize [
              aspis_r1_cost_probe.r1_wire.DOMAIN,
              aspis_r1_cost_probe.f5w24_format.DOMAIN_TAG, s, s1, s2, root
              ]))
        let state ← hostDigest hash s3
        let wide := Array.repeat 17#usize aspis_core.field.quintic.Quintic.ZERO
        let alpha :=
          Array.repeat 10#usize aspis_core.field.quintic.Quintic.ZERO
        let (r2, wide1, alpha1) ←
          read_rows
             sem_prefix hash state wide alpha
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let («at», state1, running) := val1
          let tail ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
              sem_prefix { start := «at» }
          let r3 ←
            aspis_r1_cost_probe.f5w24_format.parse_record_f5 27#u8 tail
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let i4 ←
              lift (Std.Usize.wrapping_mul 4#usize
                aspis_r1_cost_probe.f5w24_format.COLS)
            let r4 ← aspis_r1_cost_probe.f5w24_verify.decode_f_slice val2 i4
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r4
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let i5 ←
                lift (Std.Usize.wrapping_mul 3#usize
                  aspis_r1_cost_probe.f5w24_format.COLS)
              let s4 ←
                alloc.vec.Vec.index
                  (core.slice.index.SliceIndexRangeToUsizeSlice
                  aspis_core.field.quintic.Quintic) val3 { «end» := i5 }
              let (s5, _) ← core.slice.Slice.as_chunks 30#usize s4
              let r5 ← core.array.TryFromSharedArraySlice.try_from 3#usize s5
              let r6 ←
                core.result.Result.map_err
                  (aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError
                  sha) r5 ()
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r6
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue val4 =>
                let r7 ←
                  aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24
                    «public» val4 alpha1 wide1
                let r8 ←
                  core.result.Result.map_err
                    (aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices.closure_2.Insts.CoreOpsFunctionFnOnceTupleTupleError
                    sha) r7 ()
                let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r8
                match cf5 with
                | core.ops.control_flow.ControlFlow.Continue val5 =>
                  let i6 ←
                    lift (Std.Usize.wrapping_mul 3#usize
                      aspis_r1_cost_probe.f5w24_format.COLS)
                  let i7 ← lift (Std.Usize.wrapping_add i6 29#usize)
                  let mask ←
                    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                      aspis_core.field.quintic.Quintic) val3 i7
                  let q ← Array.index_usize wide1 11#usize
                  let q1 ← aspis_core.field.quintic.Quintic.mul q val5
                  let q2 ← aspis_core.field.quintic.Quintic.add mask q1
                  let b ←
                    core.cmp.PartialEq.ne.trait_default
                      aspis_core.field.quintic.Quintic.Insts.CoreCmpPartialEqQuintic
                      running q2
                  if b
                  then
                    pure (core.result.Result.Err
                      aspis_r1_cost_probe.verifier.Error.Semantic)
                  else pure (core.result.Result.Ok (alpha1, val3, state1))
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    ((Array aspis_core.field.quintic.Quintic 10#usize) ×
                    (alloc.vec.Vec aspis_core.field.quintic.Quintic) × (Array
                    Std.U8 32#usize)) (core.convert.FromSame
                    aspis_r1_cost_probe.verifier.Error) residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  ((Array aspis_core.field.quintic.Quintic 10#usize) ×
                  (alloc.vec.Vec aspis_core.field.quintic.Quintic) × (Array
                  Std.U8 32#usize)) (core.convert.FromSame
                  aspis_r1_cost_probe.verifier.Error) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                ((Array aspis_core.field.quintic.Quintic 10#usize) ×
                (alloc.vec.Vec aspis_core.field.quintic.Quintic) × (Array
                Std.U8 32#usize)) (core.convert.FromSame
                aspis_r1_cost_probe.verifier.Error) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              ((Array aspis_core.field.quintic.Quintic 10#usize) ×
              (alloc.vec.Vec aspis_core.field.quintic.Quintic) × (Array Std.U8
              32#usize)) (core.convert.FromSame
              aspis_r1_cost_probe.verifier.Error) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            ((Array aspis_core.field.quintic.Quintic 10#usize) ×
            (alloc.vec.Vec aspis_core.field.quintic.Quintic) × (Array Std.U8
            32#usize)) (core.convert.FromSame
            aspis_r1_cost_probe.verifier.Error) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          ((Array aspis_core.field.quintic.Quintic 10#usize) × (alloc.vec.Vec
          aspis_core.field.quintic.Quintic) × (Array Std.U8 32#usize))
          (core.convert.FromSame aspis_r1_cost_probe.verifier.Error) residual
    | some cps =>
      let i2 := Slice.len cps.pay_bytes
      let i3 ← lift (Std.Usize.wrapping_add 8#usize i2)
      let i4 ← lift (Std.Usize.wrapping_add i3 1#usize)
      let i5 ← lift (Std.Usize.wrapping_add i4 8#usize)
      let i6 ← lift (Std.Usize.wrapping_add i5 8#usize)
      let i7 := Slice.len cps.live_tree_bytes
      let i8 ← lift (Std.Usize.wrapping_add i6 i7)
      let i9 := Slice.len cps.afterstate_bytes
      let i10 ← lift (Std.Usize.wrapping_add i8 i9)
      let total_len ← lift (UScalar.cast .U32 i10)
      let hdr := Array.repeat 96#usize 0#u8
      let i11 := Slice.len aspis_r1_cost_probe.r1_wire.DOMAIN
      let i12 ← lift (Std.Usize.wrapping_add 0#usize i11)
      let (s, index_mut_back) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) hdr
          { start := 0#usize, «end» := i12 }
      let s1 ←
        core.slice.Slice.copy_from_slice core.marker.CopyU8 s
          aspis_r1_cost_probe.r1_wire.DOMAIN
      let i13 := Slice.len aspis_r1_cost_probe.r1_wire.DOMAIN
      let hlen ← lift (Std.Usize.wrapping_add 0#usize i13)
      let hdr1 := index_mut_back s1
      let i14 := Slice.len aspis_r1_cost_probe.f5w24_format.DOMAIN_TAG
      let i15 ← lift (Std.Usize.wrapping_add hlen i14)
      let (s2, index_mut_back1) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) hdr1
          { start := hlen, «end» := i15 }
      let s3 ←
        core.slice.Slice.copy_from_slice core.marker.CopyU8 s2
          aspis_r1_cost_probe.f5w24_format.DOMAIN_TAG
      let i16 := Slice.len aspis_r1_cost_probe.f5w24_format.DOMAIN_TAG
      let hlen1 ← lift (Std.Usize.wrapping_add hlen i16)
      let hdr2 := index_mut_back1 s3
      let hdr3 ← Array.update hdr2 hlen1 0#u8
      let hlen2 ← lift (Std.Usize.wrapping_add hlen1 1#usize)
      let i17 ← lift (Std.Usize.wrapping_add hlen2 4#usize)
      let (s4, index_mut_back2) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) hdr3
          { start := hlen2, «end» := i17 }
      let a ← lift (core.num.U32.to_le_bytes total_len)
      let s5 ← lift (Array.to_slice a)
      let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s4 s5
      let hlen3 ← lift (Std.Usize.wrapping_add hlen2 4#usize)
      let hdr4 := index_mut_back2 s6
      let i18 ← lift (Std.Usize.wrapping_add hlen3 8#usize)
      let (s7, index_mut_back3) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) hdr4
          { start := hlen3, «end» := i18 }
      let s8 ←
        lift (Array.to_slice
          (Array.make 8#usize [
            65#u8, 83#u8, 70#u8, 50#u8, 52#u8, 86#u8, 48#u8, 49#u8
            ]))
      let s9 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s7 s8
      let hlen4 ← lift (Std.Usize.wrapping_add hlen3 8#usize)
      let «meta» := Array.repeat 17#usize 0#u8
      let meta1 ←
        Array.update «meta» 0#usize «public».transition.output_lane
      let (s10, index_mut_back4) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) meta1
          { start := 1#usize, «end» := 9#usize }
      let a1 ←
        lift (core.num.U64.to_le_bytes
          «public».transition.checkpoint_sequence)
      let s11 ← lift (Array.to_slice a1)
      let s12 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s10 s11
      let meta2 := index_mut_back4 s12
      let (s13, index_mut_back5) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) meta2
          { start := 9#usize, «end» := 17#usize }
      let a2 ←
        lift (core.num.U64.to_le_bytes
          «public».transition.live_snapshot.sequence)
      let s14 ← lift (Array.to_slice a2)
      let s15 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s13 s14
      let hdr5 := index_mut_back3 s9
      let s16 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) hdr5
          { «end» := hlen4 }
      let meta3 := index_mut_back5 s15
      let s17 ← lift (Array.to_slice meta3)
      let s18 ←
        lift (Array.to_slice
          (Array.make 6#usize [
            s16, cps.pay_bytes, s17, cps.live_tree_bytes, cps.afterstate_bytes,
            root
            ]))
      let state ← hostDigest hash s18
      let wide := Array.repeat 17#usize aspis_core.field.quintic.Quintic.ZERO
      let alpha := Array.repeat 10#usize aspis_core.field.quintic.Quintic.ZERO
      let (r, wide1, alpha1) ←
        read_rows
          sem_prefix hash state wide alpha
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let («at», state1, running) := val
        let tail ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) sem_prefix
            { start := «at» }
        let r1 ← aspis_r1_cost_probe.f5w24_format.parse_record_f5 27#u8 tail
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let i19 ←
            lift (Std.Usize.wrapping_mul 4#usize
              aspis_r1_cost_probe.f5w24_format.COLS)
          let r2 ← aspis_r1_cost_probe.f5w24_verify.decode_f_slice val1 i19
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let i20 ←
              lift (Std.Usize.wrapping_mul 3#usize
                aspis_r1_cost_probe.f5w24_format.COLS)
            let s19 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
                aspis_core.field.quintic.Quintic) val2 { «end» := i20 }
            let (s20, _) ← core.slice.Slice.as_chunks 30#usize s19
            let r3 ← core.array.TryFromSharedArraySlice.try_from 3#usize s20
            let r4 ←
              core.result.Result.map_err
                (aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError
                sha) r3 ()
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r4
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let r5 ←
                aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24
                  «public» val3 alpha1 wide1
              let r6 ←
                core.result.Result.map_err
                  (aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices.closure_2.Insts.CoreOpsFunctionFnOnceTupleTupleError
                  sha) r5 ()
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r6
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue val4 =>
                let i21 ←
                  lift (Std.Usize.wrapping_mul 3#usize
                    aspis_r1_cost_probe.f5w24_format.COLS)
                let i22 ← lift (Std.Usize.wrapping_add i21 29#usize)
                let mask ←
                  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                    aspis_core.field.quintic.Quintic) val2 i22
                let q ← Array.index_usize wide1 11#usize
                let q1 ← aspis_core.field.quintic.Quintic.mul q val4
                let q2 ← aspis_core.field.quintic.Quintic.add mask q1
                let b ←
                  core.cmp.PartialEq.ne.trait_default
                    aspis_core.field.quintic.Quintic.Insts.CoreCmpPartialEqQuintic
                    running q2
                if b
                then
                  pure (core.result.Result.Err
                    aspis_r1_cost_probe.verifier.Error.Semantic)
                else pure (core.result.Result.Ok (alpha1, val2, state1))
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  ((Array aspis_core.field.quintic.Quintic 10#usize) ×
                  (alloc.vec.Vec aspis_core.field.quintic.Quintic) × (Array
                  Std.U8 32#usize)) (core.convert.FromSame
                  aspis_r1_cost_probe.verifier.Error) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                ((Array aspis_core.field.quintic.Quintic 10#usize) ×
                (alloc.vec.Vec aspis_core.field.quintic.Quintic) × (Array
                Std.U8 32#usize)) (core.convert.FromSame
                aspis_r1_cost_probe.verifier.Error) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              ((Array aspis_core.field.quintic.Quintic 10#usize) ×
              (alloc.vec.Vec aspis_core.field.quintic.Quintic) × (Array Std.U8
              32#usize)) (core.convert.FromSame
              aspis_r1_cost_probe.verifier.Error) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            ((Array aspis_core.field.quintic.Quintic 10#usize) ×
            (alloc.vec.Vec aspis_core.field.quintic.Quintic) × (Array Std.U8
            32#usize)) (core.convert.FromSame
            aspis_r1_cost_probe.verifier.Error) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          ((Array aspis_core.field.quintic.Quintic 10#usize) × (alloc.vec.Vec
          aspis_core.field.quintic.Quintic) × (Array Std.U8 32#usize))
          (core.convert.FromSame aspis_r1_cost_probe.verifier.Error) residual

theorem exact_read_state_f5_with_slices : ∀ «public» slices sem_prefix hash,
    read_state_f5_with_slices «public» slices sem_prefix hash = Code.aspis_r1_cost_probe.f5w24_verify.read_state_f5_with_slices «public» slices sem_prefix hash := by
  intro «public» slices sem_prefix hash
  rfl

#print axioms exact_read_state_f5_with_slices

end
end V2.Refine.Explicit
