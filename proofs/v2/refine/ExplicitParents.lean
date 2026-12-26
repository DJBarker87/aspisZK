import ExplicitRounds

namespace V2.Refine.Explicit
open Aeneas Aeneas.Std AspisV2 Result ControlFlow Error
noncomputable section
set_option maxRecDepth 4096

def batch_leaf_into_f5

  (hash : SolanaDigest) (tree : Std.Usize) (q : Slice Std.U8)
  (out : Array Std.U8 32#usize) :
  Program (Array Std.U8 32#usize)
  := do
  match tree.val with
  | 0 =>
    let s ←
      lift (Array.to_slice
        (Array.make 2#usize [ 16#u8, aspis_core.r0.merkle.C1_TAG ]))
    let i ← aspis_r1_cost_probe.f5w24_format.C1_LEAF_BYTES
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) q
        { «end» := i }
    let i1 ← aspis_r1_cost_probe.f5w24_format.C2_LEAF_BYTES
    let i2 ← lift (Std.Usize.wrapping_add i i1)
    let i3 ← lift (Std.Usize.wrapping_add i i1)
    let i4 ← lift (Std.Usize.wrapping_add i3 32#usize)
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) q { start := i2, «end» := i4 }
    let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
    hostInto hash s3 out
  | 1 =>
    let s ←
      lift (Array.to_slice
        (Array.make 2#usize [ 16#u8, aspis_core.r0.merkle.C2_TAG ]))
    let i ← aspis_r1_cost_probe.f5w24_format.C1_LEAF_BYTES
    let i1 ← aspis_r1_cost_probe.f5w24_format.C2_LEAF_BYTES
    let i2 ← lift (Std.Usize.wrapping_add i i1)
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) q { start := i, «end» := i2 }
    let i3 ← lift (Std.Usize.wrapping_add i i1)
    let i4 ← lift (Std.Usize.wrapping_add i3 32#usize)
    let i5 ← lift (Std.Usize.wrapping_add i i1)
    let i6 ← lift (Std.Usize.wrapping_add i5 64#usize)
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) q { start := i4, «end» := i6 }
    let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
    hostInto hash s3 out
  | _ =>
    let s ← lift (Array.to_slice (Array.make 2#usize [ 16#u8, 114#u8 ]))
    let i ← aspis_r1_cost_probe.f5w24_one_tx.batch_leaf_into_f5.FOLD_OFF
    let i1 ← aspis_r1_cost_probe.f5w24_format.FOLDED_LEAF_BYTES
    let i2 ← lift (Std.Usize.wrapping_add i i1)
    let i3 ← lift (Std.Usize.wrapping_add i2 32#usize)
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) q { start := i, «end» := i3 }
    let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
    hostInto hash s2 out

theorem exact_batch_leaf_into_f5 : ∀ hash tree q out,
    batch_leaf_into_f5 hash tree q out = Code.aspis_r1_cost_probe.f5w24_one_tx.batch_leaf_into_f5 hash tree q out := by
  intro hash tree q out
  rfl

#print axioms exact_batch_leaf_into_f5

def parent_level_loop_body

  (hash : SolanaDigest) (n : Std.Usize) (nodes_len : Std.Usize)
  (src : Array aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize)
  (nodes : Slice Std.U8) (ix : Array Std.U32 21#usize) («at» : Std.Usize)
  (sib_buf : aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode)
  (dst : Array aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize)
  (i : Std.Usize) (w : Std.Usize) :
  Program (ControlFlow ((Array Std.U32 21#usize) × Std.Usize ×
    aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode × (Array
    aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize) × Std.Usize ×
    Std.Usize) ((Array Std.U32 21#usize) × Std.Usize ×
    aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode × (Array
    aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize) × Std.Usize ×
    Std.Usize))
  := do
  if i < n
  then
    let cur ← Array.index_usize ix i
    let parent ← lift (Std.U32.wrapping_shr cur 1#u32)
    let (pn, index_mut_back) ← Array.index_mut_usize dst w
    let (out, digest_mut_back) ←
      aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode.digest_mut pn
    let i1 ← lift (Std.Usize.wrapping_add i 1#usize)
    if i1 < n
    then
      let i2 ← lift (Std.Usize.wrapping_add i 1#usize)
      let i3 ← Array.index_usize ix i2
      let i4 ← lift (Std.U32.wrapping_shr i3 1#u32)
      if i4 = parent
      then
        let pn1 ← Array.index_usize src i
        let s ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) pn1
            { start := 6#usize, «end» := 40#usize }
        let i5 ← lift (Std.Usize.wrapping_add i 1#usize)
        let pn2 ← Array.index_usize src i5
        let s1 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) pn2
            { start := 8#usize, «end» := 40#usize }
        let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
        let out1 ← hostInto hash s2 out
        let a ← Array.update ix w parent
        let w1 ← lift (Std.Usize.wrapping_add w 1#usize)
        let i6 ← lift (Std.Usize.wrapping_add i 2#usize)
        let pn3 := digest_mut_back out1
        let a1 := index_mut_back pn3
        pure (cont (a, «at», sib_buf, a1, i6, w1))
      else
        let next_at ← lift (Std.Usize.wrapping_add «at» 32#usize)
        if next_at > nodes_len
        then
          let pn1 := digest_mut_back out
          let a := index_mut_back pn1
          pure (done (ix, «at», sib_buf, a, i, w))
        else
          let sib ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) nodes
              { start := «at», «end» := next_at }
          let i5 ← lift (cur &&& 1#u32)
          let (sib_buf1, out1) ←
            (if i5 = 0#u32
            then
              do
              let pn1 ← Array.index_usize src i
              let s ←
                core.array.Array.index (core.ops.index.IndexSlice
                  (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) pn1
                  { start := 6#usize, «end» := 40#usize }
              let s1 ← lift (Array.to_slice (Array.make 2#usize [ s, sib ]))
              let out2 ← hostInto hash s1 out
              pure (sib_buf, out2)
            else
              do
              let (s, index_mut_back1) ←
                core.array.Array.index_mut (core.ops.index.IndexMutSlice
                  (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) sib_buf
                  { start := 8#usize, «end» := 40#usize }
              let s1 ←
                core.slice.Slice.copy_from_slice core.marker.CopyU8 s sib
              let a := index_mut_back1 s1
              let s2 ←
                core.array.Array.index (core.ops.index.IndexSlice
                  (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) a
                  { start := 6#usize, «end» := 40#usize }
              let pn1 ← Array.index_usize src i
              let s3 ←
                core.array.Array.index (core.ops.index.IndexSlice
                  (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) pn1
                  { start := 8#usize, «end» := 40#usize }
              let s4 ← lift (Array.to_slice (Array.make 2#usize [ s2, s3 ]))
              let out2 ← hostInto hash s4 out
              pure (a, out2))
          let a ← Array.update ix w parent
          let w1 ← lift (Std.Usize.wrapping_add w 1#usize)
          let i6 ← lift (Std.Usize.wrapping_add i 1#usize)
          let pn1 := digest_mut_back out1
          let a1 := index_mut_back pn1
          pure (cont (a, next_at, sib_buf1, a1, i6, w1))
    else
      let next_at ← lift (Std.Usize.wrapping_add «at» 32#usize)
      if next_at > nodes_len
      then
        let pn1 := digest_mut_back out
        let a := index_mut_back pn1
        pure (done (ix, «at», sib_buf, a, i, w))
      else
        let sib ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) nodes
            { start := «at», «end» := next_at }
        let i2 ← lift (cur &&& 1#u32)
        let (sib_buf1, out1) ←
          (if i2 = 0#u32
          then
            do
            let pn1 ← Array.index_usize src i
            let s ←
              core.array.Array.index (core.ops.index.IndexSlice
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) pn1
                { start := 6#usize, «end» := 40#usize }
            let s1 ← lift (Array.to_slice (Array.make 2#usize [ s, sib ]))
            let out2 ← hostInto hash s1 out
            pure (sib_buf, out2)
          else
            do
            let (s, index_mut_back1) ←
              core.array.Array.index_mut (core.ops.index.IndexMutSlice
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) sib_buf
                { start := 8#usize, «end» := 40#usize }
            let s1 ←
              core.slice.Slice.copy_from_slice core.marker.CopyU8 s sib
            let a := index_mut_back1 s1
            let s2 ←
              core.array.Array.index (core.ops.index.IndexSlice
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) a
                { start := 6#usize, «end» := 40#usize }
            let pn1 ← Array.index_usize src i
            let s3 ←
              core.array.Array.index (core.ops.index.IndexSlice
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) pn1
                { start := 8#usize, «end» := 40#usize }
            let s4 ← lift (Array.to_slice (Array.make 2#usize [ s2, s3 ]))
            let out2 ← hostInto hash s4 out
            pure (a, out2))
        let a ← Array.update ix w parent
        let w1 ← lift (Std.Usize.wrapping_add w 1#usize)
        let i3 ← lift (Std.Usize.wrapping_add i 1#usize)
        let pn1 := digest_mut_back out1
        let a1 := index_mut_back pn1
        pure (cont (a, next_at, sib_buf1, a1, i3, w1))
  else pure (done (ix, «at», sib_buf, dst, i, w))

theorem exact_parent_level_loop_body : ∀ hash n nodes_len src nodes ix «at» sib_buf dst i w,
    parent_level_loop_body hash n nodes_len src nodes ix «at» sib_buf dst i w = Code.aspis_r1_cost_probe.f5w24_one_tx.parent_level_loop.body hash n nodes_len src nodes ix «at» sib_buf dst i w := by
  intro hash n nodes_len src nodes ix «at» sib_buf dst i w
  rfl

#print axioms exact_parent_level_loop_body

def parent_level_loop

  (hash : SolanaDigest) (ix : Array Std.U32 21#usize) (n : Std.Usize) («at» : Std.Usize)
  (sib_buf : aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode)
  (nodes_len : Std.Usize)
  (src : Array aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize)
  (dst : Array aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize)
  (nodes : Slice Std.U8) (i : Std.Usize) (w : Std.Usize) :
  Program ((Array Std.U32 21#usize) × Std.Usize ×
    aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode × (Array
    aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize) × Std.Usize ×
    Std.Usize)
  := do
  Program.iter
    (fun (ix1, at1, sib_buf1, dst1, i1, w1) =>
      parent_level_loop_body
       hash n nodes_len src nodes ix1 at1 sib_buf1
      dst1 i1 w1)
    (ix, «at», sib_buf, dst, i, w)

theorem exact_parent_level_loop : ∀ hash ix n «at» sib_buf nodes_len src dst nodes i w,
    parent_level_loop hash ix n «at» sib_buf nodes_len src dst nodes i w = Code.aspis_r1_cost_probe.f5w24_one_tx.parent_level_loop hash ix n «at» sib_buf nodes_len src dst nodes i w := by
  intro hash ix n «at» sib_buf nodes_len src dst nodes i w
  rfl

#print axioms exact_parent_level_loop

def parent_level

  (hash : SolanaDigest) (ix : Array Std.U32 21#usize) (n : Std.Usize) («at» : Std.Usize)
  (sib_buf : aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode)
  (nodes_len : Std.Usize)
  (src : Array aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize)
  (dst : Array aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize)
  (nodes : Slice Std.U8) :
  Program ((Option (Std.Usize × Std.Usize)) × (Array Std.U32 21#usize) ×
    aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode × (Array
    aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize))
  := do
  let (ix1, at1, sib_buf1, dst1, i, w) ←
    parent_level_loop
       hash ix n «at» sib_buf nodes_len src dst
      nodes 0#usize 0#usize
  if i = n
  then pure (some (w, at1), ix1, sib_buf1, dst1)
  else pure (none, ix1, sib_buf1, dst1)

theorem exact_parent_level : ∀ hash ix n «at» sib_buf nodes_len src dst nodes,
    parent_level hash ix n «at» sib_buf nodes_len src dst nodes = Code.aspis_r1_cost_probe.f5w24_one_tx.parent_level hash ix n «at» sib_buf nodes_len src dst nodes := by
  intro hash ix n «at» sib_buf nodes_len src dst nodes
  rfl

#print axioms exact_parent_level

def verify_parents_prefixed_f5_loop_body

  (hash : SolanaDigest) (nodes : Slice Std.U8) (nodes_len : Std.Usize)
  (ix : Array Std.U32 21#usize)
  (buf_a : Array aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize)
  (n : Std.Usize)
  (buf_b : Array aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize)
  (sib_buf : aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode)
  («at» : Std.Usize) (level : Std.Usize) :
  Program (ControlFlow ((Array Std.U32 21#usize) × (Array
    aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize) × Std.Usize ×
    (Array aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize) ×
    aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode × Std.Usize × Std.Usize)
    ((Array Std.U32 21#usize) × (Array
    aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize) × Std.Usize ×
    (Array aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize) × Std.Usize
    × Std.Usize))
  := do
  if level < aspis_r1_cost_probe.f5w24_format.TREE_LEVELS
  then
    let i ← lift (level &&& 1#usize)
    let (ix1, buf_a1, buf_b1, sib_buf1, step) ←
      (if i = 0#usize
      then
        do
        let (step1, ix2, sib_buf2, buf_b2) ←
          parent_level
             hash ix n «at» sib_buf nodes_len
            buf_a buf_b nodes
        pure (ix2, buf_a, buf_b2, sib_buf2, step1)
      else
        do
        let (step1, ix2, sib_buf2, buf_a2) ←
          parent_level
             hash ix n «at» sib_buf nodes_len
            buf_b buf_a nodes
        pure (ix2, buf_a2, buf_b, sib_buf2, step1))
    match step with
    | none => pure (done (ix1, buf_a1, n, buf_b1, «at», level))
    | some p =>
      let (w, «end») := p
      let level1 ← lift (Std.Usize.wrapping_add level 1#usize)
      pure (cont (ix1, buf_a1, w, buf_b1, sib_buf1, «end», level1))
  else pure (done (ix, buf_a, n, buf_b, «at», level))

theorem exact_verify_parents_prefixed_f5_loop_body : ∀ hash nodes nodes_len ix buf_a n buf_b sib_buf «at» level,
    verify_parents_prefixed_f5_loop_body hash nodes nodes_len ix buf_a n buf_b sib_buf «at» level = Code.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_prefixed_f5_loop.body hash nodes nodes_len ix buf_a n buf_b sib_buf «at» level := by
  intro hash nodes nodes_len ix buf_a n buf_b sib_buf «at» level
  rfl

#print axioms exact_verify_parents_prefixed_f5_loop_body

def verify_parents_prefixed_f5_loop

  (hash : SolanaDigest) (ix : Array Std.U32 21#usize)
  (buf_a : Array aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize)
  (n : Std.Usize) (nodes : Slice Std.U8)
  (buf_b : Array aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize)
  (sib_buf : aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode)
  («at» : Std.Usize) (nodes_len : Std.Usize) (level : Std.Usize) :
  Program ((Array Std.U32 21#usize) × (Array
    aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize) × Std.Usize ×
    (Array aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize) × Std.Usize
    × Std.Usize)
  := do
  Program.iter
    (fun (ix1, buf_a1, n1, buf_b1, sib_buf1, at1, level1) =>
      verify_parents_prefixed_f5_loop_body
       hash nodes nodes_len ix1 buf_a1 n1 buf_b1
      sib_buf1 at1 level1)
    (ix, buf_a, n, buf_b, sib_buf, «at», level)

theorem exact_verify_parents_prefixed_f5_loop : ∀ hash ix buf_a n nodes buf_b sib_buf «at» nodes_len level,
    verify_parents_prefixed_f5_loop hash ix buf_a n nodes buf_b sib_buf «at» nodes_len level = Code.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_prefixed_f5_loop hash ix buf_a n nodes buf_b sib_buf «at» nodes_len level := by
  intro hash ix buf_a n nodes buf_b sib_buf «at» nodes_len level
  rfl

#print axioms exact_verify_parents_prefixed_f5_loop

def verify_parents_prefixed_f5

  (hash : SolanaDigest) (root : Array Std.U8 32#usize) (ix : Array Std.U32 21#usize)
  (buf_a : Array aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize)
  (n : Std.Usize) (nodes : Slice Std.U8) :
  Program ((core.result.Result Unit aspis_r1_cost_probe.verifier.Error) ×
    (Array Std.U32 21#usize) × (Array
    aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize))
  := do
  if n = 0#usize
  then
    pure (core.result.Result.Err aspis_r1_cost_probe.verifier.Error.Parse, ix,
      buf_a)
  else
    if n > aspis_r1_cost_probe.f5w24_format.QUERIES
    then
      pure (core.result.Result.Err aspis_r1_cost_probe.verifier.Error.Parse, ix,
        buf_a)
    else
      let i ← lift (Std.Usize.wrapping_sub n 1#usize)
      let i1 ← Array.index_usize ix i
      let i2 ←
        lift (UScalar.cast .U32 aspis_r1_cost_probe.f5w24_format.TREE_LEVELS)
      let i3 ← lift (Std.U32.wrapping_shl 1#u32 i2)
      if i1 >= i3
      then
        pure (core.result.Result.Err aspis_r1_cost_probe.verifier.Error.Parse,
          ix, buf_a)
      else
        let r ← aspis_r1_cost_probe.f5w24_one_tx.strict_order ix n
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let pn ←
            aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode.new_parent_prefixed
          let buf_b := Array.repeat 21#usize pn
          let nodes_len := Slice.len nodes
          let (ix1, buf_a1, n1, buf_b1, «at», level) ←
            verify_parents_prefixed_f5_loop
               hash ix buf_a n nodes buf_b pn
              0#usize nodes_len 0#usize
          if level != aspis_r1_cost_probe.f5w24_format.TREE_LEVELS
          then
            pure (core.result.Result.Err
              aspis_r1_cost_probe.verifier.Error.Parse, ix1, buf_a1)
          else
            let i4 ←
              lift (aspis_r1_cost_probe.f5w24_format.TREE_LEVELS &&& 1#usize)
            let buf_a2 ←
              (if i4 = 1#usize
              then
                do
                let (pn1, index_mut_back) ←
                  Array.index_mut_usize buf_a1 0#usize
                let (s, index_mut_back1) ←
                  core.array.Array.index_mut (core.ops.index.IndexMutSlice
                    (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) pn1
                    { start := 8#usize, «end» := 40#usize }
                let pn2 ← Array.index_usize buf_b1 0#usize
                let s1 ←
                  core.array.Array.index (core.ops.index.IndexSlice
                    (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) pn2
                    { start := 8#usize, «end» := 40#usize }
                let s2 ←
                  core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
                let a := index_mut_back1 s2
                pure (index_mut_back a)
              else pure buf_a1)
            if n1 != 1#usize
            then
              pure (core.result.Result.Err
                aspis_r1_cost_probe.verifier.Error.Merkle, ix1, buf_a2)
            else
              let i5 ← Array.index_usize ix1 0#usize
              if i5 != 0#u32
              then
                pure (core.result.Result.Err
                  aspis_r1_cost_probe.verifier.Error.Merkle, ix1, buf_a2)
              else
                let pn1 ← Array.index_usize buf_a2 0#usize
                let s ←
                  core.array.Array.index (core.ops.index.IndexSlice
                    (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) pn1
                    { start := 8#usize, «end» := 40#usize }
                let b ←
                  core.cmp.impls.PartialEqShared.ne
                    (Slice.Insts.CoreCmpPartialEqArray 32#usize
                    core.cmp.PartialEqU8) s root
                if b
                then
                  pure (core.result.Result.Err
                    aspis_r1_cost_probe.verifier.Error.Merkle, ix1, buf_a2)
                else
                  let r1 ←
                    aspis_r1_cost_probe.f5w24_one_tx.padding_check nodes «at»
                  pure (r1, ix1, buf_a2)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame aspis_r1_cost_probe.verifier.Error)
              residual
          pure (r1, ix, buf_a)

theorem exact_verify_parents_prefixed_f5 : ∀ hash root ix buf_a n nodes,
    verify_parents_prefixed_f5 hash root ix buf_a n nodes = Code.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_prefixed_f5 hash root ix buf_a n nodes := by
  intro hash root ix buf_a n nodes
  rfl

#print axioms exact_verify_parents_prefixed_f5

def merged_tree_f5_loop_body

  (proof : Slice Std.U8) (root : Array Std.U8 32#usize) (tree : Std.Usize)
  (hash : SolanaDigest) (iter : core.slice.iter.Iter Std.U64)
  (idx : Array Std.U32 21#usize)
  (buf_a : Array aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize)
  (dup : Array Std.U8 32#usize) (d : Std.Usize) :
  Program (ControlFlow ((core.slice.iter.Iter Std.U64) × (Array Std.U32
    21#usize) × (Array aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize)
    × (Array Std.U8 32#usize) × Std.Usize) (core.result.Result Unit
    aspis_r1_cost_probe.verifier.Error))
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none =>
    let i ← aspis_r1_cost_probe.f5w24_format.slot_offset tree
    let i1 ← lift (Std.Usize.wrapping_add tree 1#usize)
    let i2 ← aspis_r1_cost_probe.f5w24_format.slot_offset i1
    let nodes ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) proof { start := i, «end» := i2 }
    let (r, _, _) ←
      verify_parents_prefixed_f5
         hash root idx buf_a d nodes
    pure (done r)
  | some key =>
    let i ← lift (Std.U64.wrapping_shr key 8#u32)
    let index ← lift (UScalar.cast .U32 i)
    let i1 ← lift (key &&& 255#u64)
    let qi ← lift (UScalar.cast .Usize i1)
    let i2 ← aspis_r1_cost_probe.f5w24_format.OPENING_BYTES
    let i3 ← lift (Std.Usize.wrapping_mul qi i2)
    let i4 ← aspis_r1_cost_probe.f5w24_format.OFF_OPENINGS
    let i5 ← lift (Std.Usize.wrapping_add i4 i3)
    let i6 ← lift (Std.Usize.wrapping_add qi 1#usize)
    let i7 ← lift (Std.Usize.wrapping_mul i6 i2)
    let i8 ← lift (Std.Usize.wrapping_add i4 i7)
    let q ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) proof { start := i5, «end» := i8 }
    if d > 0#usize
    then
      let i9 ← lift (Std.Usize.wrapping_sub d 1#usize)
      let i10 ← Array.index_usize idx i9
      if i10 = index
      then
        let dup1 ←
          batch_leaf_into_f5
             hash tree q dup
        let i11 ← lift (Std.Usize.wrapping_sub d 1#usize)
        let pn ← Array.index_usize buf_a i11
        let s ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) pn
            { start := 8#usize, «end» := 40#usize }
        let b ←
          core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqArray
            32#usize core.cmp.PartialEqU8) s dup1
        if b
        then
          pure (done (core.result.Result.Err
            aspis_r1_cost_probe.verifier.Error.Merkle))
        else pure (cont (iter1, idx, buf_a, dup1, d))
      else
        let (pn, index_mut_back) ← Array.index_mut_usize buf_a d
        let (a, digest_mut_back) ←
          aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode.digest_mut pn
        let a1 ←
          batch_leaf_into_f5
             hash tree q a
        let a2 ← Array.update idx d index
        let d1 ← lift (Std.Usize.wrapping_add d 1#usize)
        let pn1 := digest_mut_back a1
        let a3 := index_mut_back pn1
        pure (cont (iter1, a2, a3, dup, d1))
    else
      let (pn, index_mut_back) ← Array.index_mut_usize buf_a d
      let (a, digest_mut_back) ←
        aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode.digest_mut pn
      let a1 ←
        batch_leaf_into_f5
           hash tree q a
      let a2 ← Array.update idx d index
      let d1 ← lift (Std.Usize.wrapping_add d 1#usize)
      let pn1 := digest_mut_back a1
      let a3 := index_mut_back pn1
      pure (cont (iter1, a2, a3, dup, d1))

theorem exact_merged_tree_f5_loop_body : ∀ proof root tree hash iter idx buf_a dup d,
    merged_tree_f5_loop_body proof root tree hash iter idx buf_a dup d = Code.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_f5_loop.body proof root tree hash iter idx buf_a dup d := by
  intro proof root tree hash iter idx buf_a dup d
  rfl

#print axioms exact_merged_tree_f5_loop_body

def merged_tree_f5_loop

  (iter : core.slice.iter.Iter Std.U64) (proof : Slice Std.U8)
  (root : Array Std.U8 32#usize) (tree : Std.Usize) (hash : SolanaDigest)
  (idx : Array Std.U32 21#usize)
  (buf_a : Array aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize)
  (dup : Array Std.U8 32#usize) (d : Std.Usize) :
  Program (core.result.Result Unit aspis_r1_cost_probe.verifier.Error)
  := do
  Program.iter
    (fun (iter1, idx1, buf_a1, dup1, d1) =>
      merged_tree_f5_loop_body
       proof root tree hash iter1 idx1 buf_a1 dup1
      d1)
    (iter, idx, buf_a, dup, d)

theorem exact_merged_tree_f5_loop : ∀ iter proof root tree hash idx buf_a dup d,
    merged_tree_f5_loop iter proof root tree hash idx buf_a dup d = Code.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_f5_loop iter proof root tree hash idx buf_a dup d := by
  intro iter proof root tree hash idx buf_a dup d
  rfl

#print axioms exact_merged_tree_f5_loop

def merged_tree_f5

  (proof : Slice Std.U8) (keys : Array Std.U64 21#usize)
  (root : Array Std.U8 32#usize) (tree : Std.Usize) (hash : SolanaDigest) :
  Program (core.result.Result Unit aspis_r1_cost_probe.verifier.Error)
  := do
  let idx := Array.repeat 21#usize 0#u32
  let pn ← aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode.new_parent_prefixed
  let buf_a := Array.repeat 21#usize pn
  let dup := Array.repeat 32#usize 0#u8
  let iter ←
    SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
      keys
  merged_tree_f5_loop
     iter proof root tree hash idx buf_a dup
    0#usize

theorem exact_merged_tree_f5 : ∀ proof keys root tree hash,
    merged_tree_f5 proof keys root tree hash = Code.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_f5 proof keys root tree hash := by
  intro proof keys root tree hash
  rfl

#print axioms exact_merged_tree_f5

end
end V2.Refine.Explicit
