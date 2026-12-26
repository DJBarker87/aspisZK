import ExplicitParents

namespace V2.Refine.Explicit
open Aeneas Aeneas.Std AspisV2 Result ControlFlow Error
noncomputable section
set_option maxRecDepth 4096

def parent_pair_level_loop_body

  (hash : SolanaDigest) (n : Std.Usize) (nodes_len : Std.Usize)
  (src0 : Array aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize)
  (nodes0 : Slice Std.U8)
  (src1 : Array aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize)
  (nodes1 : Slice Std.U8) (ix : Array Std.U32 21#usize) («at» : Std.Usize)
  (sib_buf : aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode)
  (dst0 : Array aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize)
  (dst1 : Array aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize)
  (i : Std.Usize) (w : Std.Usize) :
  Program (ControlFlow ((Array Std.U32 21#usize) × Std.Usize ×
    aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode × (Array
    aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize) × (Array
    aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize) × Std.Usize ×
    Std.Usize) ((Array Std.U32 21#usize) × Std.Usize ×
    aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode × (Array
    aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize) × (Array
    aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize) × Std.Usize ×
    Std.Usize))
  := do
  if i < n
  then
    let cur ← Array.index_usize ix i
    let parent ← lift (Std.U32.wrapping_shr cur 1#u32)
    let (pn, index_mut_back) ← Array.index_mut_usize dst0 w
    let (out0, digest_mut_back) ←
      aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode.digest_mut pn
    let (pn1, index_mut_back1) ← Array.index_mut_usize dst1 w
    let (out1, digest_mut_back1) ←
      aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode.digest_mut pn1
    let i1 ← lift (Std.Usize.wrapping_add i 1#usize)
    if i1 < n
    then
      let i2 ← lift (Std.Usize.wrapping_add i 1#usize)
      let i3 ← Array.index_usize ix i2
      let i4 ← lift (Std.U32.wrapping_shr i3 1#u32)
      if i4 = parent
      then
        let pn2 ← Array.index_usize src0 i
        let s ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) pn2
            { start := 6#usize, «end» := 40#usize }
        let i5 ← lift (Std.Usize.wrapping_add i 1#usize)
        let pn3 ← Array.index_usize src0 i5
        let s1 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) pn3
            { start := 8#usize, «end» := 40#usize }
        let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
        let out01 ← hostInto hash s2 out0
        let pn4 ← Array.index_usize src1 i
        let s3 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) pn4
            { start := 6#usize, «end» := 40#usize }
        let i6 ← lift (Std.Usize.wrapping_add i 1#usize)
        let pn5 ← Array.index_usize src1 i6
        let s4 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) pn5
            { start := 8#usize, «end» := 40#usize }
        let s5 ← lift (Array.to_slice (Array.make 2#usize [ s3, s4 ]))
        let out11 ← hostInto hash s5 out1
        let a ← Array.update ix w parent
        let w1 ← lift (Std.Usize.wrapping_add w 1#usize)
        let i7 ← lift (Std.Usize.wrapping_add i 2#usize)
        let pn6 := digest_mut_back1 out11
        let pn7 := digest_mut_back out01
        let a1 := index_mut_back1 pn6
        let a2 := index_mut_back pn7
        pure (cont (a, «at», sib_buf, a2, a1, i7, w1))
      else
        let next_at ← lift (Std.Usize.wrapping_add «at» 32#usize)
        if next_at > nodes_len
        then
          let pn2 := digest_mut_back1 out1
          let pn3 := digest_mut_back out0
          let a := index_mut_back1 pn2
          let a1 := index_mut_back pn3
          pure (done (ix, «at», sib_buf, a1, a, i, w))
        else
          let sib0 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) nodes0
              { start := «at», «end» := next_at }
          let sib1 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) nodes1
              { start := «at», «end» := next_at }
          let i5 ← lift (cur &&& 1#u32)
          let (sib_buf1, out01, out11) ←
            (if i5 = 0#u32
            then
              do
              let pn2 ← Array.index_usize src0 i
              let s ←
                core.array.Array.index (core.ops.index.IndexSlice
                  (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) pn2
                  { start := 6#usize, «end» := 40#usize }
              let s1 ← lift (Array.to_slice (Array.make 2#usize [ s, sib0 ]))
              let out02 ←
                hostInto hash s1 out0
              let pn3 ← Array.index_usize src1 i
              let s2 ←
                core.array.Array.index (core.ops.index.IndexSlice
                  (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) pn3
                  { start := 6#usize, «end» := 40#usize }
              let s3 ←
                lift (Array.to_slice (Array.make 2#usize [ s2, sib1 ]))
              let out12 ←
                hostInto hash s3 out1
              pure (sib_buf, out02, out12)
            else
              do
              let (s, index_mut_back2) ←
                core.array.Array.index_mut (core.ops.index.IndexMutSlice
                  (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) sib_buf
                  { start := 8#usize, «end» := 40#usize }
              let s1 ←
                core.slice.Slice.copy_from_slice core.marker.CopyU8 s sib0
              let a := index_mut_back2 s1
              let s2 ←
                core.array.Array.index (core.ops.index.IndexSlice
                  (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) a
                  { start := 6#usize, «end» := 40#usize }
              let pn2 ← Array.index_usize src0 i
              let s3 ←
                core.array.Array.index (core.ops.index.IndexSlice
                  (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) pn2
                  { start := 8#usize, «end» := 40#usize }
              let s4 ← lift (Array.to_slice (Array.make 2#usize [ s2, s3 ]))
              let out02 ←
                hostInto hash s4 out0
              let (s5, index_mut_back3) ←
                core.array.Array.index_mut (core.ops.index.IndexMutSlice
                  (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) a
                  { start := 8#usize, «end» := 40#usize }
              let s6 ←
                core.slice.Slice.copy_from_slice core.marker.CopyU8 s5 sib1
              let a1 := index_mut_back3 s6
              let s7 ←
                core.array.Array.index (core.ops.index.IndexSlice
                  (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) a1
                  { start := 6#usize, «end» := 40#usize }
              let pn3 ← Array.index_usize src1 i
              let s8 ←
                core.array.Array.index (core.ops.index.IndexSlice
                  (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) pn3
                  { start := 8#usize, «end» := 40#usize }
              let s9 ← lift (Array.to_slice (Array.make 2#usize [ s7, s8 ]))
              let out12 ←
                hostInto hash s9 out1
              pure (a1, out02, out12))
          let a ← Array.update ix w parent
          let w1 ← lift (Std.Usize.wrapping_add w 1#usize)
          let i6 ← lift (Std.Usize.wrapping_add i 1#usize)
          let pn2 := digest_mut_back1 out11
          let pn3 := digest_mut_back out01
          let a1 := index_mut_back1 pn2
          let a2 := index_mut_back pn3
          pure (cont (a, next_at, sib_buf1, a2, a1, i6, w1))
    else
      let next_at ← lift (Std.Usize.wrapping_add «at» 32#usize)
      if next_at > nodes_len
      then
        let pn2 := digest_mut_back1 out1
        let pn3 := digest_mut_back out0
        let a := index_mut_back1 pn2
        let a1 := index_mut_back pn3
        pure (done (ix, «at», sib_buf, a1, a, i, w))
      else
        let sib0 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) nodes0
            { start := «at», «end» := next_at }
        let sib1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) nodes1
            { start := «at», «end» := next_at }
        let i2 ← lift (cur &&& 1#u32)
        let (sib_buf1, out01, out11) ←
          (if i2 = 0#u32
          then
            do
            let pn2 ← Array.index_usize src0 i
            let s ←
              core.array.Array.index (core.ops.index.IndexSlice
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) pn2
                { start := 6#usize, «end» := 40#usize }
            let s1 ← lift (Array.to_slice (Array.make 2#usize [ s, sib0 ]))
            let out02 ← hostInto hash s1 out0
            let pn3 ← Array.index_usize src1 i
            let s2 ←
              core.array.Array.index (core.ops.index.IndexSlice
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) pn3
                { start := 6#usize, «end» := 40#usize }
            let s3 ← lift (Array.to_slice (Array.make 2#usize [ s2, sib1 ]))
            let out12 ← hostInto hash s3 out1
            pure (sib_buf, out02, out12)
          else
            do
            let (s, index_mut_back2) ←
              core.array.Array.index_mut (core.ops.index.IndexMutSlice
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) sib_buf
                { start := 8#usize, «end» := 40#usize }
            let s1 ←
              core.slice.Slice.copy_from_slice core.marker.CopyU8 s sib0
            let a := index_mut_back2 s1
            let s2 ←
              core.array.Array.index (core.ops.index.IndexSlice
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) a
                { start := 6#usize, «end» := 40#usize }
            let pn2 ← Array.index_usize src0 i
            let s3 ←
              core.array.Array.index (core.ops.index.IndexSlice
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) pn2
                { start := 8#usize, «end» := 40#usize }
            let s4 ← lift (Array.to_slice (Array.make 2#usize [ s2, s3 ]))
            let out02 ← hostInto hash s4 out0
            let (s5, index_mut_back3) ←
              core.array.Array.index_mut (core.ops.index.IndexMutSlice
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) a
                { start := 8#usize, «end» := 40#usize }
            let s6 ←
              core.slice.Slice.copy_from_slice core.marker.CopyU8 s5 sib1
            let a1 := index_mut_back3 s6
            let s7 ←
              core.array.Array.index (core.ops.index.IndexSlice
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) a1
                { start := 6#usize, «end» := 40#usize }
            let pn3 ← Array.index_usize src1 i
            let s8 ←
              core.array.Array.index (core.ops.index.IndexSlice
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) pn3
                { start := 8#usize, «end» := 40#usize }
            let s9 ← lift (Array.to_slice (Array.make 2#usize [ s7, s8 ]))
            let out12 ← hostInto hash s9 out1
            pure (a1, out02, out12))
        let a ← Array.update ix w parent
        let w1 ← lift (Std.Usize.wrapping_add w 1#usize)
        let i3 ← lift (Std.Usize.wrapping_add i 1#usize)
        let pn2 := digest_mut_back1 out11
        let pn3 := digest_mut_back out01
        let a1 := index_mut_back1 pn2
        let a2 := index_mut_back pn3
        pure (cont (a, next_at, sib_buf1, a2, a1, i3, w1))
  else pure (done (ix, «at», sib_buf, dst0, dst1, i, w))

theorem exact_parent_pair_level_loop_body : ∀ hash n nodes_len src0 nodes0 src1 nodes1 ix «at» sib_buf dst0 dst1 i w,
    parent_pair_level_loop_body hash n nodes_len src0 nodes0 src1 nodes1 ix «at» sib_buf dst0 dst1 i w = Code.aspis_r1_cost_probe.f5w24_one_tx.parent_pair_level_loop.body hash n nodes_len src0 nodes0 src1 nodes1 ix «at» sib_buf dst0 dst1 i w := by
  intro hash n nodes_len src0 nodes0 src1 nodes1 ix «at» sib_buf dst0 dst1 i w
  rfl

#print axioms exact_parent_pair_level_loop_body

def parent_pair_level_loop

  (hash : SolanaDigest) (ix : Array Std.U32 21#usize) (n : Std.Usize) («at» : Std.Usize)
  (sib_buf : aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode)
  (nodes_len : Std.Usize)
  (src0 : Array aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize)
  (dst0 : Array aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize)
  (nodes0 : Slice Std.U8)
  (src1 : Array aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize)
  (dst1 : Array aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize)
  (nodes1 : Slice Std.U8) (i : Std.Usize) (w : Std.Usize) :
  Program ((Array Std.U32 21#usize) × Std.Usize ×
    aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode × (Array
    aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize) × (Array
    aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize) × Std.Usize ×
    Std.Usize)
  := do
  Program.iter
    (fun (ix1, at1, sib_buf1, dst01, dst11, i1, w1) =>
      parent_pair_level_loop_body
       hash n nodes_len src0 nodes0 src1 nodes1 ix1
      at1 sib_buf1 dst01 dst11 i1 w1)
    (ix, «at», sib_buf, dst0, dst1, i, w)

theorem exact_parent_pair_level_loop : ∀ hash ix n «at» sib_buf nodes_len src0 dst0 nodes0 src1 dst1 nodes1 i w,
    parent_pair_level_loop hash ix n «at» sib_buf nodes_len src0 dst0 nodes0 src1 dst1 nodes1 i w = Code.aspis_r1_cost_probe.f5w24_one_tx.parent_pair_level_loop hash ix n «at» sib_buf nodes_len src0 dst0 nodes0 src1 dst1 nodes1 i w := by
  intro hash ix n «at» sib_buf nodes_len src0 dst0 nodes0 src1 dst1 nodes1 i w
  rfl

#print axioms exact_parent_pair_level_loop

def parent_pair_level

  (hash : SolanaDigest) (ix : Array Std.U32 21#usize) (n : Std.Usize) («at» : Std.Usize)
  (sib_buf : aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode)
  (nodes_len : Std.Usize)
  (src0 : Array aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize)
  (dst0 : Array aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize)
  (nodes0 : Slice Std.U8)
  (src1 : Array aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize)
  (dst1 : Array aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize)
  (nodes1 : Slice Std.U8) :
  Program ((Option (Std.Usize × Std.Usize)) × (Array Std.U32 21#usize) ×
    aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode × (Array
    aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize) × (Array
    aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize))
  := do
  let (ix1, at1, sib_buf1, dst01, dst11, i, w) ←
    parent_pair_level_loop
       hash ix n «at» sib_buf nodes_len src0 dst0
      nodes0 src1 dst1 nodes1 0#usize 0#usize
  if i = n
  then pure (some (w, at1), ix1, sib_buf1, dst01, dst11)
  else pure (none, ix1, sib_buf1, dst01, dst11)

theorem exact_parent_pair_level : ∀ hash ix n «at» sib_buf nodes_len src0 dst0 nodes0 src1 dst1 nodes1,
    parent_pair_level hash ix n «at» sib_buf nodes_len src0 dst0 nodes0 src1 dst1 nodes1 = Code.aspis_r1_cost_probe.f5w24_one_tx.parent_pair_level hash ix n «at» sib_buf nodes_len src0 dst0 nodes0 src1 dst1 nodes1 := by
  intro hash ix n «at» sib_buf nodes_len src0 dst0 nodes0 src1 dst1 nodes1
  rfl

#print axioms exact_parent_pair_level

def verify_parents_pair_prefixed_f5_loop_body

  (hash : SolanaDigest) (nodes0 : Slice Std.U8) (nodes1 : Slice Std.U8)
  (nodes_len : Std.Usize) (ix : Array Std.U32 21#usize)
  (buf_a0 : Array aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize)
  (buf_a1 : Array aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize)
  (n : Std.Usize)
  (buf_b0 : Array aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize)
  (buf_b1 : Array aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize)
  (sib_buf : aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode)
  («at» : Std.Usize) (level : Std.Usize) :
  Program (ControlFlow ((Array Std.U32 21#usize) × (Array
    aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize) × (Array
    aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize) × Std.Usize ×
    (Array aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize) × (Array
    aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize) ×
    aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode × Std.Usize × Std.Usize)
    ((Array Std.U32 21#usize) × (Array
    aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize) × (Array
    aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize) × Std.Usize ×
    (Array aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize) × (Array
    aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize) × Std.Usize ×
    Std.Usize))
  := do
  if level < aspis_r1_cost_probe.f5w24_format.TREE_LEVELS
  then
    let i ← lift (level &&& 1#usize)
    let (ix1, buf_a01, buf_a11, buf_b01, buf_b11, sib_buf1, step) ←
      (if i = 0#usize
      then
        do
        let (step1, ix2, sib_buf2, buf_b02, buf_b12) ←
          parent_pair_level
             hash ix n «at» sib_buf nodes_len
            buf_a0 buf_b0 nodes0 buf_a1 buf_b1 nodes1
        pure (ix2, buf_a0, buf_a1, buf_b02, buf_b12, sib_buf2, step1)
      else
        do
        let (step1, ix2, sib_buf2, buf_a02, buf_a12) ←
          parent_pair_level
             hash ix n «at» sib_buf nodes_len
            buf_b0 buf_a0 nodes0 buf_b1 buf_a1 nodes1
        pure (ix2, buf_a02, buf_a12, buf_b0, buf_b1, sib_buf2, step1))
    match step with
    | none =>
      pure (done (ix1, buf_a01, buf_a11, n, buf_b01, buf_b11, «at», level))
    | some p =>
      let (w, «end») := p
      let level1 ← lift (Std.Usize.wrapping_add level 1#usize)
      pure (cont (ix1, buf_a01, buf_a11, w, buf_b01, buf_b11, sib_buf1, «end»,
        level1))
  else pure (done (ix, buf_a0, buf_a1, n, buf_b0, buf_b1, «at», level))

theorem exact_verify_parents_pair_prefixed_f5_loop_body : ∀ hash nodes0 nodes1 nodes_len ix buf_a0 buf_a1 n buf_b0 buf_b1 sib_buf «at» level,
    verify_parents_pair_prefixed_f5_loop_body hash nodes0 nodes1 nodes_len ix buf_a0 buf_a1 n buf_b0 buf_b1 sib_buf «at» level = Code.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_pair_prefixed_f5_loop.body hash nodes0 nodes1 nodes_len ix buf_a0 buf_a1 n buf_b0 buf_b1 sib_buf «at» level := by
  intro hash nodes0 nodes1 nodes_len ix buf_a0 buf_a1 n buf_b0 buf_b1 sib_buf «at» level
  rfl

#print axioms exact_verify_parents_pair_prefixed_f5_loop_body

def verify_parents_pair_prefixed_f5_loop

  (hash : SolanaDigest) (ix : Array Std.U32 21#usize)
  (buf_a0 : Array aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize)
  (buf_a1 : Array aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize)
  (n : Std.Usize) (nodes0 : Slice Std.U8) (nodes1 : Slice Std.U8)
  (buf_b0 : Array aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize)
  (buf_b1 : Array aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize)
  (sib_buf : aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode)
  («at» : Std.Usize) (nodes_len : Std.Usize) (level : Std.Usize) :
  Program ((Array Std.U32 21#usize) × (Array
    aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize) × (Array
    aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize) × Std.Usize ×
    (Array aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize) × (Array
    aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize) × Std.Usize ×
    Std.Usize)
  := do
  Program.iter
    (fun (ix1, buf_a01, buf_a11, n1, buf_b01, buf_b11, sib_buf1, at1, level1)
      =>
      verify_parents_pair_prefixed_f5_loop_body
       hash nodes0 nodes1 nodes_len ix1 buf_a01
      buf_a11 n1 buf_b01 buf_b11 sib_buf1 at1 level1)
    (ix, buf_a0, buf_a1, n, buf_b0, buf_b1, sib_buf, «at», level)

theorem exact_verify_parents_pair_prefixed_f5_loop : ∀ hash ix buf_a0 buf_a1 n nodes0 nodes1 buf_b0 buf_b1 sib_buf «at» nodes_len level,
    verify_parents_pair_prefixed_f5_loop hash ix buf_a0 buf_a1 n nodes0 nodes1 buf_b0 buf_b1 sib_buf «at» nodes_len level = Code.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_pair_prefixed_f5_loop hash ix buf_a0 buf_a1 n nodes0 nodes1 buf_b0 buf_b1 sib_buf «at» nodes_len level := by
  intro hash ix buf_a0 buf_a1 n nodes0 nodes1 buf_b0 buf_b1 sib_buf «at» nodes_len level
  rfl

#print axioms exact_verify_parents_pair_prefixed_f5_loop

def verify_parents_pair_prefixed_f5

  (hash : SolanaDigest) (root0 : Array Std.U8 32#usize) (root1 : Array Std.U8 32#usize)
  (ix : Array Std.U32 21#usize)
  (buf_a0 : Array aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize)
  (buf_a1 : Array aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize)
  (n : Std.Usize) (nodes0 : Slice Std.U8) (nodes1 : Slice Std.U8) :
  Program ((core.result.Result Unit aspis_r1_cost_probe.verifier.Error) ×
    (Array Std.U32 21#usize) × (Array
    aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize) × (Array
    aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize))
  := do
  if n = 0#usize
  then
    pure (core.result.Result.Err aspis_r1_cost_probe.verifier.Error.Parse, ix,
      buf_a0, buf_a1)
  else
    if n > aspis_r1_cost_probe.f5w24_format.QUERIES
    then
      pure (core.result.Result.Err aspis_r1_cost_probe.verifier.Error.Parse, ix,
        buf_a0, buf_a1)
    else
      let i ← lift (Std.Usize.wrapping_sub n 1#usize)
      let i1 ← Array.index_usize ix i
      let i2 ←
        lift (UScalar.cast .U32 aspis_r1_cost_probe.f5w24_format.TREE_LEVELS)
      let i3 ← lift (Std.U32.wrapping_shl 1#u32 i2)
      if i1 >= i3
      then
        pure (core.result.Result.Err aspis_r1_cost_probe.verifier.Error.Parse,
          ix, buf_a0, buf_a1)
      else
        let i4 := Slice.len nodes0
        let i5 := Slice.len nodes1
        if i4 != i5
        then
          pure (core.result.Result.Err aspis_r1_cost_probe.verifier.Error.Parse,
            ix, buf_a0, buf_a1)
        else
          let r ← aspis_r1_cost_probe.f5w24_one_tx.strict_order ix n
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let pn ←
              aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode.new_parent_prefixed
            let buf_b0 := Array.repeat 21#usize pn
            let buf_b1 := Array.repeat 21#usize pn
            let nodes_len := Slice.len nodes0
            let (ix1, buf_a01, buf_a11, n1, buf_b01, buf_b11, «at», level)
              ←
              verify_parents_pair_prefixed_f5_loop
                 hash ix buf_a0 buf_a1 n nodes0
                nodes1 buf_b0 buf_b1 pn 0#usize nodes_len 0#usize
            if level != aspis_r1_cost_probe.f5w24_format.TREE_LEVELS
            then
              pure (core.result.Result.Err
                aspis_r1_cost_probe.verifier.Error.Parse, ix1, buf_a01,
                buf_a11)
            else
              let i6 ←
                lift (aspis_r1_cost_probe.f5w24_format.TREE_LEVELS &&& 1#usize)
              let (got0, got1) ←
                (if i6 = 0#usize
                then
                  do
                  let pn1 ← Array.index_usize buf_a01 0#usize
                  let s ←
                    core.array.Array.index (core.ops.index.IndexSlice
                      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) pn1
                      { start := 8#usize, «end» := 40#usize }
                  let pn2 ← Array.index_usize buf_a11 0#usize
                  let s1 ←
                    core.array.Array.index (core.ops.index.IndexSlice
                      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) pn2
                      { start := 8#usize, «end» := 40#usize }
                  pure (s, s1)
                else
                  do
                  let pn1 ← Array.index_usize buf_b01 0#usize
                  let s ←
                    core.array.Array.index (core.ops.index.IndexSlice
                      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) pn1
                      { start := 8#usize, «end» := 40#usize }
                  let pn2 ← Array.index_usize buf_b11 0#usize
                  let s1 ←
                    core.array.Array.index (core.ops.index.IndexSlice
                      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) pn2
                      { start := 8#usize, «end» := 40#usize }
                  pure (s, s1))
              if n1 != 1#usize
              then
                pure (core.result.Result.Err
                  aspis_r1_cost_probe.verifier.Error.Merkle, ix1, buf_a01,
                  buf_a11)
              else
                let i7 ← Array.index_usize ix1 0#usize
                if i7 != 0#u32
                then
                  pure (core.result.Result.Err
                    aspis_r1_cost_probe.verifier.Error.Merkle, ix1, buf_a01,
                    buf_a11)
                else
                  let b ←
                    core.cmp.impls.PartialEqShared.ne
                      (Slice.Insts.CoreCmpPartialEqArray 32#usize
                      core.cmp.PartialEqU8) got0 root0
                  if b
                  then
                    pure (core.result.Result.Err
                      aspis_r1_cost_probe.verifier.Error.Merkle, ix1, buf_a01,
                      buf_a11)
                  else
                    let b1 ←
                      core.cmp.impls.PartialEqShared.ne
                        (Slice.Insts.CoreCmpPartialEqArray 32#usize
                        core.cmp.PartialEqU8) got1 root1
                    if b1
                    then
                      pure (core.result.Result.Err
                        aspis_r1_cost_probe.verifier.Error.Merkle, ix1,
                        buf_a01, buf_a11)
                    else
                      let r1 ←
                        aspis_r1_cost_probe.f5w24_one_tx.padding_pair_check
                          nodes0 nodes1 «at»
                      pure (r1, ix1, buf_a01, buf_a11)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r1 ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                Unit (core.convert.FromSame aspis_r1_cost_probe.verifier.Error)
                residual
            pure (r1, ix, buf_a0, buf_a1)

theorem exact_verify_parents_pair_prefixed_f5 : ∀ hash root0 root1 ix buf_a0 buf_a1 n nodes0 nodes1,
    verify_parents_pair_prefixed_f5 hash root0 root1 ix buf_a0 buf_a1 n nodes0 nodes1 = Code.aspis_r1_cost_probe.f5w24_one_tx.verify_parents_pair_prefixed_f5 hash root0 root1 ix buf_a0 buf_a1 n nodes0 nodes1 := by
  intro hash root0 root1 ix buf_a0 buf_a1 n nodes0 nodes1
  rfl

#print axioms exact_verify_parents_pair_prefixed_f5

def merged_tree_pair_f5_loop_body

  (proof : Slice Std.U8) (root0 : Array Std.U8 32#usize)
  (root1 : Array Std.U8 32#usize) (hash : SolanaDigest)
  (iter : core.slice.iter.Iter Std.U64) (idx : Array Std.U32 21#usize)
  (buf_a0 : Array aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize)
  (buf_a1 : Array aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize)
  (dup : Array Std.U8 32#usize) (d : Std.Usize) :
  Program (ControlFlow ((core.slice.iter.Iter Std.U64) × (Array Std.U32
    21#usize) × (Array aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize)
    × (Array aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize) × (Array
    Std.U8 32#usize) × Std.Usize) (core.result.Result Unit
    aspis_r1_cost_probe.verifier.Error))
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none =>
    let i ← aspis_r1_cost_probe.f5w24_format.slot_offset 0#usize
    let i1 ← aspis_r1_cost_probe.f5w24_format.slot_offset 1#usize
    let nodes0 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) proof { start := i, «end» := i1 }
    let i2 ← aspis_r1_cost_probe.f5w24_format.slot_offset 2#usize
    let nodes1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) proof { start := i1, «end» := i2 }
    let (r, _, _, _) ←
      verify_parents_pair_prefixed_f5
         hash root0 root1 idx buf_a0 buf_a1 d
        nodes0 nodes1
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
             hash 0#usize q dup
        let i11 ← lift (Std.Usize.wrapping_sub d 1#usize)
        let pn ← Array.index_usize buf_a0 i11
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
        else
          let dup2 ←
            batch_leaf_into_f5
               hash 1#usize q dup1
          let i12 ← lift (Std.Usize.wrapping_sub d 1#usize)
          let pn1 ← Array.index_usize buf_a1 i12
          let s1 ←
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) pn1
              { start := 8#usize, «end» := 40#usize }
          let b1 ←
            core.cmp.impls.PartialEqShared.ne
              (Slice.Insts.CoreCmpPartialEqArray 32#usize core.cmp.PartialEqU8)
              s1 dup2
          if b1
          then
            pure (done (core.result.Result.Err
              aspis_r1_cost_probe.verifier.Error.Merkle))
          else pure (cont (iter1, idx, buf_a0, buf_a1, dup2, d))
      else
        let (pn, index_mut_back) ← Array.index_mut_usize buf_a0 d
        let (a, digest_mut_back) ←
          aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode.digest_mut pn
        let a1 ←
          batch_leaf_into_f5
             hash 0#usize q a
        let (pn1, index_mut_back1) ← Array.index_mut_usize buf_a1 d
        let (a2, digest_mut_back1) ←
          aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode.digest_mut pn1
        let a3 ←
          batch_leaf_into_f5
             hash 1#usize q a2
        let a4 ← Array.update idx d index
        let d1 ← lift (Std.Usize.wrapping_add d 1#usize)
        let pn2 := digest_mut_back1 a3
        let pn3 := digest_mut_back a1
        let a5 := index_mut_back1 pn2
        let a6 := index_mut_back pn3
        pure (cont (iter1, a4, a6, a5, dup, d1))
    else
      let (pn, index_mut_back) ← Array.index_mut_usize buf_a0 d
      let (a, digest_mut_back) ←
        aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode.digest_mut pn
      let a1 ←
        batch_leaf_into_f5
           hash 0#usize q a
      let (pn1, index_mut_back1) ← Array.index_mut_usize buf_a1 d
      let (a2, digest_mut_back1) ←
        aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode.digest_mut pn1
      let a3 ←
        batch_leaf_into_f5
           hash 1#usize q a2
      let a4 ← Array.update idx d index
      let d1 ← lift (Std.Usize.wrapping_add d 1#usize)
      let pn2 := digest_mut_back1 a3
      let pn3 := digest_mut_back a1
      let a5 := index_mut_back1 pn2
      let a6 := index_mut_back pn3
      pure (cont (iter1, a4, a6, a5, dup, d1))

theorem exact_merged_tree_pair_f5_loop_body : ∀ proof root0 root1 hash iter idx buf_a0 buf_a1 dup d,
    merged_tree_pair_f5_loop_body proof root0 root1 hash iter idx buf_a0 buf_a1 dup d = Code.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_pair_f5_loop.body proof root0 root1 hash iter idx buf_a0 buf_a1 dup d := by
  intro proof root0 root1 hash iter idx buf_a0 buf_a1 dup d
  rfl

#print axioms exact_merged_tree_pair_f5_loop_body

def merged_tree_pair_f5_loop

  (iter : core.slice.iter.Iter Std.U64) (proof : Slice Std.U8)
  (root0 : Array Std.U8 32#usize) (root1 : Array Std.U8 32#usize) (hash : SolanaDigest)
  (idx : Array Std.U32 21#usize)
  (buf_a0 : Array aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize)
  (buf_a1 : Array aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode 21#usize)
  (dup : Array Std.U8 32#usize) (d : Std.Usize) :
  Program (core.result.Result Unit aspis_r1_cost_probe.verifier.Error)
  := do
  Program.iter
    (fun (iter1, idx1, buf_a01, buf_a11, dup1, d1) =>
      merged_tree_pair_f5_loop_body
       proof root0 root1 hash iter1 idx1 buf_a01
      buf_a11 dup1 d1)
    (iter, idx, buf_a0, buf_a1, dup, d)

theorem exact_merged_tree_pair_f5_loop : ∀ iter proof root0 root1 hash idx buf_a0 buf_a1 dup d,
    merged_tree_pair_f5_loop iter proof root0 root1 hash idx buf_a0 buf_a1 dup d = Code.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_pair_f5_loop iter proof root0 root1 hash idx buf_a0 buf_a1 dup d := by
  intro iter proof root0 root1 hash idx buf_a0 buf_a1 dup d
  rfl

#print axioms exact_merged_tree_pair_f5_loop

def merged_tree_pair_f5

  (proof : Slice Std.U8) (keys : Array Std.U64 21#usize)
  (root0 : Array Std.U8 32#usize) (root1 : Array Std.U8 32#usize) (hash : SolanaDigest) :
  Program (core.result.Result Unit aspis_r1_cost_probe.verifier.Error)
  := do
  let idx := Array.repeat 21#usize 0#u32
  let pn ← aspis_r1_cost_probe.f5w24_one_tx.PrefixedNode.new_parent_prefixed
  let buf_a0 := Array.repeat 21#usize pn
  let buf_a1 := Array.repeat 21#usize pn
  let dup := Array.repeat 32#usize 0#u8
  let iter ←
    SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
      keys
  merged_tree_pair_f5_loop
     iter proof root0 root1 hash idx buf_a0 buf_a1
    dup 0#usize

theorem exact_merged_tree_pair_f5 : ∀ proof keys root0 root1 hash,
    merged_tree_pair_f5 proof keys root0 root1 hash = Code.aspis_r1_cost_probe.f5w24_one_tx.merged_tree_pair_f5 proof keys root0 root1 hash := by
  intro proof keys root0 root1 hash
  rfl

#print axioms exact_merged_tree_pair_f5

def merged_merkle_f5

  (proof : Slice Std.U8) (p : aspis_r1_cost_probe.f5w24_verify.PreparedF5W24)
  (folded_root : Array Std.U8 32#usize) (hash : SolanaDigest) :
  Program (core.result.Result Unit aspis_r1_cost_probe.verifier.Error)
  := do
  let keys ← aspis_r1_cost_probe.f5w24_one_tx.merged_keys_f5 p.queries
  let a ← Array.index_usize p.roots 0#usize
  let a1 ← Array.index_usize p.roots 1#usize
  let r ←
    merged_tree_pair_f5
       proof keys a a1 hash
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let keys1 ←
      aspis_r1_cost_probe.f5w24_one_tx.merged_merkle_f5_loop
        { start := 0#usize, «end» := aspis_r1_cost_probe.f5w24_format.QUERIES
        } keys
    merged_tree_f5
       proof keys1 folded_root 2#usize hash
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame aspis_r1_cost_probe.verifier.Error) residual

theorem exact_merged_merkle_f5 : ∀ proof p folded_root hash,
    merged_merkle_f5 proof p folded_root hash = Code.aspis_r1_cost_probe.f5w24_one_tx.merged_merkle_f5 proof p folded_root hash := by
  intro proof p folded_root hash
  rfl

#print axioms exact_merged_merkle_f5

end
end V2.Refine.Explicit
