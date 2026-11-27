import AspisRRKS31Parts

/-! Value-level unfolding of all five emitted node digest sites. -/
set_option autoImplicit false
namespace AspisRR.RoundKS31
open Aeneas Aeneas.Std Result ControlFlow AspisX1 AspisRefine
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

def bodyOracle (H : Oracle) (cur : Array (Array Std.U8 32#usize) 22#usize) (n : Std.Usize)
  (slot : Slice Std.U8) (tag : Array Std.U8 1#usize)
  (sep : Array Std.U8 1#usize) (idx : Array Std.U32 22#usize)
  (nxt : Array (Array Std.U8 32#usize) 22#usize) («at» : Std.Usize)
  (w : Std.Usize) (i : Std.Usize) (index : Std.U32) :
  Result (ControlFlow ((Array Std.U32 22#usize) × (Array (Array Std.U8
    32#usize) 22#usize) × Std.Usize × Std.Usize × Std.Usize × Std.U32)
    ((Option (Std.Usize × Std.Usize)) × (Array Std.U32 22#usize) × (Array
    (Array Std.U8 32#usize) 22#usize)))
  := do
  if i < n
  then
    let i1 ← lift (Std.Usize.wrapping_add i 1#usize)
    let next ←
      if i1 < n
      then
        do
        let i2 ← lift (Std.Usize.wrapping_add i 1#usize)
        Array.index_usize idx i2
      else ok 0#u32
    let parent ← lift (Std.U32.wrapping_shr index 1#u32)
    if i1 < n
    then
      let i2 ← lift (index ^^^ 1#u32)
      if next = i2
      then
        let s ← lift (Array.to_slice tag)
        let a ← Array.index_usize cur i
        let s1 ← lift (Array.to_slice a)
        let s2 ← lift (Array.to_slice sep)
        let i3 ← lift (Std.Usize.wrapping_add i 1#usize)
        let a1 ← Array.index_usize cur i3
        let s3 ← lift (Array.to_slice a1)
        let s4 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, s3 ]))
        let (a2, index_mut_back) ← Array.index_mut_usize nxt w
        let a3 ← ok (bytesOf (H (flatten s4)))
        let i4 ← lift (Std.Usize.wrapping_add i 2#usize)
        let index1 ← if i4 < n
                       then Array.index_usize idx i4
                       else ok 0#u32
        let a4 ← Array.update idx w parent
        let w1 ← lift (Std.Usize.wrapping_add w 1#usize)
        let a5 := index_mut_back a3
        ok (cont (a4, a5, «at», w1, i4, index1))
      else
        let i3 ← lift (Std.Usize.wrapping_add «at» 32#usize)
        let o ←
          core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice
            Std.U8) slot { start := «at», «end» := i3 }
        match o with
        | none => ok (done (none, idx, nxt))
        | some sibling =>
          let at1 ← lift (Std.Usize.wrapping_add «at» 32#usize)
          let i4 ← lift (index &&& 1#u32)
          let nxt1 ←
            if i4 = 0#u32
            then
              do
              let s ← lift (Array.to_slice tag)
              let a ← Array.index_usize cur i
              let s1 ← lift (Array.to_slice a)
              let s2 ← lift (Array.to_slice sep)
              let s3 ←
                lift (Array.to_slice
                  (Array.make 4#usize [ s, s1, s2, sibling ]))
              let (a1, index_mut_back) ← Array.index_mut_usize nxt w
              let a2 ← ok (bytesOf (H (flatten s3)))
              ok (index_mut_back a2)
            else
              do
              let s ← lift (Array.to_slice tag)
              let s1 ← lift (Array.to_slice sep)
              let a ← Array.index_usize cur i
              let s2 ← lift (Array.to_slice a)
              let s3 ←
                lift (Array.to_slice
                  (Array.make 4#usize [ s, sibling, s1, s2 ]))
              let (a1, index_mut_back) ← Array.index_mut_usize nxt w
              let a2 ← ok (bytesOf (H (flatten s3)))
              ok (index_mut_back a2)
          let i5 ← lift (Std.Usize.wrapping_add i 1#usize)
          let a ← Array.update idx w parent
          let w1 ← lift (Std.Usize.wrapping_add w 1#usize)
          ok (cont (a, nxt1, at1, w1, i5, next))
    else
      let i2 ← lift (Std.Usize.wrapping_add «at» 32#usize)
      let o ←
        core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U8) slot { start := «at», «end» := i2 }
      match o with
      | none => ok (done (none, idx, nxt))
      | some sibling =>
        let at1 ← lift (Std.Usize.wrapping_add «at» 32#usize)
        let i3 ← lift (index &&& 1#u32)
        let nxt1 ←
          if i3 = 0#u32
          then
            do
            let s ← lift (Array.to_slice tag)
            let a ← Array.index_usize cur i
            let s1 ← lift (Array.to_slice a)
            let s2 ← lift (Array.to_slice sep)
            let s3 ←
              lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, sibling ]))
            let (a1, index_mut_back) ← Array.index_mut_usize nxt w
            let a2 ← ok (bytesOf (H (flatten s3)))
            ok (index_mut_back a2)
          else
            do
            let s ← lift (Array.to_slice tag)
            let s1 ← lift (Array.to_slice sep)
            let a ← Array.index_usize cur i
            let s2 ← lift (Array.to_slice a)
            let s3 ←
              lift (Array.to_slice (Array.make 4#usize [ s, sibling, s1, s2 ]))
            let (a1, index_mut_back) ← Array.index_mut_usize nxt w
            let a2 ← ok (bytesOf (H (flatten s3)))
            ok (index_mut_back a2)
        let i4 ← lift (Std.Usize.wrapping_add i 1#usize)
        let a ← Array.update idx w parent
        let w1 ← lift (Std.Usize.wrapping_add w 1#usize)
        ok (cont (a, nxt1, at1, w1, i4, next))
  else ok (done (some (w, «at»), idx, nxt))


theorem body_runtime (H : Oracle) (runtime : AspisContracts.RuntimeSha256Value.digest H)
  (cur : Array (Array U8 32#usize) 22#usize) (n : Usize)
  (slot : Slice U8) (tag sep : Array U8 1#usize) (idx : Array U32 22#usize)
  (nxt : Array (Array U8 32#usize) 22#usize) («at» w i : Usize) (index : U32) :
  aspis_r1_cost_probe.multiproof.merged_level_loop.body
    SolanaDigest.Insts.Aspis_coreDigestDigest32 () cur n slot tag sep idx nxt «at» w i index =
    bodyOracle H cur n slot tag sep idx nxt «at» w i index := by
  simp only [aspis_r1_cost_probe.multiproof.merged_level_loop.body, bodyOracle,
    solana_digest_into_eq H runtime, dig_into_total]
  rfl

#print axioms body_runtime
end AspisRR.RoundKS31
