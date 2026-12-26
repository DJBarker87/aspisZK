import TaggedFrame
import TraceRules
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_core.field.quintic
noncomputable section

-- The common continuation of both branches of read_row, up to the
-- update of the running claim. The caller supplies the rest of the row.
def tagHash {α : Type} (row : U8) (size : Usize) (v1 : Slice U8)
    (state : Block) (hash : SolanaDigest) (finish : Block → Quintic → Plan α) : Plan α := do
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
    if size = 0#usize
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
      askInto hash s7 absorbed_out
    else
      do
      let hdr3 := index_mut_back1 i1
      let s4 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) hdr3
          { «end» := 34#usize }
      let s5 ← lift (Array.to_slice (Array.make 2#usize [ s4, v1 ]))
      askInto hash s5 absorbed_out
  let r2 := unwrap_back absorbed_out1
  let s4 := try_from_back r2
  let sbuf1 := index_mut_back2 s4
  let sbuf2 ← Array.update sbuf1 32#usize 1#u8
  let s5 ← lift (Array.to_slice sbuf2)
  let s6 ← lift (Array.to_slice (Array.make 1#usize [ s5 ]))
  let block1 ← askInto hash s6 block
  let sample ← aspis_core.field.quintic.ordinary_sample_f block1
  let sbuf3 ← Array.update sbuf2 32#usize 2#u8
  let s7 ← lift (Array.to_slice sbuf3)
  let s8 ← lift (Array.to_slice (Array.make 1#usize [ s7 ]))
  let state1 ← askInto hash s8 state
  finish state1 sample

abbrev Hdr := Array U8 39#usize
abbrev ShortBuf := Array U8 33#usize

theorem header_slot (hdr : Hdr) :
    ∃ x back, Array.index_mut_usize hdr 33#usize = Result.ok (x,back) ∧
      ∀ b, (back b).val = hdr.val.set 33 b := by
  simp [Array.index_mut_usize,Array.index_usize]

theorem tag_copy (x : Hdr) (d : Slice U8) (len : d.val.length = 5) :
    ∃ a back, core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) x {start := 34#usize,«end» := 39#usize}
        = Result.ok (a,back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 a d = Result.ok d ∧
      (back d).val = x.val.take 34 ++ d.val := by
  simp [core.array.Array.index_mut,core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut,core.slice.index.SliceIndexRangeUsizeSlice.index_mut,
    Array.to_slice,Array.from_slice,core.slice.Slice.copy_from_slice,
    Slice.len,Slice.length,List.slice,len]
  simp [List.setSlice!,List.take_of_length_le,len]

theorem tag_take (x : Hdr) :
    ∃ a, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U8)) x {«end» := 34#usize}
      = Result.ok a ∧ a.val = x.val.take 34 := by
  simp [core.array.Array.index,core.ops.index.IndexSlice,core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index,Array.to_slice,Slice.length,List.slice]

theorem borrow_digest (x : ShortBuf) :
    ∃ (a : Slice U8) (back : Slice U8 → ShortBuf)
      (r : core.result.Result Block core.array.TryFromSliceError)
      (tr : core.result.Result Block core.array.TryFromSliceError → Slice U8)
      (out : Block) (un : Block → core.result.Result Block core.array.TryFromSliceError),
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) x {«end» := 32#usize}
        = Result.ok (a,back) ∧
      core.array.TryFromMutArraySlice.try_from 32#usize a = Result.ok (r,tr) ∧
      core.result.Result.unwrap.mut core.fmt.DebugTryFromSliceError r = Result.ok (out,un) ∧
      ∀ b : Block, (back (tr (un b))).val = b.val ++ x.val.drop 32 := by
  simp [core.array.Array.index_mut,core.ops.index.IndexMutSlice,core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,Array.to_slice,Array.from_slice,
    Slice.len,Slice.length,core.array.TryFromMutArraySlice.try_from,core.result.Result.unwrap.mut,
    Usize.ofNatCore,List.setSlice!,List.take_of_length_le]

theorem write_suffixes (x : ShortBuf) (b : Block) (h : x.val = b.val ++ [0#u8]) :
    ∃ y z, Array.update x 32#usize 1#u8 = Result.ok y ∧
      Array.update y 32#usize 2#u8 = Result.ok z ∧ bytes y.val = suffix b 1 ∧
      bytes z.val = suffix b 2 := by
  obtain ⟨y,ey,ry⟩ := set_byte x 32#usize 1#u8 (by simp)
  obtain ⟨z,ez,rz⟩ := set_byte y 32#usize 2#u8 (by simp)
  refine ⟨y,z,ey,ez,?_,?_⟩
  · rw [ry,h]; exact advance_bytes b 0#u8 1#u8
  · rw [rz,ry,List.set_set,h]; exact advance_bytes b 0#u8 2#u8

#print axioms header_slot
#print axioms tag_copy
#print axioms tag_take
#print axioms borrow_digest
#print axioms write_suffixes
end
end V2.Refine
