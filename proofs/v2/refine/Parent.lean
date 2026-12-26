import Nodes

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify

abbrev inc (i : Usize) := Usize.wrapping_add i 1#usize
abbrev parent (x : U32) := U32.wrapping_shr x 1#u32
abbrev rightBit (x : U32) := x &&& 1#u32
abbrev nextAt (k : Usize) := Usize.wrapping_add k 32#usize

theorem parent_val (x : U32) : (parent x).val = x.val / 2 := by
  change (x.bv.ushiftRight (1 % 64)).toNat = _
  rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rfl

theorem parity (x : U32) : rightBit x = 0#u32 ↔ x.val % 2 = 0 := by
  have h : (rightBit x).val = x.val % 2 := by
    rw [rightBit,UScalar.val_and]
    exact Nat.and_two_pow_sub_one_eq_mod x.val 1
  rw [← h]
  exact ⟨fun e => congrArg UScalar.val e,fun e => UScalar.val_eq_imp _ _ e⟩

theorem paired (H : Bytes → Block) (hash : SHA H) (s : SolanaDigest) (n k : Usize)
    (src dst : Buffer) (nodes : Slice U8) (ix : Keys) (buf : PrefixedNode) (i w : Usize)
    (hw : w.val < 21) (hn : n.val ≤ 21) (hi : i < n) (hj : inc i < n)
    (same : parent (get21 ix (inc i)) = parent (get21 ix i)) (a b : Digest)
    (ha : Prefixed (get21 src i) a) (hb : Prefixed (get21 src (inc i)) b) :
    parent_level_loop.body sha s n (Slice.len nodes) src nodes ix k buf dst i w =
      Result.ok (.cont (put ix w (parent (get21 ix i)), k, buf,
        put dst w (replaceD (get21 dst w) (H (branch a b))),
        Usize.wrapping_add i 2#usize,inc w)) := by
  have h1 : i.val < 21 := lt_of_lt_of_le hi hn
  have h2 : (inc i).val < 21 := lt_of_lt_of_le hj hn
  obtain ⟨out,ho⟩ := digest_slot (get21 dst w)
  obtain ⟨l,el,rl⟩ := read_left _ a ha
  obtain ⟨r,er,rr⟩ := read_right _ b hb
  unfold inc parent at *
  have call (parts : Slice (Slice U8)) (o : Block) :
      SolanaDigest.Insts.Aspis_coreDigestDigest32.digest_into s parts o =
        Result.ok (H (keyBytes parts)) := hash parts
  simp only [Aeneas.Std.uncurry,parent_level_loop.body,hi,hj,↓reduceIte,get_ok _ _ h1,get_ok _ _ h2,
    get_mut _ _ hw,ho,bind_ok,bind_lift,same,el,er,call,key_two,rl,rr,
    put_ok _ _ _ hw,branch,List.append_assoc]

theorem sibling_read (nodes : Slice U8) (k : Usize) (hk : k.val + 32 ≤ nodes.val.length) :
    (nextAt k).val = k.val + 32 ∧
    ∃ sib, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      nodes { start := k, «end» := nextAt k } = Result.ok sib ∧
      sib.val = (nodes.val.drop k.val).take 32 ∧ sib.val.length = 32 := by
  have e : (nextAt k).val = k.val + 32 := by
    rw [nextAt,Usize.wrapping_add_val_eq,UScalar.size_def,UScalar.ofNatCore_val_eq]
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt hk (Slice.len nodes).hBounds)
  refine ⟨e,?_⟩
  simp [core.slice.index.SliceIndexRangeUsizeSlice.index,Slice.length,List.slice,e,hk,
    show 32 ≤ nodes.val.length - k.val by omega]

theorem copy_sibling (buf : PrefixedNode) (sib : Slice U8) (h : sib.val.length = 32) :
    ∃ a back, core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) buf {start := 8#usize,«end» := 40#usize}
      = Result.ok (a,back) ∧ core.slice.Slice.copy_from_slice core.marker.CopyU8 a sib = Result.ok sib ∧
      (back sib).val = buf.val.take 8 ++ sib.val := by
  simp [core.array.Array.index_mut,core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut,core.slice.index.SliceIndexRangeUsizeSlice.index_mut,
    Array.to_slice,Array.from_slice,core.slice.Slice.copy_from_slice,
    Slice.len,Slice.length,List.slice,h]
  simp [List.setSlice!,h,List.take_of_length_le]

#print axioms parent_val
#print axioms parity
#print axioms paired
#print axioms sibling_read
#print axioms copy_sibling
end
end V2.Refine
