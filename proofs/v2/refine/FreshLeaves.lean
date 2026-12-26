import OpeningRead
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential

theorem single_fresh (H : Bytes → Block) (h : SHA H) (b : Slice U8) (len : 32440 ≤ b.val.length)
    (r tmp : Block) (s : SolanaDigest) (it next : KeyIter) (k : U64)
    (ev : core.slice.iter.IteratorSliceIter.next it = Result.ok (some k,next))
    (j : Fin 21) (hj : (rowNumber k).val = j.val) (ix : Keys) (a : Buffer) (d : Usize)
    (hi : d.val < 21) (fresh : 0 < d.val → get21 ix (predIx d) ≠ rowIndex k) :
    let leaf := openingsAt (bytes b.val) j
    merged_tree_f5_loop.body sha b r 2#usize s it ix a tmp d =
      Result.ok (.cont (next,put ix d (rowIndex k),writeLeaf a d (H leaf.2.2),
        tmp,inc d)) := by
  intro leaf
  obtain ⟨q,read,size,key⟩ := opening_read b len k j hj
  have call (u : Block) := leaf_hashes H h s q size u
  rw [key] at call
  unfold addr openPos rowNumber inc at read
  obtain ⟨u,eu⟩ := digest_slot (get21 a d)
  simp only [merged_tree_f5_loop.body,ev,bind_ok,Aeneas.Std.uncurry,bind_lift,
    opening_size,openings_start,read,get_mut _ d hi,eu,(call u).2.2,
    put_ok _ d _ hi,writeLeaf,inc,rowIndex,leaf]
  split
  · rename_i pos
    have bound : (predIx d).val < 21 := by rw [pred_val d pos]; omega
    have diff := fresh pos
    unfold predIx at bound
    unfold predIx rowIndex at diff
    rw [get_ok _ _ bound,bind_ok]
    simp only [diff,↓reduceIte]
  · rfl

theorem pair_fresh (H : Bytes → Block) (h : SHA H) (b : Slice U8) (len : 32440 ≤ b.val.length)
    (r t tmp : Block) (s : SolanaDigest) (it next : KeyIter) (k : U64)
    (ev : core.slice.iter.IteratorSliceIter.next it = Result.ok (some k,next))
    (j : Fin 21) (hj : (rowNumber k).val = j.val) (ix : Keys) (a c : Buffer) (d : Usize)
    (hi : d.val < 21) (fresh : 0 < d.val → get21 ix (predIx d) ≠ rowIndex k) :
    let leaf := openingsAt (bytes b.val) j
    merged_tree_pair_f5_loop.body sha b r t s it ix a c tmp d =
      Result.ok (.cont (next,put ix d (rowIndex k),writeLeaf a d (H leaf.1),
        writeLeaf c d (H leaf.2.1),tmp,inc d)) := by
  intro leaf
  obtain ⟨q,read,size,key⟩ := opening_read b len k j hj
  have call (u : Block) := leaf_hashes H h s q size u
  rw [key] at call
  unfold addr openPos rowNumber inc at read
  obtain ⟨u,eu⟩ := digest_slot (get21 a d)
  obtain ⟨v,ev2⟩ := digest_slot (get21 c d)
  simp only [merged_tree_pair_f5_loop.body,ev,bind_ok,Aeneas.Std.uncurry,bind_lift,
    opening_size,openings_start,read,get_mut _ d hi,eu,ev2,(call u).1,(call v).2.1,
    put_ok _ d _ hi,writeLeaf,inc,rowIndex,leaf]
  split
  · rename_i pos
    have bound : (predIx d).val < 21 := by rw [pred_val d pos]; omega
    have diff := fresh pos
    unfold predIx at bound
    unfold predIx rowIndex at diff
    rw [get_ok _ _ bound,bind_ok]
    simp only [diff,↓reduceIte]
  · rfl

#print axioms single_fresh
#print axioms pair_fresh
end
end V2.Refine
