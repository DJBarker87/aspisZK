import OpeningRead
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential

theorem single_duplicate (H : Bytes → Block) (h : SHA H) (b : Slice U8) (len : 32440 ≤ b.val.length)
    (r tmp : Block) (s : SolanaDigest) (it next : KeyIter) (k : U64)
    (ev : core.slice.iter.IteratorSliceIter.next it = Result.ok (some k,next))
    (j : Fin 21) (hj : (rowNumber k).val = j.val) (ix : Keys) (a : Buffer) (d : Usize)
    (pos : 0 < d.val) (hi : d.val ≤ 21) (same : get21 ix (predIx d) = rowIndex k)
    (old : Digest) (pa : Prefixed (get21 a (predIx d)) old) :
    let leaf := openingsAt (bytes b.val) j
    merged_tree_f5_loop.body sha b r 2#usize s it ix a tmp d =
      Result.ok (if old = value (H leaf.2.2) then
        .cont (next,ix,a,H leaf.2.2,d) else .done (.Err .Merkle)) := by
  intro leaf
  obtain ⟨q,read,size,key⟩ := opening_read b len k j hj
  have call (u : Block) := leaf_hashes H h s q size u
  rw [key] at call
  unfold addr openPos rowNumber inc at read
  have bound : (predIx d).val < 21 := by rw [pred_val d pos]; omega
  obtain ⟨v,ev1,cmp⟩ := root_read root_law _ _ (H leaf.2.2) pa
  unfold predIx rowIndex at same
  unfold predIx at bound ev1
  unfold leaf at cmp ⊢
  simp only [merged_tree_f5_loop.body,ev,bind_ok,Aeneas.Std.uncurry,bind_lift,
    opening_size,openings_start,read,show d > 0#usize from pos,↓reduceIte,get_ok _ _ bound,same,
    (call tmp).2.2,ev1,cmp,decide_eq_true_eq]
  split_ifs <;> first | rfl | tauto

theorem both_equal {α : Type} (a b : Prop) [Decidable a] [Decidable b]
    (success failure : α) :
    (if ¬a then Result.ok failure else if ¬b then Result.ok failure else Result.ok success) =
      Result.ok (if a ∧ b then success else failure) := by
  by_cases x : a <;> by_cases y : b <;> simp [x,y]

theorem pair_duplicate (H : Bytes → Block) (h : SHA H) (b : Slice U8) (len : 32440 ≤ b.val.length)
    (r t tmp : Block) (s : SolanaDigest) (it next : KeyIter) (k : U64)
    (ev : core.slice.iter.IteratorSliceIter.next it = Result.ok (some k,next))
    (j : Fin 21) (hj : (rowNumber k).val = j.val) (ix : Keys) (a c : Buffer) (d : Usize)
    (pos : 0 < d.val) (hi : d.val ≤ 21) (same : get21 ix (predIx d) = rowIndex k)
    (old : Digest) (pa : Prefixed (get21 a (predIx d)) old)
    (prev : Digest) (pc : Prefixed (get21 c (predIx d)) prev) :
    let leaf := openingsAt (bytes b.val) j
    merged_tree_pair_f5_loop.body sha b r t s it ix a c tmp d =
      Result.ok (if old = value (H leaf.1) ∧ prev = value (H leaf.2.1) then
        .cont (next,ix,a,c,H leaf.2.1,d) else .done (.Err .Merkle)) := by
  intro leaf
  obtain ⟨q,read,size,key⟩ := opening_read b len k j hj
  have call (u : Block) := leaf_hashes H h s q size u
  rw [key] at call
  unfold addr openPos rowNumber inc at read
  have bound : (predIx d).val < 21 := by rw [pred_val d pos]; omega
  obtain ⟨v,ev1,cmp⟩ := root_read root_law _ _ (H leaf.1) pa
  obtain ⟨w,ev2,cmp2⟩ := root_read root_law _ _ (H leaf.2.1) pc
  unfold predIx rowIndex at same
  unfold predIx at bound ev1 ev2
  unfold leaf at cmp cmp2 ⊢
  simp only [merged_tree_pair_f5_loop.body,ev,bind_ok,Aeneas.Std.uncurry,bind_lift,
    opening_size,openings_start,read,show d > 0#usize from pos,↓reduceIte,get_ok _ _ bound,same,
    (call tmp).1,(call (H (openingsAt (bytes b.val) j).1)).2.1,ev1,ev2,cmp,cmp2,decide_eq_true_eq]
  exact both_equal _ _ _ _

#print axioms both_equal
#print axioms single_duplicate
#print axioms pair_duplicate
end
end V2.Refine
