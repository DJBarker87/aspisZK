import LeafState
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

theorem exact_new {H : Bytes → Block} (h : SHA H) (d : Bool) (s : SolanaDigest)
    (b : Slice U8) (len : 32440 ≤ b.val.length) (r t : Block) (it next : KeyIter) (k : U64)
    (ev : core.slice.iter.IteratorSliceIter.next it = Result.ok (some k,next))
    (j : Fin 21) (hj : (rowNumber k).val = j.val) (ix : Keys) (buf : Bank) (tmp : Block)
    (n : Usize) (hi : n.val < 21) (fresh : 0 < n.val → get21 ix (predIx n) ≠ rowIndex k)
    {ks} (run : Returns H (leafWalk d s b r t it ix buf tmp n) (.Ok ()) ks) :
    ∃ rest, ks = calls d (leafA d b j) (leafB b j) ++ rest ∧
      Returns H (leafWalk d s b r t next (put ix n (rowIndex k))
        (storeNode d buf n (H (leafA d b j)) (H (leafB b j))) tmp (inc n)) (.Ok ()) rest := by
  cases d
  · obtain ⟨i,u,v,w,rest,st,eq,more⟩ :=
      exact_single_leaf_step h s b len r tmp it next k ev j hj ix buf.1 n run
    rw [single_fresh H h b len r tmp s it next k ev j hj ix buf.1 n hi fresh] at st
    rw [Result.ok.injEq] at st
    cases st
    exact ⟨_,eq,more⟩
  · obtain ⟨i,u,y,v,w,rest,st,eq,more⟩ :=
      exact_pair_leaf_step h s b len r t tmp it next k ev j hj ix buf.1 buf.2 n run
    rw [pair_fresh H h b len r t tmp s it next k ev j hj ix buf.1 buf.2 n hi fresh] at st
    rw [Result.ok.injEq] at st
    cases st
    exact ⟨_,eq,more⟩

theorem exact_same {H : Bytes → Block} (h : SHA H) (d : Bool) (s : SolanaDigest)
    (b : Slice U8) (len : 32440 ≤ b.val.length) (r t : Block) (it next : KeyIter) (k : U64)
    (ev : core.slice.iter.IteratorSliceIter.next it = Result.ok (some k,next))
    (j : Fin 21) (hj : (rowNumber k).val = j.val) (ix : Keys) (buf : Bank) (tmp : Block)
    (n : Usize) (pos : 0 < n.val) (hi : n.val ≤ 21) (same : get21 ix (predIx n) = rowIndex k)
    (x : Cell) (cell : Holds d buf (predIx n) x)
    {ks} (run : Returns H (leafWalk d s b r t it ix buf tmp n) (.Ok ()) ks) :
    matchesLeaf d H b j x ∧ ∃ v rest, ks = calls d (leafA d b j) (leafB b j) ++ rest ∧
      Returns H (leafWalk d s b r t next ix buf v n) (.Ok ()) rest := by
  cases d
  · obtain ⟨i,u,v,w,rest,st,eq,more⟩ :=
      exact_single_leaf_step h s b len r tmp it next k ev j hj ix buf.1 n run
    rw [single_duplicate H h b len r tmp s it next k ev j hj ix buf.1 n pos hi same x.a cell.1] at st
    rw [Result.ok.injEq] at st
    split at st <;> cases st
    rename_i hit
    exact ⟨⟨hit,by simp⟩,_,_,eq,more⟩
  · obtain ⟨i,u,y,v,w,rest,st,eq,more⟩ :=
      exact_pair_leaf_step h s b len r t tmp it next k ev j hj ix buf.1 buf.2 n run
    rw [pair_duplicate H h b len r t tmp s it next k ev j hj ix buf.1 buf.2 n pos hi same
      x.a cell.1 x.b (cell.2 rfl)] at st
    rw [Result.ok.injEq] at st
    split at st <;> cases st
    rename_i hit
    exact ⟨⟨hit.1,fun _ => hit.2⟩,_,_,eq,more⟩

#print axioms exact_new
#print axioms exact_same
end
end V2.Refine
