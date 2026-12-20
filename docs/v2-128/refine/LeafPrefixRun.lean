import PairLeafStep
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

def leafWalk (d : Bool) (s : SolanaDigest) (b : Slice U8) (r t : Block) (it : KeyIter)
    (ix : Keys) (buf : Bank) (tmp : Block) (n : Usize) :=
  if d then Observed.merged_tree_pair_f5_loop it b r t s ix buf.1 buf.2 tmp n
  else Observed.merged_tree_f5_loop it b r 2#usize s ix buf.1 tmp n

def treePlan (d : Bool) (s : SolanaDigest) (b : Slice U8) (r t : Block) (x : RowKeys) :=
  if d then Observed.merged_tree_pair_f5 b x r t s else Observed.merged_tree_f5 b x r 2#usize s

def leafRequests (d : Bool) (b : Slice U8) (p : Rows) (m : ℕ) :=
  ((List.finRange 21).take m).flatMap fun j =>
    if d then [leafA true b (p j),leafB b (p j)] else [leafA false b (p j)]

theorem leaf_prefix_run {H : Bytes → Block} (h : SHA H) (s : SolanaDigest)
    (b : Slice U8) (len : 32440 ≤ b.val.length) (r t : Block)
    (x : RowKeys) (p : Rows) (d : Bool)
    (rows : ∀ j, (rowNumber (at21 x j)).val = (p j).val)
    (ks : List Bytes) (run : Returns H (treePlan d s b r t x) (.Ok ()) ks)
    (m : ℕ) (hm : m ≤ 21) :
    ∃ ix buf tmp n post, ks = leafRequests d b p m ++ post ∧
      Returns H (leafWalk d s b r t (keyIter x m) ix buf tmp n) (.Ok ()) post := by
  induction m with
  | zero =>
    obtain ⟨z,init,_⟩ := new_node
    have it : SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter x =
        Result.ok (keyIter x 0) := rfl
    let a := Array.repeat 21#usize z
    refine ⟨Array.repeat 21#usize 0#u32,(a,a),Array.repeat 32#usize 0#u8,0#usize,ks,rfl,?_⟩
    cases d <;> simp only [treePlan,leafWalk,Bool.false_eq_true,↓reduceIte,
      Observed.merged_tree_f5,Observed.merged_tree_pair_f5,init,it,returns_ok,a] at run ⊢ <;> exact run
  | succ m ih =>
    obtain ⟨ix,⟨a,c⟩,tmp,n,post,rfl,prev⟩ := ih (by omega)
    have e : (List.finRange 21)[m]? = some ⟨m,hm⟩ := by simp [List.getElem?_eq_getElem (show m < (List.finRange 21).length by simpa)]
    have next := key_next x ⟨m,hm⟩
    have hj := rows ⟨m,hm⟩
    cases d
    · obtain ⟨i,u,v,w,rest,rfl,more⟩ := single_leaf_step h s b len r tmp _ _ _ next _ hj ix a n prev
      exact ⟨i,(u,c),v,w,rest,by simp [leafRequests,List.take_add_one,e],more⟩
    · obtain ⟨i,u,y,v,w,rest,rfl,more⟩ := pair_leaf_step h s b len r t tmp _ _ _ next _ hj ix a c n prev
      exact ⟨i,(u,y),v,w,rest,by simp [leafRequests,List.take_add_one,e],more⟩

#print axioms leaf_prefix_run
end
end V2.Refine
