import ParentAgreement
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

theorem exact_single_leaf_step {H : Bytes → Block} (h : SHA H) (s : SolanaDigest)
    (b : Slice U8) (len : 32440 ≤ b.val.length) (r tmp : Block) (it next : KeyIter) (k : U64)
    (ev : core.slice.iter.IteratorSliceIter.next it = Result.ok (some k,next))
    (j : Fin 21) (hj : (rowNumber k).val = j.val) (ix : Keys) (a : Buffer) (n : Usize)
    {ks} (run : Returns H (Observed.merged_tree_f5_loop it b r 2#usize s ix a tmp n) (.Ok ()) ks) :
    ∃ ix' a' tmp' n' rest,
      merged_tree_f5_loop.body sha b r 2#usize s it ix a tmp n =
        Result.ok (.cont (next,ix',a',tmp',n')) ∧
      ks = leafA false b j :: rest ∧
      Returns H (Observed.merged_tree_f5_loop next b r 2#usize s ix' a' tmp' n') (.Ok ()) rest := by
  obtain ⟨q,read,size,key⟩ := opening_read b len k j hj
  have call (u : Block) := leaf_runs H h s q size u
  rw [key] at call
  unfold addr openPos rowNumber inc at read
  unfold Observed.merged_tree_f5_loop at run
  obtain ⟨v,pre,body,tail⟩ := returns_unroll h _ _ _ _ run
  have state := body.1
  rw [Observed.back_merged_tree_f5_loop_body] at state
  simp only [Observed.merged_tree_f5_loop_body,ev,returns_ok,Aeneas.Std.lift,
    opening_size,openings_start,read] at body
  repeat' first
    | obtain ⟨_,_,body⟩ := (returns_local h).mp body
    | obtain ⟨_,body,eq⟩ := take_call h (call _).2.2 body
    | split at body
  all_goals
    obtain ⟨rfl,rfl⟩ := returns_pure.mp body
    simp only [reduceCtorEq,false_and] at tail
  all_goals
    obtain ⟨post,rest,rfl⟩ := tail
    refine ⟨_,_,_,_,post,state,?_,rest⟩
    subst_vars
    rfl

theorem exact_pair_leaf_step {H : Bytes → Block} (h : SHA H) (s : SolanaDigest)
    (b : Slice U8) (len : 32440 ≤ b.val.length) (r t tmp : Block) (it next : KeyIter) (k : U64)
    (ev : core.slice.iter.IteratorSliceIter.next it = Result.ok (some k,next))
    (j : Fin 21) (hj : (rowNumber k).val = j.val) (ix : Keys) (a c : Buffer) (n : Usize)
    {ks} (run : Returns H (Observed.merged_tree_pair_f5_loop it b r t s ix a c tmp n) (.Ok ()) ks) :
    ∃ ix' a' c' tmp' n' rest,
      merged_tree_pair_f5_loop.body sha b r t s it ix a c tmp n =
        Result.ok (.cont (next,ix',a',c',tmp',n')) ∧
      ks = leafA true b j :: leafB b j :: rest ∧
      Returns H (Observed.merged_tree_pair_f5_loop next b r t s ix' a' c' tmp' n') (.Ok ()) rest := by
  obtain ⟨q,read,size,key⟩ := opening_read b len k j hj
  have call (u : Block) := leaf_runs H h s q size u
  rw [key] at call
  unfold addr openPos rowNumber inc at read
  unfold Observed.merged_tree_pair_f5_loop at run
  obtain ⟨v,pre,body,tail⟩ := returns_unroll h _ _ _ _ run
  have state := body.1
  rw [Observed.back_merged_tree_pair_f5_loop_body] at state
  simp only [Observed.merged_tree_pair_f5_loop_body,ev,returns_ok,Aeneas.Std.lift,
    opening_size,openings_start,read] at body
  repeat' first
    | obtain ⟨_,_,body⟩ := (returns_local h).mp body
    | obtain ⟨_,body,eq⟩ := take_call h (call _).1 body
    | obtain ⟨_,body,eq⟩ := take_call h (call _).2.1 body
    | split at body
  all_goals
    obtain ⟨rfl,rfl⟩ := returns_pure.mp body
    simp only [reduceCtorEq,false_and] at tail
  all_goals
    obtain ⟨post,rest,rfl⟩ := tail
    refine ⟨_,_,_,_,_,post,state,?_,rest⟩
    subst_vars
    rfl

#print axioms exact_single_leaf_step
#print axioms exact_pair_leaf_step
end
end V2.Refine
