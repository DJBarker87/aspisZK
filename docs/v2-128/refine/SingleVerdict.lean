import Verdict
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

set_option maxHeartbeats 500000 in
theorem single_verdict (H : Bytes → Block) (hash : SHA H) (law : RootLaw) (s : SolanaDigest)
    (r : Block) (ix : Keys) (src : Bank) (n : Usize) (nodes : Slots) (xs : List Cell)
    (ready : Prepared false ix src n nodes xs) :
    ∃ ks result j u, verify_parents_prefixed_f5 sha s r ix src.1 n nodes.1 =
      Result.ok (result,j,u) ∧ Report H false nodes xs r r ks result := by
  obtain ⟨v,ev,t⟩ := new_node
  obtain ⟨i,a,m,b,l,z,ks,e,post⟩ := prepared_loop H hash false s ix src n nodes xs ready v t
  obtain ⟨sp,ord,range,_,pos,hn,safe,aligned⟩ := ready
  obtain ⟨last,guard,check⟩ := last_ok sp ord range hn pos
  unfold predIx at last guard
  have nz : n ≠ 0#usize := ne_of_gt (show 0#usize < n from pos)
  have ng : ¬ n > QUERIES := by rw [QUERIES]; exact not_lt.mpr hn
  have first : evenLevel 0#usize := by rw [level_parity]; simp
  simp only [stages,first,↓reduceIte,Bool.false_eq_true] at e
  cases run : verify_parents_prefixed_f5_loop sha s ix src.1 n nodes.1
      (Array.repeat 21#usize v) v 0#usize (Slice.len nodes.1) 0#usize with
  | ret p =>
    rcases p with ⟨j,u,w,g,k,lev⟩
    rw [run,bind_ok] at e
    simp at e
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := e
    rcases post with ⟨short,h⟩|⟨y,rfl,rfl,zero,holds,h,key,auth,div,le⟩
    · refine ⟨ks,.Err .Parse,j,u,?_,Or.inl ⟨h,rfl⟩⟩
      simp only [verify_parents_prefixed_f5,nz,ng,↓reduceIte,bind_lift,bind_ok,last,guard,
        check,core.result.Result.Insts.CoreOpsTry.branch,ev,run,bne_iff_ne,ne_eq,short,not_false_eq_true,Aeneas.Std.uncurry]
    have pad := (padding nodes.1 nodes.2 k safe.1 le (by omega)).1
    have odd : (TREE_LEVELS &&& 1#usize) = 1#usize := by rw [TREE_LEVELS]; decide
    have hw : (0#usize).val < 21 := by simp
    obtain ⟨t',back,sib,et,es,ec,eb⟩ := root_copy (get21 u 0#usize) _ _ holds.1
    obtain ⟨p,ep,rp⟩ := copied_read law _ _ r eb
    unfold compareRoot at rp
    refine ⟨ks,verdict false r r nodes y k.val,j,put u 0#usize (back sib),?_,
      Or.inr ⟨y,k.val,h,key,auth,div,le,rfl⟩⟩
    simp only [verify_parents_prefixed_f5,nz,ng,↓reduceIte,bind_lift,bind_ok,last,guard,
        check,core.result.Result.Insts.CoreOpsTry.branch,ev,run,bne_iff_ne,ne_eq,odd,not_true_eq_false,
      get_ok _ _ hw,zero,ep,rp,pad,decide_eq_true_eq,Aeneas.Std.uncurry,
      get_mut _ _ hw,et,es,ec,get_after_put _ _ _ hw]
    by_cases hr : y.a = value r <;> simp [hr,verdict]
  | _ => simp [run] at e

#print axioms single_verdict
end
end V2.Refine
