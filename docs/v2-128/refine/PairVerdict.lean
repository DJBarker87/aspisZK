import Verdict
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

set_option maxHeartbeats 500000 in
theorem pair_verdict (H : Bytes → Block) (hash : SHA H) (law : RootLaw) (s : SolanaDigest)
    (r q : Block) (ix : Keys) (src : Bank) (n : Usize) (nodes : Slots) (xs : List Cell)
    (ready : Prepared true ix src n nodes xs) :
    ∃ ks result j u v, verify_parents_pair_prefixed_f5 sha s r q ix src.1 src.2 n nodes.1 nodes.2 =
      Result.ok (result,j,u,v) ∧ Report H true nodes xs r q ks result := by
  obtain ⟨v,ev,t⟩ := new_node
  obtain ⟨i,a,m,b,l,z,ks,e,post⟩ := prepared_loop H hash true s ix src n nodes xs ready v t
  obtain ⟨sp,ord,range,_,pos,hn,safe,aligned⟩ := ready
  obtain ⟨last,guard,check⟩ := last_ok sp ord range hn pos
  unfold predIx at last guard
  have nz : n ≠ 0#usize := ne_of_gt (show 0#usize < n from pos)
  have ng : ¬ n > QUERIES := by rw [QUERIES]; exact not_lt.mpr hn
  have len : Slice.len nodes.1 = Slice.len nodes.2 := UScalar.val_eq_imp _ _ safe.1
  have first : evenLevel 0#usize := by rw [level_parity]; simp
  simp only [stages,first,↓reduceIte] at e
  cases run : verify_parents_pair_prefixed_f5_loop sha s ix src.1 src.2 n nodes.1 nodes.2
      (Array.repeat 21#usize v) (Array.repeat 21#usize v) v 0#usize (Slice.len nodes.1) 0#usize with
  | ret p =>
    rcases p with ⟨j,u,u1,w,g,g1,k,lev⟩
    rw [run,bind_ok] at e
    simp at e
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := e
    rcases post with ⟨short,h⟩|⟨y,rfl,rfl,zero,holds,h,key,auth,div,le⟩
    · refine ⟨ks,.Err .Parse,j,u,u1,?_,Or.inl ⟨h,rfl⟩⟩
      simp only [verify_parents_pair_prefixed_f5,nz,ng,↓reduceIte,bind_lift,bind_ok,last,guard,← len,bne_self_eq_false,Bool.false_eq_true,
        check,core.result.Result.Insts.CoreOpsTry.branch,ev,run,bne_iff_ne,ne_eq,short,not_false_eq_true,Aeneas.Std.uncurry]
    have pad := (padding nodes.1 nodes.2 k safe.1 le (by omega)).2
    have odd : (TREE_LEVELS &&& 1#usize) = 1#usize := by rw [TREE_LEVELS]; decide
    have hw : (0#usize).val < 21 := by simp
    obtain ⟨p,ep,rp⟩ := root_read law _ _ r holds.1
    obtain ⟨q',eq,rq⟩ := root_read law _ _ q (holds.2 rfl)
    refine ⟨ks,verdict true r q nodes y k.val,j,u,u1,?_,
      Or.inr ⟨y,k.val,h,key,auth,div,le,rfl⟩⟩
    simp only [verify_parents_pair_prefixed_f5,nz,ng,↓reduceIte,bind_lift,bind_ok,last,guard,← len,bne_self_eq_false,Bool.false_eq_true,
        check,core.result.Result.Insts.CoreOpsTry.branch,ev,run,bne_iff_ne,ne_eq,odd,not_true_eq_false,
      get_ok _ _ hw,zero,ep,rp,pad,decide_eq_true_eq,Aeneas.Std.uncurry,
      eq,rq,show (1#usize) ≠ 0#usize by decide]
    by_cases hr : y.a = value r <;> by_cases hq : y.b = value q <;> simp [hr,hq,verdict]
  | _ => simp [run] at e

#print axioms pair_verdict
end
end V2.Refine
