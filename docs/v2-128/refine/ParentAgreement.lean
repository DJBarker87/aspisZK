import ParentTraversal
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

def ParentRun (H : Bytes → Block) (d : Bool) (s : SolanaDigest) (r t : Block)
    (ix : Keys) (src : Bank) (n : Usize) (nodes : Slots) (ks : List Bytes) :=
  if d then ∃ j u v, Returns H (Observed.verify_parents_pair_prefixed_f5 s r t ix
    src.1 src.2 n nodes.1 nodes.2) (.Ok (),j,u,v) ks
  else ∃ j u, Returns H (Observed.verify_parents_prefixed_f5 s r ix src.1 n nodes.1)
    (.Ok (),j,u) ks

set_option maxHeartbeats 500000 in
theorem parent_agreement {H : Bytes → Block} (h : SHA H) {d s r t ix src n nodes xs ks actual}
    (ready : Prepared d ix src n nodes xs)
    (report : Report H d nodes xs r t ks (.Ok ()))
    (run : ParentRun H d s r t ix src n nodes actual) : actual = ks := by
  rcases report with ⟨_,bad⟩ | ⟨y,l,tr,_⟩
  · contradiction
  obtain ⟨v,ev,tv⟩ := new_node
  obtain ⟨sp,ord,range,tags,pos,hn,safe,_⟩ := ready
  have levels := trace_traversal h s tr safe hn sp tv tags (repeated_tag d v tv)
    (k := 0#usize) (lev := 0#usize) rfl (by simp) rfl
  obtain ⟨last,guard,check⟩ := last_ok sp ord range hn pos
  unfold predIx at last guard
  have nz : n ≠ 0#usize := ne_of_gt (show 0#usize < n from pos)
  have ng : ¬ n > QUERIES := by rw [QUERIES]; exact not_lt.mpr hn
  have len : Slice.len nodes.1 = Slice.len nodes.2 := UScalar.val_eq_imp _ _ safe.1
  have first : evenLevel 0#usize := by rw [level_parity]; simp
  cases d <;> simp only [LevelsRun,ParentRun,first,↓reduceIte,Bool.false_eq_true] at run levels
  · obtain ⟨_,_,body⟩ := run
    obtain ⟨⟨j,u,m,g,k,lev⟩,main⟩ := levels
    simp only [Observed.verify_parents_prefixed_f5,nz,ng,↓reduceIte,Aeneas.Std.lift,returns_ok,last,
      guard,check,core.result.Result.Insts.CoreOpsTry.branch,ev] at body
    obtain ⟨post,tail,eq⟩ := take_call h main body
    have odd : (TREE_LEVELS &&& 1#usize) = 1#usize := by rw [TREE_LEVELS]; decide
    simp only [plan_lift_ok,plan_return,odd,↓reduceIte] at tail
    repeat' first | obtain ⟨_,_,tail⟩ := (returns_local h).mp tail | split at tail
    all_goals rw [eq,(returns_pure.mp tail).2,List.append_nil]
  · obtain ⟨_,_,_,body⟩ := run
    obtain ⟨⟨j,u,w,m,g,q,k,lev⟩,main⟩ := levels
    simp only [Observed.verify_parents_pair_prefixed_f5,nz,ng,↓reduceIte,Aeneas.Std.lift,returns_ok,last,
      guard,← len,bne_self_eq_false,Bool.false_eq_true,check,core.result.Result.Insts.CoreOpsTry.branch,ev] at body
    obtain ⟨post,tail,eq⟩ := take_call h main body
    have odd : (TREE_LEVELS &&& 1#usize) ≠ 0#usize := by rw [TREE_LEVELS]; decide
    simp only [plan_lift_ok,plan_return,odd,↓reduceIte] at tail
    repeat' first | obtain ⟨_,_,tail⟩ := (returns_local h).mp tail | split at tail
    all_goals rw [eq,(returns_pure.mp tail).2,List.append_nil]

#print axioms parent_agreement
end
end V2.Refine
