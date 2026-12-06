import AspisSemanticPreweighted
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- Natural-indexed high word, with zero outside the native array domain. -/
def highValue (s : Selectors) (k : Nat) : QM31Exact :=
  if h : k<64 then absQM31 (arrayAt s.high ⟨k,by scalar_tac⟩) else 0

/-- Ordered bounded high range, expressed without concrete field evaluation. -/
def highSum (s : Selectors) (start count : Nat) : QM31Exact :=
  (List.ofFn (fun k : Fin count => highValue s (start+k.val))).sum

/-- Complete emitted high-range accumulator, including exhausted ranges. -/
theorem sum_high_range_refines (s : Selectors) (sum : aspis_core.field.QM31)
    (a b : Usize) (he : b.val≤64) (cs : CanonQM31 sum)
    (hc : ∀ j, CanonQM31 (arrayAt s.high j)) :
    ∃ out, sum_high_loop0_loop0 {start:=a,«end»:=b} s sum = .ok (s,out) ∧
      CanonQM31 out ∧ absQM31 out=absQM31 sum+highSum s a.val (b.val-a.val) := by
  by_cases hab : a.val<b.val
  · obtain ⟨t,et,ht⟩ := usize_range_next_lt a b hab
    let k : Fin (64#usize).val := ⟨a.val,by scalar_tac⟩
    obtain ⟨v,hv,cv,ev⟩ := qm31_add_refines sum (arrayAt s.high k) cs (hc k)
    obtain ⟨out,ho,co,eo⟩ := sum_high_range_refines s v t b he cv hc
    have body : sum_high_loop0_loop0.body s {start:=a,«end»:=b} sum =
        .ok (.cont ({start:=t,«end»:=b},v)) := by
      dsimp only [k] at hv
      simp only [sum_high_loop0_loop0.body,ht,bind_ok,uncurry,
        array_index_at s.high a (by scalar_tac),hv]
    refine ⟨out,?_,co,?_⟩
    · unfold sum_high_loop0_loop0
      rw [loop.eq_1]
      simp only [uncurry,body,bind_ok]
      exact ho
    · rw [eo,ev,et]
      have hn : b.val-a.val=(b.val-(a.val+1))+1 := by omega
      rw [hn]
      simp only [highSum]
      rw [List.ofFn_succ,List.sum_cons]
      simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ]
      rw [highValue,dif_pos (show a.val<64 from by omega)]
      simp only [Nat.add_assoc,Nat.add_comm 1]
      rw [add_assoc]
  · refine ⟨sum,?_,cs,?_⟩
    · have hn := usize_range_next_ge a b (by omega)
      unfold sum_high_loop0_loop0
      rw [loop.eq_1]
      simp only [uncurry,sum_high_loop0_loop0.body,hn,bind_ok]
    · rw [show b.val-a.val=0 from by omega]
      simp only [highSum,List.ofFn_zero,List.sum_nil,add_zero]
termination_by b.val-a.val
decreasing_by omega

#print axioms sum_high_range_refines
end AspisRefine.Semantic
