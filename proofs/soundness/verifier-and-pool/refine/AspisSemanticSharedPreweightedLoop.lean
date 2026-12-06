import AspisSemanticSharedPreweightedUpdate
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal

private theorem result_of_spec {α : Type} (m : Result α) (p : α → Prop)
    (hm : WP.spec m p) : ∃ a, m = .ok a ∧ p a := by
  cases h : m with
  | ret a => exact ⟨a,rfl,by simpa [h] using hm⟩
  | vis e k => simp [h] at hm
  | div => simp [h] at hm

/-- Complete bounded inclusive loop, including exhausted and descending ranges. -/
theorem shared_preweighted_loop {N : Usize} (a : Array aspis_core.field.QM31 N)
    (packed : Array aspis_core.field.QM31 24#usize) (start : Usize)
    (iter : core.ops.range.RangeInclusive Usize)
    (selector : aspis_core.field.QM31) (cs : CanonQM31 selector) (h : start.val+N.val≤96) (he : iter.«end».val<24)
    (hc : ∀ j, CanonQM31 (arrayAt a j)) (cp : ∀ j, CanonQM31 (arrayAt packed j)) :
    ∃ out, add_preweighted_shared_selector_loop iter packed start a selector = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j, absQM31 (arrayAt out j) = absQM31 (arrayAt packed j) +
        if iter.exhausted=false ∧ iter.start.val≤j.val ∧ j.val≤ iter.«end».val then
          absQM31 selector*preweightedGroup a start.val j.val else 0) := by
  have ns := core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next_Usize_spec iter
  obtain ⟨⟨o,t⟩,hn,nt⟩ := result_of_spec _ _ ns
  simp only [WP.uncurry'] at nt
  by_cases hempty : iter.exhausted=true ∨ iter.«end».val< iter.start.val
  · have nt' : o=none ∧ t=iter := by simpa only [if_pos hempty] using nt
    obtain ⟨rfl,rfl⟩ := nt'
    refine ⟨packed,?_,cp,?_⟩
    · unfold add_preweighted_shared_selector_loop
      rw [loop.eq_1]
      simp only [uncurry,add_preweighted_shared_selector_loop.body,hn,bind_ok,aspis_core.field.square_n_loop.body.match_1]
    · intro j
      rw [if_neg (by rcases hempty with hh | hh <;> simp_all; omega),add_zero]
  · have hex : iter.exhausted=false := by cases hv : iter.exhausted <;> simp_all
    have hle : iter.start.val≤ iter.«end».val := by omega
    have progress : t.«end»=iter.«end» ∧
        (if t.exhausted then 0 else t.«end».val-t.start.val+1) <
          (if iter.exhausted then 0 else iter.«end».val-iter.start.val+1) ∧
        (∀ j : Nat, (t.exhausted=false ∧ t.start.val≤j ∧ j≤t.«end».val) ↔
          iter.start.val<j ∧ j≤ iter.«end».val) ∧ o=some iter.start := by
      by_cases hlt : iter.start.val< iter.«end».val
      · simp only [if_neg hempty,if_pos hlt] at nt
        obtain ⟨ho,hs,he',hx⟩ := nt
        refine ⟨he',?_,?_,ho⟩
        · simp only [hx,hex,Bool.false_eq_true,ite_false,he',hs]; omega
        · intro j
          simp only [hx,he',hs,true_and]
          omega
      · simp only [if_neg hempty,if_neg hlt] at nt
        obtain ⟨ho,hs,he',hx⟩ := nt
        refine ⟨he',?_,?_,ho⟩
        · simp only [hx,hex,ite_true,Bool.false_eq_true,ite_false]; omega
        · intro j
          have heq : iter.«end».val=iter.start.val := by omega
          simp only [hx,Bool.true_eq_false,false_and,heq]
          constructor
          · intro hh; contradiction
          · rintro ⟨h1,h2⟩; omega
    obtain ⟨hte,hprogress,hinterval,rfl⟩ := progress
    obtain ⟨b,hu,cb,eb⟩ := shared_preweighted_update a packed start iter.start selector cs h (by omega) hc cp
    obtain ⟨out,ho,co,eo⟩ := shared_preweighted_loop a b start t selector cs h (by rw [hte]; exact he) hc cb
    have hb : add_preweighted_shared_selector_loop.body start a selector iter packed = .ok (.cont (t,b)) := by
      simp only [add_preweighted_shared_selector_loop.body,hn,bind_ok,lift]
      simpa only [uncurry,bind_tc_eq,Aeneas.Std.bind_assoc,bind_ok] using
        congrArg (fun r => Bind.bind r (fun b => Result.ok (ControlFlow.cont (t,b) :
          ControlFlow (core.ops.range.RangeInclusive Usize × Array aspis_core.field.QM31 24#usize)
            (Array aspis_core.field.QM31 24#usize)))) hu
    refine ⟨out,?_,co,?_⟩
    · unfold add_preweighted_shared_selector_loop
      rw [loop.eq_1]
      simp only [uncurry,hb,bind_ok]
      exact ho
    · intro j
      rw [eo,eb]
      simp only [hinterval,hex,true_and]
      by_cases hj : j.val=iter.start.val
      · rw [if_pos hj,if_neg (by omega : ¬(iter.start.val<j.val ∧ j.val≤ iter.«end».val)),
          if_pos (by omega : iter.start.val≤j.val ∧ j.val≤ iter.«end».val),add_zero,hj]
      · rw [if_neg hj]
        by_cases hr : iter.start.val<j.val ∧ j.val≤ iter.«end».val
        · rw [if_pos hr,if_pos (by omega : iter.start.val≤j.val ∧ j.val≤ iter.«end».val),add_zero]
        · rw [if_neg hr,if_neg (by omega : ¬(iter.start.val≤j.val ∧ j.val≤ iter.«end».val)),add_zero]
termination_by if iter.exhausted then 0 else iter.«end».val-iter.start.val+1
decreasing_by exact hprogress

#print axioms shared_preweighted_loop
end AspisRefine.Semantic
