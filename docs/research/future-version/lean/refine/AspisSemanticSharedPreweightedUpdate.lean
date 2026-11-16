import AspisSemanticPreweighted
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- These two emitted lane builders are the same symbolic function. -/
theorem shared_preweighted_lanes_eq {N : Usize} (a : Array aspis_core.field.QM31 N)
    (start g : Usize) :
    core.array.from_fn 4#usize
      (add_preweighted_shared_selector.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 N) (g,start,a) =
    core.array.from_fn 4#usize
      (add_preweighted.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 N) (g,start,a) := by rfl

/-- The actual read/pack/add/write tail updates exactly one destination. -/
theorem shared_preweighted_update {N : Usize} (a : Array aspis_core.field.QM31 N)
    (packed : Array aspis_core.field.QM31 24#usize) (start g : Usize) (selector : aspis_core.field.QM31)
    (cs : CanonQM31 selector) (h : start.val+N.val≤96) (hg : g.val<24)
    (hc : ∀ j, CanonQM31 (arrayAt a j)) (cp : ∀ j, CanonQM31 (arrayAt packed j)) :
    ∃ b, (do
      let lanes ← core.array.from_fn 4#usize
        (add_preweighted_shared_selector.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 N) (g,start,a)
      let q ← Array.index_usize packed g
      let q1 ← aspis_core.field.qm31_pack_base4 (Array.to_slice lanes)
      let weighted ← aspis_core.field.QM31.mul selector q1
      let q2 ← aspis_core.field.QM31.add q weighted
      Array.update packed g q2) = .ok b ∧
      (∀ j, CanonQM31 (arrayAt b j)) ∧
      (∀ j, absQM31 (arrayAt b j) = absQM31 (arrayAt packed j) +
        if j.val=g.val then absQM31 selector*preweightedGroup a start.val g.val else 0) := by
  obtain ⟨lanes,out,hl,ho,co,eo⟩ := preweighted_pack a start g h hg hc
  let k : Fin (24#usize).val := ⟨g.val,by scalar_tac⟩
  obtain ⟨weighted,hw,cw,ew⟩ := qm31_mul_refines selector out cs co
  obtain ⟨sum,hs,csum,es⟩ := qm31_add_refines (arrayAt packed k) weighted (cp k) cw
  obtain ⟨b,hb,eb⟩ := state_array_update packed g sum (by scalar_tac)
  dsimp only [k] at hs
  refine ⟨b,?_,?_,?_⟩
  · simp only [shared_preweighted_lanes_eq,hl,array_index_at packed g (by scalar_tac),ho,hw,hs,hb,bind_tc_eq,bind_ok]
  · intro j
    rw [eb]
    split_ifs
    · exact csum
    · exact cp j
  · intro j
    rw [eb]
    by_cases he : j.val=g.val
    · simp only [if_pos he,es,ew,eo]
      rw [show k=j from Fin.ext he.symm]
    · simp only [if_neg he,add_zero]

#print axioms shared_preweighted_lanes_eq
#print axioms shared_preweighted_update
end AspisRefine.Semantic
