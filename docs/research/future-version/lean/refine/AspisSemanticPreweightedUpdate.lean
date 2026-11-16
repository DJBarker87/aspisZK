import AspisSemanticPreweightedPack
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- The actual read/pack/add/write tail updates exactly one destination. -/
theorem preweighted_update {N : Usize} (a : Array aspis_core.field.QM31 N)
    (packed : Array aspis_core.field.QM31 24#usize) (start g : Usize)
    (h : start.val+N.val≤96) (hg : g.val<24)
    (hc : ∀ j, CanonQM31 (arrayAt a j)) (cp : ∀ j, CanonQM31 (arrayAt packed j)) :
    ∃ b, (do
      let lanes ← core.array.from_fn 4#usize
        (add_preweighted.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 N) (g,start,a)
      let q ← Array.index_usize packed g
      let q1 ← aspis_core.field.qm31_pack_base4 (Array.to_slice lanes)
      let q2 ← aspis_core.field.QM31.add q q1
      Array.update packed g q2) = .ok b ∧
      (∀ j, CanonQM31 (arrayAt b j)) ∧
      (∀ j, absQM31 (arrayAt b j) = absQM31 (arrayAt packed j) +
        if j.val=g.val then preweightedGroup a start.val g.val else 0) := by
  obtain ⟨lanes,out,hl,ho,co,eo⟩ := preweighted_pack a start g h hg hc
  let k : Fin (24#usize).val := ⟨g.val,by scalar_tac⟩
  obtain ⟨sum,hs,cs,es⟩ := qm31_add_refines (arrayAt packed k) out (cp k) co
  obtain ⟨b,hb,eb⟩ := state_array_update packed g sum (by scalar_tac)
  dsimp only [k] at hs
  refine ⟨b,?_,?_,?_⟩
  · simp only [hl,array_index_at packed g (by scalar_tac),ho,hs,hb,bind_tc_eq,bind_ok]
  · intro j
    rw [eb]
    split_ifs
    · exact cs
    · exact cp j
  · intro j
    rw [eb]
    by_cases he : j.val=g.val
    · simp only [if_pos he,es,eo]
      rw [show k=j from Fin.ext he.symm]
    · simp only [if_neg he,add_zero]

#print axioms preweighted_update
end AspisRefine.Semantic
