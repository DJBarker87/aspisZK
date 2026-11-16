import AspisSemanticSelectorExpand
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_terminal

/-- Complete source expansion, on the bounded nonempty array domain. -/
theorem selector_expand_refines (N : Usize) (coords : Slice aspis_core.field.QM31)
    (hc : ∀ x ∈ coords.val, CanonQM31 x) (hn : N.val≤64) (hpos : 0<N.val)
    (hb : 2^coords.val.length≤N.val) :
    ∃ out, Selectors.expand N coords=.ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j, absQM31 (arrayAt out j)=selectorExpandValue coords.val 1
        (fun j => if j.val=0 then 1 else 0) j) := by
  let a : Array aspis_core.field.QM31 N := Array.repeat N aspis_core.field.QM31.ZERO
  obtain ⟨a1,h1,e1⟩ := state_array_update a 0#usize aspis_core.field.QM31.ONE (by scalar_tac)
  have cz (j) : arrayAt a j=aspis_core.field.QM31.ZERO := by
    simp only [a,arrayAt,Array.repeat,Array.from_val,List.getElem_replicate]
  have ca : ∀ j, CanonQM31 (arrayAt a1 j) := by
    intro j; rw [e1]; split_ifs
    · exact qm31_one_canon
    · rw [cz]; exact qm31_zero_canon
  obtain ⟨out,ho,co,eo⟩ := selector_expand_loop_refines ⟨coords,0⟩ a1 1#usize hc ca hn
    (by simpa only [Nat.sub_zero,show (1#usize).val=1 from by scalar_tac,one_mul] using hb)
  refine ⟨out,?_,co,?_⟩
  · simpa only [Selectors.expand,← show a=Array.repeat N aspis_core.field.QM31.ZERO from rfl,
      h1,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok] using ho
  · intro j
    rw [eo]
    simp only [List.drop_zero,show (1#usize).val=1 from by scalar_tac]
    have values : (fun j => absQM31 (arrayAt a1 j))=(fun j : Fin N.val => if j.val=0 then 1 else 0) := by
      funext j
      rw [e1]
      simp only [show (0#usize).val=0 from by scalar_tac]
      split_ifs <;> simp only [cz,absQM31_one,absQM31_zero]
    rw [values]

/-- Actual point prefix and suffix used by Selectors.at_point. -/
def selectorPointHigh (point : Array aspis_core.field.QM31 10#usize) : Slice aspis_core.field.QM31 :=
  Slice.from (point.val.take 6) (by have := point.property; scalar_tac)

def selectorPointLow (point : Array aspis_core.field.QM31 10#usize) : Slice aspis_core.field.QM31 :=
  (Array.to_slice point).drop 6#usize

/-- Canonical point coordinates produce the complete boxed selector tensor. -/
theorem point_selectors_refines (point : Array aspis_core.field.QM31 10#usize)
    (hc : ∀ j, CanonQM31 (arrayAt point j)) :
    ∃ s, Selectors.boxed_at_point point=.ok s ∧
      (∀ j, CanonQM31 (arrayAt s.high j)) ∧
      (∀ j, CanonQM31 (arrayAt s.low j)) ∧
      (∀ j, absQM31 (arrayAt s.high j)=selectorExpandValue (point.val.take 6) 1
        (fun j => if j.val=0 then 1 else 0) j) ∧
      (∀ j, absQM31 (arrayAt s.low j)=selectorExpandValue (point.val.drop 6) 1
        (fun j => if j.val=0 then 1 else 0) j) := by
  have hlen : point.val.length=10 := point.property
  have hc' : ∀ x ∈ point.val, CanonQM31 x := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hx
    exact hc ⟨j,by scalar_tac⟩
  have hh : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice aspis_core.field.QM31)) point {«end»:=6#usize}
      =.ok (selectorPointHigh point) := by
    simp [core.array.Array.index,core.ops.index.IndexSlice,core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeToUsizeSlice,core.slice.index.SliceIndexRangeToUsizeSlice.index,
      Array.to_slice,Slice.length,hlen,List.slice,selectorPointHigh]
  have hl : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice aspis_core.field.QM31)) point {start:=6#usize}
      =.ok (selectorPointLow point) := by
    simp [core.array.Array.index,core.ops.index.IndexSlice,core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeFromUsizeSlice,core.slice.index.SliceIndexRangeFromUsizeSlice.index,
      Array.to_slice,Slice.length,hlen,selectorPointLow]
  have hhigh : (selectorPointHigh point).val=point.val.take 6 := by simp [selectorPointHigh]
  have hlow : (selectorPointLow point).val=point.val.drop 6 := by simp [selectorPointLow]
  obtain ⟨a,ha,ca,ea⟩ := selector_expand_refines 64#usize (selectorPointHigh point)
    (by intro x hx; rw [hhigh] at hx; exact hc' x (List.mem_of_mem_take hx))
    (by scalar_tac) (by scalar_tac) (by rw [hhigh,List.length_take,hlen]; norm_num)
  obtain ⟨b,hb,cb,eb⟩ := selector_expand_refines 16#usize (selectorPointLow point)
    (by intro x hx; rw [hlow] at hx; exact hc' x (List.mem_of_mem_drop hx))
    (by scalar_tac) (by scalar_tac) (by rw [hlow,List.length_drop,hlen]; norm_num)
  refine ⟨⟨a,b⟩,?_,ca,cb,?_,?_⟩
  · simp only [Selectors.boxed_at_point,Selectors.at_point,hh,hl,ha,hb,bind_ok]
  · simpa only [hhigh] using ea
  · simpa only [hlow] using eb

#print axioms selector_expand_refines
#print axioms selectorPointHigh
#print axioms selectorPointLow
#print axioms point_selectors_refines
end AspisRefine.Semantic
