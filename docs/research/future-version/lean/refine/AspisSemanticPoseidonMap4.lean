import AspisSemanticPoseidonLocalPacked
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.state_only_poseidon

/-- The four static reads reconstruct any four-element source array. -/
theorem state_array4_eta {α : Type} (a : Array α 4#usize) :
    a = Array.make 4#usize [arrayAt a ⟨0,by scalar_tac⟩,arrayAt a ⟨1,by scalar_tac⟩,
      arrayAt a ⟨2,by scalar_tac⟩,arrayAt a ⟨3,by scalar_tac⟩] := by
  apply Aeneas.Std.Array.ext _ _
  apply List.ext_getElem
  · simp only [Array.make,Array.from_val,List.length_cons,List.length_nil]
    exact a.property
  · intro i hi hj
    have hb : i<4 := by have hlen : a.val.length=4 := a.property; omega
    interval_cases i <;> rfl

/-- The actual packed-layer map adds its captured sum to all four lanes. -/
theorem state_packed_map4 (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (a : Array aspis_core.field.QM31 4#usize) (sum : aspis_core.field.QM31)
    (ha : ∀ j, CanonQM31 (arrayAt a j)) (hs : CanonQM31 sum) :
    ∃ b, core.array.Array.map
        external_linear_packed.closure.Insts.CoreOpsFunctionFnMutTupleQM31QM31 a sum = .ok b ∧
      (∀ j, CanonQM31 (arrayAt b j)) ∧
      (∀ j, absQM31 (arrayAt b j) = absQM31 (arrayAt a j)+absQM31 sum) := by
  letI : NeZero (4#usize).val := ⟨by decide⟩
  obtain ⟨b0,h0,c0,e0⟩ := qm31_add_refines (arrayAt a ⟨0,by scalar_tac⟩) sum (ha _) hs
  obtain ⟨b1,h1,c1,e1⟩ := qm31_add_refines (arrayAt a ⟨1,by scalar_tac⟩) sum (ha _) hs
  obtain ⟨b2,h2,c2,e2⟩ := qm31_add_refines (arrayAt a ⟨2,by scalar_tac⟩) sum (ha _) hs
  obtain ⟨b3,h3,c3,e3⟩ := qm31_add_refines (arrayAt a ⟨3,by scalar_tac⟩) sum (ha _) hs
  have h0' : aspis_core.field.QM31.add (arrayAt a 0) sum = .ok b0 := h0
  have h1' : aspis_core.field.QM31.add (arrayAt a 1) sum = .ok b1 := h1
  let b := Array.make 4#usize [b0,b1,b2,b3]
  have hm := contract external_linear_packed.closure.Insts.CoreOpsFunctionFnMutTupleQM31QM31 a sum
  have rhs : AspisContracts.CoreArraySliceOps.mapList
      external_linear_packed.closure.Insts.CoreOpsFunctionFnMutTupleQM31QM31 a.val sum =
      .ok ([b0,b1,b2,b3],sum) := by
    conv_lhs => arg 2; rw [state_array4_eta a]
    simp [Array.make,Array.from_val,AspisContracts.CoreArraySliceOps.mapList,
      external_linear_packed.closure.Insts.CoreOpsFunctionFnMutTupleQM31QM31,
      external_linear_packed.closure.Insts.CoreOpsFunctionFnMutTupleQM31QM31.call_mut,
      h0,h1,h2,h3,h0',h1',bind_ok]
  rw [rhs] at hm
  simp only [uncurry,bind_ok] at hm
  have exec : core.array.Array.map
      external_linear_packed.closure.Insts.CoreOpsFunctionFnMutTupleQM31QM31 a sum = .ok b := by
    cases he : core.array.Array.map
        external_linear_packed.closure.Insts.CoreOpsFunctionFnMutTupleQM31QM31 a sum with
    | ret arr =>
      simp [he,bind_tc_eq] at hm
      congr 1; apply Aeneas.Std.Array.ext _ _; exact hm
    | vis e k => simp [he] at hm
    | div => simp [he] at hm
  refine ⟨b,exec,?_,?_⟩
  · intro j
    have hj : j.val<4 := j.isLt
    generalize hv : j.val=k at *
    interval_cases k <;> simp only [b,arrayAt,Array.make,Array.from_val,hv,
      List.getElem_cons_zero,List.getElem_cons_succ] <;> assumption
  · intro j
    have hj : j.val<4 := j.isLt
    generalize hv : j.val=k at *
    interval_cases k <;> simp only [b,arrayAt,Array.make,Array.from_val,hv,
      List.getElem_cons_zero,List.getElem_cons_succ] <;> first | exact e0 | exact e1 | exact e2 | exact e3

#print axioms state_array4_eta
#print axioms state_packed_map4
end AspisRefine.Semantic
