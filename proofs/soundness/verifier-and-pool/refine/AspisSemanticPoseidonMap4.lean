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

#print axioms state_array4_eta
end AspisRefine.Semantic
