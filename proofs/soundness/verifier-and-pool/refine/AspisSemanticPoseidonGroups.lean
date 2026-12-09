import AspisSemanticPoseidonMat4Row
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.state_only_poseidon

/-- Every group address and offset in the four-group layer is exact on both
supported machine widths. -/
theorem state_group_offsets (g : Usize) (hg : g.val < 4) :
    (Usize.wrapping_mul 4#usize g).val=4*g.val ∧
    (∀ o : Usize, o.val < 4 →
      (Usize.wrapping_add (Usize.wrapping_mul 4#usize g) o).val=4*g.val+o.val) := by
  have hw : 16 < UScalar.size UScalarTy.Usize := by
    rw [UScalar.size_def]
    change 16 < 2^System.Platform.numBits
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have hm : (Usize.wrapping_mul 4#usize g).val=4*g.val := by
    rw [Usize.wrapping_mul_val_eq]
    simp only [show (4#usize).val=4 from by scalar_tac]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨hm,?_⟩
  intro o ho
  rw [Usize.wrapping_add_val_eq,hm]
  exact Nat.mod_eq_of_lt (by omega)

#print axioms state_group_offsets
end AspisRefine.Semantic
