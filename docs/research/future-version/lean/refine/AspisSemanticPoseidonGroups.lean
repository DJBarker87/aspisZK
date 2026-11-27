import AspisSemanticPoseidonMat4Row
import contracts.CoreArraySliceOps_arrayMap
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

/-- Four symbolic extension-limb reads, through the actual map implementation. -/
theorem state_extension_map4 (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (a b c d : aspis_core.field.QM31) :
    core.array.Array.map P.Insts.CoreOpsFunctionFnMutTupleQM31ArrayU324
      (Array.make 4#usize [a,b,c,d]) extension_limbs =
      .ok (Array.make 4#usize [stateLimbs a,stateLimbs b,stateLimbs c,stateLimbs d]) := by
  have hm := contract P.Insts.CoreOpsFunctionFnMutTupleQM31ArrayU324
    (Array.make 4#usize [a,b,c,d]) extension_limbs
  have rhs : AspisContracts.CoreArraySliceOps.mapList
      P.Insts.CoreOpsFunctionFnMutTupleQM31ArrayU324
      (Array.make 4#usize [a,b,c,d]).val extension_limbs =
      .ok ([stateLimbs a,stateLimbs b,stateLimbs c,stateLimbs d],extension_limbs) := by
    simp [Array.make,Array.from_val,AspisContracts.CoreArraySliceOps.mapList,
      P.Insts.CoreOpsFunctionFnMutTupleQM31ArrayU324,
      P.Insts.CoreOpsFunctionFnMutTupleQM31ArrayU324.call_mut,extension_limbs,stateLimbs]
  rw [rhs] at hm
  simp only [uncurry,bind_ok] at hm
  cases he : core.array.Array.map P.Insts.CoreOpsFunctionFnMutTupleQM31ArrayU324
      (Array.make 4#usize [a,b,c,d]) extension_limbs with
  | ret arr =>
    simp [he,bind_tc_eq] at hm
    congr 1
    apply Aeneas.Std.Array.ext _ _
    exact hm
  | vis e k => simp [he] at hm
  | div => simp [he] at hm

#print axioms state_group_offsets
#print axioms state_extension_map4
end AspisRefine.Semantic
