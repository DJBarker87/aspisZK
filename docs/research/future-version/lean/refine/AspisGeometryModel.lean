import AspisAbsField
import R1FirstFold
import R1SecondFoldRestoration

/-! Names the existing model geometry in emitted five-entry order. These are
model theorems, not yet a refinement of fast_domain's constant tables. -/
namespace AspisRefine
open AspisV8R15.ExactTowerBase
open AspisCircleGroupOrder AspisV7ExactOneFoldDomains
open AspisWide.FinalEncoder AspisR1.SecondFoldRestoration

theorem geometry_base_map (z : ZMod AspisCircleGroupOrder.P) :
    algebraMap (ZMod AspisCircleGroupOrder.P) M31Exact z = z := by
  have h : algebraMap (ZMod AspisCircleGroupOrder.P) M31Exact =
      RingHom.id M31Exact := Subsingleton.elim _ _
  rw [h]
  rfl

noncomputable def modelGeometry (u : Fin 262144) (j : Fin 5) : M31Exact :=
  let parent : Fin 65536 := ⟨u.val / 4, by have := u.isLt; omega⟩
  match j.val with
  | 0 => exactCircleX u
  | 1 => exactCircleY u
  | 2 => x0 parent
  | 3 => -x1 parent
  | _ => x2 parent

/-- In particular, the batch inversion domain is satisfied by every model
query, with no assumption about a randomly sampled query. -/
theorem model_geometry_nonzero (u : Fin 262144) (j : Fin 5) :
    modelGeometry u j ≠ 0 := by
  obtain ⟨hx, hy⟩ := AspisR1.FirstFold.fibre_coordinates_nonzero (K := M31Exact) u
  have hj := j.isLt
  rcases j with ⟨j, hj⟩
  interval_cases j <;> simp only [modelGeometry]
  · exact hx
  · exact hy
  · exact x0_ne_zero _
  · exact neg_ne_zero.mpr (x1_ne_zero _)
  · exact x2_ne_zero _

/-- The actual line-node formula, stated in the original model's base field. -/
theorem model_line_node_formula (u : Fin 262144) :
    storedFirstLineX18 u =
      2 * (exactCircleX (K := M31Exact) u) ^ 2 - 1 := by
  simpa only [exactCircleX, geometry_base_map,
    AspisCircleTensorBinding.doubledFactor, pow_one] using
    storedFirstLineX18_eq_doubled u

/-- Slot 3 is the negative inner coordinate, not x1 itself. -/
theorem model_geometry_line_y (u : Fin 65536) :
    storedFirstLineX18 (AspisR1.childIndex u 3) = -(x1 (K := M31Exact) u) := by
  simpa only [x1, geometry_base_map, AspisR1.childIndex,
    AspisV5ComponentCConcreteFoldLinearity.childIndex] using AspisR1.storedLine18_slot3 u

#print axioms geometry_base_map
#print axioms model_geometry_nonzero
#print axioms model_line_node_formula
#print axioms model_geometry_line_y
end AspisRefine
