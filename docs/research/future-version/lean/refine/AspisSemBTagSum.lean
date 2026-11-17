import AspisSemBTagModel
import AspisSemBTensorRegistry
import AspisSemBFiniteScatter
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_terminal
open scoped BigOperators
attribute [local irreducible] semBTagOffset semBTagCoordinate semBTagLink semBTagSide
  semBTagHigh semBGroupKey semBNativeLink semBEndpointHigh semBEndpointGroup semBTagModelTerm

theorem semB_tag_dot_sum (s : Selectors) (c : Fin 30) :
    semBTagDotValue s c=∑ i : Fin 272, if semBTagCoordinate i=c then
      absQM31 (arrayAt s.high (semBTagHigh i))*((semBNativeLink (semBTagLink i)).tag.val : QM31Exact) else 0 := by
  rw [semB_tag_dot_range,semB_range_fin _ _ _ 272 (semB_tag_offset_bounds c).2]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [semB_tag_interval]
  by_cases h : semBTagCoordinate i=c
  · simp only [if_pos h,semBTagModelTerm,dif_pos i.isLt]
  · simp only [if_neg h]

/-- The tag tensor is the endpoint sum, with the frozen sorted registry's
permutation proved rather than presumed. -/
theorem semB_tensor_tag_sum (s : Selectors) (g : Fin 4) :
    semBTensorValueGroup s g=∑ p : Fin 136 × Bool,
      if (semBGroupKey (semBEndpointGroup p.1 p.2)).1=g then
        (absQM31 (arrayAt s.high (semBEndpointHigh p.1 p.2))*((semBNativeLink p.1).tag.val : QM31Exact))*
          absQM31 (arrayAt s.low (semBGroupKey (semBEndpointGroup p.1 p.2)).2) else 0 := by
  have start : semBTensorValueGroup s g=∑ c : Fin 30,
      if (semBGroupKey c).1=g then semBTagDotValue s c*absQM31 (arrayAt s.low (semBGroupKey c).2) else 0 := by
    unfold semBTensorValueGroup
    rw [semB_range_fin _ _ _ 30 (semB_tensor_group_bound _)]
    apply Finset.sum_congr rfl
    intro c hc
    simp only [semB_tensor_group_interval]
    simp only [semBTensorTag,semBTensorLow,dif_pos c.isLt]
  rw [start]
  simp_rw [semB_tag_dot_sum]
  rw [semB_finite_scatter semBTagCoordinate (fun c => (semBGroupKey c).1) g]
  let f := fun p : Fin 136 × Bool => if (semBGroupKey (semBEndpointGroup p.1 p.2)).1=g then
    (absQM31 (arrayAt s.high (semBEndpointHigh p.1 p.2))*((semBNativeLink p.1).tag.val : QM31Exact))*
      absQM31 (arrayAt s.low (semBGroupKey (semBEndpointGroup p.1 p.2)).2) else 0
  calc
    _=∑ i : Fin 272, f (semBTagPairEquiv i) := by
      apply Finset.sum_congr rfl
      intro i hi
      have reg := semB_tag_registry i
      have eh : semBTagHigh i=semBEndpointHigh (semBTagLink i) (semBTagSide i) := by
        apply Fin.ext
        unfold semBEndpointHigh
        exact reg.2.2.1
      simp only [f,semBTagPairEquiv,Equiv.coe_fn_mk,reg.2.2.2.1,eh]
    _=_ := semBTagPairEquiv.sum_comp f

#check semB_tag_dot_sum
#print axioms semB_tag_dot_sum
#check semB_tensor_tag_sum
#print axioms semB_tensor_tag_sum
end AspisRefine.Semantic
