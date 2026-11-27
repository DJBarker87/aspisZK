import AspisSemBFiniteScatter
import AspisSemBScratchModel
import AspisSemBTensorRegistry
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_terminal
open scoped BigOperators
attribute [local irreducible] semBGroupKey semBEndpointGroup semBEndpointHigh semBModelLink semBTensorSuffix

/-- Weight-coordinate grouping of the actual scratch invariant. -/
theorem semB_tensor_weight_sum (scratch : Slice aspis_core.field.QM31) (s : Selectors)
    (index : Nat) (variant : R0P.Variant) (g : Fin 4)
    (hs : ∀ c : Fin 30, semBScratchAbs scratch (30+c.val)=semBTensorSuffix s index variant 0 (30+c.val)) :
    semBTensorWeightGroup scratch s g=∑ p : Fin 136 × Bool,
      if (semBGroupKey (semBEndpointGroup p.1 p.2)).1=g then
        (absQM31 (arrayAt s.high (semBEndpointHigh p.1 p.2))*R0P.copyLinkWeight (semBModelLink p.1) index variant)*
          absQM31 (arrayAt s.low (semBGroupKey (semBEndpointGroup p.1 p.2)).2) else 0 := by
  have cells (c : Fin 30) : semBScratchAbs scratch (30+c.val)=∑ p : Fin 136 × Bool,
      if semBEndpointGroup p.1 p.2=c then
        absQM31 (arrayAt s.high (semBEndpointHigh p.1 p.2))*R0P.copyLinkWeight (semBModelLink p.1) index variant else 0 := by
    rw [hs c,semB_tensor_weight_cell]
    exact semB_pair_sum (fun i side => if semBEndpointGroup i side=c then
      absQM31 (arrayAt s.high (semBEndpointHigh i side))*R0P.copyLinkWeight (semBModelLink i) index variant else 0)
  calc
    _=∑ c : Fin 30, if (semBGroupKey c).1=g then
      (∑ p : Fin 136 × Bool, if semBEndpointGroup p.1 p.2=c then
        absQM31 (arrayAt s.high (semBEndpointHigh p.1 p.2))*R0P.copyLinkWeight (semBModelLink p.1) index variant else 0)*
          absQM31 (arrayAt s.low (semBGroupKey c).2) else 0 := by
      unfold semBTensorWeightGroup
      rw [semB_range_fin _ _ _ 30 (semB_tensor_group_bound _)]
      apply Finset.sum_congr rfl
      intro c hc
      simp only [semB_tensor_group_interval,semBTensorLow,dif_pos c.isLt,cells]
    _=_ := semB_finite_scatter (fun p : Fin 136 × Bool => semBEndpointGroup p.1 p.2)
      (fun c => (semBGroupKey c).1) g _ _

#check semB_tensor_weight_sum
#print axioms semB_tensor_weight_sum
end AspisRefine.Semantic
