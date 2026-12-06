import AspisSemBTagSum
import AspisSemBTensorWeightSum
import AspisSemBTensorPatternSum
import AspisSemBEndpointModel
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_terminal
open scoped BigOperators
attribute [local irreducible] semBGroupKey semBPatternKey semBEndpointGroup semBEndpointPattern
  semBEndpointHigh semBModelLink semBNativeLink semBTensorValueGroup semBTensorPatternGroup
  semBTensorWeightGroup semBModelCopyRow R0P.copySelectorRow R0P.copyLinkWeight

def semBModelGroup (side : Bool) (slot : Fin 2) : Fin 4 :=
  ⟨(if side then 2 else 0)+slot.val,by have := slot.isLt; split <;> omega⟩

theorem semB_endpoint_group_choice (i : Fin 136) (side chosen : Bool) (slot : Fin 2) :
    ((semBGroupKey (semBEndpointGroup i side)).1=semBModelGroup chosen slot) ↔
      side=chosen ∧ (semBModelEndpoint (semBModelLink i) side).slot=slot := by
  rw [Fin.ext_iff]
  exact semB_endpoint_group_model i side chosen slot

/-- The tag plus pattern tensor is the model's ordered link fold. -/
theorem semB_tensor_values_model (scratch : Slice aspis_core.field.QM31) (s : Selectors)
    (patterns : Array aspis_core.field.QM31 14#usize) (index : Nat) (variant : R0P.Variant)
    (side : Bool) (slot : Fin 2)
    (hs : ∀ c : Fin 43, semBScratchAbs scratch (60+c.val)=semBTensorSuffix s index variant 0 (60+c.val)) :
    semBTensorValueGroup s (semBModelGroup side slot)+semBTensorPatternGroup scratch s patterns (semBModelGroup side slot)=
      semBModelValue (semBModelCopyRow (fun j => absQM31 (arrayAt patterns j)) (absSelectors s) index variant) side slot := by
  rw [semB_tensor_tag_sum,semB_tensor_pattern_sum scratch s patterns index variant _ hs,←Finset.sum_add_distrib]
  have term (i : Fin 136) (b : Bool) :
      (if (semBGroupKey (semBEndpointGroup i b)).1=semBModelGroup side slot then
        (absQM31 (arrayAt s.high (semBEndpointHigh i b))*((semBNativeLink i).tag.val : QM31Exact))*absQM31 (arrayAt s.low (semBGroupKey (semBEndpointGroup i b)).2) else 0)+
      (if (semBPatternKey (semBEndpointPattern i b)).1=semBModelGroup side slot then
        absQM31 (arrayAt s.high (semBEndpointHigh i b))*(absQM31 (arrayAt s.low (semBPatternKey (semBEndpointPattern i b)).2.2)*absQM31 (arrayAt patterns (semBPatternKey (semBEndpointPattern i b)).2.1)) else 0)=
      if b=side ∧ (semBModelEndpoint (semBModelLink i) b).slot=slot then
        R0P.copySelectorRow (absSelectors s) (semBModelEndpoint (semBModelLink i) b).row*
          (((semBModelLink i).tag : QM31Exact)+absQM31 (arrayAt patterns (semBModelEndpoint (semBModelLink i) b).pattern)) else 0 := by
    have addr := semB_endpoint_address i b
    rw [←addr.2.2.2.2.1,←addr.2.2.2.2.2,semB_endpoint_pattern_model,
      (semB_copy_link_registry i).1]
    simp only [semB_endpoint_group_choice]
    split_ifs with h
    · rw [←semB_endpoint_selector_model s i b]
      ring
    · rw [zero_add]
  simp_rw [term]
  rw [semB_model_row_values,Fintype.sum_prod_type]
  cases side <;> simp only [Fintype.sum_bool,Bool.false_eq_true,Bool.true_eq_false,not_false_eq_true,
    false_and,true_and,ite_false,ite_true,zero_add,add_zero]

/-- The weight tensor is the same model fold, without a binary-selector premise. -/
theorem semB_tensor_weights_model (scratch : Slice aspis_core.field.QM31) (s : Selectors)
    (patterns : Array aspis_core.field.QM31 14#usize) (index : Nat) (variant : R0P.Variant)
    (side : Bool) (slot : Fin 2)
    (hs : ∀ c : Fin 30, semBScratchAbs scratch (30+c.val)=semBTensorSuffix s index variant 0 (30+c.val)) :
    semBTensorWeightGroup scratch s (semBModelGroup side slot)=
      semBModelWeight (semBModelCopyRow (fun j => absQM31 (arrayAt patterns j)) (absSelectors s) index variant) side slot := by
  rw [semB_tensor_weight_sum scratch s index variant _ hs]
  have term (i : Fin 136) (b : Bool) :
      (if (semBGroupKey (semBEndpointGroup i b)).1=semBModelGroup side slot then
        (absQM31 (arrayAt s.high (semBEndpointHigh i b))*R0P.copyLinkWeight (semBModelLink i) index variant)*absQM31 (arrayAt s.low (semBGroupKey (semBEndpointGroup i b)).2) else 0)=
      if b=side ∧ (semBModelEndpoint (semBModelLink i) b).slot=slot then
        R0P.copySelectorRow (absSelectors s) (semBModelEndpoint (semBModelLink i) b).row*R0P.copyLinkWeight (semBModelLink i) index variant else 0 := by
    simp only [semB_endpoint_group_choice]
    split_ifs with h
    · rw [←semB_endpoint_selector_model s i b]; ring
    · rfl
  simp_rw [term]
  rw [semB_model_row_weights,Fintype.sum_prod_type]
  cases side <;> simp only [Fintype.sum_bool,Bool.false_eq_true,Bool.true_eq_false,not_false_eq_true,
    false_and,true_and,ite_false,ite_true,zero_add,add_zero]

#check semB_endpoint_group_choice
#print axioms semB_endpoint_group_choice
#check semB_tensor_values_model
#print axioms semB_tensor_values_model
#check semB_tensor_weights_model
#print axioms semB_tensor_weights_model
end AspisRefine.Semantic
