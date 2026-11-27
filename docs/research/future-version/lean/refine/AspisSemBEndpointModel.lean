import AspisSemBCopyFoldModel
import AspisSemBEndpointAddress
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open scoped BigOperators
attribute [local irreducible] semBNativeLink semBModelLink semBGroupKey semBPatternKey semBEndpointGroup semBEndpointPattern

theorem semB_endpoint_model_fields (i : Fin 136) (side : Bool) :
    (semBNativeEndpoint i side).row.val=(semBModelEndpoint (semBModelLink i) side).row.val ∧
    (semBNativeEndpoint i side).slot.val=(semBModelEndpoint (semBModelLink i) side).slot.val ∧
    (semBNativeEndpoint i side).pattern.val=(semBModelEndpoint (semBModelLink i) side).pattern.val := by
  have reg := semB_copy_link_registry i
  cases side
  · exact ⟨reg.2.2.2.1,reg.2.2.2.2.1,reg.2.2.2.2.2.1⟩
  · exact ⟨reg.2.2.2.2.2.2.1,reg.2.2.2.2.2.2.2.1,reg.2.2.2.2.2.2.2.2⟩

theorem semB_endpoint_selector_model (s : Selectors) (i : Fin 136) (side : Bool) :
    absQM31 (arrayAt s.high (semBEndpointHigh i side))*absQM31 (arrayAt s.low (semBGroupKey (semBEndpointGroup i side)).2)=
      R0P.copySelectorRow (absSelectors s) (semBModelEndpoint (semBModelLink i) side).row := by
  have row := (semB_endpoint_model_fields i side).1
  have low := (semB_endpoint_group_key i side).2
  unfold R0P.copySelectorRow absSelectors
  have highEq : semBEndpointHigh i side=⟨(semBModelEndpoint (semBModelLink i) side).row.val/16,by have := (semBModelEndpoint (semBModelLink i) side).row.isLt; omega⟩ := by
    apply Fin.ext
    change (semBNativeEndpoint i side).row.val/16=_
    rw [row]
  have lowEq : (semBGroupKey (semBEndpointGroup i side)).2=⟨(semBModelEndpoint (semBModelLink i) side).row.val%16,by omega⟩ := by
    apply Fin.ext
    rw [low,row]
  rw [highEq,lowEq]

theorem semB_endpoint_pattern_model (i : Fin 136) (side : Bool) :
    (semBPatternKey (semBEndpointPattern i side)).2.1=(semBModelEndpoint (semBModelLink i) side).pattern := by
  apply Fin.ext
  rw [(semB_endpoint_pattern_key i side).2.1,(semB_endpoint_model_fields i side).2.2]

/-- The source's side-plus-slot group equals the actual model endpoint slot. -/
theorem semB_endpoint_group_model (i : Fin 136) (side chosen : Bool) (slot : Fin 2) :
    ((semBGroupKey (semBEndpointGroup i side)).1.val=(if chosen then 2 else 0)+slot.val) ↔
      side=chosen ∧ (semBModelEndpoint (semBModelLink i) side).slot=slot := by
  rw [(semB_endpoint_group_key i side).1,(semB_endpoint_model_fields i side).2.1]
  have h := (semBModelEndpoint (semBModelLink i) side).slot.isLt
  have hs := slot.isLt
  cases side <;> cases chosen <;> simp [Fin.ext_iff] at * <;> omega

#check semB_endpoint_model_fields
#print axioms semB_endpoint_model_fields
#check semB_endpoint_selector_model
#print axioms semB_endpoint_selector_model
#check semB_endpoint_pattern_model
#print axioms semB_endpoint_pattern_model
#check semB_endpoint_group_model
#print axioms semB_endpoint_group_model
end AspisRefine.Semantic
