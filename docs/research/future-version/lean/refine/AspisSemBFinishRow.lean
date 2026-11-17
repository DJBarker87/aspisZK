import AspisSemBTensorModel
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_terminal
attribute [local irreducible] semBModelCopyRow

def semBFinishRow (values weights : Array aspis_core.field.QM31 4#usize) : CopyRowExtension :=
  { producer_values := Array.make 2#usize [arrayAt values ⟨0,by scalar_tac⟩,arrayAt values ⟨1,by scalar_tac⟩]
    producer_weights := Array.make 2#usize [arrayAt weights ⟨0,by scalar_tac⟩,arrayAt weights ⟨1,by scalar_tac⟩]
    consumer_values := Array.make 2#usize [arrayAt values ⟨2,by scalar_tac⟩,arrayAt values ⟨3,by scalar_tac⟩]
    consumer_weights := Array.make 2#usize [arrayAt weights ⟨2,by scalar_tac⟩,arrayAt weights ⟨3,by scalar_tac⟩] }

theorem semB_finish_row_value (values weights : Array aspis_core.field.QM31 4#usize) (side : Bool) (slot : Fin 2) :
    semBModelValue (semBCopyRow (semBFinishRow values weights)) side slot=absQM31 (arrayAt values (semBModelGroup side slot)) := by
  cases side <;> fin_cases slot <;> rfl

theorem semB_finish_row_weight (values weights : Array aspis_core.field.QM31 4#usize) (side : Bool) (slot : Fin 2) :
    semBModelWeight (semBCopyRow (semBFinishRow values weights)) side slot=absQM31 (arrayAt weights (semBModelGroup side slot)) := by
  cases side <;> fin_cases slot <;> rfl

/-- Complete tensor-to-model row identity, with the scratch invariant supplied
by the proved scratch builder at the caller. -/
theorem semB_finish_row_model (scratch : Slice aspis_core.field.QM31) (s : Selectors)
    (patterns : Array aspis_core.field.QM31 14#usize) (index : Nat) (variant : R0P.Variant)
    (values weights : Array aspis_core.field.QM31 4#usize)
    (hv : ∀ j, absQM31 (arrayAt values j)=semBTensorValueGroup s j+semBTensorPatternGroup scratch s patterns j)
    (hw : ∀ j, absQM31 (arrayAt weights j)=semBTensorWeightGroup scratch s j)
    (hs : ∀ j : Fin 103, semBScratchAbs scratch j.val=semBTensorSuffix s index variant 0 j.val) :
    semBCopyRow (semBFinishRow values weights)=
      semBModelCopyRow (fun j => absQM31 (arrayAt patterns j)) (absSelectors s) index variant := by
  have ev (side : Bool) (slot : Fin 2) : semBModelValue (semBCopyRow (semBFinishRow values weights)) side slot=
      semBModelValue (semBModelCopyRow (fun j => absQM31 (arrayAt patterns j)) (absSelectors s) index variant) side slot := by
    rw [semB_finish_row_value,hv]
    exact semB_tensor_values_model scratch s patterns index variant side slot (fun c => hs ⟨60+c.val,by have := c.isLt; omega⟩)
  have ew (side : Bool) (slot : Fin 2) : semBModelWeight (semBCopyRow (semBFinishRow values weights)) side slot=
      semBModelWeight (semBModelCopyRow (fun j => absQM31 (arrayAt patterns j)) (absSelectors s) index variant) side slot := by
    rw [semB_finish_row_weight,hw]
    exact semB_tensor_weights_model scratch s patterns index variant side slot (fun c => hs ⟨30+c.val,by have := c.isLt; omega⟩)
  have rowExt (x y : R0P.CopyRowExtension QM31Exact)
      (hval : ∀ side slot, semBModelValue x side slot=semBModelValue y side slot)
      (hweight : ∀ side slot, semBModelWeight x side slot=semBModelWeight y side slot) : x=y := by
    cases x with
    | mk a b c d =>
      cases y with
      | mk a' b' c' d' =>
        have ha : a=a' := funext (hval false)
        have hb : b=b' := funext (hweight false)
        have hc : c=c' := funext (hval true)
        have hd : d=d' := funext (hweight true)
        cases ha; cases hb; cases hc; cases hd
        rfl
  exact rowExt _ _ ev ew

#check semB_finish_row_value
#print axioms semB_finish_row_value
#check semB_finish_row_weight
#print axioms semB_finish_row_weight
#check semB_finish_row_model
#print axioms semB_finish_row_model
end AspisRefine.Semantic
