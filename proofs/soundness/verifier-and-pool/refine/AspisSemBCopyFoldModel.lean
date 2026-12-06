import AspisSemBCopyResidual
import AspisSemBCopyLinks
import AspisSemBMaskAlgebra
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open scoped BigOperators
attribute [local irreducible] R0P.copyLinks R0P.copyLinkWeight R0P.copySelectorRow

/-- Additive observation of a state fold; no execution fact is assumed. -/
theorem semB_fold_observe {α β : Type} (xs : List α) (step : β → α → β)
    (observe : β → QM31Exact) (term : α → QM31Exact)
    (hstep : ∀ b a, observe (step b a)=observe b+term a) (initial : β) :
    observe (xs.foldl step initial)=observe initial+(xs.map term).sum := by
  induction xs generalizing initial with
  | nil => simp only [List.foldl_nil,List.map_nil,List.sum_nil,add_zero]
  | cons x xs ih => rw [List.foldl_cons,ih,hstep,List.map_cons,List.sum_cons,add_assoc]

def semBModelCopyStep (patterns : Fin 14 → QM31Exact) (s : R0P.CopySelectors QM31Exact)
    (index : Nat) (variant : R0P.Variant) (row : R0P.CopyRowExtension QM31Exact) (link : R0P.CopyLink) : R0P.CopyRowExtension QM31Exact :=
  let weight := R0P.copyLinkWeight link index variant
  let producer := R0P.copyAccumulateEndpoint row.producerValues row.producerWeights link.producer link.tag weight patterns s
  let consumer := R0P.copyAccumulateEndpoint row.consumerValues row.consumerWeights link.consumer link.tag weight patterns s
  ⟨producer.1,producer.2,consumer.1,consumer.2⟩

def semBModelCopyRow (patterns : Fin 14 → QM31Exact) (s : R0P.CopySelectors QM31Exact)
    (index : Nat) (variant : R0P.Variant) : R0P.CopyRowExtension QM31Exact :=
  R0P.copyLinks.foldl (semBModelCopyStep patterns s index variant) ⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0⟩

def semBModelEndpoint (link : R0P.CopyLink) (side : Bool) : R0P.CopyEndpoint :=
  if side then link.consumer else link.producer

def semBModelValue (row : R0P.CopyRowExtension QM31Exact) (side : Bool) (slot : Fin 2) : QM31Exact :=
  if side then row.consumerValues slot else row.producerValues slot

def semBModelWeight (row : R0P.CopyRowExtension QM31Exact) (side : Bool) (slot : Fin 2) : QM31Exact :=
  if side then row.consumerWeights slot else row.producerWeights slot

theorem semB_model_row_values (patterns : Fin 14 → QM31Exact) (s : R0P.CopySelectors QM31Exact)
    (index : Nat) (variant : R0P.Variant) (side : Bool) (slot : Fin 2) :
    semBModelValue (semBModelCopyRow patterns s index variant) side slot=
      ∑ i : Fin 136, if (semBModelEndpoint (semBModelLink i) side).slot=slot then
        R0P.copySelectorRow s (semBModelEndpoint (semBModelLink i) side).row*
          ((semBModelLink i).tag+patterns (semBModelEndpoint (semBModelLink i) side).pattern) else 0 := by
  let term := fun link : R0P.CopyLink => if (semBModelEndpoint link side).slot=slot then
    R0P.copySelectorRow s (semBModelEndpoint link side).row*((link.tag : QM31Exact)+patterns (semBModelEndpoint link side).pattern) else 0
  have step (row : R0P.CopyRowExtension QM31Exact) (link : R0P.CopyLink) :
      semBModelValue (semBModelCopyStep patterns s index variant row link) side slot=
        semBModelValue row side slot+term link := by
    cases side <;> simp only [semBModelValue,semBModelCopyStep,semBModelEndpoint,term,R0P.copyAccumulateEndpoint,Bool.false_eq_true,ite_false,ite_true]
    all_goals simp only [Function.update_apply]
    all_goals split_ifs <;> simp_all [eq_comm]
  unfold semBModelCopyRow
  rw [semB_fold_observe _ _ (fun row => semBModelValue row side slot) term step]
  have reg : List.ofFn semBModelLink=R0P.copyLinks := by
    apply List.ext_getElem
    · simp only [List.length_ofFn,semB_copy_links_length]
    · intro i hi hj; simp only [List.getElem_ofFn,semBModelLink]
  rw [←reg,List.map_ofFn,List.sum_ofFn]
  have zero : semBModelValue (⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0⟩ : R0P.CopyRowExtension QM31Exact) side slot=0 := by cases side <;> rfl
  rw [zero,zero_add]
  rfl

theorem semB_model_row_weights (patterns : Fin 14 → QM31Exact) (s : R0P.CopySelectors QM31Exact)
    (index : Nat) (variant : R0P.Variant) (side : Bool) (slot : Fin 2) :
    semBModelWeight (semBModelCopyRow patterns s index variant) side slot=
      ∑ i : Fin 136, if (semBModelEndpoint (semBModelLink i) side).slot=slot then
        R0P.copySelectorRow s (semBModelEndpoint (semBModelLink i) side).row*
          R0P.copyLinkWeight (semBModelLink i) index variant else 0 := by
  let term := fun link : R0P.CopyLink => if (semBModelEndpoint link side).slot=slot then
    R0P.copySelectorRow s (semBModelEndpoint link side).row*R0P.copyLinkWeight link index variant else 0
  have step (row : R0P.CopyRowExtension QM31Exact) (link : R0P.CopyLink) :
      semBModelWeight (semBModelCopyStep patterns s index variant row link) side slot=
        semBModelWeight row side slot+term link := by
    cases side <;> simp only [semBModelWeight,semBModelCopyStep,semBModelEndpoint,term,R0P.copyAccumulateEndpoint,Bool.false_eq_true,ite_false,ite_true]
    all_goals simp only [Function.update_apply]
    all_goals split_ifs <;> simp_all [eq_comm]
  unfold semBModelCopyRow
  rw [semB_fold_observe _ _ (fun row => semBModelWeight row side slot) term step]
  have reg : List.ofFn semBModelLink=R0P.copyLinks := by
    apply List.ext_getElem
    · simp only [List.length_ofFn,semB_copy_links_length]
    · intro i hi hj; simp only [List.getElem_ofFn,semBModelLink]
  rw [←reg,List.map_ofFn,List.sum_ofFn]
  have zero : semBModelWeight (⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0⟩ : R0P.CopyRowExtension QM31Exact) side slot=0 := by cases side <;> rfl
  rw [zero,zero_add]
  rfl

#check semB_fold_observe
#print axioms semB_fold_observe
#check semB_model_row_weights
#print axioms semB_model_row_weights
#check semB_model_row_values
#print axioms semB_model_row_values
end AspisRefine.Semantic
