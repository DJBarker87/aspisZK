import AspisSemBCopyLinks
set_option autoImplicit false
namespace AspisRefine.Semantic
open AspisV8R15.ExactTowerBase

/-- The model fold is linear in each slot. This lemma leaves the entire frozen
registry symbolic and performs no field computation on its concrete entries. -/
theorem semB_copy_endpoint_slot (values weights : Fin 2 → QM31Exact)
    (endpoint : R0P.CopyEndpoint) (tag : Nat) (weight : QM31Exact)
    (patterns : Fin 14 → QM31Exact) (selectors : R0P.CopySelectors QM31Exact) (j : Fin 2) :
    (R0P.copyAccumulateEndpoint values weights endpoint tag weight patterns selectors).1 j=
      values j+(if j=endpoint.slot then
        R0P.copySelectorRow selectors endpoint.row*((tag : QM31Exact)+patterns endpoint.pattern) else 0) ∧
    (R0P.copyAccumulateEndpoint values weights endpoint tag weight patterns selectors).2 j=
      weights j+(if j=endpoint.slot then R0P.copySelectorRow selectors endpoint.row*weight else 0) := by
  classical
  simp only [R0P.copyAccumulateEndpoint,Function.update_apply]
  by_cases h : j=endpoint.slot
  · subst j
    simp only [ite_true,and_self]
  · simp only [if_neg h,if_neg (Ne.symm h),add_zero,and_self]

def semBCopyFoldStep (patterns : Fin 14 → QM31Exact) (selectors : R0P.CopySelectors QM31Exact)
    (index : Nat) (variant : R0P.Variant) (row : R0P.CopyRowExtension QM31Exact)
    (link : R0P.CopyLink) : R0P.CopyRowExtension QM31Exact :=
  let weight := R0P.copyLinkWeight link index variant
  let producer := R0P.copyAccumulateEndpoint row.producerValues row.producerWeights
    link.producer link.tag weight patterns selectors
  let consumer := R0P.copyAccumulateEndpoint row.consumerValues row.consumerWeights
    link.consumer link.tag weight patterns selectors
  ⟨producer.1,producer.2,consumer.1,consumer.2⟩

def semBCopyRowCell (row : R0P.CopyRowExtension QM31Exact) (weight side : Bool) (j : Fin 2) : QM31Exact :=
  if side then (if weight then row.consumerWeights j else row.consumerValues j)
  else (if weight then row.producerWeights j else row.producerValues j)

def semBCopyLinkCell (patterns : Fin 14 → QM31Exact) (selectors : R0P.CopySelectors QM31Exact)
    (index : Nat) (variant : R0P.Variant) (weight side : Bool) (j : Fin 2) (link : R0P.CopyLink) : QM31Exact :=
  let endpoint := if side then link.consumer else link.producer
  if j=endpoint.slot then R0P.copySelectorRow selectors endpoint.row*
    (if weight then R0P.copyLinkWeight link index variant else (link.tag : QM31Exact)+patterns endpoint.pattern)
  else 0

theorem semB_copy_fold_step (patterns : Fin 14 → QM31Exact) (selectors : R0P.CopySelectors QM31Exact)
    (index : Nat) (variant : R0P.Variant) (row : R0P.CopyRowExtension QM31Exact)
    (link : R0P.CopyLink) (weight side : Bool) (j : Fin 2) :
    semBCopyRowCell (semBCopyFoldStep patterns selectors index variant row link) weight side j=
      semBCopyRowCell row weight side j+semBCopyLinkCell patterns selectors index variant weight side j link := by
  cases side <;> cases weight
  all_goals simp only [semBCopyRowCell,semBCopyFoldStep,semBCopyLinkCell,Bool.false_eq_true,ite_false,ite_true]
  · exact (semB_copy_endpoint_slot _ _ _ _ _ _ _ _).1
  · exact (semB_copy_endpoint_slot _ _ _ _ _ _ _ _).2
  · exact (semB_copy_endpoint_slot _ _ _ _ _ _ _ _).1
  · exact (semB_copy_endpoint_slot _ _ _ _ _ _ _ _).2

/-- Closed sum for an arbitrary remaining model registry. -/
theorem semB_copy_fold_sum (links : List R0P.CopyLink) (patterns : Fin 14 → QM31Exact)
    (selectors : R0P.CopySelectors QM31Exact) (index : Nat) (variant : R0P.Variant)
    (row : R0P.CopyRowExtension QM31Exact) (weight side : Bool) (j : Fin 2) :
    semBCopyRowCell (links.foldl (semBCopyFoldStep patterns selectors index variant) row) weight side j=
      semBCopyRowCell row weight side j+
        (links.map (semBCopyLinkCell patterns selectors index variant weight side j)).sum := by
  induction links generalizing row with
  | nil => simp only [List.foldl_nil,List.map_nil,List.sum_nil,add_zero]
  | cons link links ih =>
    simp only [List.foldl_cons,ih,semB_copy_fold_step,List.map_cons,List.sum_cons,add_assoc]

#check semB_copy_endpoint_slot
#check semB_copy_fold_step
#check semB_copy_fold_sum
#print axioms semB_copy_endpoint_slot
#print axioms semB_copy_fold_step
#print axioms semB_copy_fold_sum
end AspisRefine.Semantic
