import ComposeCheckZeroRegistrySum

noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeCheckZero
open EarlyRows
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq
variable {F X Y : Type} [Field F]

theorem fold_project_mem (xs : List X) (step : Y → X → Y) (proj : Y → F) (delta : X → F)
    (law : ∀ x ∈ xs, ∀ y, proj (step y x) = proj y + delta x) (initial : Y) :
    proj (xs.foldl step initial) = proj initial + (xs.map delta).sum := by
  induction xs generalizing initial with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih (fun y hy => law y (List.mem_cons_of_mem x hy)),
      law x (List.mem_cons_self),List.map_cons,List.sum_cons,add_assoc]

theorem tag_fold (pub : R0P.Public F) (patterns : Fin 14 → F) (r : Fin 1024)
    (hp : ∀ link ∈ R0P.copyLinks, link.producer.row = r → patterns link.producer.pattern = 0)
    (hc : ∀ link ∈ R0P.copyLinks, link.consumer.row = r → patterns link.consumer.pattern = 0) :
    R0P.copyLinks.foldl
      (R0P.copyAccumulateRow pub patterns (R0P.copySelectors (R0P.rowSel r)))
      ⟨0,0,0,0⟩ = tagRow pub r := by
  have extRow (x y : R0P.CopyRowExtension F)
      (a : ∀ i, x.producerValues i = y.producerValues i)
      (b : ∀ i, x.producerWeights i = y.producerWeights i)
      (c : ∀ i, x.consumerValues i = y.consumerValues i)
      (d : ∀ i, x.consumerWeights i = y.consumerWeights i) : x = y := by
    cases x; cases y
    cases funext a; cases funext b; cases funext c; cases funext d
    rfl
  apply extRow
  · intro k
    have law : ∀ link ∈ R0P.copyLinks, ∀ row : R0P.CopyRowExtension F,
        (R0P.copyAccumulateRow pub patterns (R0P.copySelectors (R0P.rowSel r)) row link).producerValues k =
          row.producerValues k + if endpointKey R0P.CopyLink.producer link = (r,k) then (link.tag : F) else 0 := by
      intro link hl row
      change (R0P.copyAccumulateEndpoint row.producerValues row.producerWeights link.producer
        link.tag (R0P.copyLinkWeight link pub.nextPairIndex pub.variant) patterns
        (R0P.copySelectors (R0P.rowSel r))).1 k = _
      rw [endpoint_value_projection]
      by_cases hr : link.producer.row = r
      · simp only [endpointKey,Prod.mk.injEq,hr,true_and,hp link hl hr,add_zero]
      · simp [endpointKey,Prod.mk.injEq,hr]
    have h := fold_project_mem R0P.copyLinks
      (R0P.copyAccumulateRow pub patterns (R0P.copySelectors (R0P.rowSel r)))
      (fun row => row.producerValues k)
      (fun link => if endpointKey R0P.CopyLink.producer link = (r,k) then (link.tag : F) else 0)
      law (⟨0,0,0,0⟩ : R0P.CopyRowExtension F)
    change _ = tagSlot R0P.CopyLink.producer r k
    simpa only [tagSlot,Pi.zero_apply,zero_add] using h
  · intro k
    have law : ∀ link ∈ R0P.copyLinks, ∀ row : R0P.CopyRowExtension F,
        (R0P.copyAccumulateRow pub patterns (R0P.copySelectors (R0P.rowSel r)) row link).producerWeights k =
          row.producerWeights k + if endpointKey R0P.CopyLink.producer link = (r,k) then R0P.copyLinkWeight link pub.nextPairIndex pub.variant else 0 := by
      intro link hl row
      change (R0P.copyAccumulateEndpoint row.producerValues row.producerWeights link.producer
        link.tag (R0P.copyLinkWeight link pub.nextPairIndex pub.variant) patterns
        (R0P.copySelectors (R0P.rowSel r))).2 k = _
      rw [endpoint_weight_projection]
      simp only [endpointKey,Prod.mk.injEq]
    have h := fold_project_mem R0P.copyLinks
      (R0P.copyAccumulateRow pub patterns (R0P.copySelectors (R0P.rowSel r)))
      (fun row => row.producerWeights k)
      (fun link => if endpointKey R0P.CopyLink.producer link = (r,k) then R0P.copyLinkWeight link pub.nextPairIndex pub.variant else 0)
      law (⟨0,0,0,0⟩ : R0P.CopyRowExtension F)
    change _ = weightSlot pub R0P.CopyLink.producer r k
    simpa only [weightSlot,Pi.zero_apply,zero_add] using h
  · intro k
    have law : ∀ link ∈ R0P.copyLinks, ∀ row : R0P.CopyRowExtension F,
        (R0P.copyAccumulateRow pub patterns (R0P.copySelectors (R0P.rowSel r)) row link).consumerValues k =
          row.consumerValues k + if endpointKey R0P.CopyLink.consumer link = (r,k) then (link.tag : F) else 0 := by
      intro link hl row
      change (R0P.copyAccumulateEndpoint row.consumerValues row.consumerWeights link.consumer
        link.tag (R0P.copyLinkWeight link pub.nextPairIndex pub.variant) patterns
        (R0P.copySelectors (R0P.rowSel r))).1 k = _
      rw [endpoint_value_projection]
      by_cases hr : link.consumer.row = r
      · simp only [endpointKey,Prod.mk.injEq,hr,true_and,hc link hl hr,add_zero]
      · simp [endpointKey,Prod.mk.injEq,hr]
    have h := fold_project_mem R0P.copyLinks
      (R0P.copyAccumulateRow pub patterns (R0P.copySelectors (R0P.rowSel r)))
      (fun row => row.consumerValues k)
      (fun link => if endpointKey R0P.CopyLink.consumer link = (r,k) then (link.tag : F) else 0)
      law (⟨0,0,0,0⟩ : R0P.CopyRowExtension F)
    change _ = tagSlot R0P.CopyLink.consumer r k
    simpa only [tagSlot,Pi.zero_apply,zero_add] using h
  · intro k
    have law : ∀ link ∈ R0P.copyLinks, ∀ row : R0P.CopyRowExtension F,
        (R0P.copyAccumulateRow pub patterns (R0P.copySelectors (R0P.rowSel r)) row link).consumerWeights k =
          row.consumerWeights k + if endpointKey R0P.CopyLink.consumer link = (r,k) then R0P.copyLinkWeight link pub.nextPairIndex pub.variant else 0 := by
      intro link hl row
      change (R0P.copyAccumulateEndpoint row.consumerValues row.consumerWeights link.consumer
        link.tag (R0P.copyLinkWeight link pub.nextPairIndex pub.variant) patterns
        (R0P.copySelectors (R0P.rowSel r))).2 k = _
      rw [endpoint_weight_projection]
      simp only [endpointKey,Prod.mk.injEq]
    have h := fold_project_mem R0P.copyLinks
      (R0P.copyAccumulateRow pub patterns (R0P.copySelectors (R0P.rowSel r)))
      (fun row => row.consumerWeights k)
      (fun link => if endpointKey R0P.CopyLink.consumer link = (r,k) then R0P.copyLinkWeight link pub.nextPairIndex pub.variant else 0)
      law (⟨0,0,0,0⟩ : R0P.CopyRowExtension F)
    change _ = weightSlot pub R0P.CopyLink.consumer r k
    simpa only [weightSlot,Pi.zero_apply,zero_add] using h

#print axioms fold_project_mem
#print axioms tag_fold
end PTOP.ComposeCheckZero
end
