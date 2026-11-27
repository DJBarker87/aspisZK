import ComposeCheckZeroHelperBalanced

noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.Satisfier.Copy
open PTOP.ComposeCheckZero PTOP.EarlyRows
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local irreducible] R0P.copyLinks
variable {F : Type} [Field F]

/-- Common tagged tuple values; the same value is used at both endpoints. -/
def valueSlot (value : R0P.CopyLink → F) (ep : R0P.CopyLink → R0P.CopyEndpoint)
    (r : Fin 1024) (k : Fin 2) : F :=
  (R0P.copyLinks.map (fun l => if endpointKey ep l = (r,k) then value l else 0)).sum

def matchedRow (pub : R0P.Public F) (value : R0P.CopyLink → F) (r : Fin 1024) : R0P.CopyRowExtension F :=
  ⟨valueSlot value R0P.CopyLink.producer r, weightSlot pub R0P.CopyLink.producer r,
   valueSlot value R0P.CopyLink.consumer r, weightSlot pub R0P.CopyLink.consumer r⟩

/-- A symbolic fold theorem; no concrete registry recurrence is normalized. -/
theorem matched_fold (pub : R0P.Public F) (patterns : Fin 14 → F) (value : R0P.CopyLink → F) (r : Fin 1024)
    (hp : ∀ link ∈ R0P.copyLinks, link.producer.row = r → (link.tag : F) + patterns link.producer.pattern = value link)
    (hc : ∀ link ∈ R0P.copyLinks, link.consumer.row = r → (link.tag : F) + patterns link.consumer.pattern = value link) :
    R0P.copyLinks.foldl
      (R0P.copyAccumulateRow pub patterns (R0P.copySelectors (R0P.rowSel r)))
      ⟨0,0,0,0⟩ = matchedRow pub value r := by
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
          row.producerValues k + if endpointKey R0P.CopyLink.producer link = (r,k) then value link else 0 := by
      intro link hl row
      change (R0P.copyAccumulateEndpoint row.producerValues row.producerWeights link.producer
        link.tag (R0P.copyLinkWeight link pub.nextPairIndex pub.variant) patterns
        (R0P.copySelectors (R0P.rowSel r))).1 k = _
      rw [endpoint_value_projection]
      by_cases hr : link.producer.row = r
      · simp only [endpointKey,Prod.mk.injEq,hr,true_and,hp link hl hr]
      · simp [endpointKey,Prod.mk.injEq,hr]
    have h := fold_project_mem R0P.copyLinks
      (R0P.copyAccumulateRow pub patterns (R0P.copySelectors (R0P.rowSel r)))
      (fun row => row.producerValues k)
      (fun link => if endpointKey R0P.CopyLink.producer link = (r,k) then value link else 0)
      law (⟨0,0,0,0⟩ : R0P.CopyRowExtension F)
    change _ = valueSlot value R0P.CopyLink.producer r k
    simpa only [valueSlot,Pi.zero_apply,zero_add] using h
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
          row.consumerValues k + if endpointKey R0P.CopyLink.consumer link = (r,k) then value link else 0 := by
      intro link hl row
      change (R0P.copyAccumulateEndpoint row.consumerValues row.consumerWeights link.consumer
        link.tag (R0P.copyLinkWeight link pub.nextPairIndex pub.variant) patterns
        (R0P.copySelectors (R0P.rowSel r))).1 k = _
      rw [endpoint_value_projection]
      by_cases hr : link.consumer.row = r
      · simp only [endpointKey,Prod.mk.injEq,hr,true_and,hc link hl hr]
      · simp [endpointKey,Prod.mk.injEq,hr]
    have h := fold_project_mem R0P.copyLinks
      (R0P.copyAccumulateRow pub patterns (R0P.copySelectors (R0P.rowSel r)))
      (fun row => row.consumerValues k)
      (fun link => if endpointKey R0P.CopyLink.consumer link = (r,k) then value link else 0)
      law (⟨0,0,0,0⟩ : R0P.CopyRowExtension F)
    change _ = valueSlot value R0P.CopyLink.consumer r k
    simpa only [valueSlot,Pi.zero_apply,zero_add] using h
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


theorem matched_total_zero (pub : R0P.Public F) (value : R0P.CopyLink → F) (chi : F) :
    (∑ r : Fin 1024, TraceValidityP.helperRowR (matchedRow pub value r) chi) = 0 := by
  have hp := sum_slot_terms R0P.copyLinks (endpointKey R0P.CopyLink.producer)
    R0P.copy_producer_slots_nodup value
    (fun l => R0P.copyLinkWeight l pub.nextPairIndex pub.variant) chi
  have hc := sum_slot_terms R0P.copyLinks (endpointKey R0P.CopyLink.consumer)
    R0P.copy_consumer_slots_nodup value
    (fun l => R0P.copyLinkWeight l pub.nextPairIndex pub.variant) chi
  rw [Fintype.sum_prod_type] at hp hc
  simp only [Fin.sum_univ_two] at hp hc
  change (∑ r, ((0 + TraceValidityP.helperTermR chi (valueSlot value R0P.CopyLink.producer r 0)
      (weightSlot pub R0P.CopyLink.producer r 0) +
      TraceValidityP.helperTermR chi (valueSlot value R0P.CopyLink.producer r 1)
      (weightSlot pub R0P.CopyLink.producer r 1)) -
      TraceValidityP.helperTermR chi (valueSlot value R0P.CopyLink.consumer r 0)
      (weightSlot pub R0P.CopyLink.consumer r 0) -
      TraceValidityP.helperTermR chi (valueSlot value R0P.CopyLink.consumer r 1)
      (weightSlot pub R0P.CopyLink.consumer r 1))) = 0
  change (∑ r, (TraceValidityP.helperTermR chi (valueSlot value R0P.CopyLink.producer r 0)
      (weightSlot pub R0P.CopyLink.producer r 0) +
      TraceValidityP.helperTermR chi (valueSlot value R0P.CopyLink.producer r 1)
      (weightSlot pub R0P.CopyLink.producer r 1))) = _ at hp
  change (∑ r, (TraceValidityP.helperTermR chi (valueSlot value R0P.CopyLink.consumer r 0)
      (weightSlot pub R0P.CopyLink.consumer r 0) +
      TraceValidityP.helperTermR chi (valueSlot value R0P.CopyLink.consumer r 1)
      (weightSlot pub R0P.CopyLink.consumer r 1))) = _ at hc
  simp only [zero_add,Finset.sum_add_distrib,Finset.sum_sub_distrib] at hp hc ⊢
  linear_combination hp - hc


#print axioms matched_fold
#print axioms matched_total_zero
end PTOP.Satisfier.Copy
end
