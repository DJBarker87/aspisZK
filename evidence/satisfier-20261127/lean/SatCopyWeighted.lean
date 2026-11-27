import SatCopyCore

noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.Satisfier.Copy
open PTOP.ComposeCheckZero
set_option autoImplicit false
set_option maxHeartbeats 400000
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local irreducible] R0P.copyLinks
variable {F : Type} [Field F]

/-- Endpoints may differ on links with zero public weight. -/
def separateRow (pub : R0P.Public F) (p c : R0P.CopyLink → F) (r : Fin 1024) : R0P.CopyRowExtension F :=
  ⟨valueSlot p R0P.CopyLink.producer r, weightSlot pub R0P.CopyLink.producer r,
   valueSlot c R0P.CopyLink.consumer r, weightSlot pub R0P.CopyLink.consumer r⟩

/-- A checker may supply weighted tuple agreement. Pole operands are allowed. -/
theorem weighted_total_zero (pub : R0P.Public F) (p c : R0P.CopyLink → F)
    (agree : ∀ l ∈ R0P.copyLinks,
      R0P.copyLinkWeight (K := F) l pub.nextPairIndex pub.variant = 0 ∨ p l = c l) (chi : F) :
    (∑ r : Fin 1024, TraceValidityP.helperRowR (separateRow pub p c r) chi) = 0 := by
  have hp := sum_slot_terms R0P.copyLinks (endpointKey R0P.CopyLink.producer)
    R0P.copy_producer_slots_nodup p (fun l => R0P.copyLinkWeight (K := F) l pub.nextPairIndex pub.variant) chi
  have hc := sum_slot_terms R0P.copyLinks (endpointKey R0P.CopyLink.consumer)
    R0P.copy_consumer_slots_nodup c (fun l => R0P.copyLinkWeight (K := F) l pub.nextPairIndex pub.variant) chi
  have he : (R0P.copyLinks.map (fun l => TraceValidityP.helperTermR chi (p l)
      (R0P.copyLinkWeight (K := F) l pub.nextPairIndex pub.variant))).sum =
    (R0P.copyLinks.map (fun l => TraceValidityP.helperTermR chi (c l)
      (R0P.copyLinkWeight (K := F) l pub.nextPairIndex pub.variant))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro l hl
    rcases agree l hl with hw | hv
    · rw [hw,helperTerm_zero_weight,helperTerm_zero_weight]
    · rw [hv]
  rw [Fintype.sum_prod_type] at hp hc
  simp only [Fin.sum_univ_two] at hp hc
  change (∑ r, ((0 + TraceValidityP.helperTermR chi (valueSlot p R0P.CopyLink.producer r 0)
    (weightSlot pub R0P.CopyLink.producer r 0) +
    TraceValidityP.helperTermR chi (valueSlot p R0P.CopyLink.producer r 1)
    (weightSlot pub R0P.CopyLink.producer r 1)) -
    TraceValidityP.helperTermR chi (valueSlot c R0P.CopyLink.consumer r 0)
    (weightSlot pub R0P.CopyLink.consumer r 0) -
    TraceValidityP.helperTermR chi (valueSlot c R0P.CopyLink.consumer r 1)
    (weightSlot pub R0P.CopyLink.consumer r 1))) = 0
  change (∑ r, (TraceValidityP.helperTermR chi (valueSlot p R0P.CopyLink.producer r 0)
    (weightSlot pub R0P.CopyLink.producer r 0) +
    TraceValidityP.helperTermR chi (valueSlot p R0P.CopyLink.producer r 1)
    (weightSlot pub R0P.CopyLink.producer r 1))) = _ at hp
  change (∑ r, (TraceValidityP.helperTermR chi (valueSlot c R0P.CopyLink.consumer r 0)
    (weightSlot pub R0P.CopyLink.consumer r 0) +
    TraceValidityP.helperTermR chi (valueSlot c R0P.CopyLink.consumer r 1)
    (weightSlot pub R0P.CopyLink.consumer r 1))) = _ at hc
  simp only [zero_add, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hp hc ⊢
  linear_combination hp - hc + he

#print axioms weighted_total_zero
end PTOP.Satisfier.Copy
end
