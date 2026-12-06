import ComposeCheckZeroFold
import ComposeCheckZeroBalancedPre

noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeCheckZero
open EarlyRows
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq
variable {F : Type} [Field F]

def endpointKey (ep : R0P.CopyLink → R0P.CopyEndpoint) (l : R0P.CopyLink) : Fin 1024 × Fin 2 :=
  ((ep l).row,(ep l).slot)

def tagSlot (ep : R0P.CopyLink → R0P.CopyEndpoint) (r : Fin 1024) (k : Fin 2) : F :=
  (R0P.copyLinks.map (fun l => if endpointKey ep l = (r,k) then (l.tag : F) else 0)).sum

def weightSlot (pub : R0P.Public F) (ep : R0P.CopyLink → R0P.CopyEndpoint)
    (r : Fin 1024) (k : Fin 2) : F :=
  (R0P.copyLinks.map (fun l => if endpointKey ep l = (r,k) then
    R0P.copyLinkWeight l pub.nextPairIndex pub.variant else 0)).sum

def tagRow (pub : R0P.Public F) (r : Fin 1024) : R0P.CopyRowExtension F :=
  ⟨tagSlot R0P.CopyLink.producer r,weightSlot pub R0P.CopyLink.producer r,
    tagSlot R0P.CopyLink.consumer r,weightSlot pub R0P.CopyLink.consumer r⟩

theorem tagRow_total_zero (pub : R0P.Public F) (chi : F) :
    (∑ r : Fin 1024, TraceValidityP.helperRowR (tagRow pub r) chi) = 0 := by
  have hp := sum_slot_terms R0P.copyLinks (endpointKey R0P.CopyLink.producer)
    R0P.copy_producer_slots_nodup (fun l => (l.tag : F))
    (fun l => R0P.copyLinkWeight l pub.nextPairIndex pub.variant) chi
  have hc := sum_slot_terms R0P.copyLinks (endpointKey R0P.CopyLink.consumer)
    R0P.copy_consumer_slots_nodup (fun l => (l.tag : F))
    (fun l => R0P.copyLinkWeight l pub.nextPairIndex pub.variant) chi
  rw [Fintype.sum_prod_type] at hp hc
  simp only [Fin.sum_univ_two] at hp hc
  change (∑ r, ((0 + TraceValidityP.helperTermR chi (tagSlot R0P.CopyLink.producer r 0)
      (weightSlot pub R0P.CopyLink.producer r 0) +
      TraceValidityP.helperTermR chi (tagSlot R0P.CopyLink.producer r 1)
      (weightSlot pub R0P.CopyLink.producer r 1)) -
      TraceValidityP.helperTermR chi (tagSlot R0P.CopyLink.consumer r 0)
      (weightSlot pub R0P.CopyLink.consumer r 0) -
      TraceValidityP.helperTermR chi (tagSlot R0P.CopyLink.consumer r 1)
      (weightSlot pub R0P.CopyLink.consumer r 1))) = 0
  change (∑ r, (TraceValidityP.helperTermR chi (tagSlot R0P.CopyLink.producer r 0)
      (weightSlot pub R0P.CopyLink.producer r 0) +
      TraceValidityP.helperTermR chi (tagSlot R0P.CopyLink.producer r 1)
      (weightSlot pub R0P.CopyLink.producer r 1))) = _ at hp
  change (∑ r, (TraceValidityP.helperTermR chi (tagSlot R0P.CopyLink.consumer r 0)
      (weightSlot pub R0P.CopyLink.consumer r 0) +
      TraceValidityP.helperTermR chi (tagSlot R0P.CopyLink.consumer r 1)
      (weightSlot pub R0P.CopyLink.consumer r 1))) = _ at hc
  simp only [zero_add,Finset.sum_add_distrib,Finset.sum_sub_distrib] at hp hc ⊢
  linear_combination hp - hc

#print axioms tagRow_total_zero
end PTOP.ComposeCheckZero
end
