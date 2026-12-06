import AspisPrefixCandidates
import PublicSimAdapter

/-! Bind the public view from the native instance's actual projections.
Availability is not implied by WitnessValid and stays a named family premise. -/
noncomputable section
open Classical
set_option autoImplicit false
namespace ManySpend.AdaptivePublic
open V1Close ManySpend.PublicSampler ManySpend.PrefixCandidates
open PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PVSim.Causal
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool}
variable (P : PublicProtocol pivot F E)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)

/-- Name the source constructor's protocol variant through a projection,
without repeating its current wire numeral. The reference is irrelevant. -/
def sourceVariant (reference : Start F) : Fin 256 :=
  (candidateData P aw ae reference.witness reference.publicInput reference.wallet).s.variant

theorem candidate_variant (reference : Start F) (w : ManySpend.Witness F)
    (x : AspisRR.Public) (st : WalletStore) :
    (candidateData P aw ae w x st).s.variant = sourceVariant P aw ae reference := rfl

theorem sourceVariant_reference (a b : Start F) :
    sourceVariant P aw ae a = sourceVariant P aw ae b := rfl

theorem candidate_available (w : ManySpend.Witness F) (x : AspisRR.Public)
    (st : WalletStore) (k : Nat) :
    ((candidateData P aw ae w x st).s.data k).available = (w.data k).available := rfl

/-- The complete view binding requires only that the native family's unchanged
availability function be the chosen public ready function. Initial nonces and
history remain the actual selected native store. -/
theorem candidate_view (reference : Start F) (ready : AspisRR.Public → Nat → Fin 16 → Bool)
    (w : ManySpend.Witness F) (x : AspisRR.Public) (st : WalletStore)
    (available : ∀ k, (w.data k).available = ready x k) :
    pubView (candidateData P aw ae w x st).s (candidateData P aw ae w x st).store =
      adapterView (fun _ => sourceVariant P aw ae reference) (fun x _ => ready x) x st := by
  change PublicView.mk x _ ⟨(fun k => (w.data k).available),st.nonces,st.history⟩ =
    PublicView.mk x _ ⟨ready x,st.nonces,st.history⟩
  rw [show (fun k => (w.data k).available) = ready x from funext available]
  rfl

/-- This instance discharges both selected-store and suffix-store availability
alignment for every request, including publicly denied requests. -/
theorem ready_store_independent (ready : AspisRR.Public → Nat → Fin 16 → Bool)
    (x : AspisRR.Public) (st ss : WalletStore) :
    (fun x (_ : WalletStore) => ready x) x st = (fun x (_ : WalletStore) => ready x) x ss := rfl

end ManySpend.AdaptivePublic
end
#print axioms ManySpend.AdaptivePublic.candidate_variant
#print axioms ManySpend.AdaptivePublic.sourceVariant_reference
#print axioms ManySpend.AdaptivePublic.candidate_available
#print axioms ManySpend.AdaptivePublic.candidate_view
#print axioms ManySpend.AdaptivePublic.ready_store_independent
