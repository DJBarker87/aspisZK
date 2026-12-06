import PinnedInstanceInterface
import V1OriginalHypotheses

/-! Abstract seven-premise assembly: keep concrete compiler records out of
rewriting tactics. The all-store hypotheses are supplied by AllPayStore. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Classical
namespace ManySpend.OnePayment.AllPayGeneric
open V1Close ManySpend.AdaptivePublic
open PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP
open PTOP.AspisPrivacyCertificate62
open AspisV8R19.SourceDuplexStep
open PVSim.Causal
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool}

/-- The exact PaymentSide structure; no availability or allocator convention
is silently changed. Every abstract hypothesis has a compiled supplier in A. -/
theorem payment_side_of_original (P : PublicProtocol pivot F E)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (w : ManySpend.Witness F) (x : AspisRR.Public) (st0 : WalletStore)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (original : ∀ st, OriginalHypotheses (candidateData P aw ae w x st))
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (epsChk : ℚ) (hEps : 0 ≤ epsChk) :
    PaymentSide P aw ae w x st0 (fun _ t => (w.data t).available) mu nu epsChk := by
  have allStores := fun st => original_to_statement _ (original st) epsChk hEps
  have h0 := original st0
  refine ⟨?_, allStores st0, walletKeys, ?_, ?_, ?_, ?_⟩
  · intro r st hr
    have hx : r.publicInput = x := hr.2
    change StatementHypotheses (candidateData P aw ae w r.publicInput st) epsChk
    rw [hx]
    exact allStores st
  · intro r hr t
    rfl
  · intro r hr
    exact h0.hpre
  · intro r hr
    exact ⟨h0.nodes_distinct_added, h0.helper_balance_added, h0.material_degree_added,
      h0.material_cube_clear_added, h0.padding_support_added, h0.padding_total_added⟩
  · intro r hr
    exact ⟨h0.weights_total, h0.evaluation_total⟩

end ManySpend.OnePayment.AllPayGeneric
end
#print axioms ManySpend.OnePayment.AllPayGeneric.payment_side_of_original
