import SatPayment

noncomputable section
namespace PTOP.Satisfier
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP
open PTOP.AspisPrivacyCertificate62

/-- Five exact hypotheses at the exported payment's input and witness.
This is a progress statement, not the requested 20-hypothesis inhabitant. -/
theorem real_payment_five :
    PVSim.Causal.sourcePublicCheck Payment.publicInput = true ∧
    Payment.pre ∈ PTOP.TypedSpecPivot.typedColumns base ∧
    (∀ m k, allocateWeights m k = true) ∧
    (∀ q, allocateEvaluation q = true) ∧
    KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 walletMu 190 walletNu :=
  ⟨Payment.guard, Payment.hpre, weights_total, evaluation_total, wallet_product⟩

#print axioms real_payment_five
end PTOP.Satisfier
end
