import F2MorningForestDelivery

/-! Factor the forest delivery receipt through the exact callback outputs,
successful envelope framing and the wallet's two-part digest input. -/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace AspisE2E.F2Morning

open Aeneas Aeneas.Std
open AspisR1 SpendRelation
open AspisR1.PublicByteCodec (Bytes)
open AspisE2E.F2Night
open AspisE2E.F2CountExt
open AspisE2E.WitnessHardnessN1 (Key)
open AspisE2E.IdealKeyRecovery (run)
open AspisV8R15.ExactTowerBase (M31Exact)
open AspisV8R19.MemoizedProgramLaw (eval)
open R0P (poseidonPermutation)

attribute [local irreducible] R0P.poseidonPermutation

/-- The two updates supplied to SHA-256 by the wallet. -/
def walletDigestParts (r : Option RecipientCipher) (c : ChangeCipher) : List (List U8) :=
  [deliveryDomain, deliveryCiphertexts r c]

theorem walletDigestParts_flatten (r : Option RecipientCipher) (c : ChangeCipher) :
    (walletDigestParts r c).flatten = deliveryDomain ++ deliveryCiphertexts r c := by
  simp [walletDigestParts]

theorem finishDelivery_success_iff (H : List U8 → DeliveryDigest)
    (sealed : Option (Option RecipientCipher × ChangeCipher)) (d : DeliveryDigest) :
    (finishDelivery H sealed).2 = some d ↔
      ∃ r c, sealed = some (r, c) ∧
        (checkCiphertexts r c).2 = true ∧ H (walletDigestParts r c).flatten = d := by
  cases sealed with
  | none => simp [finishDelivery]
  | some payload =>
    rcases payload with ⟨r, c⟩
    cases hc : (checkCiphertexts r c).2 <;>
      simp [finishDelivery, wrapCiphertexts, hc, eval, walletDigestParts_flatten]

theorem withdrawal_sealFields_receipt (H : List U8 → DeliveryDigest)
    (finishR : SealContext → Option RecipientCipher)
    (finishC : SealContext → Option ChangeCipher)
    (pub : R0P.Public M31Exact) (w : Wspend) (h : Rspend pub w)
    (hv : pub.variant = .withdrawal) (hp : pub.pool ≠ List.replicate 32 0)
    (hd : pub.deploymentDomain ≠ List.replicate 32 0) (hi : pub.nextPairIndex < 524288)
    (hc : pub.change 7 ≠ 0) (c : ChangeCipher)
    (hC : finishC (contextImageFields pub.pool pub.deploymentDomain
      (2 * pub.nextPairIndex) pub.change) = some c)
    (hFrame : validChange c = true) (d : DeliveryDigest)
    (hBound : H (walletDigestParts none c).flatten = d) :
    forestDeliveryReceipt H false true finishR finishC pub w = some d := by
  have hfields := (withdrawal_spend_trace finishR finishC pub w h hv hp hd hi hc).1
  have hs := congrArg Prod.fst (buildWithSeal_spend false true finishR finishC pub w h)
  dsimp only at hs
  rw [hs, hC] at hfields
  apply (finishDelivery_success_iff H _ d).mpr
  exact ⟨none, c, hfields, by simp [checkCiphertexts, hFrame], hBound⟩

theorem transfer_sealFields_receipt (H : List U8 → DeliveryDigest)
    (finishR : SealContext → Option RecipientCipher)
    (finishC : SealContext → Option ChangeCipher)
    (pub : R0P.Public M31Exact) (w : Wspend) (h : Rspend pub w)
    (hv : pub.variant = .privateTransfer) (hp : pub.pool ≠ List.replicate 32 0)
    (hd : pub.deploymentDomain ≠ List.replicate 32 0) (hi : pub.nextPairIndex < 524288)
    (hc : pub.change 7 ≠ 0) (rm : Key) (hrm : pub.recipient = some rm) (hr : rm 7 ≠ 0)
    (r : RecipientCipher) (c : ChangeCipher)
    (hR : finishR (contextImageFields pub.pool pub.deploymentDomain
      (2 * pub.nextPairIndex) rm) = some r)
    (hC : finishC (contextImageFields pub.pool pub.deploymentDomain
      (2 * pub.nextPairIndex + 1) pub.change) = some c)
    (hFrameR : validRecipient r = true) (hFrameC : validChange c = true) (d : DeliveryDigest)
    (hBound : H (walletDigestParts (some r) c).flatten = d) :
    forestDeliveryReceipt H true true finishR finishC pub w = some d := by
  have htrace := transfer_spend_trace finishR finishC pub w h hv hp hd hi hc rm hrm hr
  dsimp only at htrace
  rw [hR, hC] at htrace
  have hfields := congrArg Prod.fst htrace
  dsimp only at hfields
  have hs := congrArg Prod.fst (buildWithSeal_spend true true finishR finishC pub w h)
  dsimp only at hs
  rw [hs] at hfields
  apply (finishDelivery_success_iff H _ d).mpr
  exact ⟨some r, c, hfields, by simp [checkCiphertexts, hFrameC, hFrameR], hBound⟩

#print axioms finishDelivery_success_iff
#print axioms withdrawal_sealFields_receipt
#print axioms transfer_sealFields_receipt
end AspisE2E.F2Morning
