import F2MorningSealObservable

/-! Sealing order and its bridge to the existing delivery checker once
the wallet has produced the admitted typed note and context inputs. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning

open Aeneas Aeneas.Std AspisE2E.F2Night

structure RecipientSealCall where
  input : NoteSealInput
  recipient : ExactBytes 1216
  entropy : Option (ExactBytes 64)

def sealOutputs (p : NoteSealPrimitives) (recipient : Option RecipientSealCall)
    (change : NoteSealInput) (changeKey : ExactBytes 32) (changeEntropy : Option (ExactBytes 24)) :
    Except SealFailure DeliveryPayload := do
  let r ← match recipient with
    | none => pure none
    | some call => some <$> sealRecipientPrimitives p call.input call.recipient call.entropy
  let c ← sealChangePayload p change changeKey changeEntropy
  return (r, c)

theorem sealOutputs_recipient_error (p : NoteSealPrimitives) (r : RecipientSealCall)
    (c : NoteSealInput) (key : ExactBytes 32) (entropy : Option (ExactBytes 24))
    (err : SealFailure) (hr : sealRecipientPrimitives p r.input r.recipient r.entropy = .error err) :
    sealOutputs p (some r) c key entropy = .error err := by
  simp only [sealOutputs, hr]
  rfl

theorem sealRecipientPrimitives_success_valid (p : NoteSealPrimitives) (i : NoteSealInput)
    (pk : ExactBytes 1216) (entropy : Option (ExactBytes 64)) (r : RecipientCipher)
    (h : sealRecipientPrimitives p i pk entropy = .ok r) :
    validRecipient r = true := by
  cases entropy with
  | none => simp [sealRecipientPrimitives] at h
  | some seed =>
    cases hCommit : checkSealCommitment p i with
    | error err =>
      simp only [sealRecipientPrimitives, hCommit] at h
      change Except.error err = Except.ok r at h
      contradiction
    | ok pass =>
      simp [sealRecipientPrimitives, hCommit] at h
      split at h
      · split at h
        · rw [← Except.ok.inj h]
          exact recipientEnvelopeImage_valid _ _
        · contradiction
      · contradiction

theorem sealOutputs_success_recipient_valid (p : NoteSealPrimitives) (recipient : Option RecipientSealCall)
    (c : NoteSealInput) (key : ExactBytes 32) (entropy : Option (ExactBytes 24))
    (r : RecipientCipher) (change : ChangePayload)
    (h : sealOutputs p recipient c key entropy = .ok (some r, change)) :
    validRecipient r = true := by
  cases recipient with
  | none =>
    cases hc : sealChangePayload p c key entropy <;> simp [sealOutputs, hc] at h
  | some call =>
    cases hr : sealRecipientPrimitives p call.input call.recipient call.entropy with
    | error err => rw [sealOutputs_recipient_error p call c key entropy err hr] at h
                   contradiction
    | ok ct =>
      cases hc : sealChangePayload p c key entropy with
      | error err =>
        simp only [sealOutputs, hr, hc] at h
        change Except.error err = Except.ok (some r, change) at h
        contradiction
      | ok payload =>
        simp only [sealOutputs, hr, hc] at h
        have hPair : (some ct, payload) = (some r, change) := Except.ok.inj h
        rw [← Option.some.inj (congrArg Prod.fst hPair)]
        exact sealRecipientPrimitives_success_valid p call.input call.recipient call.entropy ct hr

def deliveryCheckerInput (sealed : Except SealFailure DeliveryPayload) :
    Option (Option RecipientCipher × ChangeCipher) :=
  match sealed with
  | .error _ => none
  | .ok (r, c) => some (r, frameChangePayload c)

def publishedDigest (sealed : Except SealFailure PublishedDelivery) : Option DeliveryDigest :=
  match sealed with
  | .error _ => none
  | .ok (_, _, digest) => some digest

theorem sealOutputs_checked_digest (p : NoteSealPrimitives) (recipient : Option RecipientSealCall)
    (c : NoteSealInput) (key : ExactBytes 32) (entropy : Option (ExactBytes 24))
    (H : List U8 → DeliveryDigest) :
    let sealed := sealOutputs p recipient c key entropy
    (finishDelivery H (deliveryCheckerInput sealed)).2 =
      publishedDigest (publishSealedDelivery H sealed) := by
  dsimp only
  cases h : sealOutputs p recipient c key entropy with
  | error err => rfl
  | ok pair =>
    obtain ⟨r, tag, salt, body⟩ := pair
    apply (finishDelivery_success_iff H _ _).mpr
    refine ⟨r, frameChangePayload (tag, salt, body), rfl, ?_, rfl⟩
    cases r with
    | none =>
      simp [checkCiphertexts, frameChangePayload, changeEnvelopeImage_valid]
    | some ct =>
      have hR := sealOutputs_success_recipient_valid p recipient c key entropy ct (tag, salt, body) h
      simp [checkCiphertexts, frameChangePayload, changeEnvelopeImage_valid, hR]

#print axioms sealOutputs_recipient_error
#print axioms sealRecipientPrimitives_success_valid
#print axioms sealOutputs_success_recipient_valid
#print axioms sealOutputs_checked_digest
end AspisE2E.F2Morning
