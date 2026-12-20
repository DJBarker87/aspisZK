import F2MorningSealExecution
import F2MorningSealReceipt

/-! Observable preparation charges at the typed sealing boundary.
Entropy entries count attempts, including a failed OS call. The SHA
entries record direct SHA-256 salt construction and delivery-digest calls.
HMAC invocations internal to HKDF belong to the primitive interface. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning

open Aeneas Aeneas.Std AspisE2E.F2Night

inductive SealCharge where
  | recipientEntropy
  | recipientCommitCheck
  | recipientSha (input : List U8)
  | changeEntropy
  | changeCommitCheck
  | changeSha (input : List U8)

def recipientSealCharges (p : NoteSealPrimitives) (call : RecipientSealCall) :
    List SealCharge :=
  .recipientEntropy ::
    match call.entropy with
    | none => []
    | some seed =>
      .recipientCommitCheck ::
        match checkSealCommitment p call.input with
        | .error _ => []
        | .ok _ =>
          match p.encapsulate call.recipient seed with
          | none => []
          | some (_, kem) => [.recipientSha (recipientKdfSaltPreimage call.input.context kem)]

def changeSealCharges (p : NoteSealPrimitives) (input : NoteSealInput)
    (entropy : Option (ExactBytes 24)) : List SealCharge :=
  .changeEntropy ::
    match entropy with
    | none => []
    | some salt => .changeCommitCheck ::
        match checkSealCommitment p input with
        | .error _ => []
        | .ok _ => [.changeSha (changeKdfSaltPreimage input.context salt)]

def outputSealCharges (p : NoteSealPrimitives) (recipient : Option RecipientSealCall)
    (change : NoteSealInput) (entropy : Option (ExactBytes 24)) : List SealCharge :=
  match recipient with
  | none => changeSealCharges p change entropy
  | some call => recipientSealCharges p call ++
      match sealRecipientPrimitives p call.input call.recipient call.entropy with
      | .error _ => []
      | .ok _ => changeSealCharges p change entropy

/-- Commitment refusal on the recipient leg follows a successful entropy
read and precedes encapsulation and direct SHA-256. -/
theorem sealRefusal_recipientCommit (p : NoteSealPrimitives)
    (input change : NoteSealInput) (pk : ExactBytes 1216) (seed : ExactBytes 64)
    (key : ExactBytes 32) (entropy : Option (ExactBytes 24)) (err : SealFailure)
    (hCheck : checkSealCommitment p input = .error err) :
    sealOutputs p (some ⟨input, pk, some seed⟩) change key entropy = .error err ∧
      outputSealCharges p (some ⟨input, pk, some seed⟩) change entropy =
        [.recipientEntropy, .recipientCommitCheck] := by
  have hRec : sealRecipientPrimitives p input pk (some seed) = .error err := by
    simp only [sealRecipientPrimitives, hCheck]
    rfl
  exact ⟨sealOutputs_recipient_error p ⟨input, pk, some seed⟩ change key entropy err hRec,
    by simp [outputSealCharges, recipientSealCharges, hRec, hCheck]⟩

/-- Absence of change entropy after a successful recipient seal is an
outer refusal with a consumed recipient seed and one recipient SHA input. -/
theorem sealRefusal_changeEntropy_after_recipient (p : NoteSealPrimitives)
    (input change : NoteSealInput) (pk : ExactBytes 1216) (seed : ExactBytes 64)
    (key : ExactBytes 32) (secret : ExactBytes 32) (kem : ExactBytes 1120)
    (cipher : RecipientCipher) (hc : checkSealCommitment p input = .ok ())
    (hk : p.encapsulate pk seed = some (secret, kem))
    (hs : sealRecipientPrimitives p input pk (some seed) = .ok cipher) :
    sealOutputs p (some ⟨input, pk, some seed⟩) change key none = .error .randomness ∧
      outputSealCharges p (some ⟨input, pk, some seed⟩) change none =
        [.recipientEntropy, .recipientCommitCheck,
         .recipientSha (recipientKdfSaltPreimage input.context kem), .changeEntropy] := by
  constructor
  · simp only [sealOutputs, hs]
    rfl
  · simp [outputSealCharges, recipientSealCharges, changeSealCharges, hs, hk, hc]

/-- Withdrawal change commitment refusal follows entropy but has no
direct SHA-256 charge at this layer. -/
theorem sealRefusal_withdrawalCommit (p : NoteSealPrimitives)
    (input : NoteSealInput) (key : ExactBytes 32) (salt : ExactBytes 24)
    (err : SealFailure) (hc : checkSealCommitment p input = .error err) :
    sealOutputs p none input key (some salt) = .error err ∧
      outputSealCharges p none input (some salt) = [.changeEntropy, .changeCommitCheck] := by
  constructor
  · simp only [sealOutputs, sealChangePayload, hc]
    rfl
  · simp [outputSealCharges, changeSealCharges, hc]

def SealCharge.directShaInput : SealCharge → Option (List U8)
  | .recipientSha bytes | .changeSha bytes => some bytes
  | _ => none

theorem outputSeal_directSha_bound (p : NoteSealPrimitives)
    (recipient : Option RecipientSealCall) (change : NoteSealInput)
    (entropy : Option (ExactBytes 24)) :
    ((outputSealCharges p recipient change entropy).filterMap SealCharge.directShaInput).length ≤ 2 := by
  have hc : ((changeSealCharges p change entropy).filterMap SealCharge.directShaInput).length ≤ 1 := by
    cases entropy with
    | none => simp [changeSealCharges, List.filterMap_cons, SealCharge.directShaInput]
    | some salt =>
      cases h : checkSealCommitment p change <;> simp [changeSealCharges, h, List.filterMap_cons, SealCharge.directShaInput]
  cases recipient with
  | none => exact hc.trans (by decide)
  | some call =>
    have hr : ((recipientSealCharges p call).filterMap SealCharge.directShaInput).length ≤ 1 := by
      cases he : call.entropy with
      | none => simp [recipientSealCharges, he, List.filterMap_cons, SealCharge.directShaInput]
      | some seed =>
        cases h : checkSealCommitment p call.input with
        | error err => simp [recipientSealCharges, he, h, List.filterMap_cons, SealCharge.directShaInput]
        | ok val =>
          cases hk : p.encapsulate call.recipient seed with
          | none => simp [recipientSealCharges, he, h, hk, List.filterMap_cons, SealCharge.directShaInput]
          | some pair =>
            obtain ⟨secret, kem⟩ := pair
            simp [recipientSealCharges, he, h, hk, List.filterMap_cons, SealCharge.directShaInput]
    cases hs : sealRecipientPrimitives p call.input call.recipient call.entropy with
    | error err => simpa [outputSealCharges, hs] using hr.trans (by decide : 1 ≤ 2)
    | ok ct =>
      simp only [outputSealCharges, hs, List.filterMap_append, List.length_append]
      omega

/-- Infer the delivery digest invocation only after framing validation.
The ordered prefix retains the role-specific KDF salt hashes. -/
def prepareSealShaInputs (p : NoteSealPrimitives) (recipient : Option RecipientSealCall)
    (change : NoteSealInput) (key : ExactBytes 32) (entropy : Option (ExactBytes 24)) :
    List (List U8) :=
  let book := (outputSealCharges p recipient change entropy).filterMap SealCharge.directShaInput
  match deliveryCheckerInput (sealOutputs p recipient change key entropy) with
  | none => book
  | some (r, c) => if (checkCiphertexts r c).2 then book ++ [(walletDigestParts r c).flatten]
    else book

theorem prepareSealShaInputs_refusal (p : NoteSealPrimitives) (recipient : Option RecipientSealCall)
    (change : NoteSealInput) (key : ExactBytes 32) (entropy : Option (ExactBytes 24))
    (err : SealFailure) (h : sealOutputs p recipient change key entropy = .error err) :
    prepareSealShaInputs p recipient change key entropy =
      (outputSealCharges p recipient change entropy).filterMap SealCharge.directShaInput := by
  simp only [prepareSealShaInputs, h, deliveryCheckerInput]

theorem prepareSealShaInputs_bound (p : NoteSealPrimitives) (recipient : Option RecipientSealCall)
    (change : NoteSealInput) (key : ExactBytes 32) (entropy : Option (ExactBytes 24)) :
    (prepareSealShaInputs p recipient change key entropy).length ≤ 3 := by
  have h := outputSeal_directSha_bound p recipient change entropy
  dsimp only [prepareSealShaInputs]
  split
  · omega
  · split
    · simp only [List.length_append, List.length_singleton]
      omega
    · omega

theorem prepareSeal_transfer_changeEntropy_exactSha (p : NoteSealPrimitives)
    (input change : NoteSealInput) (pk : ExactBytes 1216) (seed : ExactBytes 64)
    (key : ExactBytes 32) (secret : ExactBytes 32) (kem : ExactBytes 1120)
    (cipher : RecipientCipher) (hc : checkSealCommitment p input = .ok ())
    (hk : p.encapsulate pk seed = some (secret, kem))
    (hs : sealRecipientPrimitives p input pk (some seed) = .ok cipher) :
    prepareSealShaInputs p (some ⟨input, pk, some seed⟩) change key none =
      [recipientKdfSaltPreimage input.context kem] := by
  have h := sealRefusal_changeEntropy_after_recipient p input change pk seed key secret kem
    cipher hc hk hs
  rw [prepareSealShaInputs_refusal p _ change key none .randomness h.1, h.2]
  rfl

#print axioms sealRefusal_recipientCommit
#print axioms sealRefusal_changeEntropy_after_recipient
#print axioms sealRefusal_withdrawalCommit
#print axioms outputSeal_directSha_bound
#print axioms prepareSealShaInputs_refusal
#print axioms prepareSealShaInputs_bound
#print axioms prepareSeal_transfer_changeEntropy_exactSha
end AspisE2E.F2Morning
