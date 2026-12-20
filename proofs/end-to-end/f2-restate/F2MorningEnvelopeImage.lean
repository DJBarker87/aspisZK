import F2MorningSealBind
import F2MorningForestSelected

/-! The fixed framing added after successful PQ primitive calls.
The encrypted body and entropy bytes remain the exact supplied outputs. -/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace AspisE2E.F2Morning

open Aeneas Aeneas.Std Result ProverAspis PTOP.R2L
open aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.payment_relation
open AspisRefine.G37
open AspisE2E.F2Night
open AspisE2E.F2Fac (erase Matches)
open AspisE2E.WitnessHardnessN1 (Key)
open R0P (poseidonPermutation ownerKey nullifierHash)

attribute [local irreducible] buildTypedDelivery finishForestSnapshot R0P.poseidonPermutation

abbrev ExactBytes (n : Nat) := { bytes : List U8 // bytes.length = n }

def recipientEnvelopeImage (encapsulation : ExactBytes 1120) (body : ExactBytes 96) :
    RecipientCipher :=
  ⟨(envelopePrefix 1#u8 100#u8 122#u8 ++ [0#u8]) ++ (encapsulation.val ++ body.val),
    by simp [envelopePrefix, encapsulation.property, body.property]⟩

def changeEnvelopeImage (viewTag : U8) (salt : ExactBytes 24) (body : ExactBytes 96) :
    ChangeCipher :=
  ⟨envelopePrefix 2#u8 0#u8 0#u8 ++ (viewTag :: (salt.val ++ body.val)),
    by simp [envelopePrefix, salt.property, body.property]⟩

theorem recipientEnvelopeImage_valid (encapsulation : ExactBytes 1120) (body : ExactBytes 96) :
    validRecipient (recipientEnvelopeImage encapsulation body) = true := by
  have h : (envelopePrefix 1#u8 100#u8 122#u8 ++ [0#u8]).length = 16 := rfl
  simp only [validRecipient, recipientEnvelopeImage, List.take_left' h, decide_true]

theorem changeEnvelopeImage_valid (viewTag : U8) (salt : ExactBytes 24) (body : ExactBytes 96) :
    validChange (changeEnvelopeImage viewTag salt body) = true := by
  have h : (envelopePrefix 2#u8 0#u8 0#u8).length = 15 := rfl
  simp only [validChange, changeEnvelopeImage, List.take_left' h, decide_true]

theorem withdrawalEnvelopeImage_digest
    (H : List U8 → DeliveryDigest)
    (viewTag : U8) (salt : ExactBytes 24) (body : ExactBytes 96) :
    let c := changeEnvelopeImage viewTag salt body
    let query := deliveryDomain ++ c.val
    finishDelivery H (some (none, c)) = ([.validate .change, .digest query], some (H query)) := by
  simp [finishDelivery, checkCiphertexts, wrapCiphertexts, deliveryCiphertexts,
    changeEnvelopeImage_valid, AspisV8R19.MemoizedProgramLaw.eval]

theorem transferEnvelopeImage_digest
    (H : List U8 → DeliveryDigest)
    (encapsulation : ExactBytes 1120) (rBody : ExactBytes 96)
    (viewTag : U8) (salt : ExactBytes 24) (cBody : ExactBytes 96) :
    let r := recipientEnvelopeImage encapsulation rBody
    let c := changeEnvelopeImage viewTag salt cBody
    let query := deliveryDomain ++ (r.val ++ c.val)
    finishDelivery H (some (some r, c)) =
      ([.validate .change, .validate .recipient, .digest query], some (H query)) := by
  simp [finishDelivery, checkCiphertexts, wrapCiphertexts, deliveryCiphertexts,
    recipientEnvelopeImage_valid, changeEnvelopeImage_valid, AspisV8R19.MemoizedProgramLaw.eval]

theorem sourceTransfer_sealedEnvelope_selectedSnapshot
    (p : PoolV1PrivateTransferPublicV1) (w : PoolV1PairForestPrivateTransferWitnessV1)
    (ctx : PoolV1PaymentRelationContextV1) (s : PoolV1PairLiveSnapshotV1) (c : I1.Compilation)
    (h : compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w ctx s = ok (.Ok c))
    (hWallet : WalletBuilt (.PrivateTransfer p)) (hIndex : s.next_pair_index.val < 524288)
    (H : List U8 → DeliveryDigest)
    (finishR : SealContext → Option RecipientCipher) (finishC : SealContext → Option ChangeCipher)
    (encapsulation : ExactBytes 1120) (rBody : ExactBytes 96)
    (viewTag : U8) (sealSalt : ExactBytes 24) (cBody : ExactBytes 96)
    (hR : let x := pubOfTransfer p c
      finishR (contextImageFields x.pool x.deploymentDomain
        (2 * s.next_pair_index.val) (x.recipient.getD 0)) =
          some (recipientEnvelopeImage encapsulation rBody))
    (hC : let x := pubOfTransfer p c
      finishC (contextImageFields x.pool x.deploymentDomain (2 * s.next_pair_index.val + 1) x.change) =
        some (changeEnvelopeImage viewTag sealSalt cBody))
    (key : Key) (salts : List Key) (slot : Nat)
    (hKey : absDigestPA w.input.pair.nullifier_key = key)
    (hSalt : salts[slot]? = some (absDigestPA w.input.pair.salt)) :
    let digest := H (walletDigestParts (some (recipientEnvelopeImage encapsulation rBody))
      (changeEnvelopeImage viewTag sealSalt cBody)).flatten
    let bound := { p with delivery_digest := digest }
    let x := pubOfTransfer bound c
    let a := absWitnessTransfer w
    let source := finishForestSnapshot poseidonPermutation s
      (buildTypedDelivery poseidonPermutation H true true finishR finishC x.pool x.deploymentDomain
        s.next_pair_index.val (ownerKey key) (nullifierHash key a.salt) (fromSpend x a) (.PrivateTransfer bound))
    let masked := finishForestSnapshot poseidonPermutation s
      (buildTypedDelivery poseidonPermutation H true true finishR finishC x.pool x.deploymentDomain
        s.next_pair_index.val (ownerKey key) 0 (fromSpend x a) (.PrivateTransfer bound))
    Matches salts key (I3.publicOf32 (.PrivateTransfer bound) c) (some slot) ∧
      masked.1 = source.1 ∧ masked.2 = some (erase (I3.publicOf32 (.PrivateTransfer bound) c) (some slot)) := by
  obtain ⟨hc, hReceipt⟩ := sourceTransfer_sealBind_exact p w ctx s c h hWallet hIndex H
    finishR finishC (recipientEnvelopeImage encapsulation rBody) _ hR hC
      (recipientEnvelopeImage_valid encapsulation rBody) (changeEnvelopeImage_valid viewTag sealSalt cBody)
  exact sourceTransfer_selectedForestSnapshot _ w ctx s c hc hWallet H true true finishR finishC
    hReceipt key salts slot hKey hSalt

theorem sourceWithdrawal_sealedEnvelope_selectedSnapshot
    (p : PoolV1WithdrawalPublicV1) (w : PoolV1PairForestWithdrawalWitnessV1)
    (ctx : PoolV1PaymentRelationContextV1) (s : PoolV1PairLiveSnapshotV1) (c : I1.Compilation)
    (h : compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s = ok (.Ok c))
    (hWallet : WalletBuilt (.Withdrawal p)) (hIndex : s.next_pair_index.val < 524288)
    (H : List U8 → DeliveryDigest)
    (finishR : SealContext → Option RecipientCipher) (finishC : SealContext → Option ChangeCipher)
    (viewTag : U8) (sealSalt : ExactBytes 24) (cBody : ExactBytes 96)
    (hC : let x := pubOfWithdrawal p c
      finishC (contextImageFields x.pool x.deploymentDomain (2 * s.next_pair_index.val) x.change) =
        some (changeEnvelopeImage viewTag sealSalt cBody))
    (key : Key) (salts : List Key) (slot : Nat)
    (hKey : absDigestPA w.input.pair.nullifier_key = key)
    (hSalt : salts[slot]? = some (absDigestPA w.input.pair.salt)) :
    let digest := H (walletDigestParts none
      (changeEnvelopeImage viewTag sealSalt cBody)).flatten
    let bound := { p with delivery_digest := digest }
    let x := pubOfWithdrawal bound c
    let a := absWitnessWithdrawal p w
    let source := finishForestSnapshot poseidonPermutation s
      (buildTypedDelivery poseidonPermutation H false true finishR finishC x.pool x.deploymentDomain
        s.next_pair_index.val (ownerKey key) (nullifierHash key a.salt) (fromSpend x a) (.Withdrawal bound))
    let masked := finishForestSnapshot poseidonPermutation s
      (buildTypedDelivery poseidonPermutation H false true finishR finishC x.pool x.deploymentDomain
        s.next_pair_index.val (ownerKey key) 0 (fromSpend x a) (.Withdrawal bound))
    Matches salts key (I3.publicOf32 (.Withdrawal bound) c) (some slot) ∧
      masked.1 = source.1 ∧ masked.2 = some (erase (I3.publicOf32 (.Withdrawal bound) c) (some slot)) := by
  obtain ⟨hc, hReceipt⟩ := sourceWithdrawal_sealBind_exact p w ctx s c h hWallet hIndex H
    finishR finishC _ hC (changeEnvelopeImage_valid viewTag sealSalt cBody)
  exact sourceWithdrawal_selectedForestSnapshot _ w ctx s c hc hWallet H false true finishR finishC
    hReceipt key salts slot hKey hSalt

#print axioms recipientEnvelopeImage_valid
#print axioms changeEnvelopeImage_valid
#print axioms withdrawalEnvelopeImage_digest
#print axioms transferEnvelopeImage_digest
#print axioms sourceTransfer_sealedEnvelope_selectedSnapshot
#print axioms sourceWithdrawal_sealedEnvelope_selectedSnapshot
end AspisE2E.F2Morning
