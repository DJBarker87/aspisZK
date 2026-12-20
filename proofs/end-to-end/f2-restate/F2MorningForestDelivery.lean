import F2MorningForestRoster
import F2NightDeliveryFields

/-! Fill the exact source payload with the fields of the full forest
witness and the digest from the successful delivery receipt. -/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace AspisE2E.F2Morning

open Aeneas Aeneas.Std Result ProverAspis PTOP.R2L
open aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_forest_terminal (PoolV1PairForestTerminalPaymentV1)
open aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.payment_relation
open AspisRefine AspisRefine.G37
open AspisRefine.Semantic AspisRefine.BorrowFix11
open AspisR1 SpendRelation
open AspisE2E.F2Night
open AspisE2E.F2Fac (wordsOf)
open AspisE2E.IdealKeyRecovery (run)
open R0P (poseidonPermutation ownerKey nullifierHash)

attribute [local irreducible] R0P.poseidonPermutation

/-- The delivery query and callback outcomes whose returned digest is
inserted in the source payload. -/
def forestDeliveryReceipt (H : List U8 → DeliveryDigest) (okR okC : Bool)
    (finishR : SealContext → Option RecipientCipher)
    (finishC : SealContext → Option ChangeCipher)
    (x : R0P.Public SemanticPublicWire.M31) (w : Wspend) : Option DeliveryDigest :=
  (finishDelivery H (run poseidonPermutation
    (sealFields okR okC finishR finishC x.pool x.deploymentDomain x.nextPairIndex
      (fromSpend x w) ⟨x.nullifier, x.anchor, x.change, x.recipient⟩))).2

private theorem typedDelivery_receipt
    (H : List U8 → DeliveryDigest) (okR okC : Bool)
    (finishR : SealContext → Option RecipientCipher)
    (finishC : SealContext → Option ChangeCipher)
    (x : R0P.Public SemanticPublicWire.M31) (w : Wspend) (h : Rspend x w)
    (template payment : I3.Payment32) (digest : DeliveryDigest)
    (hd : forestDeliveryReceipt H okR okC finishR finishC x w = some digest)
    (hp : paymentWithFields template ⟨x.nullifier, x.anchor, x.change, x.recipient⟩ digest =
      some payment) :
    (buildTypedDelivery poseidonPermutation H okR okC finishR finishC
      x.pool x.deploymentDomain x.nextPairIndex (ownerKey w.sk)
      (nullifierHash w.sk w.salt) (fromSpend x w) template).2 = some payment := by
  rw [typed_delivery_spend H okR okC finishR finishC x w h template]
  change (forestDeliveryReceipt H okR okC finishR finishC x w).bind _ = _
  rw [hd]
  exact hp

theorem sourceTransfer_forestDelivery_payload
    (p : PoolV1PrivateTransferPublicV1) (w : PoolV1PairForestPrivateTransferWitnessV1)
    (ctx : PoolV1PaymentRelationContextV1) (s : PoolV1PairLiveSnapshotV1) (c : I1.Compilation)
    (h : compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w ctx s = ok (.Ok c))
    (hWallet : WalletBuilt (.PrivateTransfer p))
    (H : List U8 → DeliveryDigest) (okR okC : Bool)
    (finishR : SealContext → Option RecipientCipher)
    (finishC : SealContext → Option ChangeCipher)
    (hReceipt : forestDeliveryReceipt H okR okC finishR finishC (pubOfTransfer p c)
      (absWitnessTransfer w) = some p.delivery_digest) :
    let x := pubOfTransfer p c
    let a := absWitnessTransfer w
    (buildTypedDelivery poseidonPermutation H okR okC finishR finishC
      x.pool x.deploymentDomain x.nextPairIndex (ownerKey a.sk)
      (nullifierHash a.sk a.salt) (fromSpend x a) (.PrivateTransfer p)).2 =
      some (PoolV1PairForestTerminalPaymentV1.PrivateTransfer p) := by
  obtain ⟨_, _, _, hH⟩ := compile_transfer_to_walletHonest20 p w ctx s c h hWallet
  have hCan := Compile.compile_canonical_rest platformWord_holds
    (.PrivateTransfer p) c ⟨w, ctx, s, h⟩
  apply typedDelivery_receipt H okR okC finishR finishC _ _ hH.1.1.1.1 _ _ _ hReceipt
  have ha := wordsOf_absDigest p.anchor_root (fun x hx => (Compile.canon_word_iff x).mpr (hCan.anchor x hx))
  have hnf := wordsOf_absDigest p.nullifier (fun x hx => (Compile.canon_word_iff x).mpr (hCan.nullifier x hx))
  have hrec := wordsOf_absDigest p.recipient_commitment
    (fun x hx => (Compile.canon_word_iff x).mpr (hCan.recipient _ rfl x hx))
  have hchg := wordsOf_absDigest p.change_commitment
    (fun x hx => (Compile.canon_word_iff x).mpr (hCan.change x hx))
  change some (PoolV1PairForestTerminalPaymentV1.PrivateTransfer
    { p with
      anchor_root := wordsOf (absDigest p.anchor_root),
      nullifier := wordsOf (absDigest p.nullifier),
      recipient_commitment := wordsOf (absDigest p.recipient_commitment),
      change_commitment := wordsOf (absDigest p.change_commitment),
      delivery_digest := p.delivery_digest }) = some (PoolV1PairForestTerminalPaymentV1.PrivateTransfer p)
  rw [ha, hnf, hrec, hchg]

theorem sourceWithdrawal_forestDelivery_payload
    (p : PoolV1WithdrawalPublicV1) (w : PoolV1PairForestWithdrawalWitnessV1)
    (ctx : PoolV1PaymentRelationContextV1) (s : PoolV1PairLiveSnapshotV1) (c : I1.Compilation)
    (h : compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s = ok (.Ok c))
    (hWallet : WalletBuilt (.Withdrawal p))
    (H : List U8 → DeliveryDigest) (okR okC : Bool)
    (finishR : SealContext → Option RecipientCipher)
    (finishC : SealContext → Option ChangeCipher)
    (hReceipt : forestDeliveryReceipt H okR okC finishR finishC (pubOfWithdrawal p c)
      (absWitnessWithdrawal p w) = some p.delivery_digest) :
    let x := pubOfWithdrawal p c
    let a := absWitnessWithdrawal p w
    (buildTypedDelivery poseidonPermutation H okR okC finishR finishC
      x.pool x.deploymentDomain x.nextPairIndex (ownerKey a.sk)
      (nullifierHash a.sk a.salt) (fromSpend x a) (.Withdrawal p)).2 =
      some (PoolV1PairForestTerminalPaymentV1.Withdrawal p) := by
  obtain ⟨_, _, _, hH⟩ := compile_withdrawal_to_walletHonest20 p w ctx s c h hWallet
  have hCan := Compile.compile_canonical_rest platformWord_holds
    (.Withdrawal p) c ⟨w, ctx, s, h⟩
  apply typedDelivery_receipt H okR okC finishR finishC _ _ hH.1.1.1.1 _ _ _ hReceipt
  have ha := wordsOf_absDigest p.anchor_root (fun x hx => (Compile.canon_word_iff x).mpr (hCan.anchor x hx))
  have hnf := wordsOf_absDigest p.nullifier (fun x hx => (Compile.canon_word_iff x).mpr (hCan.nullifier x hx))
  have hchg := wordsOf_absDigest p.change_commitment
    (fun x hx => (Compile.canon_word_iff x).mpr (hCan.change x hx))
  change some (PoolV1PairForestTerminalPaymentV1.Withdrawal
    { p with
      anchor_root := wordsOf (absDigest p.anchor_root),
      nullifier := wordsOf (absDigest p.nullifier),
      change_commitment := wordsOf (absDigest p.change_commitment),
      delivery_digest := p.delivery_digest }) = some (PoolV1PairForestTerminalPaymentV1.Withdrawal p)
  rw [ha, hnf, hchg]

#print axioms sourceTransfer_forestDelivery_payload
#print axioms sourceWithdrawal_forestDelivery_payload
end AspisE2E.F2Morning
