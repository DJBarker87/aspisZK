import F2MorningSealReceipt

/-! Supply the sealing-model facts already established by the wallet's
successful compiler return and sentinel check. -/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace AspisE2E.F2Morning

open Aeneas Aeneas.Std Result ProverAspis PTOP.R2L
open aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.payment_relation
open AspisRefine AspisRefine.G37
open AspisR1 SpendRelation
open AspisE2E.F2Night
open AspisE2E.WitnessHardnessN1 (Key)

private theorem transfer_recipient_present (p : PoolV1PrivateTransferPublicV1)
    (c : I1.Compilation) :
    (pubOfTransfer p c).recipient = some ((pubOfTransfer p c).recipient.getD 0) := rfl

theorem sourceTransfer_sealReceipt
    (p : PoolV1PrivateTransferPublicV1) (w : PoolV1PairForestPrivateTransferWitnessV1)
    (ctx : PoolV1PaymentRelationContextV1) (s : PoolV1PairLiveSnapshotV1) (c : I1.Compilation)
    (h : compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w ctx s = ok (.Ok c))
    (hWallet : WalletBuilt (.PrivateTransfer p)) (hIndex : s.next_pair_index.val < 524288)
    (H : List U8 → DeliveryDigest)
    (finishR : SealContext → Option RecipientCipher)
    (finishC : SealContext → Option ChangeCipher)
    (rc : RecipientCipher) (cc : ChangeCipher)
    (hR : let x := pubOfTransfer p c
      finishR (contextImageFields x.pool x.deploymentDomain
        (2 * s.next_pair_index.val) (x.recipient.getD 0)) = some rc)
    (hC : let x := pubOfTransfer p c
      finishC (contextImageFields x.pool x.deploymentDomain
        (2 * s.next_pair_index.val + 1) x.change) = some cc)
    (hFrameR : validRecipient rc = true) (hFrameC : validChange cc = true)
    (hBound : H (walletDigestParts (some rc) cc).flatten = p.delivery_digest) :
    forestDeliveryReceipt H true true finishR finishC (pubOfTransfer p c) (absWitnessTransfer w) =
      some p.delivery_digest := by
  let x := pubOfTransfer p c
  obtain ⟨_, _, _, hH⟩ := compile_transfer_to_walletHonest20 p w ctx s c h hWallet
  obtain ⟨hSpend, _, _, hRecipient, hChange, hPool, hDomain, _⟩ := hH.1.1.1
  have hIndexEq : x.nextPairIndex = s.next_pair_index.val := by
    have hs := (compileReturnAt_snapshot (.PrivateTransfer p) s c ⟨w, ctx, h⟩).2
    change c.public_statement.live_snapshot.next_pair_index.val = _
    rw [hs]
  rw [← hIndexEq] at hIndex
  change finishR (contextImageFields x.pool x.deploymentDomain
    (2 * s.next_pair_index.val) (x.recipient.getD 0)) = some rc at hR
  change finishC (contextImageFields x.pool x.deploymentDomain
    (2 * s.next_pair_index.val + 1) x.change) = some cc at hC
  rw [← hIndexEq] at hR hC
  have hr := transfer_recipient_present p c
  exact transfer_sealFields_receipt H finishR finishC x (absWitnessTransfer w) hSpend rfl
    hPool hDomain hIndex hChange _ hr (hRecipient _ hr) rc cc hR hC hFrameR hFrameC _ hBound

theorem sourceWithdrawal_sealReceipt
    (p : PoolV1WithdrawalPublicV1) (w : PoolV1PairForestWithdrawalWitnessV1)
    (ctx : PoolV1PaymentRelationContextV1) (s : PoolV1PairLiveSnapshotV1) (c : I1.Compilation)
    (h : compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s = ok (.Ok c))
    (hWallet : WalletBuilt (.Withdrawal p)) (hIndex : s.next_pair_index.val < 524288)
    (H : List U8 → DeliveryDigest)
    (finishR : SealContext → Option RecipientCipher)
    (finishC : SealContext → Option ChangeCipher)
    (cc : ChangeCipher)
    (hC : let x := pubOfWithdrawal p c
      finishC (contextImageFields x.pool x.deploymentDomain
        (2 * s.next_pair_index.val) x.change) = some cc)
    (hFrameC : validChange cc = true)
    (hBound : H (walletDigestParts none cc).flatten = p.delivery_digest) :
    forestDeliveryReceipt H false true finishR finishC (pubOfWithdrawal p c) (absWitnessWithdrawal p w) =
      some p.delivery_digest := by
  let x := pubOfWithdrawal p c
  obtain ⟨_, _, _, hH⟩ := compile_withdrawal_to_walletHonest20 p w ctx s c h hWallet
  obtain ⟨hSpend, _, _, _, hChange, hPool, hDomain, _⟩ := hH.1.1.1
  have hIndexEq : x.nextPairIndex = s.next_pair_index.val := by
    have hs := (compileReturnAt_snapshot (.Withdrawal p) s c ⟨w, ctx, h⟩).2
    change c.public_statement.live_snapshot.next_pair_index.val = _
    rw [hs]
  rw [← hIndexEq] at hIndex
  change finishC (contextImageFields x.pool x.deploymentDomain
    (2 * s.next_pair_index.val) x.change) = some cc at hC
  rw [← hIndexEq] at hC
  exact withdrawal_sealFields_receipt H finishR finishC x (absWitnessWithdrawal p w) hSpend rfl
    hPool hDomain hIndex hChange cc hC hFrameC _ hBound

#print axioms sourceTransfer_sealReceipt
#print axioms sourceWithdrawal_sealReceipt
end AspisE2E.F2Morning
