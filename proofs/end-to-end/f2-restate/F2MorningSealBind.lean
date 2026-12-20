import F2MorningSourceSeal
import F2NightDeliveryCompile

/-! A successful seal followed by the wallet's binding update supplies the
digest equality by construction at the same source compiler invocation. -/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace AspisE2E.F2Morning

open Aeneas Aeneas.Std Result ProverAspis PTOP.R2L
open aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.payment_relation
open AspisRefine AspisRefine.G37
open AspisE2E.F2Night

theorem sourceTransfer_sealBind_exact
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
    (hFrameR : validRecipient rc = true) (hFrameC : validChange cc = true) :
    let digest := H (walletDigestParts (some rc) cc).flatten
    let bound := { p with delivery_digest := digest }
    compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 bound w ctx s = ok (.Ok c) ∧
      forestDeliveryReceipt H true true finishR finishC
        (pubOfTransfer bound c) (absWitnessTransfer w) = some digest := by
  intro digest bound
  have hCompiled : compile_pool_v1_pair_forest_private_transfer_merged_c1_v1
      bound w ctx s = ok (.Ok c) := (compile_transfer_delivery p w ctx s digest).trans h
  exact ⟨hCompiled, sourceTransfer_sealReceipt bound w ctx s c hCompiled hWallet hIndex
    H finishR finishC rc cc hR hC hFrameR hFrameC rfl⟩

theorem sourceWithdrawal_sealBind_exact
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
    (hFrameC : validChange cc = true) :
    let digest := H (walletDigestParts none cc).flatten
    let bound := { p with delivery_digest := digest }
    compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 bound w ctx s = ok (.Ok c) ∧
      forestDeliveryReceipt H false true finishR finishC
        (pubOfWithdrawal bound c) (absWitnessWithdrawal p w) = some digest := by
  intro digest bound
  have hCompiled : compile_pool_v1_pair_forest_withdrawal_merged_c1_v1
      bound w ctx s = ok (.Ok c) := (compile_withdrawal_delivery p w ctx s digest).trans h
  exact ⟨hCompiled, sourceWithdrawal_sealReceipt bound w ctx s c hCompiled hWallet hIndex
    H finishR finishC cc hC hFrameC rfl⟩

#print axioms sourceTransfer_sealBind_exact
#print axioms sourceWithdrawal_sealBind_exact
end AspisE2E.F2Morning
