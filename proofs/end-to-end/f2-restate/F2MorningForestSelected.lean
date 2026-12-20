import F2MorningForestSnapshot

/-! Join the selected roster occurrence to the masked public row
from the exact source invocation and its delivery receipt. -/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace AspisE2E.F2Morning

open Aeneas Aeneas.Std Result ProverAspis PTOP.R2L
open aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.payment_relation
open AspisRefine AspisRefine.G37 AspisRefine.PublicWitnessW14
open AspisR1 SpendRelation
open AspisE2E.F2Night
open AspisE2E.F2Fac (erase Matches)
open AspisE2E.WitnessHardnessN1 (Key)
open R0P (poseidonPermutation ownerKey nullifierHash)

attribute [local irreducible] R0P.poseidonPermutation buildTypedDelivery finishForestSnapshot

theorem sourceTransfer_selectedForestSnapshot
    (p : PoolV1PrivateTransferPublicV1) (w : PoolV1PairForestPrivateTransferWitnessV1)
    (ctx : PoolV1PaymentRelationContextV1) (s : PoolV1PairLiveSnapshotV1) (c : I1.Compilation)
    (h : compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w ctx s = ok (.Ok c))
    (hWallet : WalletBuilt (.PrivateTransfer p))
    (H : List U8 → DeliveryDigest) (okR okC : Bool)
    (finishR : SealContext → Option RecipientCipher)
    (finishC : SealContext → Option ChangeCipher)
    (hReceipt : forestDeliveryReceipt H okR okC finishR finishC (pubOfTransfer p c)
      (absWitnessTransfer w) = some p.delivery_digest)
    (key : Key) (salts : List Key) (slot : Nat)
    (hKey : absDigestPA w.input.pair.nullifier_key = key)
    (hSalt : salts[slot]? = some (absDigestPA w.input.pair.salt)) :
    let x := pubOfTransfer p c
    let a := absWitnessTransfer w
    let source := finishForestSnapshot poseidonPermutation s
      (buildTypedDelivery poseidonPermutation H okR okC finishR finishC x.pool x.deploymentDomain
        s.next_pair_index.val (ownerKey key) (nullifierHash key a.salt) (fromSpend x a) (.PrivateTransfer p))
    let masked := finishForestSnapshot poseidonPermutation s
      (buildTypedDelivery poseidonPermutation H okR okC finishR finishC x.pool x.deploymentDomain
        s.next_pair_index.val (ownerKey key) 0 (fromSpend x a) (.PrivateTransfer p))
    Matches salts key (I3.publicOf32 (.PrivateTransfer p) c) (some slot) ∧
      masked.1 = source.1 ∧ masked.2 = some (erase (I3.publicOf32 (.PrivateTransfer p) c) (some slot)) := by
  have hc : CompiledFromInputAt (.PrivateTransfer p) c w.input s := ⟨w, ctx, rfl, h⟩
  obtain ⟨hAt, hMatch, _⟩ := selectedForestFields (.PrivateTransfer p) c w.input s hc hWallet
    key salts slot hKey hSalt
  dsimp only
  refine ⟨hMatch, ?_⟩
  have hp := sourceTransfer_forestDelivery_payload p w ctx s c h hWallet H okR okC finishR finishC hReceipt
  dsimp only at hp
  have hs := (compileReturnAt_snapshot (.PrivateTransfer p) s c hAt).2
  have hi : (pubOfTransfer p c).nextPairIndex = s.next_pair_index.val := by
    change c.public_statement.live_snapshot.next_pair_index.val = _
    rw [hs]
  have hk : (absWitnessTransfer w).sk = key := hKey
  rw [hi, hk] at hp
  exact selectedForestSnapshot_exact s H okR okC finishR finishC _ _ (ownerKey key) _ _
    (.PrivateTransfer p) (.PrivateTransfer p) c slot hAt hWallet hp

theorem sourceWithdrawal_selectedForestSnapshot
    (p : PoolV1WithdrawalPublicV1) (w : PoolV1PairForestWithdrawalWitnessV1)
    (ctx : PoolV1PaymentRelationContextV1) (s : PoolV1PairLiveSnapshotV1) (c : I1.Compilation)
    (h : compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s = ok (.Ok c))
    (hWallet : WalletBuilt (.Withdrawal p))
    (H : List U8 → DeliveryDigest) (okR okC : Bool)
    (finishR : SealContext → Option RecipientCipher)
    (finishC : SealContext → Option ChangeCipher)
    (hReceipt : forestDeliveryReceipt H okR okC finishR finishC (pubOfWithdrawal p c)
      (absWitnessWithdrawal p w) = some p.delivery_digest)
    (key : Key) (salts : List Key) (slot : Nat)
    (hKey : absDigestPA w.input.pair.nullifier_key = key)
    (hSalt : salts[slot]? = some (absDigestPA w.input.pair.salt)) :
    let x := pubOfWithdrawal p c
    let a := absWitnessWithdrawal p w
    let source := finishForestSnapshot poseidonPermutation s
      (buildTypedDelivery poseidonPermutation H okR okC finishR finishC x.pool x.deploymentDomain
        s.next_pair_index.val (ownerKey key) (nullifierHash key a.salt) (fromSpend x a) (.Withdrawal p))
    let masked := finishForestSnapshot poseidonPermutation s
      (buildTypedDelivery poseidonPermutation H okR okC finishR finishC x.pool x.deploymentDomain
        s.next_pair_index.val (ownerKey key) 0 (fromSpend x a) (.Withdrawal p))
    Matches salts key (I3.publicOf32 (.Withdrawal p) c) (some slot) ∧
      masked.1 = source.1 ∧ masked.2 = some (erase (I3.publicOf32 (.Withdrawal p) c) (some slot)) := by
  have hc : CompiledFromInputAt (.Withdrawal p) c w.input s := ⟨w, ctx, rfl, h⟩
  obtain ⟨hAt, hMatch, _⟩ := selectedForestFields (.Withdrawal p) c w.input s hc hWallet
    key salts slot hKey hSalt
  dsimp only
  refine ⟨hMatch, ?_⟩
  have hp := sourceWithdrawal_forestDelivery_payload p w ctx s c h hWallet H okR okC finishR finishC hReceipt
  dsimp only at hp
  have hs := (compileReturnAt_snapshot (.Withdrawal p) s c hAt).2
  have hi : (pubOfWithdrawal p c).nextPairIndex = s.next_pair_index.val := by
    change c.public_statement.live_snapshot.next_pair_index.val = _
    rw [hs]
  have hk : (absWitnessWithdrawal p w).sk = key := hKey
  rw [hi, hk] at hp
  exact selectedForestSnapshot_exact s H okR okC finishR finishC _ _ (ownerKey key) _ _
    (.Withdrawal p) (.Withdrawal p) c slot hAt hWallet hp

#print axioms sourceTransfer_selectedForestSnapshot
#print axioms sourceWithdrawal_selectedForestSnapshot
end AspisE2E.F2Morning
