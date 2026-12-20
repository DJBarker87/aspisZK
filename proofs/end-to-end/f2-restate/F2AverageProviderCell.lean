import F2MorningForestSelected
import F2AverageRowWindow

/-! Keep the exact compiler invocation with each forest row.
The receipt is checked once before quantifying over challenge slots. -/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace AspisE2E.F2Average.Provider
open AspisE2E.F2Morning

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

open ManySpend.RrFix (TypedPublic)
open ManySpend.Multi (CompiledPayment)

structure Sealing where
  H : List U8 → DeliveryDigest
  okR : Bool
  okC : Bool
  finishR : SealContext → Option RecipientCipher
  finishC : SealContext → Option ChangeCipher

inductive Invocation : I3.Payment32 → I1.Compilation → Type
  | transfer (p : PoolV1PrivateTransferPublicV1) (w : PoolV1PairForestPrivateTransferWitnessV1)
      (ctx : PoolV1PaymentRelationContextV1) (s : PoolV1PairLiveSnapshotV1) (c : I1.Compilation)
      (h : compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w ctx s = ok (.Ok c)) :
      Invocation (.PrivateTransfer p) c
  | withdraw (p : PoolV1WithdrawalPublicV1) (w : PoolV1PairForestWithdrawalWitnessV1)
      (ctx : PoolV1PaymentRelationContextV1) (s : PoolV1PairLiveSnapshotV1) (c : I1.Compilation)
      (h : compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s = ok (.Ok c)) :
      Invocation (.Withdrawal p) c

theorem invocation_exists (p : I3.Payment32) (c : I1.Compilation)
    (h : I3.CompileReturn32 p c) : Nonempty (Invocation p c) := by
  cases p with
  | PrivateTransfer p =>
    obtain ⟨w,ctx,s,he⟩ := h
    exact ⟨.transfer p w ctx s c he⟩
  | Withdrawal p =>
    obtain ⟨w,ctx,s,he⟩ := h
    exact ⟨.withdraw p w ctx s c he⟩

variable {p : I3.Payment32} {c : I1.Compilation} (a : Sealing)

def receipt : Invocation p c → Prop
  | .transfer t w _ _ co _ =>
    forestDeliveryReceipt a.H a.okR a.okC a.finishR a.finishC (pubOfTransfer t co)
      (absWitnessTransfer w) = some t.delivery_digest
  | .withdraw t w _ _ co _ =>
    forestDeliveryReceipt a.H a.okR a.okC a.finishR a.finishC (pubOfWithdrawal t co)
      (absWitnessWithdrawal t w) = some t.delivery_digest

def execute (k nf : Key) : Invocation p c → List DeliveryOperation × Option TypedPublic
  | .transfer t w _ s co _ =>
    let x := pubOfTransfer t co
    finishForestSnapshot poseidonPermutation s
      (buildTypedDelivery poseidonPermutation a.H a.okR a.okC a.finishR a.finishC x.pool
        x.deploymentDomain s.next_pair_index.val (ownerKey k) nf (fromSpend x (absWitnessTransfer w))
        (.PrivateTransfer t))
  | .withdraw t w _ s co _ =>
    let x := pubOfWithdrawal t co
    finishForestSnapshot poseidonPermutation s
      (buildTypedDelivery poseidonPermutation a.H a.okR a.okC a.finishR a.finishC x.pool
        x.deploymentDomain s.next_pair_index.val (ownerKey k) nf (fromSpend x (absWitnessWithdrawal t w))
        (.Withdrawal t))

theorem masked (call : Invocation p c) (hw : WalletBuilt p) (hr : receipt a call) (j : Nat) :
    let k := traceInputKey c
    let nf := nullifierHash k (traceInputSalt c)
    (execute a k 0 call).1 = (execute a k nf call).1 ∧
    (execute a k 0 call).2 = some (F2Fac.erase (I3.publicOf32 p c) (some j)) := by
  cases call with
  | transfer t w ctx s _ h =>
    obtain ⟨hk,hs⟩ := compiledInput_trace (.PrivateTransfer t) c w.input ⟨w,ctx,s,rfl,h⟩
    dsimp only
    rw [hk,hs]
    have hsal : (List.replicate (j+1) (absDigestPA w.input.pair.salt))[j]? =
        some (absDigestPA w.input.pair.salt) := by simp
    exact (sourceTransfer_selectedForestSnapshot t w ctx s c h hw a.H a.okR a.okC
      a.finishR a.finishC hr _ _ j rfl hsal).2
  | withdraw t w ctx s _ h =>
    obtain ⟨hk,hs⟩ := compiledInput_trace (.Withdrawal t) c w.input ⟨w,ctx,s,rfl,h⟩
    dsimp only
    rw [hk,hs]
    have hsal : (List.replicate (j+1) (absDigestPA w.input.pair.salt))[j]? =
        some (absDigestPA w.input.pair.salt) := by simp
    exact (sourceWithdrawal_selectedForestSnapshot t w ctx s c h hw a.H a.okR a.okC
      a.finishR a.finishC hr _ _ j rfl hsal).2

#print axioms invocation_exists
#print axioms masked
end AspisE2E.F2Average.Provider
