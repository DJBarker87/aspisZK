import F2NightDeliveryBind

/-! Delivery binding at the emitted transfer and withdrawal compiler entries. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace AspisE2E.F2Night

open Aeneas Aeneas.Std ProverAspis PTOP.R2L
open aspis_statement.pool_v1.payment_relation
open aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_tree_profile

private theorem validate_transfer_delivery (p : PoolV1PrivateTransferPublicV1)
    (d : DeliveryDigest) :
    validate_pool_v1_private_transfer_public_v1 {p with delivery_digest := d} =
      validate_pool_v1_private_transfer_public_v1 p := by
  unfold validate_pool_v1_private_transfer_public_v1 transfer_common
  rfl

private theorem validate_withdrawal_delivery (p : PoolV1WithdrawalPublicV1)
    (d : DeliveryDigest) :
    validate_pool_v1_withdrawal_public_v1 {p with delivery_digest := d} =
      validate_pool_v1_withdrawal_public_v1 p := by
  unfold validate_pool_v1_withdrawal_public_v1 withdrawal_common
  rfl

/-- The entire emitted compiler result, including early failures and the
compilation's trace and late public statement on success, is invariant. -/
theorem compile_transfer_delivery (p : PoolV1PrivateTransferPublicV1)
    (w : PoolV1PairForestPrivateTransferWitnessV1) (ctx : PoolV1PaymentRelationContextV1)
    (s : PoolV1PairLiveSnapshotV1) (d : DeliveryDigest) :
    compile_pool_v1_pair_forest_private_transfer_merged_c1_v1
        {p with delivery_digest := d} w ctx s =
      compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w ctx s := by
  unfold compile_pool_v1_pair_forest_private_transfer_merged_c1_v1
  simp only [show ∀ a, validate_pool_v1_private_transfer_public_v1
      {p with delivery_digest := d, anchor_root := a} =
        validate_pool_v1_private_transfer_public_v1 {p with anchor_root := a} from
    fun a => validate_transfer_delivery {p with anchor_root := a} d]

theorem compile_withdrawal_delivery (p : PoolV1WithdrawalPublicV1)
    (w : PoolV1PairForestWithdrawalWitnessV1) (ctx : PoolV1PaymentRelationContextV1)
    (s : PoolV1PairLiveSnapshotV1) (d : DeliveryDigest) :
    compile_pool_v1_pair_forest_withdrawal_merged_c1_v1
        {p with delivery_digest := d} w ctx s =
      compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s := by
  unfold compile_pool_v1_pair_forest_withdrawal_merged_c1_v1
  simp only [show ∀ a, validate_pool_v1_withdrawal_public_v1
      {p with delivery_digest := d, anchor_root := a} =
        validate_pool_v1_withdrawal_public_v1 {p with anchor_root := a} from
    fun a => validate_withdrawal_delivery {p with anchor_root := a} d]

/-- The same compiler witnesses certify the payment on either side of the
typed delivery update. -/
theorem compile_return_delivery (payment : I3.Payment32) (d : DeliveryDigest)
    (compiled : I1.Compilation) :
    I3.CompileReturn32 (bindPayment payment d) compiled ↔
      I3.CompileReturn32 payment compiled := by
  cases payment <;>
    simp only [bindPayment, I3.CompileReturn32, compile_transfer_delivery,
      compile_withdrawal_delivery]

/-- A successful delivery stage produces the typed payload for the same
emitted compilation. The existing trace is retained, including on failure. -/
theorem bind_delivery_compile_return (payment : I3.Payment32)
    (compiled : I1.Compilation) (result : List DeliveryOperation × Option DeliveryDigest)
    (hc : I3.CompileReturn32 payment compiled) :
    bindDeliveryResult (I3.publicOf32 payment compiled) result =
      (result.1, result.2.map fun d => I3.publicOf32 (bindPayment payment d) compiled) ∧
    ∀ d, result.2 = some d → I3.CompileReturn32 (bindPayment payment d) compiled := by
  exact ⟨by simp only [bindDeliveryResult, public_of_bound],
    fun d _ => (compile_return_delivery payment d compiled).2 hc⟩

#print axioms compile_transfer_delivery
#print axioms compile_withdrawal_delivery
#print axioms compile_return_delivery
#print axioms bind_delivery_compile_return

end AspisE2E.F2Night
