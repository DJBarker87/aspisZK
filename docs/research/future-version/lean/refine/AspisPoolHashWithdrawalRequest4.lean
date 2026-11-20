import AspisWithdrawComputationCorrection18
import AspisPoolHashRequestDecode2
import AspisPoolHashLaneEncode3

set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash4
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix18
open AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.PoolHash1
open aspis_statement.pool_v1.payment_relation aspis_statement.pool_v1.pair_forest_terminal

theorem withdrawal_public_valid4 (p : WithdrawalPublic18) (domain : PublicDomain18 p)
    (bound : p.anchor_sequence.val ≤ 1048576) :
    validate_pool_v1_withdrawal_public_v1 p = .ok (.Ok ()) := by
  obtain ⟨pool,dep,dest,asset,root,nullifier,change,positive,amount⟩ := domain
  have cap : aspis_statement.pool_v1.incremental_merkle.POOL_V1_LEAF_CAPACITY = .ok (1048576#u64) := by
    obtain ⟨out,he,hv⟩ := spec_result capacity3
    have eq : out = 1048576#u64 := by apply UScalar.eq_of_val_eq; simpa using hv
    simpa only [eq] using he
  have anchor : ¬p.anchor_sequence > 1048576#u64 := by scalar_tac
  have assetBound : ¬ p.asset_id ≥ aspis_core.field.P := by
    unfold aspis_core.field.P
    scalar_tac
  have nz : p.amount ≠ 0#u32 := by scalar_tac
  have amountBound : ¬p.amount ≥ 1073741824#u32 := by scalar_tac
  have common : validate_common ⟨p.pool,p.deployment_domain,p.anchor_sequence,p.anchor_root,p.nullifier,p.asset_id⟩ = .ok (.Ok ()) := by
    unfold validate_common
    simp only [nonzero_compare3 _ pool,nonzero_compare3 _ dep,bind_ok,Bool.false_eq_true,ite_false,
      cap,anchor,payment_check2 _ root,payment_check2 _ nullifier,ite_true,assetBound]
  unfold validate_pool_v1_withdrawal_public_v1 withdrawal_common
  simp only [bind_ok,common,core.result.Result.Insts.CoreOpsTry.branch,nz,ite_false,value_limit2,
    amountBound,nonzero_compare3 _ dest,Bool.false_eq_true,payment_check2 _ change,ite_true]

theorem withdrawal_request4 : WithdrawalRequestBoundedGoal18 := by
  intro row profile release program p profileNz releaseNz programNz domain bound
  let request : Request18 := ⟨profile,release,program,.Withdrawal p⟩
  have payment := withdrawal_encode_wire p (withdrawal_public_valid4 p domain bound)
  have encoded := request_encode_wire_of_calls request (withdrawalWire p)
    (nonzero_compare3 profile profileNz) (nonzero_compare3 release releaseNz)
    (nonzero_compare3 program programNz) payment
  exact ⟨_,encoded,request_codec_roundtrip row request _ encoded⟩

#print axioms withdrawal_public_valid4
#print axioms withdrawal_request4
end AspisRefine.PoolHash4
end
