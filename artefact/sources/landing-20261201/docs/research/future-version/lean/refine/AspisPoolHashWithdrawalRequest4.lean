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

theorem validate_fee_of_domain4 (amount : U32) (payout : Array U8 32#usize)
    (hfee : amount = 0#u32 ↔ payout.to_slice = (Array.repeat 32#usize 0#u8).to_slice)
    (hlt : amount.val < 2 ^ 30) :
    validate_fee amount payout = .ok (.Ok ()) := by
  have hv : aspis_statement.spend.VALUE_LIMIT = .ok 1073741824#u32 := by
    unfold aspis_statement.spend.VALUE_LIMIT; rfl
  have hge : ¬ amount ≥ 1073741824#u32 := by
    change ¬ amount.val ≥ 1073741824
    rw [show (2:Nat) ^ 30 = 1073741824 from rfl] at hlt
    omega
  let zero := Array.repeat 32#usize 0#u8
  have hs := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8
    payout.to_slice zero.to_slice (by intro x y; simp)
  change (amount = 0#u32 ↔ payout.to_slice = zero.to_slice) at hfee
  have heq : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 payout zero =
      core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 payout.to_slice zero.to_slice := by
    simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq,
      Array.to_slice, Slice.length]
  rw [← heq] at hs
  cases he : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 payout zero with
  | ret b =>
      have hb : (b = true ↔ payout.to_slice = zero.to_slice) := by simpa [he] using hs
      have hz : ((decide (amount = 0#u32)) != b) = false := by
        cases b <;> simp_all
      dsimp only [zero] at he
      simp only [validate_fee, hv, if_neg hge, he, bind_ok, hz, Bool.false_eq_true, ite_false]
  | vis e k => simp [he] at hs
  | div => simp [he] at hs

theorem withdrawal_public_valid4 (p : WithdrawalPublic18) (domain : PublicDomain18 p)
    (bound : p.anchor_sequence.val ≤ 1048576) :
    validate_pool_v1_withdrawal_public_v1 p = .ok (.Ok ()) := by
  obtain ⟨pool,dep,dest,asset,root,nullifier,change,positive,amount,feeDom⟩ := domain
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
    amountBound,nonzero_compare3 _ dest,Bool.false_eq_true,payment_check2 _ change,ite_true,
    validate_fee_of_domain4 _ _ feeDom.2 (by simpa using feeDom.1)]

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
