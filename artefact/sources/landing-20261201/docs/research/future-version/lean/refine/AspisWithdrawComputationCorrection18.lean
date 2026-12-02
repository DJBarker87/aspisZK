import AspisWithdrawComputationGoals18
import AspisPoolRequestRoundtrip
import contracts.CoreOptionResultCombinators_poolOptionU64Eq18

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix18
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1


open AspisRefine.BorrowFix11 AspisRefine.BorrowFix7Proof
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix18m



open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix15

def WithdrawalRequestBoundedGoal18 : Prop :=
  AspisContracts.CoreArraySliceOps.poolSliceArrayNe →
  ∀ (profile release program : Array U8 32#usize) (p : WithdrawalPublic18),
  NonzeroBytes18 profile → NonzeroBytes18 release → NonzeroBytes18 program → PublicDomain18 p → p.anchor_sequence.val ≤ 1048576 →
  let request : Request18 := ⟨profile,release,program,.Withdrawal p⟩
  ∃ bytes : Array U8 388#usize,
    aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1 request = .ok (.Ok bytes) ∧
    aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1
      (Array.to_slice bytes) = .ok (.Ok request)

def NextLaneRowGoal18 : Prop :=
  AspisContracts.CoreOptionResultCombinators.poolOptionU64Eq18 →
  ∀ (lane : Lane12) (result : TerminalResult18) (empty : EmptyRoots12),
    empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty →
    lane.tree.next_leaf_index.val < 1048576 →
    result.verified_afterstate.next_pair_index.val = lane.tree.next_leaf_index.val + 1 →
    FrontierShape12 result.verified_afterstate.next_pair_index result.verified_afterstate.next_frontier empty →
    ∃ next : Lane12, pair_forest.next_pair_forest_lane_v1 lane result = .ok (.Ok next) ∧
      next.master = lane.master ∧ next.bump = lane.bump ∧ next.lane_id = lane.lane_id ∧
      next.tree.next_leaf_index = result.verified_afterstate.next_pair_index ∧
      next.tree.root = result.verified_afterstate.next_root ∧
      next.tree.frontier = result.verified_afterstate.next_frontier


def OneBytes18 : Array U8 32#usize := Array.make 32#usize (1#u8 :: List.replicate 31 (0#u8))
def BadAnchorPublic18 : WithdrawalPublic18 :=
  ⟨OneBytes18,OneBytes18,1048577#u64,ZeroDigest11,ZeroDigest11,1#u32,1#u32,OneBytes18,ZeroDigest11,
    0#u32,Array.repeat 32#usize 0#u8,Array.repeat 32#usize 0#u8⟩

theorem bad_anchor_domain18 : PublicDomain18 BadAnchorPublic18 := by
  refine ⟨?_,?_,?_,by decide,zero_canonical11,zero_canonical11,zero_canonical11,by decide,by decide,fee_domain_of_zero18 _ rfl rfl⟩
  all_goals simp [NonzeroBytes18,BadAnchorPublic18,OneBytes18,Array.make_val]

theorem bad_anchor_rejects18 :
    aspis_statement.pool_v1.payment_relation.validate_pool_v1_withdrawal_public_v1 BadAnchorPublic18 =
      .ok (.Err aspis_statement.pool_v1.payment_relation.PoolV1PaymentStatementFormatError.InvalidAnchorSequence) := by
  have capacity : aspis_statement.pool_v1.incremental_merkle.POOL_V1_LEAF_CAPACITY = .ok (1048576#u64) := by
    simp only [aspis_statement.pool_v1.incremental_merkle.POOL_V1_LEAF_CAPACITY,
      aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH,HShiftLeft.hShiftLeft,
      UScalar.shiftLeft_UScalar,UScalar.shiftLeft,UScalar.ofNatCore_val_eq,
      UScalarTy.U64_numBits_eq,Nat.reduceLT,ite_true]
    congr 1
  simp [aspis_statement.pool_v1.payment_relation.validate_pool_v1_withdrawal_public_v1,
    aspis_statement.pool_v1.payment_relation.withdrawal_common,
    aspis_statement.pool_v1.payment_relation.validate_common,BadAnchorPublic18,OneBytes18,capacity,
    core.array.equality.PartialEqArray.eq,core.slice.cmp.PartialEqSlice.eq,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.IntoFrom.into,core.convert.FromSame,pure,lift,bind_tc_eq]

theorem request_domain_counterexample18
    (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe) : ¬ WithdrawalRequestGoal18 := by
  intro target
  have nz : NonzeroBytes18 OneBytes18 := by simp [NonzeroBytes18,OneBytes18,Array.make_val]
  obtain ⟨bytes,encoded,decoded⟩ := target
    row OneBytes18 OneBytes18 OneBytes18 BadAnchorPublic18 nz nz nz bad_anchor_domain18
  obtain ⟨_,_,_,payment,paymentEncoded⟩ := request_encode_calls _ _ encoded
  have valid := withdrawal_encode_validated BadAnchorPublic18 payment paymentEncoded
  rw [bad_anchor_rejects18] at valid
  cases Result.ok_injective valid

#print axioms WithdrawalRequestBoundedGoal18
#print axioms NextLaneRowGoal18
#print axioms bad_anchor_domain18
#print axioms bad_anchor_rejects18
#print axioms request_domain_counterexample18
end AspisRefine.BorrowFix18
end
