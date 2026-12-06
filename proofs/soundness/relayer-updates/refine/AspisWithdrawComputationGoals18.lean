import AspisWithdrawLayer2Plug18
import AspisDepositRelativeWitness15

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

abbrev WithdrawalPublic18 := aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1
abbrev Request18 := aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1
abbrev Checkpoint18 := aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestCheckpointV1
abbrev TerminalResult18 := aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalResultV1

def NonzeroBytes18 (b : Array U8 32#usize) : Prop := b.val ≠ List.replicate 32 (0#u8)

/-- Fee fields of the public input: below the value limit, and zero exactly when the payout is zero. -/
def FeeDomain18 (p : WithdrawalPublic18) : Prop :=
  p.fee_amount.val < 1073741824 ∧
    (p.fee_amount = 0#u32 ↔ p.fee_payout_token_account.to_slice = (Array.repeat 32#usize 0#u8).to_slice)

theorem fee_domain_of_zero18 (p : WithdrawalPublic18) (h1 : p.fee_amount = 0#u32)
    (h2 : p.fee_payout_token_account = Array.repeat 32#usize 0#u8) : FeeDomain18 p := by
  refine ⟨by rw [h1]; decide,?_⟩
  rw [h2]; exact ⟨fun _ => rfl,fun _ => h1⟩

/-- Exact public domain, including the corrected VALUE_LIMIT, for an encoder. -/
def PublicDomain18 (p : WithdrawalPublic18) : Prop :=
  NonzeroBytes18 p.pool ∧ NonzeroBytes18 p.deployment_domain ∧
  NonzeroBytes18 p.destination_token_account ∧ p.asset_id.val < 2147483647 ∧
  CanonicalWords11 p.anchor_root ∧ CanonicalWords11 p.nullifier ∧
  CanonicalWords11 p.change_commitment ∧ 0 < p.amount.val ∧ p.amount.val < 1073741824 ∧
  FeeDomain18 p

/-- Row-relative pure codec target; it contains no account or runtime input. -/
def WithdrawalRequestGoal18 : Prop :=
  AspisContracts.CoreArraySliceOps.poolSliceArrayNe →
  ∀ (profile release program : Array U8 32#usize) (p : WithdrawalPublic18),
  NonzeroBytes18 profile → NonzeroBytes18 release → NonzeroBytes18 program → PublicDomain18 p →
  let request : Request18 := ⟨profile,release,program,.Withdrawal p⟩
  ∃ bytes : Array U8 388#usize,
    aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1 request = .ok (.Ok bytes) ∧
    aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1
      (Array.to_slice bytes) = .ok (.Ok request)

/-- Pure bump-suffix computation, independent of any request decoder. -/
def HintSplitGoal18 : Prop :=
  ∀ (request : Array U8 388#usize) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1),
    ∃ wire : Slice U8,
      wire.val = request.val ++ [hints.current_page,hints.next_page,hints.vault_authority,hints.vault_token_account] ∧
      pair_forest.split_pair_forest_terminal_bump_hints_v1 wire = .ok (.Ok (Array.to_slice request,hints))

/-- A retained checkpoint codec. The lane-sequence capacity is explicit. -/
def CheckpointCodecGoal18 : Prop :=
  AspisContracts.CoreArraySliceOps.poolSliceArrayNe →
  ∀ c : Checkpoint18, NonzeroBytes18 c.master → NonzeroBytes18 c.deployment_domain →
    CanonicalWords11 c.global_root → (∀ n ∈ c.lane_sequences.val, n.val ≤ 1048576) →
    ∃ bytes : Array U8 192#usize,
      aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_checkpoint_v1 c = .ok (.Ok bytes) ∧
      aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_checkpoint_v1
        (Array.to_slice bytes) = .ok (.Ok c)

/-- Partial inverse only: the successful encoder precursor is a plain
computation, not an SDK or handler-success hypothesis. -/
def TerminalResultCodecGoal18 : Prop :=
  AspisContracts.CoreArraySliceOps.poolSliceArrayNe →
  ∀ (result : TerminalResult18) (bytes : Array U8 792#usize),
    aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_result_v1 result = .ok (.Ok bytes) →
    aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_result_v1
      (Array.to_slice bytes) = .ok (.Ok result)

/-- The same successful plain marker validator feeds its encoder. -/
def MarkerEncodingGoal18 : Prop :=
  ∀ marker : aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1,
    aspis_statement.pool_v1.nullifier_marker.validate_pool_v1_nullifier_marker marker = .ok (.Ok ()) →
    ∃ bytes : Array U8 208#usize,
      aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker marker = .ok (.Ok bytes)

/-- Marker seed packing is arithmetic on 32 bytes, separate from SHA and UTF8. -/
def MarkerPackGoal18 : Prop :=
  ∀ digest : Array U8 32#usize, ∃ seed : Array U8 32#usize,
    nullifier.pack_pool_v1_pair_forest_marker_seed_v1 digest = .ok seed ∧
    ∀ x ∈ seed.val, x.val < 128

/-- Next-lane update on plain source values, with exact increment and frontier.
This is not the SDK-bearing authenticated-result validator. -/
def NextLaneGoal18 : Prop :=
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

/-- Exact first missing successful checkpoint helper for the selected entry.
This is an environment frontier, explicitly excluded from closed targets. -/
def CheckpointBoundary18 (pool : solana_pubkey.Pubkey)
    (a : Fin 18 → solana_account_info.AccountInfo) (c : Checkpoint18) : Prop :=
  pair_forest.decode_terminal_checkpoint_box_v1 pool (a 0).key (a 1) = .ok (.Ok c)

/-- Reuse the nine discharged deposit computations rather than an unchanged replay. -/
theorem inherited_computation_targets18 : AspisRefine.BorrowFix14.Closed14 := closed_targets15

#print axioms WithdrawalRequestGoal18
#print axioms HintSplitGoal18
#print axioms CheckpointCodecGoal18
#print axioms TerminalResultCodecGoal18
#print axioms MarkerEncodingGoal18
#print axioms MarkerPackGoal18
#print axioms NextLaneGoal18
#print axioms CheckpointBoundary18
#print axioms inherited_computation_targets18
end AspisRefine.BorrowFix18
end
