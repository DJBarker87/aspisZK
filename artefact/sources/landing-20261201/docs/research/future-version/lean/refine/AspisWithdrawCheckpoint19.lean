import AspisWithdrawVacuityFrontier18
import AspisWithdrawEncodingGoals18

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix19
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18
attribute [local instance] Classical.propDecidable

/-- Four seeds, including this image's retained sequence and stored bump. -/
def CheckpointSeeds19 (master : Array U8 32#usize) (sequence : U64) (bump : U8) : Slice (Slice U8) :=
  Array.to_slice (Array.make 4#usize [pair_forest.POOL_V1_PAIR_FOREST_CHECKPOINT_SEED,
    Array.to_slice master,Array.to_slice (core.num.U64.to_le_bytes sequence),
    Array.to_slice (Array.make 1#usize [bump])])

/-- The checkpoint role is readonly and nonsigning; supplied keys and cells stay. -/
def CheckpointInfo19 (pool : solana_pubkey.Pubkey) (info : solana_account_info.AccountInfo) :=
  MasterInfo12 info pool

/-- Primitive observations at the retained checkpoint, including the master
byte observation reused by the load's master and lane sites. -/
def ObsCheckpoint19 (pool master : solana_pubkey.Pubkey) (info : solana_account_info.AccountInfo)
    (c : Checkpoint18) (image : Array U8 192#usize) (guard : Guard14) (release : Release14) : Prop :=
  solana_account_info.AccountInfo.try_borrow_data info = .ok (.Ok guard,release) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok (Array.to_slice image) ∧
  solana_pubkey.Pubkey.to_bytes master = .ok c.master ∧
  solana_pubkey.Pubkey.create_program_address
    (CheckpointSeeds19 c.master c.checkpoint_sequence c.bump) pool = .ok (.Ok info.key)

/-- Positive SDK-to-checkpoint boundary; the decoder precursor is plain
computation and will be selected from the named codec target. -/
theorem checkpoint_from_image19
    (pool master : solana_pubkey.Pubkey) (raw : solana_account_info.AccountInfo)
    (c : Checkpoint18) (image : Array U8 192#usize) (fixed : Fixed10)
    (guard : Guard14) (release : Release14)
    (decoded : aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_checkpoint_v1
      (Array.to_slice image) = .ok (.Ok c))
    (obs : ObsCheckpoint19 pool master (CheckpointInfo19 pool raw) c image guard release) :
    pair_forest.decode_terminal_checkpoint_box_v1 pool master (CheckpointInfo19 pool raw) = .ok (.Ok c) := by
  obtain ⟨borrow,read,bytes,pda⟩ := obs
  have eqRow := fixed.1
  have combinator := fixed.2.2.2.2.2.1
  have asRef := fixed.2.2.2.2.2.2.2.2.1 master c.master bytes
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  unfold AspisContracts.CoreOptionResultCombinators.poolIsOkAnd at combinator
  simp only [CheckpointSeeds19] at pda
  simp [pair_forest.decode_terminal_checkpoint_box_v1,
    pair_forest.decode_retained_pair_forest_checkpoint_account_v1,
    history.require_program_account,CheckpointInfo19,MasterInfo12,
    core.cmp.impls.PartialEqShared.ne,core.cmp.PartialEq.ne.default,eqRow,
    borrow,read,decoded,bytes,asRef,pda,combinator,registry.stored_bump_address_matches,
    registry.stored_bump_address_matches.closure.Insts.CoreOpsFunctionFnOnceTuplePubkeyBool,
    registry.stored_bump_address_matches.closure.Insts.CoreOpsFunctionFnOnceTuplePubkeyBool.call_once,
    core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
    core.array.equality.PartialEqArray.ne,core.array.equality.PartialEqArray.eq,
    core.slice.cmp.PartialEqSlice.eq,byte_zip_self12,lift,bind_tc_eq] at *

/-- A checkpoint and request share these fields by construction. No SDK
result or successful helper is stored in these values. -/
def CheckpointValue19 (master deployment : Array U8 32#usize) (bump : U8) : Checkpoint18 :=
  ⟨bump,master,deployment,1#u64,ZeroDigest11,Array.repeat 8#usize (1#u64)⟩

/-- The withdrawal witness value. `delivery` is the statement's delivery digest (round 6: a
parameter; the satisfiers set it to the observed hash of the relayer carrier's ciphertext tail).
Omitting it gives the zero-digest instance used by the earlier modules.
Round 10: `fee` (the statement's fee_amount) and `payout` (its fee payout token account) are parameters too;
omitting them gives the zero fee and zero payout of the earlier modules. -/
def WithdrawalValue19 (master deployment destination : Array U8 32#usize)
    (delivery : Array U8 32#usize := Array.repeat 32#usize 0#u8)
    (fee : U32 := 0#u32) (payout : Array U8 32#usize := Array.repeat 32#usize 0#u8) : WithdrawalPublic18 :=
  ⟨master,deployment,1#u64,ZeroDigest11,ZeroDigest11,1#u32,1#u32,destination,ZeroDigest11,
    fee,payout,delivery⟩

/-- Round 10: the fee fields of a withdrawal statement: below the value limit, and zero exactly when the
payout is zero (the fee half of `PublicDomain18`, as a property of the two parameters alone). -/
def FeeShape19 (fee : U32) (payout : Array U8 32#usize) : Prop :=
  fee.val < 1073741824 ∧ (fee = 0#u32 ↔ payout.to_slice = (Array.repeat 32#usize 0#u8).to_slice)

theorem feeShape_zero19 : FeeShape19 0#u32 (Array.repeat 32#usize 0#u8) :=
  ⟨by decide,⟨fun _ => rfl,fun _ => rfl⟩⟩

theorem feeDomain_of_shape19 (master deployment destination delivery : Array U8 32#usize)
    (fee : U32) (payout : Array U8 32#usize) (h : FeeShape19 fee payout) :
    FeeDomain18 (WithdrawalValue19 master deployment destination delivery fee payout) := h

theorem checkpoint_request_bindings19
    (master deployment destination : Array U8 32#usize) (bump : U8) :
    let c := CheckpointValue19 master deployment bump
    let p := WithdrawalValue19 master deployment destination
    c.master = p.pool ∧ c.deployment_domain = p.deployment_domain ∧
    c.checkpoint_sequence = p.anchor_sequence ∧ c.global_root = p.anchor_root ∧
    (∀ n ∈ c.lane_sequences.val, n.val ≤ 1048576) := by
  dsimp [CheckpointValue19,WithdrawalValue19]
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro n member
  simp only [Array.repeat_val,List.mem_replicate] at member
  rcases member with ⟨_,rfl⟩
  decide

/-- The checkpoint codec selects the image before any SDK observation.
Its CREATE uses this same checkpoint's sequence and stored bump. -/
theorem checkpoint_image_relative19
    (codec : CheckpointCodecGoal18) (fixed : Fixed10)
    (pool master : solana_pubkey.Pubkey) (raw : solana_account_info.AccountInfo)
    (masterBytes deployment destination : Array U8 32#usize) (bump : U8)
    (nonzeroMaster : NonzeroBytes18 masterBytes) (nonzeroDeployment : NonzeroBytes18 deployment) :
    let c := CheckpointValue19 masterBytes deployment bump
    let p := WithdrawalValue19 masterBytes deployment destination
    ∃ image : Array U8 192#usize,
      aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_checkpoint_v1 c = .ok (.Ok image) ∧
      c.master = p.pool ∧ c.deployment_domain = p.deployment_domain ∧
      c.checkpoint_sequence = p.anchor_sequence ∧ c.global_root = p.anchor_root ∧
      ∀ guard release, ObsCheckpoint19 pool master (CheckpointInfo19 pool raw) c image guard release →
        pair_forest.decode_terminal_checkpoint_box_v1 pool master (CheckpointInfo19 pool raw) = .ok (.Ok c) := by
  dsimp only
  have bindings := checkpoint_request_bindings19 masterBytes deployment destination bump
  obtain ⟨image,encoded,decoded⟩ := codec fixed.2.2.2.2.1
    (CheckpointValue19 masterBytes deployment bump) nonzeroMaster nonzeroDeployment zero_canonical11 bindings.2.2.2.2
  exact ⟨image,encoded,bindings.1,bindings.2.1,bindings.2.2.1,bindings.2.2.2.1,
    fun guard release obs => checkpoint_from_image19 pool master raw _ image fixed guard release decoded obs⟩

#print axioms checkpoint_from_image19
#print axioms checkpoint_request_bindings19
#print axioms checkpoint_image_relative19
end AspisRefine.BorrowFix19
end
