import compose5.States
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace V2.Compose.Step3.Capture
open Aeneas Aeneas.Std AspisV2Pool AspisV2Pool.pair_forest_w24
open V2.Funds2.RuntimeRows24 V2.Funds5 V2.Funds5P V2.Funds10 V2.Funds10.Sample Pool

variable {cb : PoolCellBytes24} {cl : PoolCellLamports24}
  (s : PoolPubkeyBytesRow) (h : Handles cb cl)
local notation "a" => info s h

def seeds :=
  let bump := (Array.make 1#usize [254#u8]).to_slice
  let parts := (Array.make 3#usize [vault.POOL_V1_VAULT_AUTHORITY_SEED,pk_master.to_slice,bump]).to_slice
  (Array.make 1#usize [parts]).to_slice

/-- Only for the signed sample. The two 10-byte TransferChecked calls
copy accounts 0 and 2, each 165 bytes. See programs/aspis-pool/src/
account_write.rs lines 194–225 and vault.rs lines 727–743. -/
structure SplWitness : Prop where
  copies : clones s h
  asRef : AspisV2Pool.solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref (a 0).key =
    .ok pk_master.to_slice
  token : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok (pk s pk_token)
  first : account_write.invoke_signed_copy_two_v1 (firstPlan (keys s)).instruction
    (legInfos s h 13).to_slice seeds 0#usize 2#usize =
    .ok (.Ok (tokenCopy s 2039280#u64 midVault,tokenCopy s 10000000#u64 after_dest))
  second : account_write.invoke_signed_copy_two_v1 (secondPlan (keys s)).instruction
    (legInfos s h 16).to_slice seeds 0#usize 2#usize =
    .ok (.Ok (tokenCopy s 2039280#u64 after_vault,tokenCopy s 10000000#u64 after_payout))

private theorem transfer (eq : PoolPubkeyEqRow) (w : SplWitness s h)
    (i : Slot) (hi : i = 13 ∨ i = 16)
    (plan : vault.LegacyWithdrawalTransferPlanV1)
    (vaultKey : plan.vault = (a 12).key) (bump : plan.authority_bump = 254#u8)
    (x y : Array U8 165#usize) (t : State)
    (onVault : t (keyAt s 12) = tokenCopy s 2039280#u64 x)
    (call : account_write.invoke_signed_copy_two_v1 plan.instruction (legInfos s h i).to_slice
      seeds 0#usize 2#usize = .ok (.Ok (tokenCopy s 2039280#u64 x,tokenCopy s 10000000#u64 y)))
    (valid : vault.validate_exact_withdrawal_delta_v1 (legAccounts s h i).to_slice
      plan x.to_slice y.to_slice = .ok (.Ok ())) :
    Transfer (a 0) (legAccounts s h i).to_slice plan t := by
  have ci : cloned (a i) := w.copies i (by rcases hi with rfl|rfl <;> decide)
    (by rcases hi with rfl|rfl <;> decide)
  have infoEq : vault.exact_withdrawal_transfer_account_infos_v1 (legAccounts s h i).to_slice =
      .ok (.Ok (legInfos s h i),fun _ => ()) :=
    infos_ok eq (distinctLeg s h i hi)
      (w.copies 11 (by decide) (by decide)) (w.copies 12 (by decide) (by decide)) ci
      (w.copies 14 (by decide) (by decide)) (w.copies 15 (by decide) (by decide))
  refine ⟨⟨a 12,rfl,vaultKey.symm,rfl,rfl⟩,?_,?_⟩
  · intro f b k v d hf hk
    cases Result.ok_injective (infoEq.symm.trans hf)
    cases Result.ok_injective (w.asRef.symm.trans hk)
    dsimp only
    rw [bump]
    intro hc ai ha _ _ _
    cases core.result.Result.Ok.inj (Result.ok_injective (call.symm.trans hc))
    have idx : (legInfos s h i).to_slice.index_usize 0#usize = .ok (a 12) := rfl
    cases Result.ok_injective (idx.symm.trans ha)
    exact onVault
  · have data (n : U64) (b : Array U8 165#usize) :
        (tokenCopy s n b).copied_data.deref = b.to_slice :=
      by
        apply (Slice.eq_iff _ _).mpr
        rw [alloc.vec.Vec.deref, Slice.from_val]
        rfl
    refine ⟨legInfos s h i,fun _ => (),pk_master.to_slice,tokenCopy s 2039280#u64 x,tokenCopy s 10000000#u64 y,
      infoEq,w.asRef,?_,?_⟩
    · rw [bump]; exact call
    · rw [data,data]; exact valid

theorem transfers (eq : PoolPubkeyEqRow) (w : SplWitness s h) :
    Transfer (a 0) (legAccounts s h 13).to_slice (firstPlan (keys s)) (physical s (middle s)) ∧
    Transfer (a 0) (legAccounts s h 16).to_slice (secondPlan (keys s)) (physical s (paidOut s)) := by
  have checks := deltas s h eq w.token
  exact ⟨transfer s h eq w 13 (.inl rfl) (firstPlan (keys s)) rfl rfl midVault after_dest (physical s (middle s)) (onSlot s (middle s) 12) w.first checks.1,
         transfer s h eq w 16 (.inr rfl) (secondPlan (keys s)) rfl rfl after_vault after_payout (physical s (paidOut s)) (onSlot s (paidOut s) 12) w.second checks.2⟩

theorem settled (eq : PoolPubkeyEqRow) (w : SplWitness s h) :
    settle_custody_w24 (inputs s h) (a 0) 11#usize true
      (withdrawal (keys s)).withdrawal (withdrawal (keys s)).fee = .ok (.Ok ()) :=
  settlement (parts s h w.copies) (transfers s h eq w).1 (transfers s h eq w).2

#print axioms transfers
#print axioms settled
end V2.Compose.Step3.Capture
