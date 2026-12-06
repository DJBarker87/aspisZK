import AspisFeeWitness32

/-! Round 10, step 4 (part). The whole `FeeAntecedent19` from one actual source tuple and its
primitive observations: `antecedent_from_source22` for the fee withdrawal.

The root is `WitnessRoot32` with the four constructed copies v1 (vault after the withdrawal, amount
1), d1 (destination, 1), v2 (vault after the fee, 0) and p2 (fee payout, 1), all non-native token
images over the same base copy. Every account image used is selected before any observation. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.Fee32
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22 AspisRefine.Fee27 AspisRefine.Fee28
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix6Corrected AspisRefine.Payment
open AspisRefine.Pool.VaultCons AspisRefine.FeeL1
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem antecedent_from_source32 (pool token : solana_pubkey.Pubkey)
    (a : Fin 19 → solana_account_info.AccountInfo) (wire : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime : processor.SolanaPoolCpiRuntimeV1) (images : Fin 19 → Slice U8)
    (lamports : PoolCellLamports) (rest : PhysicalAccountState) (base : account_write.AccountCopyV1)
    (inputs : pair_forest.TerminalInputsV1) (header : history.RootPageHeaderV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1) (plan fplan : vault.LegacyWithdrawalTransferPlanV1)
    (verified : pair_forest.TerminalVerifiedV1) (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (append : history.RootPageAppendOneV1) (master mint authority destination payout : Array U8 32#usize)
    (fixed : Fixed10) (unique : Function.Injective (fun i => (a i).key))
    (handles : Function.Injective (fun i => (a i).data))
    (different : pool ≠ token) (verifierPool : (a 9).key ≠ pool) (verifierToken : (a 9).key ≠ token)
    (owners : (a 2).owner = pool ∧ (a 3).owner = pool ∧ (a 4).owner = pool ∧ (a 12).owner = token)
    (tag : wire.val[5]? = some (2#u8))
    (counter : ∃ headBytes : Array U8 88#usize, ∃ tailBytes : Array U8 672#usize, images 2 = LaneCounter10 headBytes tailBytes)
    (zeroMarker : (images 4).val = List.replicate 208 (0#u8))
    (vaultImage : images 12 = (TokenImage10 base token (Head14 mint authority) 2#u8).copied_data.deref)
    (destinationImage : images 13 = (TokenImage10 base token (Head14 mint destination) 0#u8).copied_data.deref)
    (payoutImage : images 16 = (TokenImage10 base token (Head14 mint payout) 0#u8).copied_data.deref)
    (source : SourceSites19 pool a wire slot rent runtime runtime inputs header marker plan fplan verified dispatch append)
    (planEq : plan = WPlan32 token a inputs.hints.vault_authority)
    (fplanEq : fplan = FPlan32 token a inputs.hints.vault_authority)
    (bytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok master)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried (Cells19 a images))
    (cloneRow : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (lengths : ∀ i, solana_account_info.AccountInfo.data_len (a i) = .ok (Slice.len (images i)))
    (empty : ∀ i, solana_account_info.AccountInfo.data_is_empty (a i) = .ok (decide ((images i).val = [])))
    (balances : ∀ i, solana_account_info.AccountInfo.impl.lamports (a i) = .ok (lamports (a i).lamports))
    (sdkW : account_write.invoke_signed_copy_two_v1 plan.instruction (Settlement18 (V19 a))
      (SignedSeeds18 master plan.authority_bump) 0#usize 2#usize =
      .ok (.Ok (TokenImage10 base token (Head14 mint authority) 1#u8,
        TokenImage10 base token (Head14 mint destination) 1#u8)))
    (sdkF : account_write.invoke_signed_copy_two_v1 fplan.instruction (FeeSettlement19 a)
      (SignedSeeds18 master fplan.authority_bump) 0#usize 2#usize =
      .ok (.Ok (TokenImage10 base token (Head14 mint authority) 0#u8,
        TokenImage10 base token (Head14 mint payout) 1#u8)))
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (height : processor.runtime_stack_height_v1 = .ok 1#usize)
    (top : solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok 1#usize)
    (handler : pair_forest.process_pair_forest_terminal_v1 solana pool (Entry19 a) wire slot rent runtime = .ok (.Ok (),runtime)) :
    let v1 := TokenImage10 base token (Head14 mint authority) 1#u8
    let d1 := TokenImage10 base token (Head14 mint destination) 1#u8
    let v2 := TokenImage10 base token (Head14 mint authority) 0#u8
    let p2 := TokenImage10 base token (Head14 mint payout) 1#u8
    let root := WitnessRoot32 pool a wire (Cells19 a images) lamports rest dispatch plan fplan verified marker append v1 d1 v2 p2
    FeeAntecedent19 pool token a wire slot rent runtime runtime (Cells19 a images) lamports root
      (EntryInstruction32 pool a wire) 1#usize 1#usize 1 := by
  dsimp only
  let cells := Cells19 a images
  let b := EntryWorld32 a cells lamports rest
  have entryData (i : Fin 19) : (b (a i).key).copied_data.deref = images i := by
    dsimp only [b]
    rw [entry_at32 a unique cells lamports rest i]
    simpa [InfoCopy10,alloc.vec.Vec.deref,alloc.vec.Vec.val] using cells_at19 a images handles i
  have unique' := unique
  have beforeV := amount_from_data10 (b (a 12).key) base token (Head14 mint authority) 2#u8
    ((entryData 12).trans vaultImage)
  have beforeD := amount_from_data10 (b (a 13).key) base token (Head14 mint destination) 0#u8
    ((entryData 13).trans destinationImage)
  have beforeP := amount_from_data10 (b (a 16).key) base token (Head14 mint payout) 0#u8
    ((entryData 16).trans payoutImage)
  have i1 := token_image_amount10 base token (Head14 mint authority) 1#u8
  have i2 := token_image_amount10 base token (Head14 mint destination) 1#u8
  have i3 := token_image_amount10 base token (Head14 mint authority) 0#u8
  have i4 := token_image_amount10 base token (Head14 mint payout) 1#u8
  let root := WitnessRoot32 pool a wire cells lamports rest dispatch plan fplan verified marker append
    (TokenImage10 base token (Head14 mint authority) 1#u8) (TokenImage10 base token (Head14 mint destination) 1#u8)
    (TokenImage10 base token (Head14 mint authority) 0#u8) (TokenImage10 base token (Head14 mint payout) 1#u8)
  have entryRows : AspisContracts.EntryData cells (Entry19 a) root ∧
      AspisContracts.EntryLamports lamports (Entry19 a) root ∧ AspisContracts.EntryOwner (Entry19 a) root := by
    dsimp only [root,WitnessRoot32]
    exact entry_rows32 a unique cells lamports rest (EntryInstruction32 pool a wire) _ _
  have runtimeRows := witness_runtime32 pool a wire cells lamports rest dispatch plan fplan verified marker append
    (TokenImage10 base token (Head14 mint authority) 1#u8) (TokenImage10 base token (Head14 mint destination) 1#u8)
    (TokenImage10 base token (Head14 mint authority) 0#u8) (TokenImage10 base token (Head14 mint payout) 1#u8) height
  have sites := witness_sites32 pool token a wire slot rent runtime runtime cells lamports rest inputs header marker
    plan fplan verified dispatch append (TokenImage10 base token (Head14 mint authority) 1#u8)
    (TokenImage10 base token (Head14 mint destination) 1#u8)
    (TokenImage10 base token (Head14 mint authority) 0#u8) (TokenImage10 base token (Head14 mint payout) 1#u8)
    master unique source bytes planEq fplanEq sdkW sdkF beforeV beforeD beforeP i1.2 i2.2 i3.2 i4.2 i1.1 i2.1 i3.1 i4.1
  refine ⟨fixed,rfl,tag,different,verifierPool,verifierToken,unique,owners.1,owners.2.1,owners.2.2.1,?_,?_,?_,
    carried,?_,?_,?_,cloneRow,metadata32 a images handles lamports lengths empty balances,sites,tokenId,
    runtimeRows.1,runtimeRows.2.1,top,rfl,rfl,runtimeRows.2.2,handler⟩
  · change SamePageEntry10 b (a 2).key 1
    obtain ⟨headBytes,tailBytes,counter⟩ := counter
    have shape := lane_counter10 headBytes tailBytes
    refine ⟨?_,?_,by decide,by decide,by decide⟩
    · rw [entryData 2,counter]; exact shape.1
    · rw [entryData 2,counter]; exact shape.2
  · change (b (a 4).key).copied_data.deref.val = _
    rw [entryData 4]; exact zeroMarker
  · change NonNative3 token (b (a 12).key)
    have own : (b (a 12).key).copied_owner = token := by
      dsimp only [b]
      rw [entry_at32 a unique cells lamports rest 12]; exact owners.2.2.2
    have nn := (token_image_amount10 base token (Head14 mint authority) 2#u8).1
    refine ⟨own,?_⟩
    rw [entryData 12,vaultImage]
    exact nn.2
  · exact (entryRows.1)
  · exact (entryRows.2.1)
  · exact (entryRows.2.2)

#print axioms antecedent_from_source32
end AspisRefine.Fee32
end
