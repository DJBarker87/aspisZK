import AspisWithdrawRoot22
import AspisWithdrawJointTail21
import AspisWithdrawLaneCounter52
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix52
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21
attribute [local instance] Classical.propDecidable

open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix6Corrected AspisRefine.Payment
open AspisRefine.Pool.VaultCons
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
/-- Assemble the whole antecedent from one actual source tuple and its
primitive observations. The final relative witness discharges these local
source precursors in order; no such precursor is a new trust row. -/
theorem antecedent_from_source52 (pool token : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (wire : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime : processor.SolanaPoolCpiRuntimeV1) (images : Fin 17 → Slice U8)
    (lamports : PoolCellLamports) (rest : PhysicalAccountState) (base : account_write.AccountCopyV1)
    (inputs : pair_forest.TerminalInputsV1) (header : history.RootPageHeaderV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1) (plan : vault.LegacyWithdrawalTransferPlanV1)
    (verified : pair_forest.TerminalVerifiedV1) (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (append : history.RootPageAppendOneV1) (master mint authority destination : Array U8 32#usize)
    (fixed : Fixed10) (unique : Function.Injective (fun i => (a i).key))
    (handles : Function.Injective (fun i => (a i).data))
    (different : pool ≠ token) (verifierPool : (a 9).key ≠ pool) (verifierToken : (a 9).key ≠ token)
    (owners : (a 2).owner = pool ∧ (a 3).owner = pool ∧ (a 4).owner = pool ∧ (a 12).owner = token)
    (tag : wire.val[5]? = some (2#u8))
    (counter : ∃ headBytes : Array U8 88#usize, ∃ tailBytes : Array U8 672#usize, images 2 = LaneCounter52 headBytes tailBytes)
    (zeroMarker : (images 4).val = List.replicate 208 (0#u8))
    (vaultImage : images 12 = (TokenImage10 base token (Head14 mint authority) 1#u8).copied_data.deref)
    (destinationImage : images 13 = (TokenImage10 base token (Head14 mint destination) 0#u8).copied_data.deref)
    (source : SourceSites18 pool a wire slot rent runtime runtime inputs header marker plan verified dispatch append)
    (planEq : plan = Plan21 token a inputs.hints.vault_authority)
    (bytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok master)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried (Cells18 a images))
    (cloneRow : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (lengths : ∀ i, solana_account_info.AccountInfo.data_len (a i) = .ok (Slice.len (images i)))
    (empty : ∀ i, solana_account_info.AccountInfo.data_is_empty (a i) = .ok (decide ((images i).val = [])))
    (balances : ∀ i, solana_account_info.AccountInfo.impl.lamports (a i) = .ok (lamports (a i).lamports))
    (sdk : account_write.invoke_signed_copy_two_v1 plan.instruction (Settlement18 a)
      (SignedSeeds18 master plan.authority_bump) 0#usize 2#usize =
      .ok (.Ok (TokenImage10 base token (Head14 mint authority) 0#u8,
        TokenImage10 base token (Head14 mint destination) 1#u8)))
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (height : processor.runtime_stack_height_v1 = .ok 1#usize)
    (top : solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok 1#usize)
    (handler : pair_forest.process_pair_forest_terminal_v1 solana pool (Entry18 a) wire slot rent runtime = .ok (.Ok (),runtime)) :
    let v := TokenImage10 base token (Head14 mint authority) 0#u8
    let d := TokenImage10 base token (Head14 mint destination) 1#u8
    let root := WitnessRoot22 pool a wire (Cells18 a images) lamports rest dispatch plan verified marker append v d
    WithdrawAntecedent18 pool token a wire slot rent runtime runtime (Cells18 a images) lamports root
      (EntryInstruction22 pool a wire) 1#usize 1#usize 2 := by
  dsimp only
  let cells := Cells18 a images
  let b := EntryWorld22 a cells lamports rest
  have entryData (i : Fin 17) : (b (a i).key).copied_data.deref = images i := by
    dsimp only [b]
    rw [entry_at22 a unique cells lamports rest i]
    simpa [InfoCopy10,alloc.vec.Vec.deref,alloc.vec.Vec.val] using cells_at18 a images handles i
  have beforeV := amount_from_data10 (b (a 12).key) base token (Head14 mint authority) 1#u8
    ((entryData 12).trans vaultImage)
  have beforeD := amount_from_data10 (b (a 13).key) base token (Head14 mint destination) 0#u8
    ((entryData 13).trans destinationImage)
  have vInfo := token_image_amount10 base token (Head14 mint authority) 0#u8
  have dInfo := token_image_amount10 base token (Head14 mint destination) 1#u8
  let root := WitnessRoot22 pool a wire cells lamports rest dispatch plan verified marker append
      (TokenImage10 base token (Head14 mint authority) 0#u8) (TokenImage10 base token (Head14 mint destination) 1#u8)
  have entryRows : AspisContracts.EntryData cells (Entry18 a) root ∧
      AspisContracts.EntryLamports lamports (Entry18 a) root ∧ AspisContracts.EntryOwner (Entry18 a) root := by
    dsimp only [root,WitnessRoot22]
    exact entry_rows22 a unique cells lamports rest (EntryInstruction22 pool a wire) _ _
  have runtimeRows := witness_runtime22 pool a wire cells lamports rest dispatch plan verified marker append
    (TokenImage10 base token (Head14 mint authority) 0#u8) (TokenImage10 base token (Head14 mint destination) 1#u8) height
  refine ⟨fixed,rfl,tag,different,verifierPool,verifierToken,unique,owners.1,owners.2.1,owners.2.2.1,?_,?_,?_,
    carried,entryRows.1,entryRows.2.1,entryRows.2.2,cloneRow,
    metadata22 a images handles lamports lengths empty balances,
    witness_sites22 pool token a wire slot rent runtime cells lamports rest inputs header marker plan verified dispatch append _ _ master
      unique source bytes planEq sdk beforeV beforeD vInfo.2 dInfo.2,tokenId,
    runtimeRows.1,runtimeRows.2.1,top,rfl,rfl,runtimeRows.2.2,handler⟩
  · change SamePageEntry10 b (a 2).key 2
    obtain ⟨headBytes,tailBytes,counter⟩ := counter
    have shape := lane_counter52 headBytes tailBytes
    refine ⟨?_,?_,by decide,by decide,by decide⟩
    · rw [entryData 2,counter]; exact shape.1
    · rw [entryData 2,counter]; exact shape.2
  · change (b (a 4).key).copied_data.deref.val = _
    rw [entryData 4]; exact zeroMarker
  · change NonNative3 token (b (a 12).key)
    have own : (b (a 12).key).copied_owner = token := by
      dsimp only [b]
      rw [entry_at22 a unique cells lamports rest 12]; exact owners.2.2.2
    have nn := (token_image_amount10 base token (Head14 mint authority) 1#u8).1
    refine ⟨own,?_⟩
    rw [entryData 12,vaultImage]
    exact nn.2

#print axioms antecedent_from_source52
end AspisRefine.BorrowFix52
end
