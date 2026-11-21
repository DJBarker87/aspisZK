import AspisGenesisAntecedent28

/-! Round 28, item (h), part 4. `Antecedent26 .genesis` for `GenesisRoot28`,
from supplied primitive observations, the stage results and the handler
equation (the handler equation itself is composed in the whole theorem). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix28
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix2
attribute [local instance] Classical.propDecidable

theorem genesis_antecedent28
    (pool token system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (d : Distinct28 a)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (base : account_write.AccountCopyV1) (rest : PhysicalAccountState)
    (sourceHead vaultHead : Array U8 64#usize)
    (laneImage next : Array U8 768#usize) (prefixBytes : Array U8 128#usize)
    (inputs : pair_forest.DepositInputsV1) (bump : U8)
    (fixed : Fixed10) (programsDifferent : pool ≠ token)
    (systemTokenRow : AspisContracts.SdkConstant.poolSystemTokenDistinct)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (laneOwner : (a 1).owner = pool) (pageOwner : (a 2).owner = pool) (vaultOwner : (a 6).owner = token)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells)
    (cloneRow : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (sourceGuard vaultGuard laneGuard pageGuard : core.cell.Ref (Slice U8))
    (sourceRelease vaultRelease laneRelease pageRelease :
      core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (sourceBorrow : solana_account_info.AccountInfo.try_borrow_data (a 4) = .ok (.Ok sourceGuard,sourceRelease))
    (sourceRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref sourceGuard =
      .ok (AspisRefine.BorrowFix10.TokenImage10 base token sourceHead 1#u8).copied_data.deref)
    (vaultBorrow : solana_account_info.AccountInfo.try_borrow_data (a 6) = .ok (.Ok vaultGuard,vaultRelease))
    (vaultRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref vaultGuard =
      .ok (AspisRefine.BorrowFix10.TokenImage10 base token vaultHead 0#u8).copied_data.deref)
    (laneBorrow : solana_account_info.AccountInfo.try_borrow_data (a 1) = .ok (.Ok laneGuard,laneRelease))
    (laneRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref laneGuard = .ok (Array.to_slice laneImage))
    (laneCounter : ((laneImage.val.drop 88).take 8) = List.replicate 8 (0#u8))
    (pageBorrow : solana_account_info.AccountInfo.try_borrow_data (a 2) = .ok (.Ok pageGuard,pageRelease))
    (pageRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref pageGuard =
      .ok (Array.to_slice (AspisRefine.PoolHash3.zeroBytes3 8256#usize)))
    (lengths : ∀ j, j < 10 → solana_account_info.AccountInfo.data_len (a j) = .ok (Slice.len (cells (a j).data)))
    (empty : ∀ j, j < 10 → solana_account_info.AccountInfo.data_is_empty (a j) =
      .ok (decide ((cells (a j).data).val = [])))
    (balances : ∀ j, j < 10 → solana_account_info.AccountInfo.impl.lamports (a j) = .ok (lamports (a j).lamports))
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (heightSdk : processor.runtime_stack_height_v1 = .ok (1#usize))
    (topSdk : solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok (1#usize))
    (ours : SourceSites26 pool .genesis a OneData10 inputs .ProgramOwnedZeroed bump
      (Plan14 token (View8 a)) (Array.to_slice prefixBytes))
    (nextSame : inputs.next_lane_image = next)
    (copySdk : account_write.invoke_copy_two_v1 (Plan14 token (View8 a)).instruction
      (Settle26 (layout26 .genesis) a) 0#usize 2#usize = .ok (.Ok
        (SourceCopy10 token (View8 a) cells lamports base sourceHead,
         VaultCopy10 token (View8 a) cells lamports base vaultHead)))
    (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (handler : pair_forest.process_pair_forest_deposit_with_runtime_v1
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1 pool (Entry28 a) OneData10 rent runtime =
      .ok (.Ok (),runtimeOut)) :
    let root := GenesisRoot28 pool token a cells lamports base rest sourceHead vaultHead next prefixBytes
    Antecedent26 .genesis pool token system a OneData10 rent runtime runtimeOut cells lamports root
      (EntryInstruction28 pool a) 1#usize 1#usize ∧
    CpiFrames26 root ∧ SystemBodies26 system root := by
  dsimp only
  let root := GenesisRoot28 pool token a cells lamports base rest sourceHead vaultHead next prefixBytes
  have sourceData := entry_read28 a d cells lamports rest carried 4 (by omega) _ _ _ sourceBorrow sourceRead
  have vaultData := entry_read28 a d cells lamports rest carried 6 (by omega) _ _ _ vaultBorrow vaultRead
  have laneData := entry_read28 a d cells lamports rest carried 1 (by omega) _ _ _ laneBorrow laneRead
  have pageData := entry_read28 a d cells lamports rest carried 2 (by omega) _ _ _ pageBorrow pageRead
  have sourceAmount : vaultAmount1 (EntryWorld28 a cells lamports rest (a 4).key) = some 1 :=
    amount_from_data10 _ base token sourceHead 1#u8 sourceData
  have vaultAmount : vaultAmount1 (EntryWorld28 a cells lamports rest (a 6).key) = some 0 :=
    amount_from_data10 _ base token vaultHead 0#u8 vaultData
  have mode : ModeEntry26 pool system .genesis a root.pre := by
    change (a 1).owner = pool ∧ LaneNext26 (EntryWorld28 a cells lamports rest) (a 1).key 0 ∧
      PageFresh26 pool system (EntryWorld28 a cells lamports rest) (a 2).key
    refine ⟨laneOwner,?_,Or.inr ?_⟩
    · unfold LaneNext26
      rw [laneData]
      refine ⟨by simp,?_⟩
      have bytes : (((Array.to_slice laneImage).val.drop 88).take 8) = List.replicate 8 (0#u8) := by
        simpa [Array.to_slice] using laneCounter
      rw [bytes]
      exact little_endian_zero28 8
    · have atPage := entry_world_at28 a d cells lamports rest 2 (by omega)
      refine ⟨?_,?_,?_⟩
      · rw [atPage]; exact pageOwner
      · rw [pageData,zero_page28,List.length_replicate]; rfl
      · rw [pageData]; exact zero_page_members28 8256#usize
  have domain : NonNative3 token (root.pre (a (3 + 3)).key) := by
    change NonNative3 token (EntryWorld28 a cells lamports rest (a 6).key)
    have imageDomain := (token_image_amount10 base token vaultHead 0#u8).1
    refine ⟨?_,?_,?_,?_⟩
    · rw [entry_world_at28 a d cells lamports rest 6 (by omega)]; exact vaultOwner
    · simpa only [vaultData] using imageDomain.2.1
    · simpa only [vaultData] using imageDomain.2.2.1
    · simpa only [vaultData] using imageDomain.2.2.2
  have entryRows : AspisContracts.EntryData cells (Entry28 a) root ∧
      AspisContracts.EntryLamports lamports (Entry28 a) root ∧
      AspisContracts.EntryOwner (Entry28 a) root :=
    entry_world_rows28 a d cells lamports rest (EntryInstruction28 pool a) _ _
  have sites := genesis_sites28 pool token system a d cells lamports base rest sourceHead vaultHead next prefixBytes
    inputs bump ours nextSame sourceAmount vaultAmount copySdk
  refine ⟨⟨fixed,rfl,programsDifferent,systemId,fun i j hi hj h => d i j hi hj h,mode,domain,carried,
    entryRows.1,entryRows.2.1,entryRows.2.2,cloneRow,
    metadata28 a cells lamports lengths empty balances,sites,tokenId,⟨rfl,[],_,_,true,_,rfl⟩,?_,topSdk,rfl,rfl,?_,handler⟩,
    genesis_cpi_frames28 pool token a d cells lamports base rest sourceHead vaultHead next prefixBytes,
    genesis_system_bodies28 pool token system ?_ a cells lamports base rest sourceHead vaultHead next prefixBytes⟩
  · intro _; exact heightSdk
  · simp [root,GenesisRoot28,Body26,AllCallsSucceeded]
  · exact systemTokenRow system token systemId tokenId

#print axioms genesis_antecedent28
end AspisRefine.BorrowFix28
end
