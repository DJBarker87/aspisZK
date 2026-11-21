import AspisGenesisSites29
import AspisDepositScope16

/-! Round 29. The shape of the genesis execution tree for the program-owned
page, from the SAME antecedent: the source-supplied occurrence applied to the
source stages derived from the handler success. With the zeroed preparation the
prefix shape is empty and the body is the Token call followed by the lane write
and the page-prefix write. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix29
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix28 AspisRefine.BorrowFix17
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

variable {pool token system : solana_pubkey.Pubkey} {a : Nat → solana_account_info.AccountInfo}
  {data : Slice U8} {rent : solana_rent.Rent} {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize}

theorem shape29
    (h : Antecedent29 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    ∃ (inputs : pair_forest.DepositInputsV1) (bump : U8) (plan : vault.LegacyDepositTransferPlanV1)
      (prefixBytes : Array U8 128#usize) (laneLen pageLen : Usize) (b c w1 w2 : PhysicalAccountState)
      (tokenBody : Execution21) (signers : List solana_pubkey.Pubkey) (ix : solana_instruction.Instruction),
      SourceSites26 pool .genesis a data inputs .ProgramOwnedZeroed bump plan (Array.to_slice prefixBytes) ∧
      pair_forest.account_data_len_v1 (a 1) = .ok (.Ok laneLen) ∧
      pair_forest.account_data_len_v1 (a 2) = .ok (.Ok pageLen) ∧
      ((0#usize).val ≤ (768#usize).val ∧
        (768#usize).val - (0#usize).val = (Array.to_slice inputs.next_lane_image).val.length ∧
        (768#usize).val ≤ laneLen.val) ∧
      ((0#usize).val ≤ (128#usize).val ∧
        (128#usize).val - (0#usize).val = (Array.to_slice prefixBytes).val.length ∧
        (128#usize).val ≤ pageLen.val) ∧
      account_write.write_account_data_v1 (a 1) 0#usize 768#usize
        (Array.to_slice inputs.next_lane_image) = .ok (.Ok ()) ∧
      account_write.write_account_data_v1 (a 2) 0#usize 128#usize
        (Array.to_slice prefixBytes) = .ok (.Ok ()) ∧
      ix.program_id = pool ∧
      root = .call ix (Entry26 (layout26 .genesis) a) [] b w2 true
        (.seq (.call plan.instruction (Settle26 (layout26 .genesis) a) signers b c true tokenBody)
          (.seq (.atom c w1) (.atom w1 w2))) ∧
      (let child := Execution21.call plan.instruction (Settle26 (layout26 .genesis) a) signers b c true tokenBody
       let execute : Nat → SignedCopyTwoSemantics := fun _ ix infos _ first second =>
         account_write.invoke_copy_two_v1 ix infos first second
       AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoDataAt execute [child] 0
         plan.instruction (Settle26 (layout26 .genesis) a) EmptySeeds10 0#usize 2#usize child ∧
       AspisContracts.SPL_LEGACY_EXEC21.amountEffectAt token [child] 0
         plan.instruction (Settle26 (layout26 .genesis) a) child) ∧
      WriteAt10 (a 1) 0#usize 768#usize (Array.to_slice inputs.next_lane_image) c w1 ∧
      WriteAt10 (a 2) 0#usize 128#usize (Array.to_slice prefixBytes) w1 w2 := by
  obtain ⟨inputs,bump,plan,prefixBytes,laneLen,pageLen,loaded,selected,planned,prefixOk,laneRead,pageRead,
    laneFit,pageFit,laneWrite,pageWrite⟩ := stages29 pool token system a data rent runtime runtimeOut cells lamports
      root entryIx depth top h
  have source : SourceSites26 pool .genesis a data inputs .ProgramOwnedZeroed bump plan (Array.to_slice prefixBytes) :=
    ⟨loaded,selected,planned,prefixBytes,prefixOk,rfl⟩
  obtain ⟨h26,pageOwned⟩ := h
  rcases h26 with ⟨fixed,dataEq,different,systemId,distinct,modeEntry,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  obtain ⟨b,b',c,w1,w2,sys,tokenBody,signers,ix,ixProgram,shapeSys,chain,shape,rows,wl,wr⟩ :=
    sites inputs .ProgramOwnedZeroed bump plan (Array.to_slice prefixBytes) source
  have sysNil : sys = [] := shapeSys
  subst sysNil
  have bEq : b = b' := chain
  subst bEq
  exact ⟨inputs,bump,plan,prefixBytes,laneLen,pageLen,b,c,w1,w2,tokenBody,signers,ix,source,laneRead,pageRead,
    laneFit,pageFit,laneWrite,pageWrite,ixProgram,shape,rows,wl,wr⟩

#print axioms shape29
end AspisRefine.BorrowFix29
end
