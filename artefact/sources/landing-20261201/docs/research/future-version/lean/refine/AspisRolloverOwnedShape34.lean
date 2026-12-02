import AspisRolloverOwnedStages34
import AspisRolloverStatement30

/-! Round 34. The shape of the rollover execution tree for the program-owned next
page, from the SAME antecedent (`Antecedent26 .rollover` and `PageProgramOwned34`):
the source-supplied occurrence applied to the source stages derived from the
handler success. With the zeroed preparation the prefix shape is empty and the
body is the Token call followed by the lane write and the page-prefix write. Then
the shared source-determined values and the first clauses (depth, vault PDA,
TransferChecked, SourceSites26, the one scoped receipt). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix34
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix28 AspisRefine.BorrowFix17
open AspisRefine.BorrowFix29 AspisRefine.BorrowFix30
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

variable {pool token system : solana_pubkey.Pubkey} {a : Nat → solana_account_info.AccountInfo}
  {data : Slice U8} {rent : solana_rent.Rent} {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize}

theorem shape34
    (h : Antecedent34 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    ∃ (inputs : pair_forest.DepositInputsV1) (next : U64) (bump : U8) (plan : vault.LegacyDepositTransferPlanV1)
      (prefixBytes : Array U8 96#usize) (laneLen pageLen : Usize) (b c w1 w2 : PhysicalAccountState)
      (tokenBody : Execution21) (signers : List solana_pubkey.Pubkey) (ix : solana_instruction.Instruction),
      SourceSites26 pool .rollover a data inputs .ProgramOwnedZeroed bump plan (Array.to_slice prefixBytes) ∧
      pair_forest.account_data_len_v1 (a 1) = .ok (.Ok laneLen) ∧
      pair_forest.account_data_len_v1 (a 3) = .ok (.Ok pageLen) ∧
      ((0#usize).val ≤ (768#usize).val ∧
        (768#usize).val - (0#usize).val = (Array.to_slice inputs.next_lane_image).val.length ∧
        (768#usize).val ≤ laneLen.val) ∧
      ((0#usize).val ≤ (96#usize).val ∧
        (96#usize).val - (0#usize).val = (Array.to_slice prefixBytes).val.length ∧
        (96#usize).val ≤ pageLen.val) ∧
      account_write.write_account_data_v1 (a 1) 0#usize 768#usize
        (Array.to_slice inputs.next_lane_image) = .ok (.Ok ()) ∧
      account_write.write_account_data_v1 (a 3) 0#usize 96#usize
        (Array.to_slice prefixBytes) = .ok (.Ok ()) ∧
      ix.program_id = pool ∧
      root = .call ix (Entry26 (layout26 .rollover) a) [] b w2 true
        (.seq (.call plan.instruction (Settle26 (layout26 .rollover) a) signers b c true tokenBody)
          (.seq (.atom c w1) (.atom w1 w2))) ∧
      (let child := Execution21.call plan.instruction (Settle26 (layout26 .rollover) a) signers b c true tokenBody
       let execute : Nat → SignedCopyTwoSemantics := fun _ ix infos _ first second =>
         account_write.invoke_copy_two_v1 ix infos first second
       AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoDataAt execute [child] 0
         plan.instruction (Settle26 (layout26 .rollover) a) EmptySeeds10 0#usize 2#usize child ∧
       AspisContracts.SPL_LEGACY_EXEC21.amountEffectAt token [child] 0
         plan.instruction (Settle26 (layout26 .rollover) a) child) ∧
      WriteAt10 (a 1) 0#usize 768#usize (Array.to_slice inputs.next_lane_image) c w1 ∧
      WriteAt10 (a 3) 0#usize 96#usize (Array.to_slice prefixBytes) w1 w2 := by
  obtain ⟨inputs,next,bump,plan,prefixBytes,laneLen,pageLen,loaded,selected,planned,prefixOk,laneRead,pageRead,
    laneFit,pageFit,laneWrite,pageWrite⟩ := stages34 pool token system a data rent runtime runtimeOut cells lamports
      root entryIx depth top h
  have source : SourceSites26 pool .rollover a data inputs .ProgramOwnedZeroed bump plan
      (Array.to_slice prefixBytes) := ⟨loaded,next,selected,planned,prefixBytes,prefixOk,rfl⟩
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
  exact ⟨inputs,next,bump,plan,prefixBytes,laneLen,pageLen,b,c,w1,w2,tokenBody,signers,ix,source,laneRead,pageRead,
    laneFit,pageFit,laneWrite,pageWrite,ixProgram,shape,rows,wl,wr⟩

/-- Clause 1: depth. -/
theorem depth34
    (h : Antecedent34 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    depth = 1#usize := by
  obtain ⟨h26,pageOwned⟩ := h
  rcases h26 with ⟨fixed,dataEq,different,systemId,distinct,modeEntry,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  exact accepted.trans topOne

/-- The shared source-determined values, joined to one `SourceSites26`. -/
theorem shared34
    (h : Antecedent34 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    ∃ (inputs : pair_forest.DepositInputsV1) (bump : U8) (plan : vault.LegacyDepositTransferPlanV1)
      (prefixBytes : Slice U8),
      SourceSites26 pool .rollover a data inputs .ProgramOwnedZeroed bump plan prefixBytes ∧
      plan.instruction.program_id = token ∧
      plan.source = (a 5).key ∧ plan.mint = (a 4).key ∧ plan.vault = (a 7).key ∧
      plan.authority = (a 6).key ∧ (∃ unit : U64, vault.value_unit_from_decimals plan.decimals = .ok (.Ok unit) ∧ plan.amount.val = inputs.amount.val * unit.val) ∧
      TransferChecked10 token (a 5).key (a 4).key (a 7).key (a 6).key plan.amount plan.decimals =
        .ok plan.instruction ∧
      ∃ bump', vault.pool_v1_vault_token_account_address pool (a 0).key = .ok ((a 7).key,bump') := by
  obtain ⟨inputs,next,bump,plan,prefixBytes,laneLen,pageLen,b,c,w1,w2,tokenBody,signers,ix,source,-⟩ := shape34 h
  obtain ⟨h26,pageOwned⟩ := h
  rcases h26 with ⟨fixed,dataEq,different,systemId,distinct,modeEntry,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  obtain ⟨program,src,mint,dst,auth,amount,wire,pda⟩ :=
    plan_facts30 pool token a fixed distinct tokenId inputs plan (plan_of_source30 source)
  exact ⟨inputs,bump,plan,Array.to_slice prefixBytes,source,program,src,mint,dst,auth,amount,wire,pda⟩

/-- Clause 2: the vault PDA derivation. -/
theorem vault34
    (h : Antecedent34 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    ∃ bump, vault.pool_v1_vault_token_account_address pool (a 0).key = .ok ((a 7).key,bump) := by
  obtain ⟨inputs,bump,plan,prefixBytes,source,program,src,mint,dst,auth,amount,wire,pda⟩ := shared34 h
  exact pda

/-- Clause 3: TransferChecked and its fields. -/
theorem transferChecked34
    (h : Antecedent34 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    ∃ (inputs : pair_forest.DepositInputsV1) (bump : U8) (plan : vault.LegacyDepositTransferPlanV1)
      (prefixBytes : Slice U8),
      SourceSites26 pool .rollover a data inputs .ProgramOwnedZeroed bump plan prefixBytes ∧
      plan.instruction.program_id = token ∧
      plan.source = (a 5).key ∧ plan.mint = (a 4).key ∧ plan.vault = (a 7).key ∧
      plan.authority = (a 6).key ∧ (∃ unit : U64, vault.value_unit_from_decimals plan.decimals = .ok (.Ok unit) ∧ plan.amount.val = inputs.amount.val * unit.val) ∧
      TransferChecked10 token (a 5).key (a 4).key (a 7).key (a 6).key plan.amount plan.decimals =
        .ok plan.instruction := by
  obtain ⟨inputs,bump,plan,prefixBytes,source,program,src,mint,dst,auth,amount,wire,pda⟩ := shared34 h
  exact ⟨inputs,bump,plan,prefixBytes,source,program,src,mint,dst,auth,amount,wire⟩

/-- Clause 4: SourceSites26 (the preparation is the zeroed one). -/
theorem source_sites34
    (h : Antecedent34 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    ∃ (inputs : pair_forest.DepositInputsV1) (bump : U8) (plan : vault.LegacyDepositTransferPlanV1)
      (prefixBytes : Slice U8),
      SourceSites26 pool .rollover a data inputs .ProgramOwnedZeroed bump plan prefixBytes := by
  obtain ⟨inputs,bump,plan,prefixBytes,source,-⟩ := shared34 h
  exact ⟨inputs,bump,plan,prefixBytes,source⟩

/-- Clause 5: the one scoped receipt. -/
theorem receipts34
    (h : Antecedent34 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    ∃ (inputs : pair_forest.DepositInputsV1) (bump : U8) (plan : vault.LegacyDepositTransferPlanV1)
      (prefixBytes : Slice U8),
      SourceSites26 pool .rollover a data inputs .ProgramOwnedZeroed bump plan prefixBytes ∧
      scopedReceipts16 token [] root = [(plan.instruction,[pool])] := by
  obtain ⟨inputs,bump,plan,prefixBytes,source,program,-⟩ := shared34 h
  obtain ⟨inputs',next,bump',plan',prefixBytes',laneLen,pageLen,b,c,w1,w2,tokenBody,signers,ix,source',
    -,-,-,-,-,-,ixProgram,shape,-⟩ := shape34 h
  have same := source_sites_unique30 pool a data inputs inputs' _ _ bump bump' plan plan' _ _ source source'
  obtain ⟨hi,-,-,hp,-⟩ := same
  subst hi hp
  obtain ⟨h26,pageOwned⟩ := h
  rcases h26 with ⟨fixed,dataEq,different,systemId,distinct,modeEntry,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  refine ⟨inputs,bump,plan,prefixBytes,source,?_⟩
  rw [shape]
  simp [scopedReceipts16,ixProgram,program,different]

#print axioms shape34
#print axioms depth34
#print axioms shared34
#print axioms vault34
#print axioms transferChecked34
#print axioms source_sites34
#print axioms receipts34
end AspisRefine.BorrowFix34
end
