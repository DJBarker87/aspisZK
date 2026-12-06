import AspisDepositSites16

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix16
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
variable {pool token : solana_pubkey.Pubkey} {a : Fin 8 → solana_account_info.AccountInfo}
  {data : Slice U8} {rent : solana_rent.Rent} {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}

/-- All source-determined values are joined to SourceSites10, without
choosing a second plan. -/
theorem shared16 (h : Antecedent16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n) :
    ∃ inputs header plan append,
      SourceSites10 pool a data inputs header plan append ∧
      plan.instruction.program_id = token ∧
      plan.source = (a 4).key ∧ plan.mint = (a 3).key ∧ plan.vault = (a 6).key ∧
      plan.authority = (a 5).key ∧ (∃ unit : U64, vault.value_unit_from_decimals plan.decimals = .ok (.Ok unit) ∧ plan.amount.val = inputs.amount.val * unit.val) ∧
      TransferChecked10 token (a 4).key (a 3).key (a 6).key (a 5).key
        plan.amount plan.decimals = .ok plan.instruction ∧
      scopedReceipts16 token [] root = [(plan.instruction,[pool])] ∧
      ∃ bump, vault.pool_v1_vault_token_account_address pool (a 0).key = .ok ((a 6).key,bump) := by
  obtain ⟨inputs,header,plan,append,source⟩ := source_sites16 h
  rcases h with ⟨fixed,dataEq,different,unique,laneOwner,pageOwner,samePage,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  have inner := plan_identity16 pool a inputs plan source.2.2.1
  obtain ⟨program,src,mint,dst,auth,amount,wire⟩ :=
    identity_token16 pool token a inputs.master.identity inputs.amount plan unique fixed tokenId inner
  obtain ⟨b,c,w1,w2,w3,body,signers,ix,entryProgram,shape,rows,wl,wr,wf⟩ := sites inputs header plan append source
  refine ⟨inputs,header,plan,append,source,program,src,mint,dst,auth,amount,wire,?_,?_⟩
  · rw [shape]
    simp [scopedReceipts16,Body10,entryProgram,program,different]
  · exact identity_vault16 pool a inputs.master.identity inputs.amount plan unique fixed.1 inner

theorem scoped_receipts16 (h : Antecedent16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n) :
    ∃ inputs header plan append, SourceSites10 pool a data inputs header plan append ∧
      scopedReceipts16 token [] root = [(plan.instruction,[pool])] := by
  obtain ⟨inputs,header,plan,append,source,_,_,_,_,_,_,_,receipts,_⟩ := shared16 h
  exact ⟨inputs,header,plan,append,source,receipts⟩

#print axioms shared16
#print axioms scoped_receipts16
end AspisRefine.BorrowFix16
end
