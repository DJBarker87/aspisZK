import AspisFeeL1Statement30
import AspisWithdrawLayer2Plug25
import AspisWithdrawConsumer18


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.FeeL1
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix20
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22 AspisRefine.BorrowFix24 AspisRefine.Fee27 AspisRefine.Fee28
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

open AspisRefine.BorrowFix11 AspisRefine.BorrowFix25 AspisRefine.BorrowFix7Proof AspisRefine.Pool.VaultConfig.Sequence13

/-- Layer 2 of the fee withdrawal. The vault is debited by exactly the withdrawal amount plus the
fee amount, as the two Pool-signed Token transfers of the effective receipts. -/
theorem withdraw_fee_layer2_30 (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24)
    (pool token : solana_pubkey.Pubkey) (a : Fin 19 → solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (root : Execution21)
    (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat)
    (h : FeeAntecedent19 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (system : solana_pubkey.Pubkey) (t : ObservedTransaction13) (rss : List (List Receipt1))
    (systemDifferent : system ≠ token)
    (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1)
    (committed : t.1.committed = true)
    (rootEnumeration : t.1.instructions = t.2.map Prod.fst)
    (soleRoot : t.2.map Prod.fst = [root])
    (threading : Thread21 t.1.instructions t.1.entry t.1.tentative)
    (receiptAssembly : rss = t.2.map (fun r => scopedReceipts16 token [] r.1))
    (onlyPool : PoolCalls11 pool root = 1) :
    PhysicalTransaction pool token (a 12).key t rss ∧
    SolvencyConclusion4 pool token (a 12).key [rss] t.1.before t.1.after ∧
    ∃ (plan fplan : vault.LegacyWithdrawalTransferPlanV1), 0 < plan.amount.val ∧ 0 < fplan.amount.val ∧
      debits16 pool token (a 12).key rss.flatten = plan.amount.val + fplan.amount.val := by
  have result := withdraw_fee_layer1_30 thenRow pool token a data slot rent runtime runtimeOut cells lamports root
    entryIx depth top n h
  obtain ⟨physical0,_,inputs,header,marker,plan,fplan,verified,dispatch,append,pub,masterBytes,raw,fee,payout,
    source,publicEq,program,vaultEq,mint,destination,authority,amount,positive,built,operation,feeEq,feePositive,
    plannedF,adj,fprogram,fvaultEq,fmint,fdestination,fauthority,famount,fpositive,fbuilt,foperation,
    receipts,rest⟩ := result
  have unique := h.2.2.2.2.2.2.1
  rcases h with ⟨_,_,_,_,_,_,_,_,_,_,_,_,nonnative,_,_,_,_,_,_,_,_,_,_,_,_,_,allSuccess,_⟩
  have physical := physical_single18 pool token (a 12).key system root t rss nonnative physical0 allSuccess
    systemDifferent preprocess committed rootEnumeration soleRoot threading receiptAssembly
  have width := initial_width18 pool token (a 12).key root t rss nonnative physical
    (rootEnumeration.trans soleRoot) committed
  have assembled : rss = [scopedReceipts16 token [] root] := by
    rw [receiptAssembly]
    have eq := congrArg (List.map (scopedReceipts16 token [])) soleRoot
    simpa only [List.map_map,Function.comp_def,List.map_cons,List.map_nil] using eq
  have different : (a 12).key ≠ (a 13).key := by
    intro eq; have bad := congrArg Fin.val (unique eq); norm_num at bad
  have different2 : (a 12).key ≠ (a 16).key := by
    intro eq; have bad := congrArg Fin.val (unique eq); norm_num at bad
  refine ⟨physical,layer2_proved7 pool token (a 12).key (t.1.before (a 12).key)
    [t] [rss] t.1.before t.1.after width rfl ⟨rfl,rfl⟩ (.cons physical .nil),plan,fplan,positive,fpositive,?_⟩
  rw [assembled,receipts]
  simp [debits16,contribution4,decodedFlow4,program,fprogram,operation,foperation,different,different2]

#print axioms withdraw_fee_layer2_30

end AspisRefine.FeeL1
end
