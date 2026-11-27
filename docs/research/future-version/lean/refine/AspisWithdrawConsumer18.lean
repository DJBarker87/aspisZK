import AspisWithdrawSequencePlug18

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



theorem deposit_then_withdraw_proved_consumer18
    (withdraw : Statement18)
    (pool token : solana_pubkey.Pubkey) (aD : Fin 8 → solana_account_info.AccountInfo)
    (dataD : Slice U8) (rentD : solana_rent.Rent) (runtimeD runtimeOutD : processor.SolanaPoolCpiRuntimeV1)
    (cellsD : PoolCellBytes) (lamportsD : PoolCellLamports) (rootD : Execution21)
    (entryIxD : solana_instruction.Instruction) (depthD topD : Usize) (nD : Nat)
    (hD : Antecedent16 pool token aD dataD rentD runtimeD runtimeOutD cellsD lamportsD rootD entryIxD depthD topD nD)
    (frameD : TokenFrame17m rootD)
    (systemD : solana_pubkey.Pubkey) (tD : ObservedTransaction13) (rssD : List (List Receipt1))
    (systemDifferentD : systemD ≠ token)
    (preprocessD : AspisContracts.RUNTIME_CUSTODY21.preprocess13 systemD tD.1)
    (committedD : tD.1.committed = true)
    (rootEnumerationD : tD.1.instructions = tD.2.map Prod.fst)
    (soleRootD : tD.2.map Prod.fst = [rootD])
    (threadingD : Thread21 tD.1.instructions tD.1.entry tD.1.tentative)
    (receiptAssemblyD : rssD = tD.2.map (fun r => scopedReceipts16 token [] r.1))
    (onlyPoolD : PoolCalls11 pool rootD = 1)
    (a : Fin 17 → solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (root : Execution21)
    (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat)
    (h : WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (system : solana_pubkey.Pubkey) (t : ObservedTransaction13) (rss : List (List Receipt1))
    (systemDifferent : system ≠ token)
    (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1)
    (committed : t.1.committed = true)
    (rootEnumeration : t.1.instructions = t.2.map Prod.fst)
    (soleRoot : t.2.map Prod.fst = [root])
    (threading : Thread21 t.1.instructions t.1.entry t.1.tentative)
    (receiptAssembly : rss = t.2.map (fun r => scopedReceipts16 token [] r.1))
    (onlyPool : PoolCalls11 pool root = 1)
    (sameVault : (aD 6).key = (a 12).key) (successor : t.1.before = tD.1.after) :
    PhysicalTransaction pool token (a 12).key tD rssD ∧
    PhysicalTransaction pool token (a 12).key t rss ∧
    SolvencyConclusion4 pool token (a 12).key [rssD,rss] tD.1.before t.1.after ∧
    ∃ amount : Nat, 0 < amount ∧ debits16 pool token (a 12).key rss.flatten = amount := by
  obtain ⟨pd,pw,solvency⟩ := deposit_then_withdraw_layer2_plug18 deposit_layer1_17m withdraw pool token aD dataD rentD runtimeD runtimeOutD cellsD lamportsD rootD entryIxD depthD topD nD
    hD frameD systemD tD rssD systemDifferentD preprocessD committedD rootEnumerationD soleRootD threadingD
    receiptAssemblyD onlyPoolD a data slot rent runtime runtimeOut cells lamports root entryIx depth top n h
    system t rss systemDifferent preprocess committed rootEnumeration soleRoot threading receiptAssembly onlyPool
    sameVault successor
  exact ⟨pd,pw,solvency,withdraw_debit_positive18 withdraw pool token a data slot rent runtime runtimeOut
    cells lamports root entryIx depth top n h t rss soleRoot receiptAssembly⟩

theorem withdraw_layer2_with_debit18 (layer1 : Statement18)
    (pool token : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (root : Execution21)
    (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat)
    (h : WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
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
    ∃ amount : Nat, 0 < amount ∧ debits16 pool token (a 12).key rss.flatten = amount := by
  obtain ⟨physical,solvency⟩ := withdraw_layer2_plug18 layer1 pool token a data slot rent runtime runtimeOut
    cells lamports root entryIx depth top n h system t rss systemDifferent preprocess committed
    rootEnumeration soleRoot threading receiptAssembly onlyPool
  exact ⟨physical,solvency,withdraw_debit_positive18 layer1 pool token a data slot rent runtime runtimeOut
    cells lamports root entryIx depth top n h t rss soleRoot receiptAssembly⟩

#print axioms deposit_then_withdraw_proved_consumer18
#print axioms withdraw_layer2_with_debit18
end AspisRefine.BorrowFix18
end
