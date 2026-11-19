import AspisWithdrawLayer2Plug18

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


/-- Two complete invocation instances, with fresh per-entry cells permitted.
Only the selected vault key and physical transaction endpoints are shared. -/
theorem deposit_then_withdraw_layer2_plug18
    (deposit : Statement17m) (withdraw : Statement18)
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
    SolvencyConclusion4 pool token (a 12).key [rssD,rss] tD.1.before t.1.after := by
  have pd := (deposit_layer2_plug17m deposit pool token aD dataD rentD runtimeD runtimeOutD
    cellsD lamportsD rootD entryIxD depthD topD nD hD frameD systemD tD rssD
    systemDifferentD preprocessD committedD rootEnumerationD soleRootD threadingD receiptAssemblyD onlyPoolD).1
  rw [sameVault] at pd
  have pw := (withdraw_layer2_plug18 withdraw pool token a data slot rent runtime runtimeOut
    cells lamports root entryIx depth top n h system t rss systemDifferent preprocess committed
    rootEnumeration soleRoot threading receiptAssembly onlyPool).1
  have nonnative := hD.2.2.2.2.2.2.2.1
  have width := initial_width18 pool token (aD 6).key rootD tD rssD nonnative
    ((deposit_layer2_plug17m deposit pool token aD dataD rentD runtimeD runtimeOutD
      cellsD lamportsD rootD entryIxD depthD topD nD hD frameD systemD tD rssD
      systemDifferentD preprocessD committedD rootEnumerationD soleRootD threadingD receiptAssemblyD onlyPoolD).1)
    (rootEnumerationD.trans soleRootD) committedD
  rw [sameVault] at width
  exact ⟨pd,pw,layer2_proved7 pool token (a 12).key (tD.1.before (a 12).key)
    [tD,t] [rssD,rss] tD.1.before t.1.after width rfl
    ⟨rfl,successor,rfl⟩ (.cons pd (.cons pw .nil))⟩

/-- Explicit debit observation from Statement18 and exact root/receipt assembly. -/
theorem withdraw_debit_positive18 (layer1 : Statement18)
    (pool token : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (root : Execution21)
    (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat)
    (h : WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (t : ObservedTransaction13) (rss : List (List Receipt1))
    (soleRoot : t.2.map Prod.fst = [root])
    (receiptAssembly : rss = t.2.map (fun r => scopedReceipts16 token [] r.1)) :
    ∃ amount : Nat, 0 < amount ∧ debits16 pool token (a 12).key rss.flatten = amount := by
  obtain ⟨_,_,i,hdr,m,p,v,d,app,pub,bytes,source,payment,program,vault,mint,dest,authority,
    amount,positive,built,decoded,receipts,rest⟩ :=
      layer1 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n h
  have assembled : rss = [scopedReceipts16 token [] root] := by
    rw [receiptAssembly]
    have eq := congrArg (List.map (scopedReceipts16 token [])) soleRoot
    simpa only [List.map_map,Function.comp_def,List.map_cons,List.map_nil] using eq
  have unique := h.2.2.2.2.2.2.1
  have different : (a 12).key ≠ (a 13).key := by
    intro eq
    have bad := congrArg Fin.val (unique eq)
    norm_num at bad
  refine ⟨p.amount.val,positive,?_⟩
  rw [assembled,receipts]
  simp [debits16,contribution4,decodedFlow4,program,decoded,different]

#print axioms deposit_then_withdraw_layer2_plug18
#print axioms withdraw_debit_positive18
end AspisRefine.BorrowFix18
end
