import AspisWithdrawLayer1Statement25
import AspisWithdrawLayer2Plug24
import AspisWithdrawConsumer18
import AspisWithdrawJointTail21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix25
open AspisRefine.BorrowFix24 AspisRefine.BorrowFix22
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21
attribute [local instance] Classical.propDecidable

open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected
open AspisRefine.Payment AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultConfig.Sequence13
/-- Statement25 projects to Statement18 (the Layer 2 consumer's premise) by dropping the registered-verifier tail. -/
theorem statement25_to18 (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24) : Statement18 := by
  intro pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n antecedent
  obtain ⟨physical,depthOne,inputs,header,marker,plan,verified,dispatch,append,pub,masterBytes,
    source,publicEq,program,vaultEq,mint,destination,authority,amount,positive,built,operation,
    receipts,keyBytes,authorityCreate,vaultCreate,_⟩ :=
      withdraw_layer1_25 thenRow pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n antecedent
  exact ⟨physical,depthOne,inputs,header,marker,plan,verified,dispatch,append,pub,masterBytes,
    source,publicEq,program,vaultEq,mint,destination,authority,amount,positive,built,operation,
    receipts,keyBytes,authorityCreate,vaultCreate⟩

theorem withdraw_layer2_with_debit25 (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24)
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
  exact withdraw_layer2_with_debit18 (statement25_to18 thenRow) pool token a data slot rent runtime runtimeOut
    cells lamports root entryIx depth top n h system t rss systemDifferent preprocess committed rootEnumeration
    soleRoot threading receiptAssembly onlyPool

#print axioms withdraw_layer2_with_debit25
end AspisRefine.BorrowFix25
end
