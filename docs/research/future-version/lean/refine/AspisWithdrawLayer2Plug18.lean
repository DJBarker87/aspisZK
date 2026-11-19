import AspisWithdrawLayer1Statement18
import AspisVaultPhysicalProof7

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

/-- Transaction assembly from one successful-root refinement. -/
theorem physical_single18 (pool token key system : solana_pubkey.Pubkey)
    (root : Execution21) (t : ObservedTransaction13) (rss : List (List Receipt1))
    (nonnative : NonNative3 token (root.pre key))
    (localPhysical : LocalPhysical10 pool token key root) (allSuccess : AllCallsSucceeded root)
    (systemDifferent : system ≠ token)
    (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1)
    (committed : t.1.committed = true)
    (rootEnumeration : t.1.instructions = t.2.map Prod.fst)
    (soleRoot : t.2.map Prod.fst = [root])
    (threading : Thread21 t.1.instructions t.1.entry t.1.tentative)
    (receiptAssembly : rss = t.2.map (fun r => scopedReceipts16 token [] r.1)) :
    PhysicalTransaction pool token key t rss := by
  have rootList : t.1.instructions = [root] := rootEnumeration.trans soleRoot
  have entryLink : root.pre = t.1.entry := by
    rw [rootList] at threading
    cases threading with | cons _ _ _ _ h _ => exact h
  have rootMember (r) (hr : r ∈ t.2) : r.1 = root := by
    have hm : r.1 ∈ t.2.map Prod.fst := List.mem_map.mpr ⟨r,hr,rfl⟩
    simpa only [soleRoot,List.mem_singleton] using hm
  have entryToken : (t.1.entry key).copied_owner = token := by
    rw [← entryLink]
    exact nonnative.1
  have preprocessingData : (t.1.entry key).copied_data =
      (t.1.before key).copied_data := by
    obtain ⟨owner,frame | nonce⟩ := preprocess.2 key
    · exact frame
    · exact False.elim (systemDifferent (nonce.symm.trans (owner.symm.trans entryToken)))
  have physical : PhysicalTransaction pool token key t rss := by
    refine ⟨⟨preprocessingData,?_⟩,?_,?_⟩
    · rw [committed]
      refine ⟨rootEnumeration,threading,receiptAssembly,?_⟩
      intro r hr
      rw [rootMember r hr]
      exact localPhysical
    · intro failed
      rw [committed] at failed
      cases failed
    · intro _ e he
      rw [rootList] at he
      have eq : e = root := List.mem_singleton.mp he
      simpa only [eq] using allSuccess
  exact physical

/-- Initial width follows from preprocessing and the entry Token domain. -/
theorem initial_width18 (pool token key : solana_pubkey.Pubkey) (root : Execution21)
    (t : ObservedTransaction13) (rss : List (List Receipt1))
    (nonnative : NonNative3 token (root.pre key))
    (physical : PhysicalTransaction pool token key t rss)
    (rootList : t.1.instructions = [root]) (committed : t.1.committed = true) :
    (t.1.before key).copied_data.deref.val.length = 165 := by
  have thread := physical.1.2
  rw [committed] at thread
  have threading := thread.2.1
  rw [rootList] at threading
  have entry : root.pre = t.1.entry := by
    cases threading with | cons _ _ _ _ h _ => exact h
  rw [← physical.1.1,← entry]
  exact nonnative.2.1

/-- Statement17m is consumed as a hypothesis, retaining all transaction facts. -/
theorem deposit_layer2_plug17m (layer1 : Statement17m)
    (pool token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (root : Execution21)
    (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat)
    (h : Antecedent16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n)
    (frame : TokenFrame17m root)
    (system : solana_pubkey.Pubkey) (t : ObservedTransaction13) (rss : List (List Receipt1))
    (systemDifferent : system ≠ token)
    (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1)
    (committed : t.1.committed = true)
    (rootEnumeration : t.1.instructions = t.2.map Prod.fst)
    (soleRoot : t.2.map Prod.fst = [root])
    (threading : Thread21 t.1.instructions t.1.entry t.1.tentative)
    (receiptAssembly : rss = t.2.map (fun r => scopedReceipts16 token [] r.1))
    (onlyPool : PoolCalls11 pool root = 1) :
    PhysicalTransaction pool token (a 6).key t rss ∧
    SolvencyConclusion4 pool token (a 6).key [rss] t.1.before t.1.after := by
  have localResult := layer1 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n h frame
  rcases h with ⟨_,_,_,_,_,_,_,nonnative,_,_,_,_,_,_,_,_,_,_,_,_,_,allSuccess,_⟩
  have physical := physical_single18 pool token (a 6).key system root t rss nonnative localResult.1 allSuccess
    systemDifferent preprocess committed rootEnumeration soleRoot threading receiptAssembly
  have width := initial_width18 pool token (a 6).key root t rss nonnative physical
    (rootEnumeration.trans soleRoot) committed
  exact ⟨physical,layer2_proved7 pool token (a 6).key (t.1.before (a 6).key)
    [t] [rss] t.1.before t.1.after width rfl ⟨rfl,rfl⟩ (.cons physical .nil)⟩

/-- The unproved withdrawal statement suffices for the unchanged Layer 2. -/
theorem withdraw_layer2_plug18 (layer1 : Statement18)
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
    SolvencyConclusion4 pool token (a 12).key [rss] t.1.before t.1.after := by
  have result := layer1 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n h
  rcases h with ⟨_,_,_,_,_,_,_,_,_,_,_,_,nonnative,_,_,_,_,_,_,_,_,_,_,_,_,_,allSuccess,_⟩
  have physical := physical_single18 pool token (a 12).key system root t rss nonnative result.1 allSuccess
    systemDifferent preprocess committed rootEnumeration soleRoot threading receiptAssembly
  have width := initial_width18 pool token (a 12).key root t rss nonnative physical
    (rootEnumeration.trans soleRoot) committed
  exact ⟨physical,layer2_proved7 pool token (a 12).key (t.1.before (a 12).key)
    [t] [rss] t.1.before t.1.after width rfl ⟨rfl,rfl⟩ (.cons physical .nil)⟩

#print axioms physical_single18
#print axioms initial_width18
#print axioms deposit_layer2_plug17m
#print axioms withdraw_layer2_plug18
end AspisRefine.BorrowFix18
end
