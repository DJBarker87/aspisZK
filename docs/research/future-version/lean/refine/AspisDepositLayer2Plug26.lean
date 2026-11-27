import AspisDepositLayer1Statement26
import AspisDepositLayer2Plug16

/-! Round 26 consumer: Layer 2 through the round-11/16 transaction plug,
for the two fresh-page modes, from the Layer 1 target Statement26. The
Layer 1 statement is a HYPOTHESIS of the two plug theorems (it is not
proved this round). `layer2_of_local26` is the mode-independent tail of
deposit_layer2_plug16 over an arbitrary vault key. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix26Plug
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix7Proof AspisRefine.BorrowFix10
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.BorrowFix16 AspisRefine.BorrowFix16Plug
open AspisRefine.BorrowFix26
attribute [local instance] Classical.propDecidable

theorem layer2_of_local26 (pool token vaultKey system : solana_pubkey.Pubkey) (root : Execution21)
    (nonnative : NonNative3 token (root.pre vaultKey))
    (allSuccess : AllCallsSucceeded root)
    (localResult : LocalPhysical10 pool token vaultKey root)
    (t : ObservedTransaction13) (rss : List (List Receipt1))
    (systemDifferent : system ≠ token)
    (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1)
    (committed : t.1.committed = true)
    (rootEnumeration : t.1.instructions = t.2.map Prod.fst)
    (soleRoot : t.2.map Prod.fst = [root])
    (threading : Thread21 t.1.instructions t.1.entry t.1.tentative)
    (receiptAssembly : rss = t.2.map (fun r => scopedReceipts16 token [] r.1)) :
    PhysicalTransaction pool token vaultKey t rss ∧
    SolvencyConclusion4 pool token vaultKey [rss] t.1.before t.1.after := by
  have rootList : t.1.instructions = [root] := rootEnumeration.trans soleRoot
  have entryLink : root.pre = t.1.entry := by
    rw [rootList] at threading
    cases threading with | cons _ _ _ _ h _ => exact h
  have rootMember (r) (hr : r ∈ t.2) : r.1 = root := by
    have hm : r.1 ∈ t.2.map Prod.fst := List.mem_map.mpr ⟨r,hr,rfl⟩
    simpa only [soleRoot,List.mem_singleton] using hm
  have entryToken : (t.1.entry vaultKey).copied_owner = token := by
    rw [← entryLink]
    exact nonnative.1
  have preprocessingData : (t.1.entry vaultKey).copied_data =
      (t.1.before vaultKey).copied_data := by
    obtain ⟨owner,frame | nonce⟩ := preprocess.2 vaultKey
    · exact frame
    · exact False.elim (systemDifferent (nonce.symm.trans (owner.symm.trans entryToken)))
  have physical : PhysicalTransaction pool token vaultKey t rss := by
    refine ⟨⟨preprocessingData,?_⟩,?_,?_⟩
    · rw [committed]
      refine ⟨rootEnumeration,threading,receiptAssembly,?_⟩
      intro r hr
      rw [rootMember r hr]
      exact localResult
    · intro failed
      rw [committed] at failed
      cases failed
    · intro _ e he
      rw [rootList] at he
      have eq : e = root := List.mem_singleton.mp he
      simpa only [eq] using allSuccess
  have width : (t.1.before vaultKey).copied_data.deref.val.length = 165 := by
    rw [← preprocessingData,← entryLink]
    exact nonnative.2.1
  refine ⟨physical,?_⟩
  exact layer2_proved7 pool token vaultKey (t.1.before vaultKey)
    [t] [rss] t.1.before t.1.after width rfl ⟨rfl,rfl⟩ (.cons physical .nil)

/-- One fresh-page deposit transaction, mode `m`: from Statement26 m, the
single-root transaction facts give PhysicalTransaction and the solvency
inequality for the vault. -/
theorem deposit_layer2_plug26 (m : Mode26) (statement : Statement26 m)
    (pool token system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize)
    (h : Antecedent26 m pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top)
    (cpiFrames : CpiFrames26 root) (systemBodies : SystemBodies26 system root)
    (t : ObservedTransaction13) (rss : List (List Receipt1))
    (systemDifferent : system ≠ token)
    (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1)
    (committed : t.1.committed = true)
    (rootEnumeration : t.1.instructions = t.2.map Prod.fst)
    (soleRoot : t.2.map Prod.fst = [root])
    (threading : Thread21 t.1.instructions t.1.entry t.1.tentative)
    (receiptAssembly : rss = t.2.map (fun r => scopedReceipts16 token [] r.1))
    (onlyPool : PoolCalls11 pool root = 1) :
    PhysicalTransaction pool token (a ((layout26 m).token + 3)).key t rss ∧
    SolvencyConclusion4 pool token (a ((layout26 m).token + 3)).key [rss] t.1.before t.1.after := by
  have result := statement pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top
    h cpiFrames systemBodies
  obtain ⟨_,_,_,_,_,_,nonnative,_,_,_,_,_,_,_,_,_,_,_,_,_,allSuccess,_⟩ := h
  exact layer2_of_local26 pool token _ system root nonnative allSuccess result.1 t rss systemDifferent
    preprocess committed rootEnumeration soleRoot threading receiptAssembly

theorem deposit_layer2_plug26_genesis (statement : Statement26 .genesis) :
    ∀ (pool token system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize),
    Antecedent26 .genesis pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top →
    CpiFrames26 root → SystemBodies26 system root →
    ∀ (t : ObservedTransaction13) (rss : List (List Receipt1)), system ≠ token →
    AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1 → t.1.committed = true →
    t.1.instructions = t.2.map Prod.fst → t.2.map Prod.fst = [root] →
    Thread21 t.1.instructions t.1.entry t.1.tentative →
    rss = t.2.map (fun r => scopedReceipts16 token [] r.1) → PoolCalls11 pool root = 1 →
    PhysicalTransaction pool token (a 6).key t rss ∧
    SolvencyConclusion4 pool token (a 6).key [rss] t.1.before t.1.after :=
  fun pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top h f s t rss sd pp c re sr th ra op =>
    deposit_layer2_plug26 .genesis statement pool token system a data rent runtime runtimeOut cells lamports
      root entryIx depth top h f s t rss sd pp c re sr th ra op

theorem deposit_layer2_plug26_rollover (statement : Statement26 .rollover) :
    ∀ (pool token system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize),
    Antecedent26 .rollover pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top →
    CpiFrames26 root → SystemBodies26 system root →
    ∀ (t : ObservedTransaction13) (rss : List (List Receipt1)), system ≠ token →
    AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1 → t.1.committed = true →
    t.1.instructions = t.2.map Prod.fst → t.2.map Prod.fst = [root] →
    Thread21 t.1.instructions t.1.entry t.1.tentative →
    rss = t.2.map (fun r => scopedReceipts16 token [] r.1) → PoolCalls11 pool root = 1 →
    PhysicalTransaction pool token (a 7).key t rss ∧
    SolvencyConclusion4 pool token (a 7).key [rss] t.1.before t.1.after :=
  fun pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top h f s t rss sd pp c re sr th ra op =>
    deposit_layer2_plug26 .rollover statement pool token system a data rent runtime runtimeOut cells lamports
      root entryIx depth top h f s t rss sd pp c re sr th ra op

#print axioms layer2_of_local26
#print axioms deposit_layer2_plug26
#print axioms deposit_layer2_plug26_genesis
#print axioms deposit_layer2_plug26_rollover
end AspisRefine.BorrowFix26Plug
end
