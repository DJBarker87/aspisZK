import AspisDepositLayer1Statement10
import AspisVaultPhysicalProof7

/-! Statement-level consumer plug. The Layer 1 proposition is a hypothesis;
no clause of it is proved here. The transaction has one root instruction.
Preprocessing remains distinct from that root's entry state. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix11
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix7Proof AspisRefine.BorrowFix10
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultConfig.Sequence13
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Count the full tree, including Token implementation bodies. -/
def PoolCalls11 (pool : solana_pubkey.Pubkey) : Execution21 → Nat
  | .atom _ _ => 0
  | .seq a b => PoolCalls11 pool a + PoolCalls11 pool b
  | .call ix _ _ _ _ _ body => (if ix.program_id = pool then 1 else 0) + PoolCalls11 pool body

/-- RT facts are named individually after the unchanged Layer 1 antecedent.
See the round record for the quoted adopted rows. The single-root census
makes the other-instruction commitment obligation empty. -/
theorem deposit_layer2_plug11 (layer1 : DepositLayer1Statement10) :
  ∀ (pool token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat),
  Fixed10 →
  entryIx.data.slice = data →
  pool ≠ token → Function.Injective (fun i => (a i).key) →
  (a 1).owner = pool → (a 2).owner = pool →
  SamePageEntry10 root.pre (a 1).key n →
  NonNative3 token (root.pre (a 6).key) →
  AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells →
  AspisContracts.EntryData cells (EntrySlice10 a) root →
  AspisContracts.EntryLamports lamports (EntrySlice10 a) root →
  AspisContracts.EntryOwner (EntrySlice10 a) root →
  AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
  ReadMetadata10 cells lamports (EntrySlice10 a) →
  AtSuccessfulSites10 pool token a data root →
  vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token →
  AspisRefine.BorrowFix3.ReachedInvocation [root] 0 entryIx (EntrySlice10 a) root →
  AspisContracts.RuntimeStackHeight.stackHeightAt
    (fun _ => processor.runtime_stack_height_v1) [root] 0 entryIx (EntrySlice10 a) root depth →
  solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top →
  depth = top → top = 1#usize →
  AllCallsSucceeded root →
  pair_forest.process_pair_forest_deposit_with_runtime_v1 solana pool (EntrySlice10 a) data rent runtime =
    .ok (.Ok (),runtimeOut) →
  ∀ (system : solana_pubkey.Pubkey) (t : ObservedTransaction13) (rss : List (List Receipt1)),
  system ≠ token →
  AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1 →
  t.1.committed = true →
  t.1.instructions = t.2.map Prod.fst →
  t.2.map Prod.fst = [root] →
  Thread21 t.1.instructions t.1.entry t.1.tentative →
  rss = t.2.map (fun r => scopedReceipts16 token [] r.1) →
  PoolCalls11 pool root = 1 →
  PhysicalTransaction pool token (a 6).key t rss ∧
  SolvencyConclusion4 pool token (a 6).key [rss] t.1.before t.1.after := by
  intro pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n
  intro fixed dataEq different unique laneOwner pageOwner samePage nonnative carried
  intro entryData entryLamports entryOwner clones metadata sites tokenId reached height topSdk
  intro accepted topOne allSuccess handler
  intro system t rss systemDifferent preprocess committed rootEnumeration soleRoot
  intro threading receiptAssembly onlyPool
  have localResult := layer1 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n
    fixed dataEq different unique laneOwner pageOwner samePage nonnative carried
    entryData entryLamports entryOwner clones metadata sites tokenId reached height topSdk
    accepted topOne allSuccess handler
  have rootList : t.1.instructions = [root] := rootEnumeration.trans soleRoot
  have entryLink : root.pre = t.1.entry := by
    rw [rootList] at threading
    cases threading with | cons _ _ _ _ h _ => exact h
  have rootMember (r) (hr : r ∈ t.2) : r.1 = root := by
    have hm : r.1 ∈ t.2.map Prod.fst := List.mem_map.mpr ⟨r,hr,rfl⟩
    simpa only [soleRoot,List.mem_singleton] using hm
  have entryToken : (t.1.entry (a 6).key).copied_owner = token := by
    rw [← entryLink]
    exact nonnative.1
  have preprocessingData : (t.1.entry (a 6).key).copied_data =
      (t.1.before (a 6).key).copied_data := by
    obtain ⟨owner,frame | nonce⟩ := preprocess.2 (a 6).key
    · exact frame
    · exact False.elim (systemDifferent (nonce.symm.trans (owner.symm.trans entryToken)))
  have physical : PhysicalTransaction pool token (a 6).key t rss := by
    refine ⟨⟨preprocessingData,?_⟩,?_,?_⟩
    · rw [committed]
      refine ⟨rootEnumeration,threading,receiptAssembly,?_⟩
      intro r hr
      rw [rootMember r hr]
      exact localResult.1
    · intro failed
      rw [committed] at failed
      cases failed
    · intro _ e he
      rw [rootList] at he
      have eq : e = root := List.mem_singleton.mp he
      simpa only [eq] using allSuccess
  have width : (t.1.before (a 6).key).copied_data.deref.val.length = 165 := by
    rw [← preprocessingData,← entryLink]
    exact nonnative.2.1
  refine ⟨physical,?_⟩
  exact layer2_proved7 pool token (a 6).key (t.1.before (a 6).key)
    [t] [rss] t.1.before t.1.after width rfl ⟨rfl,rfl⟩ (.cons physical .nil)

#print axioms deposit_layer2_plug11
end AspisRefine.BorrowFix11
end
