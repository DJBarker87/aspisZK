import AspisFrozenVault49
import AspisDepositLayer1Statement26

/-! Round 49, part 2b. `Antecedent26w m` is `Antecedent26 m` (AspisDepositLayer1Statement26.lean:123) with the conjunct
`NonNative3 token V` replaced by `NonNativeShape48 token V` and `Live11 V`, `V = root.pre (a (L.token + 3)).key`.
`weak_of_full26` shows `Antecedent26 m` implies it. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix49
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix48 AspisRefine.Pool.VaultConfig.Split11
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

def Antecedent26w (m : Mode26)
    (pool token system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize) : Prop :=
  let L := layout26 m
  Fixed10 ∧
  entryIx.data.slice = data ∧
  pool ≠ token ∧
  solana_sdk_ids.system_program.id = .ok system ∧
  (∀ i j, i < L.count → j < L.count → (a i).key = (a j).key → i = j) ∧
  ModeEntry26 pool system m a root.pre ∧
  (NonNativeShape48 token (root.pre (a (L.token + 3)).key) ∧ Live11 (root.pre (a (L.token + 3)).key)) ∧
  AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells ∧
  AspisContracts.EntryData cells (Entry26 L a) root ∧
  AspisContracts.EntryLamports lamports (Entry26 L a) root ∧
  AspisContracts.EntryOwner (Entry26 L a) root ∧
  AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone ∧
  ReadMetadata10 cells lamports (Entry26 L a) ∧
  AtSuccessfulSites26 pool token system m a data root ∧
  vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token ∧
  AspisRefine.BorrowFix3.ReachedInvocation [root] 0 entryIx (Entry26 L a) root ∧
  AspisContracts.RuntimeStackHeight.stackHeightAt
    (fun _ => processor.runtime_stack_height_v1) [root] 0 entryIx (Entry26 L a) root depth ∧
  solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top ∧
  depth = top ∧ top = 1#usize ∧
  AllCallsSucceeded root ∧
  pair_forest.process_pair_forest_deposit_with_runtime_v1 solana pool (Entry26 L a) data rent runtime =
    .ok (.Ok (),runtimeOut)

theorem weak_of_full26 (m : Mode26)
    (pool token system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize)
    (h : Antecedent26 m pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    Antecedent26w m pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top := by
  rcases h with ⟨fixed,dataEq,different,systemId,distinct,modeEntry,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  obtain ⟨o, l, s, nat⟩ := nonnative
  refine ⟨fixed,dataEq,different,systemId,distinct,modeEntry,⟨⟨o, l, nat⟩, Or.inl ?_⟩,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  simp only [stateByte11, List.head?_drop]
  exact s

#print axioms weak_of_full26
end AspisRefine.BorrowFix49
end
