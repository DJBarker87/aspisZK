import AspisFrozenVault49
import AspisDepositTokenEffects16

/-! Round 49, part 2a. ExistingSamePage deposit: the not-frozen assumption removed from the Layer 1 antecedent.

`Antecedent16w` is `Antecedent16` (AspisDepositDepth16.lean:16) with the conjunct `NonNative3 token (root.pre (a 6).key)` replaced
by the two weaker conjuncts `NonNativeShape48 token V` and `Live11 V` (owner, 165 bytes, native bytes; state byte 1 or 2),
where `V = root.pre (a 6).key`. `Antecedent16` implies `Antecedent16w` (state byte 1 is live).

`full_of_weak16`: from `Antecedent16w`, a successful raw execution `exec` of the root (`Raw6`) and row F (`frozenRefuses49`),
the old antecedent `Antecedent16` follows, so every Layer 1 result of rounds 10 to 40 for this kind applies. The proof reads
the decoded transfer of the Token call out of the source sites (the first lines of `tokenEffects16`, which do not use the
state clause), gets `exec plan.instruction b = some c` from the root's raw validity, applies row F to the transfer into the
vault, and so obtains state byte 1. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix49
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.BorrowFix48
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16 AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.Pool.VaultConfig.Split11
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

def Antecedent16w
  (pool token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat) : Prop :=
  Fixed10 ∧
  entryIx.data.slice = data ∧
  pool ≠ token ∧ Function.Injective (fun i => (a i).key) ∧
  (a 1).owner = pool ∧ (a 2).owner = pool ∧
  SamePageEntry10 root.pre (a 1).key n ∧
  (NonNativeShape48 token (root.pre (a 6).key) ∧ Live11 (root.pre (a 6).key)) ∧
  AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells ∧
  AspisContracts.EntryData cells (EntrySlice10 a) root ∧
  AspisContracts.EntryLamports lamports (EntrySlice10 a) root ∧
  AspisContracts.EntryOwner (EntrySlice10 a) root ∧
  AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone ∧
  ReadMetadata10 cells lamports (EntrySlice10 a) ∧
  AtSuccessfulSites10 pool token a data root ∧
  vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token ∧
  AspisRefine.BorrowFix3.ReachedInvocation [root] 0 entryIx (EntrySlice10 a) root ∧
  AspisContracts.RuntimeStackHeight.stackHeightAt
    (fun _ => processor.runtime_stack_height_v1) [root] 0 entryIx (EntrySlice10 a) root depth ∧
  solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top ∧
  depth = top ∧ top = 1#usize ∧
  AllCallsSucceeded root ∧
  pair_forest.process_pair_forest_deposit_with_runtime_v1 solana pool (EntrySlice10 a) data rent runtime =
    .ok (.Ok (),runtimeOut)

variable {pool token : solana_pubkey.Pubkey} {a : Fin 8 → solana_account_info.AccountInfo}
  {data : Slice U8} {rent : solana_rent.Rent} {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}

theorem weak_of_full16 (h : Antecedent16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n) :
    Antecedent16w pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n := by
  rcases h with ⟨fixed,dataEq,different,unique,laneOwner,pageOwner,samePage,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  obtain ⟨o, l, s, nat⟩ := nonnative
  refine ⟨fixed,dataEq,different,unique,laneOwner,pageOwner,samePage,⟨⟨o, l, nat⟩, Or.inl ?_⟩,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  simp only [stateByte11, List.head?_drop]
  exact s

theorem full_of_weak16 {exec : Exec6} {writes : Writes6}
    (rowF : AspisContracts.SPL_LEGACY_EXEC21.frozenRefuses49 exec token)
    (trace : Raw6 writes exec root)
    (h : Antecedent16w pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n) :
    Antecedent16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n := by
  rcases h with ⟨fixed,dataEq,different,unique,laneOwner,pageOwner,samePage,⟨shapeV,live⟩,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  obtain ⟨inputs,header,plan,loaded,_notNative,selected,planned⟩ := handler_same_page16 pool a data rent runtime runtimeOut handler
  have writes' := existing_writes16 pool a data rent runtime runtimeOut inputs header plan loaded selected ⟨rent,planned⟩ handler
  obtain ⟨append,appended⟩ := write_append16 a inputs header writes'
  have source : SourceSites10 pool a data inputs header plan append := ⟨loaded,selected,⟨rent,planned⟩,appended⟩
  have inner := plan_identity16 pool a inputs plan source.2.2.1
  obtain ⟨program,src,mint,dst,auth,amount,wire⟩ :=
    identity_token16 pool token a inputs.master.identity inputs.amount plan unique fixed tokenId inner
  obtain ⟨n',decoded⟩ := transfer_class16 token (a 4).key (a 3).key (a 6).key (a 5).key
    plan.amount plan.decimals plan.instruction [] wire
  obtain ⟨b,c,w1,w2,w3,body,signers,ix,entryProgram,shape,rows,wl,wr,wf⟩ := sites inputs header plan append source
  have hpre : root.pre = b := by rw [shape]; rfl
  have ran : exec plan.instruction b = some c := by
    have v := trace
    rw [shape] at v
    simp only [Execution21.Valid, Body10] at v
    obtain ⟨-, ⟨⟨hex, -⟩, -⟩, -⟩ := v
    simpa [Invoke6] using hex
  rw [hpre] at shapeV live
  have nn : NonNative3 token (b (a 6).key) :=
    nonNative_of_touch49 rowF (plan.instruction, []) b c _ program ran decoded
      (Or.inr (Or.inl ⟨(a 4).key, n', rfl⟩)) live shapeV
  rw [← hpre] at nn
  exact ⟨fixed,dataEq,different,unique,laneOwner,pageOwner,samePage,nn,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩

#print axioms weak_of_full16
#print axioms full_of_weak16
end AspisRefine.BorrowFix49
end
