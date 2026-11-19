import AspisDepositRelativeWitness15
import AspisDepositLayer1Statement16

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
open AspisRefine.BorrowFix10

theorem witness_antecedent16
    (pool token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (root : Execution21)
    (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (handler : HandlerSuccess10 pool a rent runtime runtimeOut)
    (hyp : HypothesesExceptHandler10 pool token a cells lamports root) :
    Antecedent16 pool token a OneData10 rent runtime runtimeOut cells lamports root
      (EntryInstruction10 pool a) 1#usize 1#usize 1 := by
  rcases hyp with ⟨fixed,dataEq,different,unique,laneOwner,pageOwner,samePage,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess⟩
  exact ⟨fixed,dataEq,different,unique,laneOwner,pageOwner,samePage,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩

#print axioms witness_antecedent16
end AspisRefine.BorrowFix16
end

noncomputable section
namespace AspisRefine.BorrowFix16Witness
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool.VaultCons
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13
open AspisRefine.BorrowFix14 AspisRefine.BorrowFix15 AspisRefine.BorrowFix16
attribute [local instance] Classical.propDecidable

/-- Apply the compiled counterexample construction to the exact round-15
whole-antecedent witness and preserve its independent observation check. -/
theorem round15_counterexample16
    (pool token loader vaultAuthority : solana_pubkey.Pubkey) (raw : Fin 8 → solana_account_info.AccountInfo)
    (deployment registry authority binding : Array U8 32#usize)
    (masterBump laneBump pageBump vaultBump authorityBump : U8)
    (base : account_write.AccountCopyV1) (rest : PhysicalAccountState)
    (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (lamports : PoolCellLamports) (g : Fin 8 → Guard14) (r : Fin 8 → Release14)
    (back : Fin 8 → solana_account_info.AccountInfo → Unit)
    (fixed : Fixed10) (keyReturnTotality14 : PubkeyBytesTotality14)
    (programsDifferent : pool ≠ token) (unique : Function.Injective (fun i => (raw i).key))
    (tokenKey : (raw 7).key = token) (nonzeroKeys : NonzeroKeyDomain14 token raw)
    (dataHandlesDistinct14 : Function.Injective (fun i => (raw i).data))
    (refGuardsDistinct14 : Function.Injective g)
    (nonzeroBindings : ∀ bytes ∈ [deployment,registry,authority,binding], bytes.val ≠ List.replicate 32 (0#u8))
    (chunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12) :
    let a := Accounts13 pool token loader raw
    ∃ (zero : solana_pubkey.Pubkey) (bytes : Fin 7 → Array U8 32#usize)
      (masterImage : Array U8 384#usize) (laneImage : Array U8 768#usize)
      (inputs : pair_forest.DepositInputsV1) (rootBytes : Array U8 32#usize) (pageImage : Array U8 8256#usize),
    inputs.master = MasterValue12 (bytes 0) (bytes 3) (bytes 2) deployment registry authority binding (1#u32) masterBump ∧
    let images := EntryImages14 token base bytes masterImage laneImage pageImage
    let cells := Cells14 a images
    let root := WitnessRoot10 pool token a cells lamports base rest (Head14 (bytes 3) (bytes 4))
      (Head14 (bytes 3) (bytes 5)) inputs.next_lane_image rootBytes
    ObsConsistent13 pool token loader vaultAuthority zero a bytes images g r lamports back inputs rootBytes
      (SourceCopy10 token a cells lamports base (Head14 (bytes 3) (bytes 4)))
      (VaultCopy10 token a cells lamports base (Head14 (bytes 3) (bytes 5))) pageBump vaultBump authorityBump ∧
    (∀ i, cells (a i).data = images i) ∧
    (∀ i, solana_pubkey.Pubkey.to_bytes (KeyRoles14 token vaultAuthority zero a i) = .ok (bytes i)) ∧
    (AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells →
     AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
     Obs14 pool token loader vaultAuthority a (bytes 0) (bytes 1) (bytes 3) (bytes 2) (bytes 4) (bytes 5)
       pageBump vaultBump authorityBump masterImage laneImage pageImage rootBytes inputs cells lamports base g r back →
     HandlerSuccess10 pool a rent runtime runtime ∧ HypothesesExceptHandler10 pool token a cells lamports root ∧
     ∃ badRoot, badRoot.pre = root.pre ∧
       Antecedent16 pool token a OneData10 rent runtime runtime cells lamports badRoot
         (EntryInstruction10 pool a) 1#usize 1#usize 1 ∧
       ¬ Frames4 pool token (a 6).key [] badRoot ∧ ¬ DepositLayer1Statement10) := by
  dsimp only
  obtain ⟨zero,bytes,masterImage,laneImage,inputs,rootBytes,pageImage,masterValue,consistent,atCells,returned,whole⟩ :=
    relative_whole_and_consistent15 pool token loader vaultAuthority raw
      deployment registry authority binding masterBump laneBump pageBump vaultBump authorityBump
      base rest rent runtime lamports g r back fixed keyReturnTotality14 programsDifferent unique
      tokenKey nonzeroKeys dataHandlesDistinct14 refGuardsDistinct14 nonzeroBindings chunks
  refine ⟨zero,bytes,masterImage,laneImage,inputs,rootBytes,pageImage,masterValue,consistent,atCells,returned,?_⟩
  intro carried cloneRow obs
  obtain ⟨handler,hyp⟩ := whole carried cloneRow obs
  have h := witness_antecedent16 pool token _ _ _ _ rent runtime runtime handler hyp
  obtain ⟨badRoot,preSame,badH,badFrame⟩ := frame_counter16 h
  exact ⟨handler,hyp,badRoot,preSame,badH,badFrame,statement10_false16 h⟩

#print axioms round15_counterexample16
end AspisRefine.BorrowFix16Witness
end
