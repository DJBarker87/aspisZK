import AspisWithdrawProjection24
import AspisWithdrawSignedCall24
import AspisWithdrawLayer1Statement22
import AspisDepositVault16

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix24
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix20
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
variable {pool token : solana_pubkey.Pubkey} {a : Fin 17 → solana_account_info.AccountInfo}
  {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
  {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}

theorem signed_instruction24
    (h : WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24) :
    SourceProjection24 pool a data slot rent runtime runtimeOut
      (fun _ plan _ masterBytes => ∃ vaultCopy destinationCopy,
        account_write.invoke_signed_copy_two_v1 plan.instruction (Settlement18 a)
          (SignedSeeds18 masterBytes plan.authority_bump) 0#usize 2#usize = .ok (.Ok (vaultCopy,destinationCopy))) := by
  obtain ⟨inputs,header,marker,plan,verified,dispatch,append,pub,masterBytes,
    source,publicEq,values,keyBytes,authorityCreate,vaultCreate⟩ := source_values24 h thenRow
  rcases h with ⟨fixed,dataEq,tag,different,verifierPool,verifierToken,unique,laneOwner,pageOwner,markerOwner,
    samePage,markerZero,nonnative,carried,entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,
    reached,height,topSdk,accepted,topOne,allSuccess,handler⟩

  exact ⟨inputs,header,marker,plan,verified,dispatch,append,pub,masterBytes,source,publicEq,keyBytes,
    signed_call_at_source24 pool a plan runtime runtimeOut masterBytes fixed unique clones keyBytes source.2.2.2.2.2.1⟩

#print axioms signed_instruction24
end AspisRefine.BorrowFix24
end
