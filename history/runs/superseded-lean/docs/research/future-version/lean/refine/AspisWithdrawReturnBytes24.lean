import AspisWithdrawCallProjection24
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

theorem return_bytes24
    (h : WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24) :
    CallProjection24 pool a data slot rent runtime runtimeOut (fun dispatch auth => ∃ reported returnedBytes, account_write.invoke_for_return_data_v1 (VerifierInstruction18 a dispatch) (VerifierInfos18 a) = .ok (.Ok (some (reported,returnedBytes))) ∧
      alloc.vec.Vec.into_boxed_slice alloc.alloc.Global returnedBytes = .ok auth.exact_bytes ∧
      aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_result_v1 returnedBytes.deref = .ok (.Ok auth.value)) := by
  obtain ⟨inputs,header,marker,plan,verified,dispatch,append,pub,masterBytes,destination,
    source,publicEq,keyBytes,identityPlan,writes,invoked⟩ := source24 h thenRow
  rcases h with ⟨fixed,dataEq,tag,different,verifierPool,verifierToken,unique,laneOwner,pageOwner,markerOwner,
    samePage,markerZero,nonnative,carried,entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,
    reached,height,topSdk,accepted,topOne,allSuccess,handler⟩

  obtain ⟨reported,returnedBytes,selected,reportedEq,callOk,allocated,decoded⟩ :=
    verifier_return24 a dispatch verified.authenticated fixed clones invoked
  exact ⟨inputs,header,marker,plan,verified,dispatch,append,source,⟨reported,returnedBytes,callOk,allocated,decoded⟩⟩

#print axioms return_bytes24
end AspisRefine.BorrowFix24
end
