import AspisWithdrawProjection24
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

theorem authority_pda24
    (h : WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24) :
    SourceProjection24 pool a data slot rent runtime runtimeOut (fun _ plan _ masterBytes => solana_pubkey.Pubkey.create_program_address
      (AuthoritySeeds18 masterBytes plan.authority_bump) pool = .ok (.Ok (a 14).key)) := by
  obtain ⟨inputs,header,marker,plan,verified,dispatch,append,pub,masterBytes,
    source,publicEq,values,keyBytes,authorityCreate,vaultCreate⟩ := source_values24 h thenRow
  rcases values with ⟨program,vaultEq,mint,destination,authority,amount,positive,built,operation⟩
  exact ⟨inputs,header,marker,plan,verified,dispatch,append,pub,masterBytes,source,publicEq,keyBytes,authorityCreate⟩

#print axioms authority_pda24
end AspisRefine.BorrowFix24
end
