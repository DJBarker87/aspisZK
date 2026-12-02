import AspisWithdrawSource24
import AspisWithdrawAddresses24
import AspisWithdrawWire24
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

def TokenValues24 (token : solana_pubkey.Pubkey) (a : Fin 18 → solana_account_info.AccountInfo)
    (pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (plan : vault.LegacyWithdrawalTransferPlanV1) : Prop :=
  plan.instruction.program_id = token ∧ plan.vault = (a 12).key ∧ plan.mint = (a 11).key ∧
  plan.destination = (a 13).key ∧ plan.authority = (a 14).key ∧ (∃ unit : U64, vault.value_unit_from_decimals plan.decimals = .ok (.Ok unit) ∧ plan.amount.val = pub.amount.val * unit.val) ∧
  0 < plan.amount.val ∧
  TransferChecked10 token (a 12).key (a 11).key (a 13).key (a 14).key plan.amount plan.decimals = .ok plan.instruction ∧
  instructionOp3 (plan.instruction,[]) = some (.transfer (a 12).key (a 13).key plan.amount.val)

variable {pool token : solana_pubkey.Pubkey} {a : Fin 18 → solana_account_info.AccountInfo}
  {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
  {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}

theorem source_values24
    (h : WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24) :
    ∃ inputs header marker plan verified dispatch append pub masterBytes,
      SourceSites18 pool a data slot rent runtime runtimeOut inputs header marker plan verified dispatch append ∧
      inputs.request.public = .Withdrawal pub ∧ TokenValues24 token a pub plan ∧
      solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes ∧
      solana_pubkey.Pubkey.create_program_address (AuthoritySeeds18 masterBytes plan.authority_bump) pool = .ok (.Ok (a 14).key) ∧
      solana_pubkey.Pubkey.create_program_address (VaultSeeds18 masterBytes inputs.hints.vault_token_account) pool = .ok (.Ok (a 12).key) := by
  obtain ⟨inputs,header,marker,plan,verified,dispatch,append,pub,masterBytes,destination,
    source,publicEq,keyBytes,identityPlan,_⟩ := source24 h thenRow
  rcases h with ⟨fixed,dataEq,tag,different,verifierPool,verifierToken,unique,laneOwner,pageOwner,markerOwner,
    samePage,markerZero,nonnative,carried,entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,
    reached,height,topSdk,accepted,topOne,allSuccess,handler⟩

  obtain ⟨vaultAmount,destinationAmount,decimals,bump,checked,positive,empty,expected,authOk,vaultOk⟩ :=
    identity_checked24 pool a inputs.master.identity destination pub.amount
      ⟨inputs.hints.vault_authority,inputs.hints.vault_token_account⟩ plan fixed unique identityPlan
  obtain ⟨program,vaultEq,mint,dest,auth,amount,bumpEq,built⟩ :=
    checked_fields24 token _ _ _ _ pub.amount vaultAmount destinationAmount decimals bump plan fixed tokenId checked
  have authorityCreate := authority_source24 pool a _ empty expected bump fixed masterBytes keyBytes authOk
  rw [←bumpEq] at authorityCreate
  have vaultCreate := vault_source24 pool a _ fixed masterBytes keyBytes vaultOk
  refine ⟨inputs,header,marker,plan,verified,dispatch,append,pub,masterBytes,source,publicEq,
    ⟨program,vaultEq,mint,dest,auth,amount,?_,built,transfer_operation24 _ _ _ _ _ _ _ _ [] built⟩,
    keyBytes,authorityCreate,vaultCreate⟩
  obtain ⟨unit,hunit,hval⟩ := amount
  rw [hval]; exact Nat.mul_pos positive (value_unit_pos _ _ hunit)

#print axioms source_values24
end AspisRefine.BorrowFix24
end
