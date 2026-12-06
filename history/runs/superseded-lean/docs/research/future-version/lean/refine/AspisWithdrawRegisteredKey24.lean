import AspisWithdrawRegistry24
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
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix20
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem registry_at_source24 (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (inputs : pair_forest.TerminalInputsV1) (header : history.RootPageHeaderV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1) (plan : vault.LegacyWithdrawalTransferPlanV1)
    (verified : pair_forest.TerminalVerifiedV1) (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (append : history.RootPageAppendOneV1)
    (mode : LegacyRegistryMode24 pool a data)
    (source : SourceSites18 pool a data slot rent runtime runtimeOut inputs header marker plan verified dispatch append) :
    ∃ (entry : EntryValue21) (entryImage : Slice U8) (guard : Guard14) (release : Release14),
      solana_account_info.AccountInfo.try_borrow_data (a 8) = .ok (.Ok guard,release) ∧
      core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok entryImage ∧
      aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v1 entryImage = .ok (.Ok entry) ∧
      solana_pubkey.Pubkey.to_bytes dispatch.selected_verifier = .ok entry.verifier_program := by
  obtain ⟨selection,authenticated,checked,keyBytes⟩ := dispatch_authentication24 pool a inputs slot dispatch source.2.2.2.1
  obtain ⟨entry,entryImage,guard,release,borrowed,dereferenced,decoded,bytesEq⟩ :=
    legacy_registry_entry24 (a 0).key a inputs.master.verifier_policy selection slot authenticated (mode inputs source.1) checked
  exact ⟨entry,entryImage,guard,release,borrowed,dereferenced,decoded,by rw [bytesEq]; exact keyBytes⟩

variable {pool token : solana_pubkey.Pubkey} {a : Fin 17 → solana_account_info.AccountInfo}
  {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
  {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}

theorem registered_key24
    (h : WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24)
    (mode : LegacyRegistryMode24 pool a data) :
    CallProjection24 pool a data slot rent runtime runtimeOut (fun dispatch _ =>
      dispatch.selected_verifier = (a 9).key ∧
      ∃ (entry : EntryValue21) (entryImage : Slice U8) (guard : Guard14) (release : Release14),
      solana_account_info.AccountInfo.try_borrow_data (a 8) = .ok (.Ok guard,release) ∧
      core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok entryImage ∧
      aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v1 entryImage = .ok (.Ok entry) ∧
      solana_pubkey.Pubkey.to_bytes dispatch.selected_verifier = .ok entry.verifier_program) := by
  obtain ⟨inputs,header,marker,plan,verified,dispatch,append,pub,masterBytes,destination,
    source,publicEq,keyBytes,identityPlan,writes,invoked⟩ := source24 h thenRow
  rcases h with ⟨fixed,dataEq,tag,different,verifierPool,verifierToken,unique,laneOwner,pageOwner,markerOwner,
    samePage,markerZero,nonnative,carried,entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,
    reached,height,topSdk,accepted,topOne,allSuccess,handler⟩

  obtain ⟨reported,returnedBytes,selected,reportedEq,callOk,allocated,decoded⟩ :=
    verifier_return24 a dispatch verified.authenticated fixed clones invoked
  exact ⟨inputs,header,marker,plan,verified,dispatch,append,source,selected,
    registry_at_source24 (mode := mode) (source := source)⟩

#print axioms registry_at_source24
#print axioms registered_key24
end AspisRefine.BorrowFix24
end
