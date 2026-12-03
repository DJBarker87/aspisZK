import AspisWithdrawSourceDispatch24
import AspisWithdrawTokenFields24
import AspisDepositVault16
import AspisWithdrawTagFlag26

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

theorem terminal_plan24 (pool : solana_pubkey.Pubkey)
    (a : Fin 18 → solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (rent : solana_rent.Rent)
    (withdrawal : Option pair_forest.TerminalWithdrawalPlanV1)
    (publicEq : inputs.request.public = .Withdrawal pub)
    (success : pair_forest.plan_terminal_withdrawal_v1 pool (Entry18 a) (a 0) inputs.master inputs.request
      11#usize inputs.hints false rent = .ok (.Ok withdrawal)) :
    ∃ (plan : vault.LegacyWithdrawalTransferPlanV1) (destination : solana_pubkey.Pubkey),
    withdrawal = some (.Spl plan) ∧
    solana_pubkey.Pubkey.new_from_array pub.destination_token_account = .ok destination ∧
    vault.plan_legacy_withdrawal_transfer_from_identity_v1 pool (a 0).key inputs.master.identity
      (Token18 a) destination pub.amount
      (some ⟨inputs.hints.vault_authority,inputs.hints.vault_token_account⟩) = .ok (.Ok plan) := by
  have end16 : Usize.wrapping_add (11#usize) (5#usize) = 16#usize := usize_add_eq _ _ _ (by decide)
  have at4 : Slice.index_usize (Token18 a) 4#usize = .ok (a 15) := by simp [Token18,Slice.index_usize]
  unfold pair_forest.plan_terminal_withdrawal_v1 at success
  simp only [Bool.false_eq_true,ite_false,publicEq,end16,token_suffix21,at4,pair_forest.PoolV1PairForestTerminalBumpHintsV1.vault,lift,bind_ok] at success
  accepted_steps24 success
  all_goals
    have same := core.result.Result.Ok.inj (Result.ok_injective success)
    exact ⟨_,_,same.symm,by assumption,by assumption⟩

theorem write_append24 (a : Fin 18 → solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (header : history.RootPageHeaderV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1) (verified : pair_forest.TerminalVerifiedV1)
    (success : pair_forest.write_terminal_accounts_v1 (Entry18 a) (Layout18 header) inputs.lane verified marker.encoded_marker none = .ok (.Ok ())) :
    ∃ append, history.root_page_append_one_v1 header verified.authenticated.value.verified_afterstate.next_root = .ok append := by
  have at2 : Slice.index_usize (Entry18 a) 2#usize = .ok (a 2) := by simp [Entry18,Slice.index_usize]
  unfold pair_forest.write_terminal_accounts_v1 pair_forest.terminal_page_write_v1 at success
  simp only [Layout18,at2,pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value,bind_ok] at success
  accepted_steps24 success
  all_goals exact ⟨_,by assumption⟩
variable {pool token : solana_pubkey.Pubkey} {a : Fin 18 → solana_account_info.AccountInfo}
  {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
  {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}

/-- Every snapshot is extracted from the same successful handler. The only
additional premise is the explicit std value row for the checkpoint selector. -/
theorem source24
    (h : WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24) :
    ∃ inputs header marker plan verified dispatch append pub masterBytes destination,
      SourceSites18 pool a data slot rent runtime runtimeOut inputs header marker plan verified dispatch append ∧
      inputs.request.public = .Withdrawal pub ∧
      solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes ∧
      vault.plan_legacy_withdrawal_transfer_from_identity_v1 pool (a 0).key inputs.master.identity
        (Token18 a) destination pub.amount
        (some ⟨inputs.hints.vault_authority,inputs.hints.vault_token_account⟩) = .ok (.Ok plan) ∧
      pair_forest.write_terminal_accounts_v1 (Entry18 a) (Layout18 header) inputs.lane verified marker.encoded_marker none = .ok (.Ok ()) ∧
      pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1
        pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1
        dispatch (a 10) (a 0) (a 1) (a 2) (Registry18 a) (a 9) (VerifierCheckpoint18 a) () =
          .ok (.Ok verified.authenticated,()) := by
  rcases h with ⟨fixed,dataEq,tag,different,verifierPool,verifierToken,unique,laneOwner,pageOwner,markerOwner,
    samePage,markerZero,nonnative,carried,entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,
    reached,height,topSdk,accepted,topOne,allSuccess,handler⟩
  obtain ⟨inputs,layout,marker,withdrawal,feePlan,created,runtime1,runtime2,verified,loaded,prepared,verifiedOk,settled,feeSettled,writes⟩ :=
    handler_stages24 pool a data slot rent runtime runtimeOut handler
  obtain ⟨is_native,hnat,layoutOk⟩ := prepare_layout24 pool a inputs layout marker withdrawal feePlan created rent runtime runtime1 prepared
  have counter := (loaded_counter24 pool a data inputs cells root carried entryData loaded).trans samePage.2.1
  obtain ⟨header,layoutEq,noFee,natEq,_⟩ := layout_same_page24 pool a inputs.lane inputs.withdrawal inputs.has_fee is_native (AspisRefine.TagFlag26.load_tag_withdrawal26 pool a data inputs tag loaded) inputs.hints layout n counter
    samePage.2.2.1 samePage.2.2.2.1 samePage.2.2.2.2 thenRow layoutOk
  subst layout; subst natEq
  obtain ⟨preparation,createdEq,feeNone,masterBytes,keyBytes,planned⟩ :=
    prepare_selected24 pool a inputs header marker withdrawal feePlan created rent runtime runtime1 fixed.1 markerOwner noFee hnat layoutOk prepared
  subst created
  subst feeNone
  have runtimeOutEq : runtime2 = runtimeOut := feeSettled
  subst runtimeOutEq
  have flag := AspisRefine.TagFlag26.load_tag_withdrawal26 pool a data inputs tag loaded
  obtain ⟨pub,publicEq⟩ := loaded_withdrawal24 pool a data inputs flag loaded
  obtain ⟨plan,destination,planEq,_,identityPlan⟩ := terminal_plan24 pool a inputs pub rent withdrawal publicEq planned
  subst withdrawal
  have runtimeEq : runtime1 = runtime := Subsingleton.elim _ _
  subst runtime1
  obtain ⟨dispatch,dispatchOk,invoked⟩ := verify_dispatch24 pool a inputs header slot verified verifiedOk
  obtain ⟨append,appended⟩ := write_append24 a inputs header marker verified writes
  exact ⟨inputs,header,marker,plan,verified,dispatch,append,pub,masterBytes,destination,
    ⟨loaded,prepared,preparation,dispatchOk,verifiedOk,settled,appended⟩,publicEq,keyBytes,identityPlan,writes,invoked⟩

#print axioms terminal_plan24
#print axioms write_append24
#print axioms source24
end AspisRefine.BorrowFix24
end
