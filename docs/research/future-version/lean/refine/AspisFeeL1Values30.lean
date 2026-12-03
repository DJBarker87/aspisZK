import AspisFeeL1Source30


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.FeeL1
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix20
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22 AspisRefine.BorrowFix24 AspisRefine.Fee27 AspisRefine.Fee28
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

variable {pool token : solana_pubkey.Pubkey} {a : Fin 19 → solana_account_info.AccountInfo}
  {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
  {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}

/-- Every snapshot of the fee withdrawal is extracted from the same successful handler run. -/
theorem source19
    (h : FeeAntecedent19 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24) :
    ∃ inputs header marker plan fplan verified dispatch append pub masterBytes destination raw,
      SourceSites19 pool a data slot rent runtime runtimeOut inputs header marker plan fplan verified dispatch append ∧
      inputs.request.public = .Withdrawal pub ∧
      solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes ∧
      vault.plan_legacy_withdrawal_transfer_from_identity_v1 pool (a 0).key inputs.master.identity
        (Token18 (V19 a)) destination pub.amount
        (some ⟨inputs.hints.vault_authority,inputs.hints.vault_token_account⟩) = .ok (.Ok plan) ∧
      pair_forest.plan_terminal_fee_v1 pool (Entry19 a) (a 0) inputs.master inputs.request 11#usize
        inputs.hints true false rent = .ok (.Ok (.Spl raw)) ∧
      FeeAdjusted27 (some plan) raw (some fplan) ∧
      pair_forest.write_terminal_accounts_v1 (Entry19 a) (Layout19 header) inputs.lane verified
        marker.encoded_marker none = .ok (.Ok ()) ∧
      pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1
        pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1
        dispatch (a 10) (a 0) (a 1) (a 2) (Registry18 (V19 a)) (a 9) (VerifierCheckpoint18 (V19 a)) () =
          .ok (.Ok verified.authenticated,()) := by
  rcases h with ⟨fixed,dataEq,tag,different,verifierPool,verifierToken,unique,laneOwner,pageOwner,markerOwner,
    samePage,markerZero,nonnative,carried,entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,
    reached,height,topSdk,accepted,topOne,allSuccess,handler⟩
  obtain ⟨inputs,layout,marker,withdrawal,feePlan,created,runtime1,runtime2,verified,loaded,prepared,verifiedOk,
    settled,feeSettled,writes⟩ := handler_stages27 pool a data slot rent runtime runtimeOut handler
  obtain ⟨is_native,hnat,layoutOk⟩ := prepare_layout24F pool a inputs layout marker withdrawal feePlan created rent runtime runtime1 prepared
  have counter := (loaded_counter24F pool a data inputs cells root carried entryData loaded).trans samePage.2.1
  have flag := AspisRefine.TagFlag26.load_tag_withdrawal26 pool (V19 a) data inputs tag
    (by rw [← load_reduce19]; exact loaded)
  obtain ⟨header,layoutEq,hasFee,natEq,_⟩ := layout_same_page_fee27 pool a inputs.lane inputs.withdrawal inputs.has_fee is_native flag
    inputs.hints layout n counter samePage.2.2.1 samePage.2.2.2.1 samePage.2.2.2.2 thenRow layoutOk
  subst layout; subst natEq
  obtain ⟨preparation,createdEq,masterBytes,raw,wOpt,fOpt,hwOpt,hfOpt,keyBytes,plannedW,plannedF,adj⟩ :=
    prepare_fee27 pool a inputs header marker withdrawal feePlan created rent runtime runtime1 fixed.1 markerOwner
      hasFee hnat layoutOk prepared
  subst created
  obtain ⟨pub,publicEq⟩ := loaded_withdrawal24F pool a data inputs flag loaded
  obtain ⟨plan,destination,planEq,_,identityPlan⟩ := terminal_plan24F pool a inputs pub rent withdrawal publicEq plannedW
  rw [planEq] at hwOpt
  subst planEq
  cases wOpt with
  | none => simp at hwOpt
  | some w0 =>
    simp only [Option.map_some,Option.some.injEq,pair_forest.TerminalWithdrawalPlanV1.Spl.injEq] at hwOpt
    subst hwOpt
    obtain ⟨v,v1,hv,hv1,hf⟩ := adj
    subst hf
    simp only [Option.map_some] at hfOpt
    subst hfOpt
    have runtimeEq : runtime1 = runtime := Subsingleton.elim _ _
    subst runtimeEq
    have runtime2Eq : runtime2 = runtime1 := Subsingleton.elim _ _
    subst runtime2Eq
    rw [flag] at feeSettled plannedF
    obtain ⟨dispatch,dispatchOk,invoked⟩ := verify_dispatch24F pool a inputs header slot verified verifiedOk
    obtain ⟨append,appended⟩ := write_append24F a inputs header marker verified writes
    exact ⟨inputs,header,marker,plan,{raw with vault_before := v, vault_after := v1},verified,dispatch,append,pub,
      masterBytes,destination,raw,⟨loaded,prepared,preparation,dispatchOk,verifiedOk,settled,feeSettled,appended⟩,
      publicEq,keyBytes,identityPlan,plannedF,⟨v,v1,hv,hv1,rfl⟩,writes,invoked⟩

#print axioms source19

end AspisRefine.FeeL1
end
