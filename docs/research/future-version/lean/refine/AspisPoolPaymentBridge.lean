import AspisPoolVerifierPredicate
import AspisPoolPlannedPayment
import AspisPoolWithdrawalSettle
import AspisPoolWithdrawalDelta
import AspisPoolSettlementPath

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2
open aspis_statement.pool_v1.pair_forest_terminal

/-- Pool-side payment join on actual successful plan/settle calls. The
statement is the one built by the Pool's verifier-result validator. -/
theorem planned_settlement_payment {R : Type}
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (inst : processor.PoolCpiRuntimeV1 R) (runtime runtimeOut : R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (masterAccount : solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (layout : pair_forest.PairForestSpendLayoutV1)
    (rent : solana_rent.Rent)
    (p : vault.LegacyWithdrawalTransferPlanV1)
    (common : PoolV1PairForestTerminalCommonV1) (statement : PoolV1PairForestTerminalStatementV1)
    (hp : pair_forest.plan_terminal_withdrawal_v1 program accounts masterAccount inputs.master
      inputs.request layout.token_start inputs.hints false rent = .ok (.Ok (some (.Spl p))))
    (hs : pair_forest.settle_terminal_withdrawal_v1 inst runtime accounts masterAccount
      layout.token_start (some (.Spl p)) = .ok (.Ok (),runtimeOut))
    (hstatement : terminalStatement common inputs.request.public = .ok statement) :
    ∃ pub tokens infos back seeds v d vs ds,
      inputs.request.public = .Withdrawal pub ∧ statement = .Withdrawal common pub ∧
      solana_pubkey.Pubkey.new_from_array pub.destination_token_account = .ok p.destination ∧
      (∃ unit : U64, vault.value_unit_from_decimals p.decimals = .ok (.Ok unit) ∧
        p.amount.val = pub.amount.val * unit.val) ∧ 0 < p.amount.val ∧
      vault.exact_withdrawal_transfer_account_infos_v1 tokens = .ok (.Ok infos,back) ∧
      inst.invoke_signed_copy_two_v1 runtime p.instruction (Array.to_slice infos) seeds
        0#usize 2#usize = .ok (.Ok (v,d),runtimeOut) ∧
      vault.parse_legacy_token_account_v1 v.copied_data.deref = .ok (.Ok vs) ∧
      vault.parse_legacy_token_account_v1 d.copied_data.deref = .ok (.Ok ds) ∧
      vs.amount.val + p.amount.val = p.vault_before.val ∧
      ds.amount.val = p.destination_before.val + p.amount.val ∧
      vs.mint = p.mint ∧ ds.mint = p.mint ∧ vs.authority = p.authority := by
  obtain ⟨pub,unit,ht,hd,hunit,ha,hpos,hv,hdest⟩ := planned_payment_fields eqContract program accounts
    masterAccount inputs.master inputs.request layout.token_start inputs.hints rent p hp
  have hst : statement = .Withdrawal common pub := by
    rw [ht] at hstatement
    exact (Result.ok_injective hstatement).symm
  obtain ⟨_,tokens,infos,back,seeds,v,d,_,hi,hcall,hdelta⟩ :=
    settle_withdrawal_calls inst runtime runtimeOut accounts masterAccount layout.token_start p hs
  obtain ⟨vs,ds,hvs,hds,hvm,hdm,hva,hvb,hdb⟩ := exact_delta_values eqContract tokens p _ _ hdelta
  refine ⟨pub,tokens,infos,back,seeds,v,d,vs,ds,ht,hst,hd,⟨unit,hunit,ha⟩,hpos,hi,hcall,hvs,hds,?_,?_,hvm,hdm,hva⟩
  · rw [hvb]; exact hv
  · rw [hdb]; exact hdest

/-- End-to-end Pool half of the bridge: public handler success implies
VerifierAccepts on its encoded request. For every present settled SPL plan,
settlement's amount and destination are those of the very statement checked
against the verifier result. Writes are reached only after that settlement.
The verifier predicate remains abstract, pending the model-level verifier join. -/
theorem terminal_settlement_bridge {R : Type}
    (VerifierAccepts : VerifierAcceptance) (response : InvocationSemantics)
    (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation VerifierAccepts response))
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (neContract : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (runtime runtimeOut : R)
    (host hostOut : pair_forest.SolanaPairForestTerminalHostV1)
    (h : pair_forest.process_pair_forest_terminal_with_host_v1 inst
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      program accounts data slot rent runtime host = .ok (.Ok (),runtimeOut,hostOut)) :
    ∃ inputs layout marker plan feePlan created runtime1 runtime2 verified master image
      b selected metas infos sent returned common statement is_native,
      pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs) ∧
      pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent runtime =
        .ok (.Ok (layout,marker,plan,feePlan,created),runtime1) ∧
      payoutEncode inputs.request (requestPayout inputs.request) = some b ∧
      payoutDecode b = some (requestPayout inputs.request) ∧
      sent.slice.val = b.val ∧
      VerifierAccepts {program_id := selected,accounts := metas,data := sent}
        infos (some (selected,returned)) ∧
      terminalStatement common inputs.request.public = .ok statement ∧
      vault.is_native_sol_identity_v1 inputs.master.identity = .ok is_native ∧
      pair_forest.plan_terminal_withdrawal_v1 program accounts master inputs.master inputs.request
        layout.token_start inputs.hints is_native rent = .ok (.Ok plan) ∧
      pair_forest.settle_terminal_withdrawal_v1 inst runtime1 accounts master layout.token_start plan =
        .ok (.Ok (),runtime2) ∧
      nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker marker = .ok image ∧
      pair_forest.write_terminal_accounts_v1 accounts layout inputs.lane verified image created = .ok (.Ok ()) ∧
      (∀ p, plan = some (.Spl p) → ∃ pub,
        statement = .Withdrawal common pub ∧
        solana_pubkey.Pubkey.new_from_array pub.destination_token_account = .ok p.destination ∧
        (∃ unit : U64, vault.value_unit_from_decimals p.decimals = .ok (.Ok unit) ∧
          p.amount.val = pub.amount.val * unit.val) ∧
        ∃ (tokens : Slice solana_account_info.AccountInfo)
          (vs ds : Slice U8 × vault.LegacyTokenAccountV1),
          vault.parse_legacy_token_account_v1 vs.1 = .ok (.Ok vs.2) ∧
          vault.parse_legacy_token_account_v1 ds.1 = .ok (.Ok ds.2) ∧
          vs.2.amount.val + p.amount.val = p.vault_before.val ∧
          ds.2.amount.val = p.destination_before.val + p.amount.val ∧
          vault.validate_exact_withdrawal_delta_v1 tokens p vs.1 ds.1 = .ok (.Ok ())) := by
  obtain ⟨inputs,layout,marker,plan,feePlan,created,runtime1,runtime2,host1,verified,master,image,
      hload,hprepare,hverify,hmaster,hsettle,himage,hwrite⟩ :=
    terminal_handler_calls inst _ program accounts data slot rent runtime runtimeOut host hostOut h
  obtain ⟨b,selected,metas,infos,sent,returned,common,statement,he,hd,hbytes,haccept,hstatement,_⟩ :=
    terminal_verifier_accepts VerifierAccepts response boundary eqContract neContract program accounts
      inputs layout slot host host1 verified hverify
  obtain ⟨master',is_native,hm',hnat,hplan⟩ := prepare_terminal_plan inst program accounts inputs rent runtime runtime1
    layout marker plan feePlan created hprepare
  have hme : master' = master := Result.ok_injective (hm'.symm.trans hmaster)
  subst master'
  refine ⟨inputs,layout,marker,plan,feePlan,created,runtime1,runtime2,verified,master,image,
    b,selected,metas,infos,sent,returned,common,statement,is_native,hload,hprepare,he,hd,hbytes,haccept,
    hstatement,hnat,hplan,hsettle,himage,hwrite,?_⟩
  intro p hp
  rw [hp] at hplan hsettle
  have hnf := terminal_plan_not_native_of_spl _ _ _ _ _ _ _ _ _ _ hplan
  subst hnf
  obtain ⟨pub,tokens,ti,back,seeds,v,d,vs,ds,ht,hst,hpd,hpa,hpos,hi,hc,hvs,hds,hv,hd,_,_,_⟩ :=
    planned_settlement_payment eqContract inst runtime1 runtime2 program accounts master inputs layout rent p
      common statement hplan hsettle hstatement
  obtain ⟨_,tokens',_,_,_,_,_,_,_,_,hdelta⟩ :=
    settle_withdrawal_calls inst runtime1 runtime2 accounts master layout.token_start p hsettle
  -- The source call has a unique range, so use its own delta/copy witnesses.
  obtain ⟨vs',ds',hvs',hds',_,_,_,hvb',hdb'⟩ := exact_delta_values eqContract tokens' p _ _ hdelta
  obtain ⟨_,_,_,_,_,_,_,hpre,hpost⟩ := planned_payment_fields eqContract program accounts master inputs.master
    inputs.request layout.token_start inputs.hints rent p hplan
  refine ⟨pub,hst,hpd,hpa,tokens',(_,vs'),(_,ds'),hvs',hds',?_,?_,hdelta⟩
  · rw [hvb']; exact hpre
  · rw [hdb']; exact hpost

#print axioms planned_settlement_payment
#print axioms terminal_settlement_bridge
end AspisRefine.Pool
