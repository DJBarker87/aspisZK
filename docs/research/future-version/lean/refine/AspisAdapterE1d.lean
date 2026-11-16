import AspisAdapterAuthenticationSource
import AspisAdapterDeploymentEntry

namespace AspisRefine.Adapter
open Aeneas Aeneas.Std AspisX1
open AspisRefine.Relation
open aspis_statement.pool_v1.pair_forest_terminal
open aspis_statement.pool_v1.pair_forest_accounts

/-- The common data used by reconstruction is the authenticated common data. -/
theorem reconstructed_common (request : PoolV1PairForestTerminalRequestV1)
    (a : r1_pool_adapter.AuthenticatedAsq8Accounts)
    (candidate : aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1)
    (s : PoolV1PairForestTerminalStatementV1)
    (h : r1_pool_adapter.reconstruct_asq8_statement request a candidate = .ok (.Ok s)) :
    PoolV1PairForestTerminalStatementV1.common s = .ok (authenticatedCommon a candidate) := by
  rw [reconstruct_asq8_statement_success request a candidate s h]
  cases hp : request.public <;> simp [reconstructedStatement, hp, PoolV1PairForestTerminalStatementV1.common]

/-- e1d at the owned entry: the very public value passed to verify_unobserved
names the decoded, authenticated master pool and its deployment domain. -/
theorem stage2_owned_e1d (program : solana_pubkey.Pubkey)
    (accounts : Slice r1_pool_adapter.owned.OwnedAccount) (data : Slice U8)
    (slot : core.result.Result U64 solana_program_error.ProgramError)
    (bytes : Array U8 792#usize)
    (h : r1_pool_adapter.owned.stage2_owned program accounts data slot = .ok (.Ok bytes)) :
    ∃ v pub proofData proofSlice ma masterBytes master,
      r1_pool_adapter.owned.validate_asq8 program accounts data slot = .ok (.Ok v) ∧
      PoolV1PairForestTerminalStatementV1.semantic_public v.statement = .ok pub ∧
      aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
        SolanaDigest.Insts.Aspis_coreDigestDigest32 pub proofSlice () = .ok (.Ok ()) ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
        proofData {start := 688#usize, «end» := 56503#usize} = .ok proofSlice ∧
      Slice.index_usize accounts 1#usize = .ok ma ∧
      r1_pool_adapter.owned.OwnedAccount.data ma = .ok (.Ok masterBytes) ∧
      decode_pool_v1_pair_forest_master_v1 masterBytes = .ok (.Ok master) ∧
      solana_pubkey.Pubkey.to_bytes ma.key = .ok (semanticPayout pub).pool ∧
      master.identity.pool = (semanticPayout pub).pool ∧
      (semanticPayout pub).deployment = master.identity.deployment_domain := by
  obtain ⟨v,pub,proofData,proofSlice,hv,hpub,hs,hverify,_⟩ :=
    stage2_owned_success program accounts data slot bytes h
  obtain ⟨v',hv',hchecked⟩ := stage2_owned_checked_statement program accounts data slot bytes h
  have he : v' = v := core.result.Result.Ok.inj (ok_outputs_eq _ _ _ hv' hv)
  subst v'
  obtain ⟨request,a,pool,lane,current,candidate,_,_,_,ha,hr⟩ :=
    validated_authentication program accounts data slot v hv
  obtain ⟨c,hcommon,hpool,hdeployment⟩ := statement_deployment_checked v.statement hchecked
  have hc : c = authenticatedCommon a candidate :=
    ok_outputs_eq _ _ _ hcommon (reconstructed_common request a candidate v.statement hr)
  subst c
  have hp := semantic_public_payout_success v.statement pub hpub
  have hpPool : (semanticPayout pub).pool = a.master_account := by
    rw [hp]
    exact hpool
  have hpDep : (semanticPayout pub).deployment = a.live_snapshot.deployment_domain := by
    rw [hp]
    exact hdeployment
  obtain ⟨ma,ca,la,ra,ea,mb,cb,lb,hma,_,_,_,_,hmd,hmb,_,_,_,_,_,hbytes,hdep,_,hmp,_,_,_⟩ :=
    authenticate_source program pool accounts lane current a ha
  exact ⟨v,pub,proofData,proofSlice,ma,mb,a.master,hv,hpub,hverify,hs,hma,hmd,
    decode_master_box_success mb a.master hmb,
    hpPool ▸ hbytes, hmp.trans hpPool.symm, hpDep.trans hdep⟩

#print axioms reconstructed_common
#print axioms stage2_owned_e1d
end AspisRefine.Adapter
