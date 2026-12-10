import E2ELaneCodecBridge
import E2ETerminalAppendRun
import E2EForwardAdapter

set_option autoImplicit false
noncomputable section
namespace AspisE2E.AppendDischarge
open Aeneas Aeneas.Std AspisX1 AspisRefine.Adapter AspisRefine.Pool
open aspis_statement.pool_v1.pair_forest_accounts
open aspis_statement.pool_v1.pair_forest_terminal

/-- `validate_asq8_success` together with the equation of the `authenticate_asq8_accounts` call it made. -/
theorem validate_asq8_success_auth (program : solana_pubkey.Pubkey)
    (accounts : Slice r1_pool_adapter.owned.OwnedAccount) (data : Slice U8)
    (current_slot : core.result.Result U64 solana_program_error.ProgramError)
    (v : r1_pool_adapter.ValidatedAsqa)
    (h : r1_pool_adapter.owned.validate_asq8 program accounts data current_slot = .ok (.Ok v)) :
    ∃ request auth scanned proofData,
      decode_pool_v1_pair_forest_terminal_request_v1 data = .ok (.Ok request) ∧
      r1_pool_adapter.scan_proof_buffer proofData = .ok (.Ok scanned) ∧
      r1_pool_adapter.reconstruct_asq8_statement request auth scanned.candidate_afterstate = .ok (.Ok v.statement) ∧
      v.proof_length = scanned.proof_length ∧
      ∃ (pool : solana_pubkey.Pubkey) (ol : U8) (sl : U64),
        r1_pool_adapter.owned.authenticate_asq8_accounts program accounts pool ol sl = .ok (.Ok auth) := by
  unfold r1_pool_adapter.owned.validate_asq8 at h
  obtain ⟨size,_,h⟩ := bind_ok_inv _ _ _ h
  split at h
  · have he := Result.ok_injective h; cases he
  · obtain ⟨decoded,hd,h⟩ := bind_ok_inv _ _ _ h
    cases decoded with
    | Err e => simp [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,r1_pool_adapter.owned.validate_asq8.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError.call_once] at h
    | Ok request =>
      simp only [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
      obtain ⟨neProfile,_,h⟩ := bind_ok_inv _ _ _ h
      split at h
      · have he := Result.ok_injective h; cases he
      · obtain ⟨neRelease,_,h⟩ := bind_ok_inv _ _ _ h
        split at h
        · have he := Result.ok_injective h; cases he
        · obtain ⟨poolId,_,h⟩ := bind_ok_inv _ _ _ h
          obtain ⟨nePool,_,h⟩ := bind_ok_inv _ _ _ h
          split at h
          · have he := Result.ok_injective h; cases he
          · obtain ⟨poolProgram,_,h⟩ := bind_ok_inv _ _ _ h
            obtain ⟨nullifier,_,h⟩ := bind_ok_inv _ _ _ h
            obtain ⟨laneResult,_,h⟩ := bind_ok_inv _ _ _ h
            cases laneResult with
            | Err e => simp [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,r1_pool_adapter.owned.validate_asq8.closure_1.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestAccountErrorV1ProgramError.call_once] at h
            | Ok lane =>
              simp only [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
              cases current_slot with
              | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
              | Ok slot =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
                obtain ⟨authResult,hauthEq,h⟩ := bind_ok_inv _ _ _ h
                cases authResult with
                | Err e => simp [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
                | Ok auth =>
                  simp only [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
                  split at h
                  · have he := Result.ok_injective h; cases he
                  · obtain ⟨account,_,h⟩ := bind_ok_inv _ _ _ h
                    obtain ⟨proofResult,_,h⟩ := bind_ok_inv _ _ _ h
                    cases proofResult with
                    | Err e => simp [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
                    | Ok proofData =>
                      simp only [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
                      obtain ⟨scan,hscan,h⟩ := bind_ok_inv _ _ _ h
                      cases scan with
                      | Err e => simp [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
                      | Ok scanned =>
                        simp only [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
                        obtain ⟨reconstructed,hr,h⟩ := bind_ok_inv _ _ _ h
                        cases reconstructed with
                        | Err e => simp [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
                        | Ok statement =>
                          simp only [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
                          have hout := core.result.Result.Ok.inj (Result.ok_injective h)
                          cases hout
                          exact ⟨request,auth,scanned,proofData,hd,hscan,hr,rfl,_,_,_,hauthEq⟩



open AspisBlitzRustConv AspisBlitzRustConvW5 AspisE2E.TerminalAppendRun AspisRefine.Payment AspisRefine.Stage2 AspisRefine.Semantic
open AspisR1 SpendRelation AspisE2E.Custody AspisE2E.Verifier AspisE2E.CheckpointRoots AspisE2E.MerkleForest AspisE2E.ForestBase AspisE2E.LeafTreeCore
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3 OraclePortStoredExperimentC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisE2E.TerminalAppend AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.Payment.Codecs

attribute [local instance] Classical.propDecidable

theorem runContext19_verifier_append_ext
    (D : LiteralByteProtocol.Decoder)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (dc : DataCells) (lc : LamportCells)
    (run : PaymentRun19) (c : EntryContext) (input : Input)
    (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact) (w : Wspend)
    (hrc : RunContext19 dc lc run c)
    (H : Bytes → AspisV8R19.SourceDuplexStep.State) (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (himg : EntryImage c input)
    (hd : SemanticPublicWire.parsePublic input.statement.pubBytes = some decoded)
    (hr : Rspend decoded w) :
    ∃ (req_v : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
      (auth : AspisX1.r1_pool_adapter.AuthenticatedAsq8Accounts)
      (scanned : AspisX1.r1_pool_adapter.ScannedAsqaProof)
      (st : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalStatementV1),
      AspisX1.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1 c.data =
        .ok (.Ok req_v) ∧
      AppendOK ⟨auth.live_snapshot.next_pair_index.val, zeroDigest, frontierAt auth.live_snapshot.frontier⟩
        (pairOfX1 req_v)
        scanned.candidate_afterstate.next_pair_index.val scanned.candidate_afterstate.next_root
        scanned.candidate_afterstate.next_frontier ∧
      (∃ (pl : solana_pubkey.Pubkey) (ol : U8) (sl : U64),
        AspisX1.r1_pool_adapter.owned.authenticate_asq8_accounts c.program_id c.accounts pl ol sl =
          .ok (.Ok auth)) ∧
      (∀ bytesC : Array U8 792#usize,
        AspisX1.r1_pool_adapter.owned.stage2_owned c.program_id c.accounts c.data c.current_slot =
          .ok (.Ok bytesC) →
        AspisX1.aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_result_v1
          (AspisRefine.Adapter.statementResult st) = .ok (.Ok bytesC)) ∧
      (AspisRefine.Adapter.statementResult st).verified_afterstate = scanned.candidate_afterstate := by
  have hverdict := runContext19_rustVerdict_true D ContractAny ContractReserve dc lc run c hrc H runtime
  unfold rustVerdict at hverdict
  obtain ⟨input', hRA⟩ := of_decide_eq_true hverdict
  have hAB : AppendBinding decoded := hr.2.2.2.2.2
  obtain ⟨_, _, _, _, ix, infos, returned, owned, current, bytes, _,
    _, _, _, _, hacc, howned, _, hceq⟩ := hrc
  subst hceq
  obtain ⟨owned', current', bytesCR, _, req_v, validated, pub_v, _, _, howned', hstageCR, _, _, hdec_v, hval_v, hpub_v, _, _, _, hencR, _, _⟩ :=
    concrete_result dc lc ix infos returned hacc
  have hop : (owned', current') = (owned, current) :=
    Result.ok_injective (howned'.symm.trans howned)
  cases hop
  obtain ⟨req_v', auth, scanned, _, hdec_v', _, hrecon, _, pl, ol, sl, hauthEq⟩ :=
    validate_asq8_success_auth ix.program_id owned ix.data.slice current validated hval_v
  have hreq_eq : req_v' = req_v :=
    core.result.Result.Ok.inj (Result.ok_injective (hdec_v'.symm.trans hdec_v))
  subst hreq_eq
  refine ⟨req_v', auth, scanned, validated.statement, hdec_v, ?_, ⟨pl, ol, sl, hauthEq⟩, ?_, ?_⟩
  rotate_left
  · intro bytesC hs
    have hb : bytesC = bytesCR := core.result.Result.Ok.inj (Result.ok_injective (hs.symm.trans hstageCR))
    subst hb
    exact hencR
  · have hstmt_eq' :=
      AspisRefine.Adapter.reconstruct_asq8_statement_success req_v' auth scanned.candidate_afterstate
        validated.statement hrecon
    unfold AspisRefine.Adapter.reconstructedStatement at hstmt_eq'
    rw [hstmt_eq']
    cases hreq_pub' : req_v'.public <;> simp only [hreq_pub'] <;> rfl
  have hstmt_eq :=
    AspisRefine.Adapter.reconstruct_asq8_statement_success req_v' auth scanned.candidate_afterstate
      validated.statement hrecon
  unfold AspisRefine.Adapter.reconstructedStatement at hstmt_eq
  obtain ⟨s', pub', proof', hci, hinput_img⟩ := himg
  obtain ⟨val', hval', hs', hpub'⟩ := callerInputs_validate_eq _ s' pub' proof' hci
  have hval_eq : val' = validated :=
    core.result.Result.Ok.inj (Result.ok_injective (hval'.symm.trans hval_v))
  subst hval_eq
  subst hs'
  have hpub'_eq : pub' = pub_v := Result.ok_injective (hpub'.symm.trans hpub_v)
  subst hpub'_eq
  unfold pairOfX1
  cases hreq_pub : req_v'.public with
  | PrivateTransfer p_v =>
    rw [hreq_pub] at hstmt_eq
    have hpub_eq : pub' = .Transfer p_v (AspisRefine.Adapter.authenticatedCommon auth scanned.candidate_afterstate).lane_transition := by
      rw [hstmt_eq] at hpub_v
      simp only [AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalStatementV1.semantic_public] at hpub_v
      exact (Result.ok_injective hpub_v).symm
    rw [hpub_eq] at hinput_img
    obtain ⟨mpub, _, habs, _, _, hstmt_mpub, _⟩ := hinput_img
    rw [hstmt_mpub] at hd
    have hsem : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
        (.Transfer p_v (AspisRefine.Adapter.authenticatedCommon auth scanned.candidate_afterstate).lane_transition) =
        .ok _ := rfl
    have hv := AspisBlitzRustConvW15.validate_transition_of_rustAccepts _ H input' hRA _ _ _ _ hci
      (by rw [hpub_eq]; exact hsem)
    exact append_ok_of_emitted_transfer p_v _ mpub decoded habs hd hAB _ hsem hv
  | Withdrawal p_v =>
    rw [hreq_pub] at hstmt_eq
    have hpub_eq : pub' = .Withdrawal p_v (AspisRefine.Adapter.authenticatedCommon auth scanned.candidate_afterstate).lane_transition := by
      rw [hstmt_eq] at hpub_v
      simp only [AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalStatementV1.semantic_public] at hpub_v
      exact (Result.ok_injective hpub_v).symm
    rw [hpub_eq] at hinput_img
    obtain ⟨mpub, _, habs, _, _, hstmt_mpub, _⟩ := hinput_img
    rw [hstmt_mpub] at hd
    have hsem : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
        (.Withdrawal p_v (AspisRefine.Adapter.authenticatedCommon auth scanned.candidate_afterstate).lane_transition) =
        .ok _ := rfl
    have hv := AspisBlitzRustConvW15.validate_transition_of_rustAccepts _ H input' hRA _ _ _ _ hci
      (by rw [hpub_eq]; exact hsem)
    exact append_ok_of_emitted_withdrawal p_v _ mpub decoded habs hd hAB _ hsem hv



open AspisE2E.ForwardAdapter AspisE2E.LaneCodec AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30

/-- **Fifth-pass composite.**  For the forward run of a terminal Pool call (`load_terminal_inputs_v1`,
`verifyTrace`, `AuthenticatedPairForestResultV1::value`, exactly the hypotheses of
`TerminalRootAppendSound`), if the verifier context `c` of that call carries the extractor output
(`Rspend decoded w` on its entry image), then `TerminalAppendVerified inputs.lane inputs.request
result.verified_afterstate` holds.

Retained premises, all named: the SDK rows of `handler_context19` (`boundary`, `eqContract`), the verifier
library rows (`ContractAny`, `ContractReserve`, `runtime`), the extraction event `hExtract` (supplied on
`¬ rustFails` by `AspisE2E.Verifier.not_rustFails_extracts_valid`, the same event as M-F1-3, not a second
event), and `hshared` (`LaneBytesShared`: the Pool's lane-account guard and the verifier's lane snapshot
expose the same bytes). -/
theorem terminalAppendVerified_of_forward_run_acceptance {R : Type}
    (D : LiteralByteProtocol.Decoder)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (dc : DataCells) (lc : LamportCells) (response : AspisX2.InvocationSemantics)
    (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation (ConcreteVerifierAccepts dc lc) response))
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (H : Bytes → AspisV8R19.SourceDuplexStep.State) (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (pool : solana_pubkey.Pubkey) (infos : Slice AspisX2.solana_account_info.AccountInfo)
    (idata : Slice U8) (slot : U64) (rent : AspisX2.solana_rent.Rent)
    (inputs : AspisX2.pair_forest.TerminalInputsV1) (layout : AspisX2.pair_forest.PairForestSpendLayoutV1)
    (verified : AspisX2.pair_forest.TerminalVerifiedV1) (host1 : Unit) (l1 l2 : List (Entry R))
    (result : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalResultV1)
    (hload : AspisX2.pair_forest.load_terminal_inputs_v1 pool infos idata = .ok (.Ok inputs))
    (hver : verifyTrace pool infos inputs layout slot () l1 =
      .ok ((.Ok verified, host1), l2))
    (hAuth : AspisX2.pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value verified.authenticated =
      .ok result)
    (hExtract : ∀ c : EntryContext, RunContext19 dc lc ⟨pool, infos, idata, slot, rent, (), ()⟩ c →
      ∃ (input : Input) (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact) (w : Wspend),
        EntryImage c input ∧ SemanticPublicWire.parsePublic input.statement.pubBytes = some decoded ∧
        Rspend decoded w)
    (hshared : ∀ c : EntryContext, RunContext19 dc lc ⟨pool, infos, idata, slot, rent, (), ()⟩ c →
      ∀ ai2 la, Slice.index_usize infos 2#usize = .ok ai2 →
        Slice.index_usize c.accounts 3#usize = .ok la → LaneBytesShared ai2 la) :
    TerminalAppendVerified inputs.lane inputs.request result.verified_afterstate := by
  obtain ⟨c, bytes, hrc, hstage, hdecode⟩ :=
    forward_run_context19 dc lc response boundary eqContract pool infos idata slot rent inputs layout verified
      host1 l1 l2 hload hver
  obtain ⟨input, decoded, w, himg, hd, hr⟩ := hExtract c hrc
  obtain ⟨req_v, auth, scanned, st, hdecReq, hOK, ⟨pl, ol, sl, hauth⟩, hencF, hcand⟩ :=
    runContext19_verifier_append_ext D ContractAny ContractReserve dc lc _ c input decoded w hrc H runtime himg hd hr
  -- request identification (as in `runContext19_terminalAppendVerified_modulo_links`)
  have hreq_map : AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalRequestV1 req_v = inputs.request := by
    obtain ⟨inputs', _, _, _, ix, _, _, _, _, _, requestBytes, hload', _, henc, hdata_val, _, _, _, hceq⟩ := hrc
    have hinp_eq : inputs' = inputs :=
      core.result.Result.Ok.inj (Result.ok_injective (hload'.symm.trans hload))
    subst hinp_eq
    have henc_raw :
        AspisX2.aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1
          inputs'.request = .ok (.Ok requestBytes) :=
      (AspisRefine.Pool.payout_encode_source inputs'.request requestBytes).mp henc
    have hcdata_val : c.data.val = requestBytes.val := by
      rw [hceq]
      exact hdata_val
    exact AspisE2E.CodecBridge.pool_encode_verifier_decode_eq inputs'.request requestBytes
      c.data req_v henc_raw hcdata_val hdecReq
  -- (a) lane identification
  obtain ⟨hn, hf⟩ := lane_links_of_shared_bytes pool infos idata inputs c.program_id pl c.accounts ol sl auth hload
    (by exact hauth) (hshared c hrc)
  -- (b) result identification
  have hres : result = verified.authenticated.value := by
    unfold AspisX2.pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value at hAuth
    exact (Result.ok_injective hAuth).symm
  have henc := hencF bytes hstage
  have hrt := AspisRefine.Payment.Codecs.result_codec_roundtrip _ _ henc
  have hval : verified.authenticated.value =
      AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalResultV1 (AspisRefine.Adapter.statementResult st) :=
    core.result.Result.Ok.inj (Result.ok_injective (hdecode.symm.trans hrt))
  have hafter : result.verified_afterstate =
      AspisRefine.Payment.Codecs.poolPoolV1PairVerifiedAfterstateV1 scanned.candidate_afterstate := by
    rw [hres, hval]
    simp only [AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalResultV1, hcand]
  refine terminalAppendVerified_of_appendOK_and_links inputs.lane inputs.request result.verified_afterstate
    req_v auth scanned hreq_map hOK ⟨hn, congrArg frontierAt hf, ?_, ?_, ?_⟩
  · rw [hafter]; rfl
  · rw [hafter]; rfl
  · rw [hafter]; rfl

#print axioms terminalAppendVerified_of_forward_run_acceptance

end AspisE2E.AppendDischarge
end
