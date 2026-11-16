import AspisAdapterStatement

namespace AspisRefine.Adapter
open Aeneas Aeneas.Std AspisX1
open AspisRefine.Relation
open aspis_statement.pool_v1.pair_forest_terminal

/-- The owned validator reconstructs the same request that it decoded. Every
auxiliary call remains the actual emitted call, including all error paths. -/
theorem validate_asq8_success (program : solana_pubkey.Pubkey)
    (accounts : Slice r1_pool_adapter.owned.OwnedAccount) (data : Slice U8)
    (current_slot : core.result.Result U64 solana_program_error.ProgramError)
    (v : r1_pool_adapter.ValidatedAsqa)
    (h : r1_pool_adapter.owned.validate_asq8 program accounts data current_slot = .ok (.Ok v)) :
    ∃ request auth scanned proofData,
      decode_pool_v1_pair_forest_terminal_request_v1 data = .ok (.Ok request) ∧
      r1_pool_adapter.scan_proof_buffer proofData = .ok (.Ok scanned) ∧
      r1_pool_adapter.reconstruct_asq8_statement request auth scanned.candidate_afterstate = .ok (.Ok v.statement) ∧
      v.proof_length = scanned.proof_length := by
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
                obtain ⟨authResult,_,h⟩ := bind_ok_inv _ _ _ h
                cases authResult with
                | Err e => simp [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
                | Ok auth =>
                  simp only [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
                  obtain ⟨first,_,h⟩ := bind_ok_inv _ _ _ h
                  cases first with
                  | none => have he := Result.ok_injective h; cases he
                  | some account =>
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
                          exact ⟨request,auth,scanned,proofData,hd,hscan,hr,rfl⟩

/-- The exact source request projected to the payout model request carrier.
A transfer's unused destination is its pool address; its amount is zero. -/
def payoutRequest (request : PoolV1PairForestTerminalRequestV1) : AspisPayout.Request Address :=
  match request.public with
  | .PrivateTransfer p => ⟨p.pool,p.deployment_domain,p.pool,0,false⟩
  | .Withdrawal p => ⟨p.pool,p.deployment_domain,p.destination_token_account,p.amount.val,true⟩

theorem request_statement_fields (request : PoolV1PairForestTerminalRequestV1) :
    (requestStatement request).pool = (payoutRequest request).pool ∧
    (requestStatement request).deployment = (payoutRequest request).deployment ∧
    (requestStatement request).destination =
      (if (payoutRequest request).withdrawal then some (payoutRequest request).destination else none) ∧
    (requestStatement request).amount = (payoutRequest request).amount := by
  cases hp : request.public <;> simp [requestStatement,payoutRequest,paymentPayout,hp]

/-- No SamplerFact, authentication-success, or decoded-request premise is assumed. -/
theorem validated_statement_payout (program : solana_pubkey.Pubkey)
    (accounts : Slice r1_pool_adapter.owned.OwnedAccount) (data : Slice U8)
    (slot : core.result.Result U64 solana_program_error.ProgramError)
    (v : r1_pool_adapter.ValidatedAsqa)
    (h : r1_pool_adapter.owned.validate_asq8 program accounts data slot = .ok (.Ok v)) :
    ∃ request, decode_pool_v1_pair_forest_terminal_request_v1 data = .ok (.Ok request) ∧
      statementPayout v.statement = requestStatement request := by
  obtain ⟨request,auth,scanned,proofData,hd,_,hr,_⟩ := validate_asq8_success program accounts data slot v h
  refine ⟨request,hd,?_⟩
  rw [reconstruct_asq8_statement_success request auth scanned.candidate_afterstate v.statement hr]
  exact reconstructed_payout request auth scanned.candidate_afterstate

theorem validated_proof_length (program : solana_pubkey.Pubkey)
    (accounts : Slice r1_pool_adapter.owned.OwnedAccount) (data : Slice U8)
    (slot : core.result.Result U64 solana_program_error.ProgramError)
    (v : r1_pool_adapter.ValidatedAsqa)
    (h : r1_pool_adapter.owned.validate_asq8 program accounts data slot = .ok (.Ok v)) :
    v.proof_length = 55815#usize := by
  obtain ⟨request,auth,scanned,proofData,_,hs,_,hl⟩ := validate_asq8_success program accounts data slot v h
  exact hl.trans (scan_proof_buffer_success proofData scanned hs).2.1

#print axioms validate_asq8_success
#print axioms request_statement_fields
#print axioms validated_statement_payout
#print axioms validated_proof_length
end AspisRefine.Adapter
