import AspisAdapterValidate

namespace AspisRefine.Adapter
open Aeneas Aeneas.Std AspisX1
open AspisRefine.Relation
open aspis_statement.pool_v1.pair_forest_terminal
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- The accepted owned entry actually calls verify_unobserved on the semantic
public value of the statement it validated, and emits that same statement. -/
theorem stage2_owned_success (program : solana_pubkey.Pubkey)
    (accounts : Slice r1_pool_adapter.owned.OwnedAccount) (data : Slice U8)
    (slot : core.result.Result U64 solana_program_error.ProgramError)
    (bytes : Array U8 792#usize)
    (h : r1_pool_adapter.owned.stage2_owned program accounts data slot = .ok (.Ok bytes)) :
    ∃ validated pub proofData proofSlice,
      r1_pool_adapter.owned.validate_asq8 program accounts data slot = .ok (.Ok validated) ∧
      PoolV1PairForestTerminalStatementV1.semantic_public validated.statement = .ok pub ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
        proofData {start := 688#usize, «end» := 56503#usize} = .ok proofSlice ∧
      aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
        SolanaDigest.Insts.Aspis_coreDigestDigest32 pub proofSlice () = .ok (.Ok ()) ∧
      r1_pool_adapter.emit_result validated.statement = .ok (.Ok bytes) := by
  have hadd : Usize.checked_add 688#usize 55815#usize = some 56503#usize := by
    unfold Usize.checked_add core.num.checked_add_UScalar
    rw [Parser.usize_add_result 688#usize 55815#usize 56503#usize (by decide)]
    rfl
  unfold r1_pool_adapter.owned.stage2_owned at h
  simp only [] at h
  split at h
  · have he := Result.ok_injective h; cases he
  · obtain ⟨header,_,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨magic,_,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨ne,_,h⟩ := bind_ok_inv _ _ _ h
    split at h
    · have he := Result.ok_injective h; cases he
    · obtain ⟨validationResult,hv,h⟩ := bind_ok_inv _ _ _ h
      cases validationResult with
      | Err e => simp [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
      | Ok validated =>
        simp only [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
        have hvl := validated_proof_length program accounts data slot validated hv
        obtain ⟨proofAccount,_,h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨proofResult,_,h⟩ := bind_ok_inv _ _ _ h
        cases proofResult with
        | Err e => simp [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
        | Ok proofData =>
          simp only [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
          obtain ⟨checkpointAccount,_,h⟩ := bind_ok_inv _ _ _ h
          obtain ⟨checkpointResult,_,h⟩ := bind_ok_inv _ _ _ h
          cases checkpointResult with
          | Err e => simp [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
          | Ok checkpointData =>
            simp only [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
            simp only [afterstate_bytes,bind_ok,lift,hvl,hadd] at h
            split at h
            · have he := Result.ok_injective h; cases he
            · obtain ⟨statementCheck,_,h⟩ := bind_ok_inv _ _ _ h
              cases statementCheck with
              | Err e => simp [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError.call_once] at h
              | Ok u =>
                simp only [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
                simp only [proof_bytes,hvl,bind_ok,bne_self_eq_false,Bool.false_eq_true,ite_false] at h
                obtain ⟨pub,hpub,h⟩ := bind_ok_inv _ _ _ h
                obtain ⟨proofSlice,hslice,h⟩ := bind_ok_inv _ _ _ h
                obtain ⟨verifyResult,hverify,h⟩ := bind_ok_inv _ _ _ h
                cases verifyResult with
                | Err e =>
                  simp only [core.result.Result.map_err,bind_tc_eq,Aeneas.Std.bind_assoc] at h
                  obtain ⟨mapped,_,h⟩ := bind_ok_inv _ _ _ h
                  simp [core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
                | Ok verifiedUnit =>
                  simp only [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
                  cases verifiedUnit
                  exact ⟨validated,pub,proofData,proofSlice,hv,hpub,hslice,hverify,h⟩

theorem semantic_public_payout_success (s : PoolV1PairForestTerminalStatementV1) (p : r0.Public)
    (h : PoolV1PairForestTerminalStatementV1.semantic_public s = .ok p) :
    semanticPayout p = statementPayout s := by
  cases s <;> (
    simp only [PoolV1PairForestTerminalStatementV1.semantic_public] at h
    have he := Result.ok_injective h
    rw [← he]
    rfl)

/-- e1: accepted owned execution checks stmtOf of its decoded request, and its
returned bytes encode the result of that same validated statement. -/
theorem stage2_e1 (program : solana_pubkey.Pubkey)
    (accounts : Slice r1_pool_adapter.owned.OwnedAccount) (data : Slice U8)
    (slot : core.result.Result U64 solana_program_error.ProgramError)
    (bytes : Array U8 792#usize)
    (h : r1_pool_adapter.owned.stage2_owned program accounts data slot = .ok (.Ok bytes)) :
    ∃ request validated pub proofData proofSlice,
      decode_pool_v1_pair_forest_terminal_request_v1 data = .ok (.Ok request) ∧
      r1_pool_adapter.owned.validate_asq8 program accounts data slot = .ok (.Ok validated) ∧
      PoolV1PairForestTerminalStatementV1.semantic_public validated.statement = .ok pub ∧
      semanticPayout pub = requestStatement request ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
        proofData {start := 688#usize, «end» := 56503#usize} = .ok proofSlice ∧
      aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
        SolanaDigest.Insts.Aspis_coreDigestDigest32 pub proofSlice () = .ok (.Ok ()) ∧
      encode_pool_v1_pair_forest_terminal_result_v1 (statementResult validated.statement) = .ok (.Ok bytes) := by
  obtain ⟨validated,pub,proofData,proofSlice,hv,hpub,hs,hverify,hemit⟩ :=
    stage2_owned_success program accounts data slot bytes h
  obtain ⟨request,hd,hpayout⟩ := validated_statement_payout program accounts data slot validated hv
  have hp := semantic_public_payout_success validated.statement pub hpub
  exact ⟨request,validated,pub,proofData,proofSlice,hd,hv,hpub,hp.trans hpayout,hs,hverify,
    (emit_result_success validated.statement bytes hemit).2.1⟩

#print axioms stage2_owned_success
#print axioms stage2_e1
#print axioms semantic_public_payout_success
end AspisRefine.Adapter
