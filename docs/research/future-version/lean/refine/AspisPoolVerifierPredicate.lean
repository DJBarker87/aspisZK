import AspisPoolTerminalAcceptance

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2

/-- Abstract accepted execution graph of the verifier. Its interpretation is
joined to verifier rust_refines_offCollision at model level; no AspisX1
module is imported into the Pool environment. Return data includes attribution. -/
abbrev VerifierAcceptance := solana_instruction.Instruction →
  Slice solana_account_info.AccountInfo → InvocationReturnData → Prop

/-- Realize an abstract accepted-execution graph over an operational response.
Errors/aborts/divergence are retained. A successful response belongs to the
graph; otherwise this invocation rejects. The form-6 boundary below must be
instantiated with this semantics, not with a free invocation parameter.
No statement/amount/payment property is part of the SDK contract. -/
noncomputable def verifierInvocation (VerifierAccepts : VerifierAcceptance)
    (response : InvocationSemantics) : InvocationSemantics := by
  classical
  exact fun instruction accounts initial => do
    let returned ← response instruction accounts initial
    match returned with
    | .Err e => .ok (.Err e)
    | .Ok data => if VerifierAccepts instruction accounts data
        then .ok (.Ok data) else .ok (.Err .InvalidInstructionData)

theorem verifierInvocation_accepts (VerifierAccepts : VerifierAcceptance)
    (response : InvocationSemantics) (instruction : solana_instruction.Instruction)
    (accounts : Slice solana_account_info.AccountInfo) (initial returned : InvocationReturnData)
    (h : verifierInvocation VerifierAccepts response instruction accounts initial = .ok (.Ok returned)) :
    VerifierAccepts instruction accounts returned := by
  classical
  unfold verifierInvocation at h
  obtain ⟨res,hr,h⟩ := bind_ok_inv _ _ _ h
  cases res with
  | Err e => simp at h
  | Ok data =>
    change (if VerifierAccepts instruction accounts data then Result.ok (core.result.Result.Ok data)
      else Result.ok (core.result.Result.Err solana_program_error.ProgramError.InvalidInstructionData)) =
      .ok (.Ok returned) at h
    split at h
    · rename_i accepted
      have he := core.result.Result.Ok.inj (Result.ok_injective h)
      exact he ▸ accepted
    · simp at h

/-- Pool-side p3 with the form-6 invocation parameter instantiated by the
abstract verifier acceptance graph. Success implies graph membership on the
exact encoded request and on the verifier-attributed return data. -/
theorem terminal_verifier_accepts
    (VerifierAccepts : VerifierAcceptance) (response : InvocationSemantics)
    (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation VerifierAccepts response))
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (neContract : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (layout : pair_forest.PairForestSpendLayoutV1)
    (slot : U64) (host hostOut : pair_forest.SolanaPairForestTerminalHostV1)
    (verified : pair_forest.TerminalVerifiedV1)
    (h : pair_forest.verify_terminal_v1
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      program accounts inputs layout slot host = .ok (.Ok verified,hostOut)) :
    ∃ b selected metas infos sent returned common statement,
      payoutEncode inputs.request (requestPayout inputs.request) = some b ∧
      payoutDecode b = some (requestPayout inputs.request) ∧
      sent.slice.val = b.val ∧
      VerifierAccepts {program_id := selected,accounts := metas,data := sent}
        infos (some (selected,returned)) ∧
      terminalStatement common inputs.request.public = .ok statement ∧
      aspis_statement.pool_v1.pair_forest_terminal.validate_pool_v1_pair_forest_terminal_result_against_statement_v1
        statement verified.authenticated.value = .ok (.Ok ()) := by
  obtain ⟨_,b,selected,metas,infos,sent,returned,common,statement,
      he,hd,hbytes,hi,hs,hresult⟩ :=
    terminal_codec_acceptance (verifierInvocation VerifierAccepts response) boundary eqContract neContract
      program accounts inputs layout slot host hostOut verified h
  exact ⟨b,selected,metas,infos,sent,returned,common,statement,he,hd,hbytes,
    verifierInvocation_accepts VerifierAccepts response _ _ none _ hi,hs,hresult⟩

#print axioms verifierInvocation_accepts
#print axioms terminal_verifier_accepts
end AspisRefine.Pool
