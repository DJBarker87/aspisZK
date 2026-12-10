import E2ETerminalRootAcceptance

/-!
# E2EExtractionRestated — extraction premise restated at the root's own forward context

Eighth pass.  Seventh pass found that `ExtractedAt dc lc run` asks for an extractor output on EVERY
`c` with `RunContext19 dc lc run c`, where `ix`, `infos`, `returned` are existentially bound inside
`RunContext19`.  That is an over-quantification (see the Eighth pass section of `E2E-F16-RESULT.md`).
Here the premise is restated for the single context that `forward_run_context19` builds from the root's
own forward run (`forwardContext19`, a choice from that theorem's existential, so the premise mentions
exactly one context per root).  The old premise implies the new one (`supportF_of_support`).
Current pin only.
-/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.ExtractionRestated

open Aeneas Aeneas.Std
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment
open AspisR1 OraclePortStoredExperimentC4 SpendRelation
open AspisBlitzRustConv AspisBlitzRustConvW5
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisE2E.LeafTreeCore AspisE2E.AppendDischarge AspisE2E.LaneCodec AspisE2E.ForwardAdapter
open AspisE2E.TerminalRootAcceptance AspisE2E.TerminalAppendRun AspisE2E.TerminalAppend AspisE2E.CodecBridge AspisRefine.Payment.Codecs
open AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.InvocationEnv7
open AspisX2

/-- Extractor output for ONE verifier context `c` (the body of `ExtractedAt` with the quantifier over
contexts removed). -/
def ExtractedCtx (c : EntryContext) : Prop :=
  ∃ (input : Input) (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact) (w : Wspend),
    EntryImage c input ∧ SemanticPublicWire.parsePublic input.statement.pubBytes = some decoded ∧
    Rspend decoded w

/-- Pool lane account guard bytes equal the lane snapshot bytes of ONE verifier context `c`. -/
def SharedCtx (run : PaymentRun19) (c : EntryContext) : Prop :=
  ∀ ai2 la, Slice.index_usize run.accounts 2#usize = .ok ai2 →
    Slice.index_usize c.accounts 3#usize = .ok la → LaneBytesShared ai2 la

theorem extractedAt_iff (dc : DataCells) (lc : LamportCells) (run : PaymentRun19) :
    ExtractedAt dc lc run ↔ ∀ c : EntryContext, RunContext19 dc lc run c → ExtractedCtx c := Iff.rfl

theorem sharedAt_iff (dc : DataCells) (lc : LamportCells) (run : PaymentRun19) :
    SharedAt dc lc run ↔ ∀ c : EntryContext, RunContext19 dc lc run c → SharedCtx run c := Iff.rfl

/-- The verifier context that `forward_run_context19` builds from the forward run (`load_terminal_inputs_v1`
and `verifyTrace`) of a Pool terminal call.  A choice from that theorem's existential; the properties
used are in `forwardContext19_spec`. -/
def forwardContext19 {R : Type}
    (dc : DataCells) (lc : LamportCells) (response : InvocationSemantics)
    (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation (ConcreteVerifierAccepts dc lc) response))
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (pool : solana_pubkey.Pubkey) (infos : Slice solana_account_info.AccountInfo) (idata : Slice U8)
    (slot : U64) (rent : solana_rent.Rent)
    (inputs : pair_forest.TerminalInputsV1) (layout : pair_forest.PairForestSpendLayoutV1)
    (verified : pair_forest.TerminalVerifiedV1) (host1 : Unit) (l1 l2 : List (Entry R))
    (hload : pair_forest.load_terminal_inputs_v1 pool infos idata = .ok (.Ok inputs))
    (hver : verifyTrace pool infos inputs layout slot () l1 = .ok ((.Ok verified, host1), l2)) :
    EntryContext :=
  Classical.choose (forward_run_context19 dc lc response boundary eqContract pool infos idata slot rent
    inputs layout verified host1 l1 l2 hload hver)

theorem forwardContext19_spec {R : Type}
    (dc : DataCells) (lc : LamportCells) (response : InvocationSemantics)
    (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation (ConcreteVerifierAccepts dc lc) response))
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (pool : solana_pubkey.Pubkey) (infos : Slice solana_account_info.AccountInfo) (idata : Slice U8)
    (slot : U64) (rent : solana_rent.Rent)
    (inputs : pair_forest.TerminalInputsV1) (layout : pair_forest.PairForestSpendLayoutV1)
    (verified : pair_forest.TerminalVerifiedV1) (host1 : Unit) (l1 l2 : List (Entry R))
    (hload : pair_forest.load_terminal_inputs_v1 pool infos idata = .ok (.Ok inputs))
    (hver : verifyTrace pool infos inputs layout slot () l1 = .ok ((.Ok verified, host1), l2)) :
    ∃ bytes : Array U8 792#usize,
      RunContext19 dc lc ⟨pool, infos, idata, slot, rent, (), ()⟩
        (forwardContext19 dc lc response boundary eqContract pool infos idata slot rent
          inputs layout verified host1 l1 l2 hload hver) ∧
      AspisX1.r1_pool_adapter.owned.stage2_owned
        (forwardContext19 dc lc response boundary eqContract pool infos idata slot rent
          inputs layout verified host1 l1 l2 hload hver).program_id
        (forwardContext19 dc lc response boundary eqContract pool infos idata slot rent
          inputs layout verified host1 l1 l2 hload hver).accounts
        (forwardContext19 dc lc response boundary eqContract pool infos idata slot rent
          inputs layout verified host1 l1 l2 hload hver).data
        (forwardContext19 dc lc response boundary eqContract pool infos idata slot rent
          inputs layout verified host1 l1 l2 hload hver).current_slot = .ok (.Ok bytes) ∧
      aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_result_v1
        (Array.to_slice bytes) = .ok (.Ok verified.authenticated.value) :=
  Classical.choose_spec (forward_run_context19 dc lc response boundary eqContract pool infos idata slot rent
    inputs layout verified host1 l1 l2 hload hver)

/-- **Restated per-root premise.**  Same binders and guards as `TerminalRootAcceptanceSupport`, but
the extractor output and the shared lane bytes are required only at `forwardContext19` of the root's own
forward run (`hload`, `hver`), not at every `RunContext19` context. -/
def TerminalRootAcceptanceSupportF (dc : DataCells) (lc : LamportCells) (response : InvocationSemantics)
    (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation (ConcreteVerifierAccepts dc lc) response))
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (pool : solana_pubkey.Pubkey) (env : InvocationSyscalls7) (r : Execution21) : Prop :=
  match r with
  | .call ix infos _ _ _ _ _ =>
    ix.program_id = pool →
    ∀ (clock : solana_clock.Clock) (rent : solana_rent.Rent)
      (inputs : pair_forest.TerminalInputsV1) (layout : pair_forest.PairForestSpendLayoutV1)
      (verified : pair_forest.TerminalVerifiedV1) (host1 : Unit) (l1 l2 : List (Entry Unit))
      (hload : pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs))
      (hver : verifyTrace pool infos inputs layout clock.slot () l1 = .ok ((.Ok verified, host1), l2)),
      env.clock = .ok (.Ok clock) → env.rent = .ok (.Ok rent) →
      ExtractedCtx (forwardContext19 dc lc response boundary eqContract pool infos ix.data.slice
        clock.slot rent inputs layout verified host1 l1 l2 hload hver) ∧
      SharedCtx ⟨pool, infos, ix.data.slice, clock.slot, rent, (), ()⟩
        (forwardContext19 dc lc response boundary eqContract pool infos ix.data.slice
          clock.slot rent inputs layout verified host1 l1 l2 hload hver)
  | _ => True

/-- The old premise is at least as strong as the new one: nothing is lost by the restatement
(any use of the old support can be replaced by the new one). -/
theorem supportF_of_support (dc : DataCells) (lc : LamportCells) (response : InvocationSemantics)
    (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation (ConcreteVerifierAccepts dc lc) response))
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (pool : solana_pubkey.Pubkey) (env : InvocationSyscalls7) (r : Execution21)
    (h : TerminalRootAcceptanceSupport dc lc pool env r) :
    TerminalRootAcceptanceSupportF dc lc response boundary eqContract pool env r := by
  cases r with
  | call ix infos sg b a ok body =>
    intro hPool clock rent inputs layout verified host1 l1 l2 hload hver hClock hRent
    obtain ⟨hE, hS⟩ := h hPool clock rent hClock hRent
    obtain ⟨bytes, hrc, _⟩ := forwardContext19_spec dc lc response boundary eqContract pool infos
      ix.data.slice clock.slot rent inputs layout verified host1 l1 l2 hload hver
    exact ⟨hE _ hrc, hS _ hrc⟩
  | _ => trivial

/-- Fifth-pass composite with the restated premises. -/
theorem terminalAppendVerified_of_forward_run_acceptanceF {R : Type}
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
    (hExtract : ExtractedCtx (forwardContext19 dc lc response boundary eqContract pool infos idata slot rent
      inputs layout verified host1 l1 l2 hload hver))
    (hshared : SharedCtx ⟨pool, infos, idata, slot, rent, (), ()⟩
      (forwardContext19 dc lc response boundary eqContract pool infos idata slot rent
        inputs layout verified host1 l1 l2 hload hver)) :
    TerminalAppendVerified inputs.lane inputs.request result.verified_afterstate := by
  have hspec := forwardContext19_spec dc lc response boundary eqContract pool infos idata slot rent
    inputs layout verified host1 l1 l2 hload hver
  generalize forwardContext19 dc lc response boundary eqContract pool infos idata slot rent
    inputs layout verified host1 l1 l2 hload hver = c at hspec hExtract hshared
  obtain ⟨bytes, hrc, hstage, hdecode⟩ := hspec
  obtain ⟨input, decoded, w, himg, hd, hr⟩ := hExtract
  obtain ⟨req_v, auth, scanned, st, hdecReq, hOK, ⟨pl, ol, sl, hauth⟩, hencF, hcand⟩ :=
    runContext19_verifier_append_ext D ContractAny ContractReserve dc lc _ c input decoded w hrc H runtime himg hd hr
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
  obtain ⟨hn, hf⟩ := lane_links_of_shared_bytes pool infos idata inputs c.program_id pl c.accounts ol sl auth hload
    (by exact hauth) hshared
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

theorem terminalRootAppendSound_of_acceptanceF
    (D : LiteralByteProtocol.Decoder)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (dc : DataCells) (lc : LamportCells) (response : AspisX2.InvocationSemantics)
    (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation (ConcreteVerifierAccepts dc lc) response))
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (H : Bytes → AspisV8R19.SourceDuplexStep.State) (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (env : InvocationSyscalls7) (pool : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (r : Execution21) (hS : TerminalRootAcceptanceSupportF dc lc response boundary eqContract pool env r) :
    TerminalRootAppendSound env pool masterBytes r := by
  cases r with
  | call ix infos sg b a ok body =>
    intro hPool clock rent inputs layout marker plan feePlan created rt1 l1 verified host1 l2 result
      hClock hRent hLoad _ _ hVer hAuth
    obtain ⟨hEx, hSh⟩ := hS hPool clock rent inputs layout verified host1 l1 l2 hLoad hVer hClock hRent
    exact terminalAppendVerified_of_forward_run_acceptanceF D ContractAny ContractReserve dc lc response
      boundary eqContract H runtime pool infos ix.data.slice clock.slot rent inputs layout verified host1 l1 l2
      result hLoad hVer hAuth hEx hSh
  | _ => trivial

#print axioms supportF_of_support
#print axioms terminalAppendVerified_of_forward_run_acceptanceF
#print axioms terminalRootAppendSound_of_acceptanceF

end AspisE2E.ExtractionRestated
end
