import E2EVerifierSoundness
import E2ERequestCodecBridge
import AspisFeeSeq58
import AspisWithdrawLayer1Statement25
import AspisFeeL1Statement30
import AspisPaymentExperiment19
import AspisPaymentResult
import AspisPaymentTransport
import AspisPoolRequestRoundtrip
import AspisPaymentCodecTypes

/-!
# E2ESplCustodyBridge — Single-World Bridge from SPL Pool Custody (`AspisX2`) to Verifier (`AspisX1`)

Connects SPL Pool custody sequences and per-transaction withdrawal / fee-withdrawal executions
(`AspisX2`, via `AspisRefine.FeeL1.sequence_solvency_fee58`,
`AspisRefine.BorrowFix25.withdraw_layer1_25`, `AspisRefine.FeeL1.withdraw_fee_layer1_30`, and
`AspisRefine.Payment.handler_context19`) to the translated Rust verifier (`AspisX1`, via
`AspisRefine.Payment.concrete_result`, `AspisRefine.Adapter.validate_asq8_success`,
`AspisRefine.Stage2.deployed_acceptance_oca_lib`,
`AspisE2E.CodecBridge.pool_encode_verifier_decode_eq`, and
`AspisE2E.Verifier.withdrawal_witness_matches_emitted`) in a single fixed world `H`
(`RuntimeSha256Value.digest H`):

1. `callerInputs_validate_eq`: `callerInputs c = .ok (.Ok (s, pub, proof))` implies
   `∃ val, validate_asq8 ... = .ok (.Ok val) ∧ s = val.statement ∧ semantic_public s = .ok pub`.
2. `runContext19_rustVerdict_true`: under `RuntimeSha256Value.digest H` and the two remaining
   verifier contract hypotheses (`ContractAny`, `ContractReserve`), any `RunContext19 dc lc run c`
   has `rustVerdict H c = true` and `EntryImage c (callerImage d c)`.
3. `runContext19_verifier_withdrawal_witness`: if `RunContext19 dc lc run c`, `c.data` decodes in
   `AspisX1` to a withdrawal request `req_v`, and the soundness extractor yields `w : Wspend` with
   `Rspend decoded w` on `callerImage d c`, then `w` matches `req_v`'s exact withdrawal amount, fee,
   conservation, nullifier, anchor, asset id, and change commitment.
4. `runContext19_pool_withdrawal_witness`: using `E2ERequestCodecBridge.pool_encode_verifier_decode_eq`
   (ZERO contract hypotheses, 3 standard axioms only), binds the extracted witness `w` directly to
   the Pool's own `inputs.request` (`pub_pool : AspisX2...PoolV1WithdrawalPublicV1`).
5. `spl_withdrawal_handler_and_layer1` and `spl_fee_withdrawal_handler_and_layer1`: lift this to
   `WithdrawAntecedent18` and `FeeAntecedent19`, linking exact SPL token debits to `HandlerSuccess19`.
6. `spl_sequence_debits_backed_single_world`: over any SPL sequence satisfying `Transactions13` and
   `List.Forall₂ (TxClassFee58 pool token key initial) ts observations` in a fixed world `H`, proves
   BOTH deterministic SPL vault conservation (`SolvencyConclusion4`) AND that every transaction with
   nonzero SPL vault debits in `observations` is backed by an accepted `AspisX1` proof whose public
   statement names that exact payout (`pub_pool`), with any valid extracted `Rspend decoded w`
   matching `pub_pool`.

Note: This is a single-world bridge (fixed `H` with `RuntimeSha256Value.digest H`); lifting SPL into
a multi-oracle random-oracle campaign requires `SplHostParametricity` (refactoring
`WithdrawAntecedent18`/`FeeAntecedent19`/`TxClassFee58` from `process_pair_forest_terminal_v1` to
`process_pair_forest_terminal_with_host_v1`), stated explicitly in `E2ENativeDebitsJoin.lean`.

Zero `sorry`, zero `native_decide`, zero new axioms.
-/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.Custody

open Aeneas Aeneas.Std
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment
open AspisRefine.Pool AspisRefine.BorrowFix4 AspisRefine.BorrowFix24 AspisRefine.BorrowFix25
open AspisRefine.BorrowFix41 AspisRefine.BorrowFix43 AspisRefine.BorrowFix49
open AspisRefine.BorrowFix51 AspisRefine.BorrowFix58 AspisRefine.FeeL1
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultConfig.Split11 AspisRefine.Pool.VaultConfig.Sequence13
open AspisR1 OraclePortStoredExperimentC4 SpendRelation
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisBlitzRustConv AspisBlitzRustConvW5
open AspisE2E.Verifier

attribute [local instance] Classical.propDecidable

/-! ## 1. `callerInputs` Identifies `validate_asq8` and `semantic_public` -/

theorem callerInputs_validate_eq (c : EntryContext)
    (s : Statement) (pub : Join.Public) (proof : Slice U8)
    (h : callerInputs c = .ok (.Ok (s, pub, proof))) :
    ∃ val : AspisX1.r1_pool_adapter.ValidatedAsqa,
      AspisX1.r1_pool_adapter.owned.validate_asq8 c.program_id c.accounts c.data c.current_slot = .ok (.Ok val) ∧
      s = val.statement ∧
      AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalStatementV1.semantic_public s = .ok pub := by
  unfold callerInputs entry at h
  dsimp only at h
  split at h
  · simp at h
  · rw [AspisRefine.Parser.bind_eq_ok_iff] at h
    obtain ⟨_, _, h⟩ := h
    split at h
    · simp at h
    · rw [AspisRefine.Parser.bind_eq_ok_iff] at h
      obtain ⟨validated, hvalidated, h⟩ := h
      cases validated with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, core.result.Result.map_err,
          AspisX1.r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError,
          AspisX1.r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError.call_once,
          bind_ok, Result.ok.injEq, reduceCtorEq] at h
      | Ok val =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, core.result.Result.map_err,
          AspisX1.r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError,
          AspisX1.r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError.call_once,
          bind_ok, Result.ok.injEq, reduceCtorEq] at h
        rw [AspisRefine.Parser.bind_eq_ok_iff] at h
        obtain ⟨_, _, h⟩ := h
        rw [AspisRefine.Parser.bind_eq_ok_iff] at h
        obtain ⟨proof_data_result, _, h⟩ := h
        cases proof_data_result with
        | Err e =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame, core.result.Result.map_err,
            AspisX1.r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError,
            AspisX1.r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError.call_once,
            bind_ok, Result.ok.injEq, reduceCtorEq] at h
        | Ok proof_data =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame, core.result.Result.map_err,
            AspisX1.r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError,
            AspisX1.r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError.call_once,
            bind_ok, Result.ok.injEq, reduceCtorEq] at h
          rw [AspisRefine.Parser.bind_eq_ok_iff] at h
          obtain ⟨_, _, h⟩ := h
          rw [AspisRefine.Parser.bind_eq_ok_iff] at h
          obtain ⟨checkpoint_result, _, h⟩ := h
          cases checkpoint_result with
          | Err e =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame, core.result.Result.map_err,
              AspisX1.r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError,
              AspisX1.r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError.call_once,
              bind_ok, Result.ok.injEq, reduceCtorEq] at h
          | Ok _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame, core.result.Result.map_err,
              AspisX1.r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError,
              AspisX1.r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError.call_once,
              bind_ok, Result.ok.injEq, reduceCtorEq] at h
            rw [AspisRefine.Parser.bind_eq_ok_iff] at h
            obtain ⟨_, _, h⟩ := h
            rw [AspisRefine.Parser.bind_eq_ok_iff] at h
            obtain ⟨endopt, _, h⟩ := h
            cases endopt with
            | none => simp at h
            | some _ =>
              dsimp only at h
              split at h
              · simp at h
              · rw [AspisRefine.Parser.bind_eq_ok_iff] at h
                obtain ⟨valid, _, h⟩ := h
                cases valid with
                | Err e =>
                  simp [core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                    core.convert.FromSame, core.result.Result.map_err,
                    AspisX1.r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError,
                    AspisX1.r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError.call_once,
                    bind_ok, Result.ok.injEq, reduceCtorEq] at h
                | Ok u =>
                  cases u
                  simp only [core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                    core.convert.FromSame, core.result.Result.map_err,
                    AspisX1.r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError,
                    AspisX1.r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError.call_once,
                    bind_ok, Result.ok.injEq, reduceCtorEq] at h
                  rw [AspisRefine.Parser.bind_eq_ok_iff] at h
                  obtain ⟨_, _, h⟩ := h
                  split at h
                  · simp at h
                  · rw [AspisRefine.Parser.bind_eq_ok_iff] at h
                    obtain ⟨pub', hpub', h⟩ := h
                    rw [AspisRefine.Parser.bind_eq_ok_iff] at h
                    obtain ⟨proof', _, h⟩ := h
                    have heq := core.result.Result.Ok.inj (Result.ok_injective h)
                    simp only [Prod.mk.injEq] at heq
                    obtain ⟨hs, hpub_eq, _⟩ := heq
                    subst hs; subst hpub_eq
                    exact ⟨val, hvalidated, rfl, hpub'⟩

/-! ## 2. `RunContext19` Implies `rustVerdict H c = true` and `EntryImage c (callerImage d c)` -/

theorem runContext19_rustVerdict_true
    (D : LiteralByteProtocol.Decoder)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (dc : DataCells) (lc : LamportCells)
    (run : PaymentRun19) (c : EntryContext)
    (hrc : RunContext19 dc lc run c)
    (H : Bytes → State)
    (runtime : AspisContracts.RuntimeSha256Value.digest H) :
    rustVerdict H c = true := by
  let X := (AspisRows40.Protocol.protocol D).extract
  obtain ⟨bytes, hstage2⟩ := run_context19_accepts dc lc run c hrc
  obtain ⟨input, hacc, _⟩ :=
    deployed_acceptance_oca_lib D X ContractAny ContractReserve c H runtime ⟨bytes, hstage2⟩
  unfold rustVerdict
  exact decide_eq_true ⟨input, hacc⟩

theorem runContext19_callerImage
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (dc : DataCells) (lc : LamportCells)
    (run : PaymentRun19) (c : EntryContext)
    (hrc : RunContext19 dc lc run c)
    (H : Bytes → State)
    (runtime : AspisContracts.RuntimeSha256Value.digest H) :
    rustVerdict H c = true ∧ EntryImage c (callerImage d c) := by
  have hVerdict := runContext19_rustVerdict_true D ContractAny ContractReserve dc lc run c hrc H runtime
  have hFilt : callerFilter c = false := by
    cases hS : callerFilter c with
    | false => rfl
    | true =>
      have hf := callerFilter_verdict_false c hS H
      rw [hVerdict] at hf
      cases hf
  exact ⟨hVerdict, callerImage_spec d c hFilt⟩

/-! ## 3. Exact Witness-to-Request Matching (With and Without `RequestCodecAgreement`) -/

/-- Predicate expressing that an extracted spend witness `w` for `decoded` satisfies
`Rspend decoded w` and matches every field of a verifier withdrawal public `p_v`. -/
def WithdrawalWitnessMatchesVerifierPublic
    (p_v : AspisX1.aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact)
    (w : Wspend) : Prop :=
  Rspend decoded w ∧
  w.outputValue.val = p_v.amount.val ∧
  decoded.fee_amount.val = p_v.fee_amount.val ∧
  w.inputValue.val = w.outputValue.val + w.changeValue.val + p_v.fee_amount.val ∧
  w.inputValue.val < 2 ^ 30 ∧ w.outputValue.val < 2 ^ 30 ∧ w.changeValue.val < 2 ^ 30 ∧
  R0P.nullifierHash w.sk w.salt = absDigest p_v.nullifier ∧
  R0P.merkleRoot (R0P.noteCommitment (R0P.ownerKey w.sk)
    (w.inputValue.val : AspisV8R15.ExactTowerBase.M31Exact)
    (absM31 p_v.asset_id) w.salt) w.path = absDigest p_v.anchor_root ∧
  changeCommitment decoded w = absDigest p_v.change_commitment

/-- Unconditional verifier-side field match (ZERO `RequestCodecAgreement` needed):
if `RunContext19 dc lc run c` holds, `c` has `EntryImage c input`, and `decoded, w` satisfy
`parsePublic input.statement.pubBytes = some decoded ∧ Rspend decoded w`, then `c.data`
decodes in `AspisX1` to some `req_v`, and if `req_v.public = .Withdrawal p_v`, then `w`
satisfies `WithdrawalWitnessMatchesVerifierPublic p_v decoded w`. -/
theorem runContext19_verifier_withdrawal_witness
    (dc : DataCells) (lc : LamportCells)
    (run : PaymentRun19) (c : EntryContext) (input : Input)
    (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact) (w : Wspend)
    (hrc : RunContext19 dc lc run c)
    (himg : EntryImage c input)
    (hd : SemanticPublicWire.parsePublic input.statement.pubBytes = some decoded)
    (hr : Rspend decoded w) :
    ∃ req_v : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1,
      AspisX1.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1 c.data =
        .ok (.Ok req_v) ∧
      ∀ p_v, req_v.public = .Withdrawal p_v →
        WithdrawalWitnessMatchesVerifierPublic p_v decoded w := by
  obtain ⟨_, _, _, _, ix, infos, returned, owned, current, bytes, _,
    _, _, _, _, hacc, howned, _, hceq⟩ := hrc
  subst hceq
  obtain ⟨owned', current', _, _, req_v, validated, pub_v, _, _, howned', _, _, _, hdec_v, hval_v, hpub_v, _, _, _, _, _, _⟩ :=
    concrete_result dc lc ix infos returned hacc
  have hop : (owned', current') = (owned, current) :=
    Result.ok_injective (howned'.symm.trans howned)
  cases hop
  refine ⟨req_v, hdec_v, ?_⟩
  intro p_v hreq_pub
  obtain ⟨req_v', auth, scanned, _, hdec_v', _, hrecon, _⟩ :=
    AspisRefine.Adapter.validate_asq8_success ix.program_id owned ix.data.slice current validated hval_v
  have hreq_eq : req_v' = req_v :=
    core.result.Result.Ok.inj (Result.ok_injective (hdec_v'.symm.trans hdec_v))
  subst hreq_eq
  have hstmt_eq :=
    AspisRefine.Adapter.reconstruct_asq8_statement_success req_v' auth scanned.candidate_afterstate
      validated.statement hrecon
  unfold AspisRefine.Adapter.reconstructedStatement at hstmt_eq
  rw [hreq_pub] at hstmt_eq
  have hpub_eq : pub_v = .Withdrawal p_v (AspisRefine.Adapter.authenticatedCommon auth scanned.candidate_afterstate).lane_transition := by
    rw [hstmt_eq] at hpub_v
    simp only [AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalStatementV1.semantic_public] at hpub_v
    exact (Result.ok_injective hpub_v).symm
  obtain ⟨s', pub', proof', hci, hinput_img⟩ := himg
  obtain ⟨val', hval', hs', hpub'⟩ := callerInputs_validate_eq _ s' pub' proof' hci
  have hval_eq : val' = validated :=
    core.result.Result.Ok.inj (Result.ok_injective (hval'.symm.trans hval_v))
  subst hval_eq
  subst hs'
  have hpub'_eq : pub' = pub_v := Result.ok_injective (hpub'.symm.trans hpub_v)
  subst hpub'_eq
  rw [hpub_eq] at hinput_img
  obtain ⟨mpub, _, habs, _, _, hstmt_mpub, _⟩ := hinput_img
  rw [hstmt_mpub] at hd
  have hm := withdrawal_witness_matches_emitted p_v
    (AspisRefine.Adapter.authenticatedCommon auth scanned.candidate_afterstate).lane_transition
    mpub decoded w habs hd hr
  exact ⟨hr, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1,
    hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2⟩

/-- Full Pool-to-Witness field match using `E2ERequestCodecBridge.pool_encode_verifier_decode_eq`
(ZERO contract hypotheses: ZERO `RequestCodecAgreement`, ZERO `sliceArrayNe`, ZERO `poolSliceArrayNe`):
binds the extracted `w : Wspend` directly to the Pool's own `inputs.request`
(`pub_pool : AspisX2...PoolV1WithdrawalPublicV1`). -/
theorem runContext19_pool_withdrawal_witness
    (dc : DataCells) (lc : LamportCells)
    (run : PaymentRun19) (c : EntryContext) (input : Input)
    (inputs : AspisX2.pair_forest.TerminalInputsV1)
    (pub_pool : AspisX2.aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact) (w : Wspend)
    (hload : AspisX2.pair_forest.load_terminal_inputs_v1 run.program run.accounts run.data = .ok (.Ok inputs))
    (hpub_pool : inputs.request.public = .Withdrawal pub_pool)
    (hrc : RunContext19 dc lc run c)
    (himg : EntryImage c input)
    (hd : SemanticPublicWire.parsePublic input.statement.pubBytes = some decoded)
    (hr : Rspend decoded w) :
    ∃ p_v : AspisX1.aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1,
      AspisRefine.Payment.Codecs.poolPoolV1WithdrawalPublicV1 p_v = pub_pool ∧
      WithdrawalWitnessMatchesVerifierPublic p_v decoded w ∧
      w.outputValue.val = pub_pool.amount.val ∧
      decoded.fee_amount.val = pub_pool.fee_amount.val ∧
      w.inputValue.val = w.outputValue.val + w.changeValue.val + pub_pool.fee_amount.val := by
  obtain ⟨req_v, hdec_v, hmatch_v⟩ :=
    runContext19_verifier_withdrawal_witness dc lc run c input decoded w hrc himg hd hr
  obtain ⟨inputs', _, _, _, ix, _, _, _, _, _, requestBytes,
    hload', _, henc, hdata_val, _, _, _, hceq⟩ := hrc
  have hinp_eq : inputs' = inputs :=
    core.result.Result.Ok.inj (Result.ok_injective (hload'.symm.trans hload))
  subst hinp_eq
  have henc_raw :
      AspisX2.aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1
        inputs'.request = .ok (.Ok requestBytes) :=
    (payout_encode_source inputs'.request requestBytes).mp henc
  have hcdata_val : c.data.val = requestBytes.val := by
    rw [hceq]
    exact hdata_val
  have hreq_map : AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalRequestV1 req_v = inputs'.request :=
    AspisE2E.CodecBridge.pool_encode_verifier_decode_eq inputs'.request requestBytes
      c.data req_v henc_raw hcdata_val hdec_v
  have hpub_map :
      AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalPaymentV1 req_v.public = .Withdrawal pub_pool := by
    have := congrArg AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1.public hreq_map
    simpa [AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalRequestV1, hpub_pool] using this
  cases hrv : req_v.public with
  | PrivateTransfer _ =>
    rw [hrv] at hpub_map
    simp [AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalPaymentV1] at hpub_map
  | Withdrawal p_v =>
    rw [hrv] at hpub_map
    simp only [AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalPaymentV1] at hpub_map
    have hp_eq : AspisRefine.Payment.Codecs.poolPoolV1WithdrawalPublicV1 p_v = pub_pool := by
      cases hpub_map; rfl
    have hm := hmatch_v p_v hrv
    have hamt : p_v.amount = pub_pool.amount := by
      rw [← hp_eq]; rfl
    have hfee : p_v.fee_amount = pub_pool.fee_amount := by
      rw [← hp_eq]; rfl
    exact ⟨p_v, hp_eq, hm, by rw [← hamt]; exact hm.2.1, by rw [← hfee]; exact hm.2.2.1,
      by rw [← hfee]; exact hm.2.2.2.1⟩

/-! ## 4. Lifting to `WithdrawAntecedent18` and `FeeAntecedent19` -/

/-- Any SPL withdrawal satisfying `WithdrawAntecedent18` gives BOTH:
(a) `Layer1Conclusion25` (exact token debit `plan.amount = pub_pool.amount * unit` to `a 13`,
    registered verifier, `VerifierConclusion25`), AND
(b) `HandlerSuccess19` on `Entry18 a`, hence a `RunContext19` verifier `EntryContext`! -/
theorem spl_withdrawal_handler_and_layer1
    (pool token : solana_pubkey.Pubkey)
    (a : Fin 18 → AspisX2.solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : AspisX2.solana_rent.Rent)
    (runtime runtimeOut : AspisX2.processor.SolanaPoolCpiRuntimeV1)
    (cells : AspisX2.PoolCellBytes) (lamports : AspisX2.PoolCellLamports)
    (root : AspisRefine.Payment.Execution21)
    (entryIx : AspisX2.solana_instruction.Instruction) (depth top : Usize) (n : Nat)
    (h : AspisRefine.BorrowFix18.WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut
      cells lamports root entryIx depth top n) :
    Layer1Conclusion25 pool token a data slot rent runtime runtimeOut root depth ∧
    HandlerSuccess19 ⟨pool, AspisRefine.BorrowFix18.Entry18 a, data, slot, rent, runtime, runtimeOut⟩ := by
  refine ⟨withdraw_layer1_25 pool token a data slot rent runtime runtimeOut
    cells lamports root entryIx depth top n h, ?_⟩
  exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- Any SPL fee-withdrawal satisfying `FeeAntecedent19` gives BOTH:
(a) `FeeLayer1Conclusion30` (exact token debits `plan.amount = pub_pool.amount * unit` to `a 13`
    and `fplan.amount = fee * unit` to `a 16`, registered verifier, `VerifierConclusion25`), AND
(b) `HandlerSuccess19` on `Entry19 a`, hence a `RunContext19` verifier `EntryContext`! -/
theorem spl_fee_withdrawal_handler_and_layer1
    (pool token : solana_pubkey.Pubkey)
    (a : Fin 19 → AspisX2.solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : AspisX2.solana_rent.Rent)
    (runtime runtimeOut : AspisX2.processor.SolanaPoolCpiRuntimeV1)
    (cells : AspisX2.PoolCellBytes) (lamports : AspisX2.PoolCellLamports)
    (root : AspisRefine.Payment.Execution21)
    (entryIx : AspisX2.solana_instruction.Instruction) (depth top : Usize) (n : Nat)
    (h : FeeAntecedent19 pool token a data slot rent runtime runtimeOut
      cells lamports root entryIx depth top n) :
    FeeLayer1Conclusion30 pool token a data slot rent runtime runtimeOut root depth ∧
    HandlerSuccess19 ⟨pool, AspisRefine.Fee27.Entry19 a, data, slot, rent, runtime, runtimeOut⟩ := by
  refine ⟨withdraw_fee_layer1_30 pool token a data slot rent runtime runtimeOut
    cells lamports root entryIx depth top n h, ?_⟩
  exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-! ## 5. Single-World SPL Sequence Debits-Backed Theorem (`sequence_solvency_fee58` + Verifier) -/

private theorem contribution4_debit_zero_of_not_mem
    (pool token key : solana_pubkey.Pubkey) (r : Receipt1) (h : pool ∉ r.2) :
    (contribution4 pool token key r).2.1 = 0 := by
  unfold contribution4
  split_ifs
  · rfl
  · cases hflow : decodedFlow4 r with
    | none => rfl
    | some v =>
      rcases v with ⟨minted, src, dst, amt⟩
      dsimp only
      split_ifs <;> first | rfl | exact absurd ‹pool ∈ r.2› h

private theorem contribution4_debit_zero_of_dst_eq
    (pool token key : solana_pubkey.Pubkey) (r : Receipt1) (src : solana_pubkey.Pubkey) (amt : Nat)
    (hop : instructionOp3 r = some (.transfer src key amt)) :
    (contribution4 pool token key r).2.1 = 0 := by
  unfold contribution4 decodedFlow4
  rw [hop]
  by_cases hprog : r.1.program_id ≠ token
  · simp [hprog]
  · by_cases hself : src = key
    · simp [hprog, hself]
    · by_cases hmem : pool ∈ r.2
      · simp [hprog, hself, hmem]
      · simp [hprog, hself, hmem]

private theorem scopedReceipts16_foreign_nil
    (pool token : solana_pubkey.Pubkey) (anc : List solana_pubkey.Pubkey) (e : Execution21)
    (hf : ForeignOnly43 pool token e) :
    scopedReceipts16 token anc e = [] := by
  induction e generalizing anc with
  | atom _ _ => rfl
  | seq a b iha ihb =>
    simp only [scopedReceipts16, iha anc hf.1, ihb anc hf.2, List.append_nil]
  | call ix infos sg b a s body ih =>
    simp only [scopedReceipts16]
    split_ifs with hs ht
    · exact absurd ht hf.2.1
    · exact ih (anc ++ [ix.program_id]) hf.2.2
    · rfl

private theorem scopedReceipts16_noPool_not_mem
    (pool token : solana_pubkey.Pubkey) (anc : List solana_pubkey.Pubkey) (e : Execution21)
    (hanc : pool ∉ anc) (hnp : AspisRefine.BorrowFix44.NoPool44 pool e) :
    ∀ r ∈ scopedReceipts16 token anc e, pool ∉ r.2 := by
  induction e generalizing anc with
  | atom _ _ => intro r hr; cases hr
  | seq a b iha ihb =>
    intro r hr
    simp only [scopedReceipts16, List.mem_append] at hr
    rcases hr with ha | hb
    · exact iha anc hanc hnp.1 r ha
    · exact ihb anc hanc hnp.2 r hb
  | call ix infos sg b a s body ih =>
    intro r hr
    simp only [scopedReceipts16] at hr
    split_ifs at hr with hs ht
    · simp only [List.mem_singleton] at hr
      subst hr; exact hanc
    · have hne : ix.program_id ≠ pool := hnp.1
      have hanc' : pool ∉ anc ++ [ix.program_id] := by
        simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨hanc, Ne.symm hne⟩
      exact ih (anc ++ [ix.program_id]) hanc' hnp.2 r hr
    · cases hr

private theorem debits16_eq_zero_of_all
    (pool token key : solana_pubkey.Pubkey) (rs : List Receipt1)
    (h : ∀ r ∈ rs, (contribution4 pool token key r).2.1 = 0) :
    debits16 pool token key rs = 0 := by
  unfold debits16
  induction rs with
  | nil => rfl
  | cons r rest ih =>
    simp only [List.map_cons, List.sum_cons, h r (List.mem_cons_self ..), Nat.zero_add]
    exact ih (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))

private theorem debits16_flatten_eq_zero
    (pool token key : solana_pubkey.Pubkey) (rss : List (List Receipt1))
    (h : ∀ rs ∈ rss, ∀ r ∈ rs, (contribution4 pool token key r).2.1 = 0) :
    debits16 pool token key rss.flatten = 0 := by
  apply debits16_eq_zero_of_all
  intro r hr
  obtain ⟨rs, hrs, hr'⟩ := List.mem_flatten.mp hr
  exact h rs hrs r hr'

private theorem rss_of_soleRoot
    (token : solana_pubkey.Pubkey) (root : Execution21)
    (t : ObservedTransaction13) (rss : List (List Receipt1))
    (hSole : t.2.map Prod.fst = [root])
    (hAsm : rss = t.2.map (fun r => scopedReceipts16 token [] r.1)) :
    rss.flatten = scopedReceipts16 token [] root := by
  cases h2 : t.2 with
  | nil => rw [h2] at hSole; cases hSole
  | cons p rest =>
    rw [h2] at hSole
    cases rest with
    | cons _ _ => simp at hSole
    | nil =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hSole
      rw [hAsm, h2, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, hSole]

private theorem contribution4_pool_debit_eq
    (pool token key dst : solana_pubkey.Pubkey) (ix : AspisX2.solana_instruction.Instruction) (amt : Nat)
    (hProg : ix.program_id = token)
    (hNe : key ≠ dst)
    (hOp : instructionOp3 (ix, [pool]) = some (.transfer key dst amt)) :
    (contribution4 pool token key (ix, [pool])).2.1 = amt := by
  unfold contribution4 decodedFlow4
  rw [hOp]
  have hProg' : ¬ ix.program_id ≠ token := not_not.mpr hProg
  have hNe' : ¬ (some key = some dst) := fun h => hNe (Option.some.inj h)
  simp [hProg', hNe']

/-- Single-world debit-backing predicate for one SPL transaction's receipt list `rss` under a fixed
SHA-256 oracle `H` (`RuntimeSha256Value.digest H`):
EITHER the transaction makes zero SPL vault debits (`debits16 pool token key rss.flatten = 0`),
OR it is a Pool withdrawal (`pub_pool.amount * unit`) or Pool fee withdrawal
(`pub_pool.amount * unit + pub_pool.fee_amount * funit`) backed by an accepted `AspisX1` proof
(`RunContext19 dc lc run c`, `rustVerdict H c = true`, `EntryImage c (callerImage d c)`) whose
public statement names that exact payout (`pub_pool`), AND every extracted valid spend witness
`w : Wspend` with `Rspend decoded w` matches `pub_pool` on exact withdrawal amount, relayer fee,
integer conservation, nullifier, anchor root, asset id, and change commitment. -/
def SplTxDebitsBackedSingleWorld
    (d : Input) (dc : DataCells) (lc : LamportCells) (H : Bytes → State)
    (pool token key : solana_pubkey.Pubkey)
    (rss : List (List Receipt1)) : Prop :=
  debits16 pool token key rss.flatten = 0 ∨
  ∃ (run : PaymentRun19) (c : EntryContext)
    (inputs : AspisX2.pair_forest.TerminalInputsV1)
    (pub_pool : AspisX2.aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (unit : U64),
    run.program = pool ∧
    AspisX2.pair_forest.load_terminal_inputs_v1 run.program run.accounts run.data = .ok (.Ok inputs) ∧
    inputs.request.public = .Withdrawal pub_pool ∧
    RunContext19 dc lc run c ∧
    rustVerdict H c = true ∧
    EntryImage c (callerImage d c) ∧
    (debits16 pool token key rss.flatten = pub_pool.amount.val * unit.val ∨
     ∃ funit : U64,
       debits16 pool token key rss.flatten =
         pub_pool.amount.val * unit.val + pub_pool.fee_amount.val * funit.val) ∧
    (∀ (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact) (w : Wspend),
      SemanticPublicWire.parsePublic (callerImage d c).statement.pubBytes = some decoded →
      Rspend decoded w →
      ∃ p_v : AspisX1.aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1,
        AspisRefine.Payment.Codecs.poolPoolV1WithdrawalPublicV1 p_v = pub_pool ∧
        WithdrawalWitnessMatchesVerifierPublic p_v decoded w ∧
        w.outputValue.val = pub_pool.amount.val ∧
        decoded.fee_amount.val = pub_pool.fee_amount.val ∧
        w.inputValue.val = w.outputValue.val + w.changeValue.val + pub_pool.fee_amount.val)

private theorem tx49_debits_backed_single_world
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (dc : DataCells) (lc : LamportCells)
    (response : AspisX2.InvocationSemantics)
    (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation (ConcreteVerifierAccepts dc lc) response))
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (H : Bytes → State)
    (runtime : AspisContracts.RuntimeSha256Value.digest H)
    {pool token key : solana_pubkey.Pubkey}
    {t : ObservedTransaction13} {rss : List (List Receipt1)}
    (x : Tx49 pool token t rss) (hVault : x.vault = key)
    (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
    (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6)
    (rowF : AspisContracts.SPL_LEGACY_EXEC21.frozenRefuses49 exec token)
    (trace : AspisRefine.Pool.VaultCons.Trace6.Raw6 writes exec x.root) :
    SplTxDebitsBackedSingleWorld d dc lc H pool token key rss := by
  cases x with
  | existingSamePage a data rent rt rtOut cells lamports root entryIx depth top n system ant frame f =>
    simp only [Tx49.vault] at hVault; subst hVault
    have hFull := AspisRefine.BorrowFix49.full_of_weak16 rowF trace ant
    obtain ⟨_, _, _, _, plan, _, _, _, _, _, _, _, _, hBuilt, hRec, _⟩ :=
      AspisRefine.BorrowFix18m.deposit_layer1_17m pool token a data rent rt rtOut cells lamports root
        entryIx depth top n hFull frame
    obtain ⟨amt, hOp⟩ := AspisRefine.BorrowFix16.transfer_class16 token (a 4).key (a 3).key (a 6).key (a 5).key
      plan.amount plan.decimals plan.instruction [pool] hBuilt
    left
    rw [rss_of_soleRoot token root t rss f.soleRoot f.receiptAssembly, hRec]
    unfold debits16
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    exact contribution4_debit_zero_of_dst_eq pool token (a 6).key (plan.instruction, [pool]) (a 4).key amt hOp
  | genesisProgramOwned system a data rent rt rtOut cells lamports root entryIx depth top ant frame f =>
    simp only [Tx49.vault] at hVault; subst hVault
    have hFull := AspisRefine.BorrowFix29.full_of_weak29 rowF trace ant
    obtain ⟨_, _, _, _, _, plan, _, _, _, _, _, _, _, _, hBuilt, hRec, _⟩ :=
      AspisRefine.BorrowFix29.deposit_layer1_29 pool token system a data rent rt rtOut cells lamports root
        entryIx depth top hFull frame
    obtain ⟨amt, hOp⟩ := AspisRefine.BorrowFix16.transfer_class16 token (a 4).key (a 3).key (a 6).key (a 5).key
      plan.amount plan.decimals plan.instruction [pool] hBuilt
    left
    rw [rss_of_soleRoot token root t rss f.soleRoot f.receiptAssembly, hRec]
    unfold debits16
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    exact contribution4_debit_zero_of_dst_eq pool token (a 6).key (plan.instruction, [pool]) (a 4).key amt hOp
  | rolloverProgramOwned system a data rent rt rtOut cells lamports root entryIx depth top ant frame f =>
    simp only [Tx49.vault] at hVault; subst hVault
    have hFull := AspisRefine.BorrowFix34.full_of_weak34 rowF trace ant
    obtain ⟨_, _, _, _, _, plan, _, _, _, _, _, _, _, _, hBuilt, hRec, _⟩ :=
      AspisRefine.BorrowFix34.deposit_layer1_34 pool token system a data rent rt rtOut cells lamports root
        entryIx depth top hFull frame
    obtain ⟨amt, hOp⟩ := AspisRefine.BorrowFix16.transfer_class16 token (a 5).key (a 4).key (a 7).key (a 6).key
      plan.amount plan.decimals plan.instruction [pool] hBuilt
    left
    rw [rss_of_soleRoot token root t rss f.soleRoot f.receiptAssembly, hRec]
    unfold debits16
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    exact contribution4_debit_zero_of_dst_eq pool token (a 7).key (plan.instruction, [pool]) (a 5).key amt hOp
  | genesisSystemCreated system a data rent rt rtOut cells lamports root entryIx depth top rows ant frame rowS f =>
    simp only [Tx49.vault] at hVault; subst hVault
    have hFull := AspisRefine.BorrowFix40G.full_of_weak40 rows.poolSystemTokenDistinct rows.systemMetas33
      rowS rowF trace ant
    obtain ⟨_, _, _, _, _, plan, _, _, _, _, _, _, _, _, hBuilt, hRec, _⟩ :=
      AspisRefine.BorrowFix40G.deposit_layer1_40_genesis pool token system a data rent rt rtOut cells
        lamports root entryIx depth top rows.poolSystemTokenDistinct rows.systemMetas33 hFull frame rowS
    obtain ⟨amt, hOp⟩ := AspisRefine.BorrowFix16.transfer_class16 token (a 4).key (a 3).key (a 6).key (a 5).key
      plan.amount plan.decimals plan.instruction [pool] hBuilt
    left
    rw [rss_of_soleRoot token root t rss f.soleRoot f.receiptAssembly, hRec]
    unfold debits16
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    exact contribution4_debit_zero_of_dst_eq pool token (a 6).key (plan.instruction, [pool]) (a 4).key amt hOp
  | rolloverSystemCreated system a data rent rt rtOut cells lamports root entryIx depth top rows ant frame rowS f =>
    simp only [Tx49.vault] at hVault; subst hVault
    have hFull := AspisRefine.BorrowFix40R.full_of_weak40 rows.poolSystemTokenDistinct rows.systemMetas33
      rowS rowF trace ant
    have hB := AspisRefine.BorrowFix40R.antecedentB40_of40 rows.poolSystemTokenDistinct rows.systemMetas33 hFull
    obtain ⟨_, _, _, _, _, plan, _, _, _, _, _, _, _, _, hBuilt, hRec, _⟩ :=
      AspisRefine.BorrowFix40R.deposit_layer1_40 pool token system a data rent rt rtOut cells
        lamports root entryIx depth top rows.poolSystemTokenDistinct hB frame rowS
    obtain ⟨amt, hOp⟩ := AspisRefine.BorrowFix16.transfer_class16 token (a 5).key (a 4).key (a 7).key (a 6).key
      plan.amount plan.decimals plan.instruction [pool] hBuilt
    left
    rw [rss_of_soleRoot token root t rss f.soleRoot f.receiptAssembly, hRec]
    unfold debits16
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    exact contribution4_debit_zero_of_dst_eq pool token (a 7).key (plan.instruction, [pool]) (a 5).key amt hOp
  | withdrawal a data slot rent rt rtOut cells lamports root entryIx depth top n system ant f =>
    simp only [Tx49.vault] at hVault; subst hVault
    have hFull := AspisRefine.BorrowFix24.full_of_weak24 rowF trace ant
    obtain ⟨hL1, hHand⟩ := spl_withdrawal_handler_and_layer1 pool token a data slot rent rt rtOut
      cells lamports root entryIx depth top n hFull
    obtain ⟨_, _, inputs, _, _, plan, _, _, _, pub_pool, _, hSrc, hPub, hProg, _, _, _, _,
      ⟨unit, _, hAmtEq⟩, _, _, hOp, hRec, _⟩ := hL1
    have hInj : Function.Injective (fun i : Fin 18 => (a i).key) := hFull.2.2.2.2.2.2.1
    have hNe : (a 12).key ≠ (a 13).key := fun heq => by
      have := hInj heq; exact absurd this (by decide)
    let run : PaymentRun19 := ⟨pool, AspisRefine.BorrowFix18.Entry18 a, data, slot, rent, rt, rtOut⟩
    obtain ⟨c, hrc⟩ := handler_context19 dc lc response boundary eqContract run hHand
    obtain ⟨hVerd, hImg⟩ := runContext19_callerImage D d ContractAny ContractReserve dc lc run c hrc H runtime
    have hLoad : AspisX2.pair_forest.load_terminal_inputs_v1 run.program run.accounts run.data = .ok (.Ok inputs) :=
      hSrc.1
    have hDeb : debits16 pool token (a 12).key rss.flatten = pub_pool.amount.val * unit.val := by
      rw [rss_of_soleRoot token root t rss f.soleRoot f.receiptAssembly, hRec]
      unfold debits16
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      rw [contribution4_pool_debit_eq pool token (a 12).key (a 13).key plan.instruction plan.amount.val
        hProg hNe hOp, hAmtEq]
    right
    refine ⟨run, c, inputs, pub_pool, unit, rfl, hLoad, hPub, hrc, hVerd, hImg, Or.inl hDeb, ?_⟩
    intro decoded w hParse hRspend
    exact runContext19_pool_withdrawal_witness dc lc run c (callerImage d c) inputs pub_pool
      decoded w hLoad hPub hrc hImg hParse hRspend

private theorem txClassFee58_debits_backed_single_world
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (dc : DataCells) (lc : LamportCells)
    (response : AspisX2.InvocationSemantics)
    (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation (ConcreteVerifierAccepts dc lc) response))
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (H : Bytes → State)
    (runtime : AspisContracts.RuntimeSha256Value.digest H)
    {pool token key : solana_pubkey.Pubkey} {initial : AspisX2.account_write.AccountCopyV1}
    {t : ObservedTransaction13} {rss : List (List Receipt1)}
    (hCls : TxClassFee58 pool token key initial t rss) :
    SplTxDebitsBackedSingleWorld d dc lc H pool token key rss := by
  cases hCls with
  | old h58 =>
    cases h58 with
    | checkpoint _ _ _ _ hAsm _ _ hPoolTok _ hRoots hPoolRoot hBodyOnly _ _ _ _ =>
      left
      apply debits16_flatten_eq_zero
      intro rs hrs
      rw [hAsm] at hrs
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hrs
      obtain ⟨ix, infos, sg, b, a, s, body, hEq⟩ := hRoots r hr
      have hIsPool := hPoolRoot r hr ix infos sg b a s body hEq
      have hFO := hBodyOnly r hr ix infos sg b a s body hEq
      rw [hEq]
      simp only [scopedReceipts16]
      split_ifs with hs ht
      · exact absurd (hIsPool.symm.trans ht) hPoolTok
      · rw [scopedReceipts16_foreign_nil pool token _ body hFO]; intro _ h; cases h
      · intro _ h; cases h
    | old h51 =>
      cases h51 with
      | kind x hVault writes exec rowF trace _ _ =>
        exact tx49_debits_backed_single_world D d ContractAny ContractReserve dc lc response boundary
          eqContract H runtime x hVault writes exec rowF trace
      | failed _ _ hRec _ _ _ =>
        left; rw [hRec]; rfl
      | foreign _ _ _ _ hAsm _ _ _ _ hForeignOnly _ _ _ _ =>
        left
        apply debits16_flatten_eq_zero
        intro rs hrs
        rw [hAsm] at hrs
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hrs
        rw [scopedReceipts16_foreign_nil pool token [] r.1 (hForeignOnly r hr)]
        intro _ h; cases h
      | token _ _ _ _ _ _ _ hAsm _ _ _ _ hNoPool _ _ _ _ _ _ _ _ =>
        left
        apply debits16_flatten_eq_zero
        intro rs hrs
        rw [hAsm] at hrs
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hrs
        intro rec hrec
        exact contribution4_debit_zero_of_not_mem pool token key rec
          (scopedReceipts16_noPool_not_mem pool token [] r.1 (by simp) (hNoPool r hr) rec hrec)
  | feeKind x hVault writes exec rowF trace _ _ =>
    cases x with
    | base x49 =>
      exact tx49_debits_backed_single_world D d ContractAny ContractReserve dc lc response boundary
        eqContract H runtime x49 hVault writes exec rowF trace
    | withdrawalFee a data slot rent rt rtOut cells lamports root entryIx depth top n system ant f =>
      simp only [TxFee49.vault] at hVault; subst hVault
      have hFull := AspisRefine.FeeL1.full_of_weak19 rowF trace ant
      obtain ⟨hL1, hHand⟩ := spl_fee_withdrawal_handler_and_layer1 pool token a data slot rent rt rtOut
        cells lamports root entryIx depth top n hFull
      obtain ⟨_, _, inputs, _, _, plan, fplan, _, _, _, pub_pool, _, _, fee, _, hSrc, hPub,
        hProg, _, _, _, _, ⟨unit, _, hAmtEq⟩, _, _, hOp, hFeeEq, _, _, _,
        hfProg, _, _, _, _, ⟨funit, _, hfAmtEq⟩, _, _, hfOp, hRec, _⟩ := hL1
      have hInj : Function.Injective (fun i : Fin 19 => (a i).key) := hFull.2.2.2.2.2.2.1
      have hNe13 : (a 12).key ≠ (a 13).key := fun heq => by
        have := hInj heq; exact absurd this (by decide)
      have hNe16 : (a 12).key ≠ (a 16).key := fun heq => by
        have := hInj heq; exact absurd this (by decide)
      have hFeeVal : fee = pub_pool.fee_amount := by
        unfold AspisX2.pair_forest.terminal_fee_v1 at hFeeEq
        rw [hPub] at hFeeEq
        exact (Prod.mk.inj (Result.ok_injective hFeeEq)).1.symm
      let run : PaymentRun19 := ⟨pool, AspisRefine.Fee27.Entry19 a, data, slot, rent, rt, rtOut⟩
      obtain ⟨c, hrc⟩ := handler_context19 dc lc response boundary eqContract run hHand
      obtain ⟨hVerd, hImg⟩ := runContext19_callerImage D d ContractAny ContractReserve dc lc run c hrc H runtime
      have hLoad : AspisX2.pair_forest.load_terminal_inputs_v1 run.program run.accounts run.data = .ok (.Ok inputs) :=
        hSrc.1
      have hDeb : debits16 pool token (a 12).key rss.flatten =
          pub_pool.amount.val * unit.val + pub_pool.fee_amount.val * funit.val := by
        rw [rss_of_soleRoot token root t rss f.soleRoot f.receiptAssembly, hRec]
        unfold debits16
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        rw [contribution4_pool_debit_eq pool token (a 12).key (a 13).key plan.instruction plan.amount.val
            hProg hNe13 hOp,
          contribution4_pool_debit_eq pool token (a 12).key (a 16).key fplan.instruction fplan.amount.val
            hfProg hNe16 hfOp,
          hAmtEq, hfAmtEq, hFeeVal]
      right
      refine ⟨run, c, inputs, pub_pool, unit, rfl, hLoad, hPub, hrc, hVerd, hImg, Or.inr ⟨funit, hDeb⟩, ?_⟩
      intro decoded w hParse hRspend
      exact runContext19_pool_withdrawal_witness dc lc run c (callerImage d c) inputs pub_pool
        decoded w hLoad hPub hrc hImg hParse hRspend

/-- **Single-World SPL Sequence Debits-Backed Headline (`spl_sequence_debits_backed_single_world`)**:
Over any SPL transaction sequence `ts` satisfying `Transactions13 ts before after` and the class
hypothesis `List.Forall₂ (TxClassFee58 pool token key initial) ts observations` in a fixed world `H`
(`RuntimeSha256Value.digest H`, plus the verifier CPI boundary `invokeForReturnData`, `poolPubkeyEq`,
and the two verifier library rows `ContractAny`, `ContractReserve`):
1. Deterministic physical SPL vault conservation holds (`SolvencyConclusion4 pool token key observations before after`).
2. Every transaction's SPL vault debits in `observations` are EITHER zero OR backed by an accepted
   `AspisX1` proof (`RunContext19`, `rustVerdict H c = true`, `EntryImage c (callerImage d c)`)
   whose public statement names that exact payout (`pub_pool`), such that every extracted valid
   `w : Wspend` (`Rspend decoded w`) matches `pub_pool` on exact withdrawal amount, relayer fee,
   integer conservation, nullifier, anchor root, asset id, and change commitment.

Note: Multi-oracle probabilistic lifting for SPL requires `SplHostParametricity` (defined in
`E2ENativeDebitsJoin.lean`), because `TxClassFee58` hardcodes `process_pair_forest_terminal_v1`
instead of `process_pair_forest_terminal_with_host_v1`. -/
theorem spl_sequence_debits_backed_single_world
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (dc : DataCells) (lc : LamportCells)
    (response : AspisX2.InvocationSemantics)
    (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation (ConcreteVerifierAccepts dc lc) response))
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (H : Bytes → State)
    (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (pool token key mint pda : solana_pubkey.Pubkey)
    (initial : AspisX2.account_write.AccountCopyV1)
    (ts : List ObservedTransaction13)
    (observations : Observations1)
    (before after : AspisX2.PhysicalAccountState)
    (init : Initial11 token mint pda initial)
    (start : before key = initial)
    (thread : Transactions13 ts before after)
    (classes : List.Forall₂ (TxClassFee58 pool token key initial) ts observations) :
    SolvencyConclusion4 pool token key observations before after ∧
    List.Forall₂ (fun _ rss => SplTxDebitsBackedSingleWorld d dc lc H pool token key rss)
      ts observations := by
  refine ⟨sequence_solvency_fee58 pool token key mint pda initial ts observations before after
    init start thread classes, ?_⟩
  exact classes.imp fun _ _ hCls =>
    txClassFee58_debits_backed_single_world D d ContractAny ContractReserve dc lc response boundary
      eqContract H runtime hCls

#check @runContext19_rustVerdict_true
#check @runContext19_callerImage
#check @runContext19_verifier_withdrawal_witness
#check @runContext19_pool_withdrawal_witness
#check @spl_withdrawal_handler_and_layer1
#check @spl_fee_withdrawal_handler_and_layer1
#check @spl_sequence_debits_backed_single_world
#print axioms runContext19_rustVerdict_true
#print axioms runContext19_verifier_withdrawal_witness
#print axioms runContext19_pool_withdrawal_witness
#print axioms spl_sequence_debits_backed_single_world

end AspisE2E.Custody
end
