import E2ENativeDebitsJoin
import AspisSemanticSourcePublic
import AspisAcceptanceParserCut
import AspisAcceptanceSemanticCut
import AspisParserAllocatedCut
import AspisParserBufferedPath
import AspisRRIdxFinalTable

/-!
# E2EPoolRRBridge — M-F2-1: a committed Pool terminal is an accepted redirect-game submission

End-to-end target F2, item M-F2-1 (`pool_to_rr_cpi_bridge`).

The redirect game of `redirect_resistance_wallet7_contract` (`AspisRRPageOut3Contract`) records a
submission `c : EntryContext` as the visible entry `.verdict (pubOfIdx d0 c) (rustVerdict H c)` and
reads its statement with `realSourceParser` (`parsePublic` of the publication's `pubBytes`, nullifier
`[s.nullifier]`).  This module connects that game to the translated Pool (`AspisX2`):

1. `verifier_call_statement`: for every oracle `H` and every verifier call that the Pool's terminal
   host makes under `oracleTerminalHost dc lc H` (`OracleTerminalVerifierCall`, the M-F1-1 CPI row),
   `rustVerdict H c = true`, the redirect parser PARSES the submission's statement
   (`realSourceParser.parse (pubOf d0 c).statement = some s`; proved from the verifier's own
   semantic verification, not assumed), and `s` is the image of the Pool's OWN request
   (`PoolStatementImage inputs.request s`: `s = toPublic (withdrawalWire (ver p) t)` or
   `toPublic (transferWire (ver p) t)` for the authenticated lane transition `t`).  The request
   identity uses M-F1-2 (`request_pool_encode_verifier_decode`, zero contract hypotheses).
2. `pool_to_rr_cpi_bridge`: the same from a committed Pool terminal transaction
   (`process_pair_forest_terminal_with_host_v1 ... (oracleTerminalHost dc lc H) ... = .ok (.Ok (), _, _)`).
3. `image_nullifier`, `withdrawal_image_fields`, `transfer_image_fields`: the image has the Pool's
   nullifier, pool, deployment domain, destination (withdrawal) / recipient commitment (transfer),
   amount, fee and fee payout account.
4. `e2e_pool_redirect_sub_idx` and `e2e_pool_redirect_mass_le`: the end-to-end Pool redirect event
   (a committed Pool terminal, whose verifier call is recorded in the campaign log, spends a nullifier
   of an honest statement while its own statement is not an honest one) is contained in the redirect
   game's `IdxRedirectContract realSourceParser` event, pointwise for every log, hence its mass under
   any law is at most the mass of `IdxRedirectContract`.

Retained (not discharged here): `ContractAny` (verifier row, also a premise of the redirect theorem);
the M-F1-1 CPI modelling choice that the Pool's verifier invocation is `oracleTerminalHost dc lc H`
(at the real SHA-256, `oracleVerifier_eq_stage2_owned_at_Hreal` identifies it with `stage2_owned`).
The alignment between a Pool terminal and a campaign submission is a CONJUNCT of the event, not a
hypothesis: Pool terminals whose verifier call is not a recorded submission are not counted.

Zero `sorry`, zero `native_decide`, zero new axioms.
-/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PoolRR

open Aeneas Aeneas.Std
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment
open AspisR1 OraclePortStoredExperimentC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisBlitzRustConv AspisBlitzRustConvW5
open AspisE2E.Verifier AspisE2E.Custody AspisE2E.NativeJoin AspisE2E.CodecBridge

attribute [local instance] Classical.propDecidable

/-! ## 1. The Pool request's statement image and nullifier -/

/-- `s` is the semantic statement emitted for the Pool's own request `r` with some lane transition
`t`: every request field (pool, deployment domain, nullifier, anchor, asset, change commitment,
fee, fee payout account, delivery digest, anchor sequence, and the withdrawal amount and destination
or the transfer recipient commitment) is the Pool's. -/
def PoolStatementImage
    (r : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (s : AspisRREnv.RealStatementTy) : Prop :=
  ∃ t : AspisRefine.Semantic.Transition,
    (∀ p, r.public = .Withdrawal p →
      s = AspisR1.SemanticPublicWire.toPublic
        (BindPublicEmission.withdrawalWire (verPoolV1WithdrawalPublicV1 p) t)) ∧
    (∀ p, r.public = .PrivateTransfer p →
      s = AspisR1.SemanticPublicWire.toPublic
        (BindPublicEmission.transferWire (verPoolV1PrivateTransferPublicV1 p) t))

/-- The nullifier carried by the Pool's request (either payment kind), in verifier form. -/
def poolRequestNullifier
    (r : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1) :
    Array AspisX1.aspis_core.field.M31 8#usize :=
  match (verPoolV1PairForestTerminalRequestV1 r).public with
  | .PrivateTransfer p => p.nullifier
  | .Withdrawal p => p.nullifier

theorem image_nullifier
    (r : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (s : AspisRREnv.RealStatementTy) (h : PoolStatementImage r s) :
    s.nullifier = absDigest (poolRequestNullifier r) := by
  obtain ⟨t, hw, ht⟩ := h
  cases hr : r.public with
  | PrivateTransfer p =>
    rw [ht p hr]
    simp only [poolRequestNullifier, verPoolV1PairForestTerminalRequestV1, hr,
      verPoolV1PairForestTerminalPaymentV1] <;> rfl
  | Withdrawal p =>
    rw [hw p hr]
    simp only [poolRequestNullifier, verPoolV1PairForestTerminalRequestV1, hr,
      verPoolV1PairForestTerminalPaymentV1] <;> rfl

/-- Field list of a withdrawal image: kind, nullifier, pool, deployment domain, destination token
account, amount, fee and fee payout account are the Pool request's. -/
theorem withdrawal_image_fields
    (p : AspisX2.aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (t : AspisRefine.Semantic.Transition) :
    let s := AspisR1.SemanticPublicWire.toPublic
      (BindPublicEmission.withdrawalWire (verPoolV1WithdrawalPublicV1 p) t)
    s.variant = .withdrawal ∧
    s.nullifier = absDigest (verPoolV1WithdrawalPublicV1 p).nullifier ∧
    s.pool = (verPoolV1WithdrawalPublicV1 p).pool.val.map byteAbs ∧
    s.deploymentDomain = (verPoolV1WithdrawalPublicV1 p).deployment_domain.val.map byteAbs ∧
    s.destination = some ((verPoolV1WithdrawalPublicV1 p).destination_token_account.val.map byteAbs) ∧
    s.withdrawalAmount = some (absM31 (verPoolV1WithdrawalPublicV1 p).amount) ∧
    s.fee_amount = BindPublicEmission.absWord (verPoolV1WithdrawalPublicV1 p).fee_amount ∧
    s.fee_payout_token_account =
      BindPublicEmission.absBytes32 (verPoolV1WithdrawalPublicV1 p).fee_payout_token_account := by
  intro s
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Field list of a private-transfer image: kind, nullifier, recipient commitment, pool, deployment
domain, no destination, no amount, fee and fee payout account are the Pool request's. -/
theorem transfer_image_fields
    (p : AspisX2.aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
    (t : AspisRefine.Semantic.Transition) :
    let s := AspisR1.SemanticPublicWire.toPublic
      (BindPublicEmission.transferWire (verPoolV1PrivateTransferPublicV1 p) t)
    s.variant = .privateTransfer ∧
    s.nullifier = absDigest (verPoolV1PrivateTransferPublicV1 p).nullifier ∧
    s.recipient = some (absDigest (verPoolV1PrivateTransferPublicV1 p).recipient_commitment) ∧
    s.pool = (verPoolV1PrivateTransferPublicV1 p).pool.val.map byteAbs ∧
    s.deploymentDomain = (verPoolV1PrivateTransferPublicV1 p).deployment_domain.val.map byteAbs ∧
    s.destination = none ∧ s.withdrawalAmount = none ∧
    s.fee_amount = BindPublicEmission.absWord (verPoolV1PrivateTransferPublicV1 p).fee_amount ∧
    s.fee_payout_token_account =
      BindPublicEmission.absBytes32 (verPoolV1PrivateTransferPublicV1 p).fee_payout_token_account := by
  intro s
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 2. The bridge: verifier call ⇒ accepted submission with the Pool's statement -/

/-- **Verifier call to accepted redirect submission.**  For EVERY oracle `H` (no
`RuntimeSha256Value` premise), any verifier call made by the Pool's terminal host
`oracleTerminalHost dc lc H` on the Pool-encoded request bytes is accepted by the redirect game's
verdict (`rustVerdict H c = true`), its publication's statement parses under the redirect parser,
and the parsed statement is the image of the Pool's own request.  Only premise: `ContractAny`. -/
theorem verifier_call_statement
    (D : LiteralByteProtocol.Decoder) (d0 : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (H : Bytes → State)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice AspisX2.solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (c : EntryContext)
    (hcall : OracleTerminalVerifierCall H program_id accounts instruction_data c) :
    ∃ (inputs : AspisX2.pair_forest.TerminalInputsV1) (s : AspisRREnv.RealStatementTy),
      AspisX2.pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data =
        .ok (.Ok inputs) ∧
      rustVerdict H c = true ∧
      AspisRREnv.realSourceParser.parse (AspisRRRustCtx.pubOf d0 c).statement = some s ∧
      PoolStatementImage inputs.request s := by
  obtain ⟨inputs, requestBytes, bytes, hLoad, hEnc, hData, hStage⟩ := hcall
  obtain ⟨hVerdict, _, himg⟩ := stage2_entry_ok_rustVerdict_true D d0 ContractAny H c bytes hStage
  obtain ⟨s0, pub_v, proof, hci, hfin⟩ :=
    entry_caller_inputs (finish (dig H)) c.program_id c.accounts c.data c.current_slot bytes hStage
  obtain ⟨validated, hval_v, hs_eq, hpub_v⟩ := callerInputs_validate_eq c s0 pub_v proof hci
  subst hs_eq
  obtain ⟨req_v, auth, scanned, _, hdec_v, _, hrecon, _⟩ :=
    AspisRefine.Adapter.validate_asq8_success c.program_id c.accounts c.data c.current_slot
      validated hval_v
  have hstmt_eq :=
    AspisRefine.Adapter.reconstruct_asq8_statement_success req_v auth scanned.candidate_afterstate
      validated.statement hrecon
  -- the selected image of `c` has the same caller tuple
  obtain ⟨s', pub', proof', hci', hinput_img⟩ := himg
  have heq_ci : (s', pub', proof') = (validated.statement, pub_v, proof) :=
    core.result.Result.Ok.inj (Result.ok_injective (hci'.symm.trans hci))
  have hpub'_eq : pub' = pub_v := (Prod.mk.inj (Prod.mk.inj heq_ci).2).1
  rw [hpub'_eq] at hinput_img
  obtain ⟨mpub, _, habs, _, _, hstmt_mpub, _⟩ := hinput_img
  -- parse success from the verifier's own semantic verification
  have hhook := finish_success (dig H) validated.statement pub_v proof bytes hfin
  obtain ⟨_, prepared, gout, scratch, _, source, _, _, hpath, _, hcont, _⟩ :=
    AspisRefine.Parser.verify_success_parser_cut (dig H) pub_v proof () .NONE hhook
  obtain ⟨sem, hs, _⟩ :=
    AspisRefine.Parser.prepare_prefix_success (dig H) pub_v () .NONE _ gout source prepared hcont
  have buffered := AspisRefine.Parser.allocated_cut_buffered proof scratch source hpath
  have nativePrefix := (AspisRefine.Parser.packed_buffered_path_iff proof source).mp buffered
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hprefix⟩ := nativePrefix
  have hverify := AspisRefine.Parser.prefix_semantic_call (dig H) pub_v () source sem hprefix hs
  obtain ⟨decoded, hd⟩ :=
    AspisRefine.Messages.source_public_parsed H pub_v mpub source.1.semantic sem habs hverify
  have hparse : AspisRREnv.realSourceParser.parse (AspisRRRustCtx.pubOf d0 c).statement =
      some decoded := by
    show AspisR1.SemanticPublicWire.parsePublic (callerImage d0 c).statement.pubBytes = some decoded
    rw [hstmt_mpub]
    exact hd
  -- the verifier's decoded request is the Pool's request (M-F1-2)
  have hsl : c.data = Array.to_slice requestBytes := by
    apply Aeneas.Std.Slice.ext
    simpa [Array.to_slice] using hData
  have hV := request_pool_encode_verifier_decode inputs.request requestBytes hEnc
  rw [← hsl] at hV
  have hreq : req_v = verPoolV1PairForestTerminalRequestV1 inputs.request :=
    core.result.Result.Ok.inj (Result.ok_injective (hdec_v.symm.trans hV))
  refine ⟨inputs, decoded, hLoad, hVerdict, hparse,
    (AspisRefine.Adapter.authenticatedCommon auth scanned.candidate_afterstate).lane_transition, ?_, ?_⟩
  · intro p hp
    have hreq_pub : req_v.public = .Withdrawal (verPoolV1WithdrawalPublicV1 p) := by
      rw [hreq]
      simp only [verPoolV1PairForestTerminalRequestV1, hp, verPoolV1PairForestTerminalPaymentV1]
    have hst : validated.statement =
        AspisRefine.Adapter.reconstructedStatement req_v auth scanned.candidate_afterstate := hstmt_eq
    unfold AspisRefine.Adapter.reconstructedStatement at hst
    rw [hreq_pub] at hst
    have hpub_eq : pub_v = .Withdrawal (verPoolV1WithdrawalPublicV1 p)
        (AspisRefine.Adapter.authenticatedCommon auth scanned.candidate_afterstate).lane_transition := by
      rw [hst] at hpub_v
      simp only [AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalStatementV1.semantic_public] at hpub_v
      exact (Result.ok_injective hpub_v).symm
    rw [hpub_eq] at habs
    exact (emitted_withdrawal_decoded_eq _ _ mpub decoded habs hd).1
  · intro p hp
    have hreq_pub : req_v.public = .PrivateTransfer (verPoolV1PrivateTransferPublicV1 p) := by
      rw [hreq]
      simp only [verPoolV1PairForestTerminalRequestV1, hp, verPoolV1PairForestTerminalPaymentV1]
    have hst : validated.statement =
        AspisRefine.Adapter.reconstructedStatement req_v auth scanned.candidate_afterstate := hstmt_eq
    unfold AspisRefine.Adapter.reconstructedStatement at hst
    rw [hreq_pub] at hst
    have hpub_eq : pub_v = .Transfer (verPoolV1PrivateTransferPublicV1 p)
        (AspisRefine.Adapter.authenticatedCommon auth scanned.candidate_afterstate).lane_transition := by
      rw [hst] at hpub_v
      simp only [AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalStatementV1.semantic_public] at hpub_v
      exact (Result.ok_injective hpub_v).symm
    rw [hpub_eq] at habs
    exact emitted_transfer_decoded_eq _ _ mpub decoded habs hd

/-- **M-F2-1 (`pool_to_rr_cpi_bridge`).**  Every committed Pool terminal transaction
(`process_pair_forest_terminal_with_host_v1` returns `Ok` with the terminal host
`oracleTerminalHost dc lc H`) makes a verifier call `c` on the exact Pool-encoded request bytes,
and `c`, as a redirect-game submission in world `H`, is ACCEPTED (`rustVerdict H c = true`), its
publication `pubOfIdx d0 c` parses to a statement `s` that is the Pool request's image, so `s` has
the Pool's nullifier and the Pool's pool, amount, destination / recipient, fee and deployment domain
(`withdrawal_image_fields`, `transfer_image_fields`). -/
theorem pool_to_rr_cpi_bridge
    {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
    (dc : DataCells) (lc : LamportCells) (H : Bytes → State)
    (D : LiteralByteProtocol.Decoder) (d0 : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice AspisX2.solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (current_slot : U64) (rent : AspisX2.solana_rent.Rent)
    (runtime runtimeOut : R) (host hostOut : Unit)
    (hEntry : AspisX2.pair_forest.process_pair_forest_terminal_with_host_v1
      inst (oracleTerminalHost dc lc H) program_id accounts instruction_data current_slot rent
        runtime host = .ok (.Ok (), runtimeOut, hostOut)) :
    ∃ (inputs : AspisX2.pair_forest.TerminalInputsV1) (c : EntryContext)
      (s : AspisRREnv.RealStatementTy),
      AspisX2.pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data =
        .ok (.Ok inputs) ∧
      OracleTerminalVerifierCall H program_id accounts instruction_data c ∧
      rustVerdict H c = true ∧
      AspisRREnv.realSourceParser.parse
        (AspisRRIdxGame.wireIStatement (AspisRRIdxFinal.pubOfIdx d0 c)) = some s ∧
      PoolStatementImage inputs.request s ∧
      s.nullifier = absDigest (poolRequestNullifier inputs.request) := by
  obtain ⟨c, hcall⟩ := oracleTerminalHost_extracts_entry inst dc lc H program_id accounts
    instruction_data current_slot rent runtime runtimeOut host hostOut hEntry
  obtain ⟨inputs, s, hLoad, hV, hparse, himage⟩ :=
    verifier_call_statement D d0 ContractAny H program_id accounts instruction_data c hcall
  exact ⟨inputs, c, s, hLoad, hcall, hV, hparse, himage, image_nullifier _ _ himage⟩

/-! ## 3. The end-to-end Pool redirect event and its inclusion in the redirect event -/

/-- One Pool terminal instruction: accounts, instruction data, slot, rent and runtime states. -/
structure PoolTerminalCall (R : Type) where
  program_id : solana_pubkey.Pubkey
  accounts : Slice AspisX2.solana_account_info.AccountInfo
  data : Slice U8
  slot : U64
  rent : AspisX2.solana_rent.Rent
  runtime : R
  runtimeOut : R

/-- The Pool terminal instruction returns `Ok` (the transaction's effects are committed) with its
verifier CPI modelled as `oracleTerminalHost dc lc H` (the M-F1-1 CPI row). -/
def PoolTerminalCommitted {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
    (dc : DataCells) (lc : LamportCells) (H : Bytes → State) (t : PoolTerminalCall R) : Prop :=
  AspisX2.pair_forest.process_pair_forest_terminal_with_host_v1 inst (oracleTerminalHost dc lc H)
    t.program_id t.accounts t.data t.slot t.rent t.runtime () = .ok (.Ok (), t.runtimeOut, ())

/-- **End-to-end Pool redirect event** on a redirect-game log `L` in world `H`: some committed Pool
terminal `t ∈ calls` whose verifier call `c` is recorded in the campaign log as its submission
(`(visible L)[k]? = some (.verdict (pubOfIdx d0 c) (rustVerdict H c))`, the entry `fnGame` writes
for the submission `c`), whose own statement is NOT an honest statement of the log, and whose Pool
request nullifier IS the nullifier of an honest statement of the log. -/
def E2EPoolTerminalRedirect {R Ctx : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
    (dc : DataCells) (lc : LamportCells) (d0 : Input) (H : Bytes → State)
    (calls : List (PoolTerminalCall R))
    (L : List (HonestCall.Entry AspisRR.Public ManySpend.Request AspisRRIdxGame.WireI Bytes State Ctx)) :
    Prop :=
  ∃ t ∈ calls, ∃ (inputs : AspisX2.pair_forest.TerminalInputsV1) (c : EntryContext) (k : Nat),
    PoolTerminalCommitted inst dc lc H t ∧
    AspisX2.pair_forest.load_terminal_inputs_v1 t.program_id t.accounts t.data = .ok (.Ok inputs) ∧
    OracleTerminalVerifierCall H t.program_id t.accounts t.data c ∧
    (HonestCall.visible L)[k]? =
      some (.verdict (AspisRRIdxFinal.pubOfIdx d0 c) (rustVerdict H c)) ∧
    (∀ s, AspisRREnv.realSourceParser.parse
        (AspisRRIdxGame.wireIStatement (AspisRRIdxFinal.pubOfIdx d0 c)) = some s →
      s ∉ AspisRR.RealStatement.honestBook AspisRREnv.realSourceParser L) ∧
    ∃ u ∈ AspisRR.RealStatement.honestBook AspisRREnv.realSourceParser L,
      u.nullifier = absDigest (poolRequestNullifier inputs.request)

/-- Pointwise inclusion: the end-to-end Pool redirect event implies the redirect game's
`IdxRedirectContract realSourceParser` event on the same log.  Uses the bridge (verdict `true`,
parse success, Pool nullifier); only premise `ContractAny`. -/
theorem e2e_pool_redirect_sub_idx {R Ctx : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
    (dc : DataCells) (lc : LamportCells) (D : LiteralByteProtocol.Decoder) (d0 : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (H : Bytes → State) (calls : List (PoolTerminalCall R))
    (L : List (HonestCall.Entry AspisRR.Public ManySpend.Request AspisRRIdxGame.WireI Bytes State Ctx))
    (h : E2EPoolTerminalRedirect inst dc lc d0 H calls L) :
    AspisRRIdxGame.IdxRedirectContract AspisRREnv.realSourceParser L := by
  obtain ⟨t, _, inputs, c, k, _, hLoad, hcall, hk, hfresh, u, hu, hnull⟩ := h
  obtain ⟨inputs', s, hLoad', hV, hparse, himage⟩ :=
    verifier_call_statement D d0 ContractAny H t.program_id t.accounts t.data c hcall
  have hi : inputs' = inputs :=
    core.result.Result.Ok.inj (Result.ok_injective (hLoad'.symm.trans hLoad))
  subst hi
  rw [hV] at hk
  have hparse' : AspisRREnv.realSourceParser.parse
      (AspisRRIdxGame.wireIStatement (AspisRRIdxFinal.pubOfIdx d0 c)) = some s := hparse
  unfold AspisRRIdxGame.IdxRedirectContract AspisRRIdxGame.FnRedirectContract
    AspisRRIdxGame.FnContractAt
  refine ⟨k, AspisRRIdxFinal.pubOfIdx d0 c, s, hk, hparse', hfresh s hparse', u, hu, ?_⟩
  show ∃ nf, nf ∈ AspisRREnv.realSourceParser.nullifiers s ∧
    nf ∈ AspisRREnv.realSourceParser.nullifiers u
  refine ⟨s.nullifier, ?_, ?_⟩
  · simp [AspisRREnv.realSourceParser]
  · have hs := image_nullifier _ _ himage
    simp [AspisRREnv.realSourceParser, hs, hnull]

/-- Mass form: under any law on draws, with Pool terminals `calls d` and log `logOf d` chosen as any
functions of the draw, the end-to-end Pool redirect mass is at most the redirect-contract mass. -/
theorem e2e_pool_redirect_mass_le {R Ctx Seed : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
    (dc : DataCells) (lc : LamportCells) (D : LiteralByteProtocol.Decoder) (d0 : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (law : HonestCall.Law (HonestCall.Draw Unit Bytes State Seed))
    (calls : HonestCall.Draw Unit Bytes State Seed → List (PoolTerminalCall R))
    (logOf : HonestCall.Draw Unit Bytes State Seed →
      List (HonestCall.Entry AspisRR.Public ManySpend.Request AspisRRIdxGame.WireI Bytes State Ctx)) :
    law.mass (fun d => E2EPoolTerminalRedirect inst dc lc d0 d.oracle (calls d) (logOf d)) ≤
      law.mass (fun d => AspisRRIdxGame.IdxRedirectContract AspisRREnv.realSourceParser (logOf d)) :=
  AspisRR.RealComposition.mass_mono law _ _
    (fun d h => e2e_pool_redirect_sub_idx inst dc lc D d0 ContractAny d.oracle (calls d) (logOf d) h)

/-! ## 4. Relative non-vacuity: a committed terminal matched to an accepted campaign submission -/

/-- For ANY committed Pool terminal in world `H` (premise `hEntry`) and ANY instantiation of the
redirect game's functional components, the one-submission campaign that submits the terminal's
verifier call `c` produces, in every draw with oracle `H`, exactly the visible log
`[.verdict (pubOfIdx d0 c) true]`: an ACCEPTED submission whose statement parses to the Pool
request's image with the Pool's nullifier.  Relative: the committed terminal is a premise. -/
theorem committed_terminal_accepted_submission
    {R Secrets W Seed Coins Store Ctx : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
    (dc : DataCells) (lc : LamportCells) (H : Bytes → State)
    (D : LiteralByteProtocol.Decoder) (d0 : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice AspisX2.solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (current_slot : U64) (rent : AspisX2.solana_rent.Rent)
    (runtime runtimeOut : R)
    (hEntry : AspisX2.pair_forest.process_pair_forest_terminal_with_host_v1
      inst (oracleTerminalHost dc lc H) program_id accounts instruction_data current_slot rent
        runtime () = .ok (.Ok (), runtimeOut, ()))
    (publicOf : Secrets → Ctx → ManySpend.Request → AspisRR.Public)
    (allowed : Ctx → ManySpend.Request → Prop) (allowedDec : ∀ c r, Decidable (allowed c r))
    (realCoins : Seed → Coins)
    (F : ManySpend.Request → (Bytes → State) → Coins → Store →
      HonestCall.Reply AspisRRIdxGame.WireI × Store)
    (contextStep : Ctx → Ctx → Ctx)
    (own : Nat → Ctx → AspisRR.Public → W →
      HonestCall.Program Bytes State (HonestCall.Reply AspisRRIdxGame.WireI))
    (initial : Store) (ctx0 : Ctx) (d : HonestCall.Draw Secrets Bytes State Seed)
    (hd : d.oracle = H) :
    ∃ (inputs : AspisX2.pair_forest.TerminalInputsV1) (c : EntryContext)
      (s : AspisRREnv.RealStatementTy),
      AspisX2.pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data =
        .ok (.Ok inputs) ∧
      OracleTerminalVerifierCall H program_id accounts instruction_data c ∧
      HonestCall.visible
        (AspisRRIdxGame.fnLog publicOf allowed allowedDec realCoins F contextStep
          (AspisRRIdxFinal.pubOfIdx d0) rustVerdict own initial ctx0
          (.submit (.done c) (fun _ => .stop true)) d) =
        [.verdict (AspisRRIdxFinal.pubOfIdx d0 c) true] ∧
      AspisRREnv.realSourceParser.parse
        (AspisRRIdxGame.wireIStatement (AspisRRIdxFinal.pubOfIdx d0 c)) = some s ∧
      PoolStatementImage inputs.request s ∧
      s.nullifier = absDigest (poolRequestNullifier inputs.request) := by
  obtain ⟨inputs, c, s, hLoad, hcall, hV, hparse, himage, hnull⟩ :=
    pool_to_rr_cpi_bridge inst dc lc H D d0 ContractAny program_id accounts instruction_data
      current_slot rent runtime runtimeOut () () hEntry
  refine ⟨inputs, c, s, hLoad, hcall, ?_, hparse, himage, hnull⟩
  have hV' : rustVerdict d.oracle c = true := by rw [hd]; exact hV
  simp [AspisRRIdxGame.fnLog, AspisRRIdxGame.fnExecution, AspisRRIdxGame.fnGame, HonestCall.lift,
    HonestCall.Trace.bind, HonestCall.Trace.run, HonestCall.visible, HonestCall.visibleEntry, hV']

#check @verifier_call_statement
#check @pool_to_rr_cpi_bridge
#check @e2e_pool_redirect_sub_idx
#check @e2e_pool_redirect_mass_le
#check @committed_terminal_accepted_submission
#print axioms image_nullifier
#print axioms withdrawal_image_fields
#print axioms transfer_image_fields
#print axioms verifier_call_statement
#print axioms pool_to_rr_cpi_bridge
#print axioms e2e_pool_redirect_sub_idx
#print axioms e2e_pool_redirect_mass_le
#print axioms committed_terminal_accepted_submission

end AspisE2E.PoolRR
end
