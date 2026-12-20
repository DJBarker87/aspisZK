import E2EAssembly
import E2EF16HostParam
import E2EOracleRow

/-!
# E2EClose — discharge of `hSpendCovers` (T03, T08, T14 index map) for the native end-to-end theorem

TARGET: landing branch `codex/landing-hvzk-20261210` (`1fe32599635`) with asm-glue (`18b083f6a59`) and
f16-hparam (`fa0e6ea0913`) merged; QUICK prover translation, 32-bit wasm page; Pool translation `AspisX2`,
verifier translation `AspisX1`.  Branch `codex/e2e-close-20261210`.

Contents.

1. T03: `rspend_spendRelationCore`.  The extractor's relation `SpendRelation.Rspend` (over
   `SpendRelation.Wspend`) implies M-F1-7's `SpendRelationCore` of the projected witness `toSW w`.
2. `spendRelationCore_congr`.  `SpendRelationCore pub w` depends only on twelve fields of `pub`
   (`CoreAgree`); the lane-snapshot fields (`nextPairIndex`, frontiers, `nextRoot`), `delivery_digest` and
   `anchor_sequence` do not enter it.
3. `decoded_coreAgree`.  If a verifier context `c` carries the Pool encoding of a terminal request and the
   oracle-`H` verifier entry accepts it (`RequestSubmittedAt`), then the statement the extractor's
   relation is about (the parse of `c`'s entry-image public bytes) agrees on those twelve fields with the
   Pool ledger's public statement `terminalInputsToPublic inputs` of every `inputs` carrying that request.
   This is the wire/codec identification (no premise: codec bridge `pool_encode_verifier_decode_eq` and
   `emitted_{transfer,withdrawal}_decoded_eq`).
4. T08 + T14 index map: the ledger witness map `extWOf` (per oracle `H`, per ledger index `i`: the ONE
   campaign extractor, `extractWords` on the run view of a campaign submission that carries the
   terminal's request) and `spendCovers_of_submitted`: on `¬ BadExtractV` every terminal event of every
   master's ledger has `extWOf … i = some w` with `SpendRelationCore pub w`.  This DISCHARGES the
   former premise `hSpendCovers` of `e2e_funds_theorem_native`, from the experiment-identification
   premise `TerminalRootsSubmitted` (below) and the adopted verifier row `ContractAny`.
5. `e2e_funds_theorem_native_closed`: the native headline with `hSpendCovers` replaced by
   `hExtW` (definition of the witness map as the extractor projection) and `hSubmitted`.

`TerminalRootsSubmitted` is the per-`H` experiment-definition premise (model premise C6, of the kind of
M-F1-3's `NativeCampaignAligned` and f16-hparam's `TerminalsPaired`): every committed Pool terminal root
of the master, in the world-`H` sequence, has its request among the campaign submissions, accepted by the
world-`H` verifier.  It is quantified only over roots of the forward run (membership in the committed
transactions of the master's own sequence).  It is implied by f16-hparam's `TerminalSubmissionAt`
(`requestSubmittedAt_of_terminalSubmissionAt`).

No `sorry`, no `native_decide`, no new axiom.
-/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.Close

open Aeneas Aeneas.Std
open AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Adapter
open AspisRefine.Pool
open AspisR1 OraclePortStoredExperimentC4 SpendRelation
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisRefine.Extension AspisRefine.Pool.VaultConfig.Sequence13
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisBlitzRustEmb AspisBlitzRustFinal AspisBlitzRustClean
open AspisE2E.Verifier AspisE2E.Custody AspisE2E.NativeJoin AspisE2E.ExtractionRestated AspisE2E.ExtractionCampaign
open AspisE2E.TerminalAppendRun AspisE2E.TerminalAppend AspisE2E.LaneCodec AspisE2E.AppendDischarge
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.Payment.Codecs
open AspisE2E.F16HostParam
open AspisE2E.UtxoConservation (SpendWitness SpendRelationCore InputWitnessRel LedgerEvent)
open AspisE2E.PoolLedgerRefinement (terminalInputsToPublic projectTxSeq txEvents rootEvents rootToEvent
  RootTerminalWitness RootDepositWitness projectF16Seq)
open AspisE2E.CheckpointRoots (terminalPoolBytes)
open AspisE2E.CampaignConservation (SpendExtractionCoversTerminals_HVZK)
open AspisE2E.CostK (BadExtractV campaignRunsV domV)

attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean R0C.V3.hitsChain3 GenericNoHit.hitFrom
  LiteralClassifier.bad AspisAcceptance.bad AspisR33.exp AspisR33.transcriptR33

/-! ## 1. T03: `Rspend → SpendRelationCore` -/

/-- Field-for-field image of the extractor's witness type in M-F1-7's witness type. -/
def toSW (w : Wspend) : SpendWitness where
  inputValue := w.inputValue
  outputValue := w.outputValue
  changeValue := w.changeValue
  sk := w.sk
  salt := w.salt
  path := w.path
  pair := w.pair
  recipientOwner := w.recipientOwner
  recipientSalt := w.recipientSalt
  changeOwner := w.changeOwner
  changeSalt := w.changeSalt

theorem merkleRootAux_eq (cur : R0P.Digest AspisV8R15.ExactTowerBase.M31Exact)
    (path : Fin 24 → Bool × R0P.Digest AspisV8R15.ExactTowerBase.M31Exact) :
    ∀ n, R0P.merkleRootAux cur path n = AspisE2E.UtxoConservation.merkleRootAux cur path n
  | 0 => rfl
  | n + 1 => by
    have ih := merkleRootAux_eq cur path n
    unfold R0P.merkleRootAux AspisE2E.UtxoConservation.merkleRootAux
    rw [ih]
    rfl

/-- **T03.**  The extractor's spend relation implies M-F1-7's `SpendRelationCore` (it drops only
`AppendBinding`, which M-F1-6 consumes). -/
theorem rspend_spendRelationCore (pub : R0P.Public AspisV8R15.ExactTowerBase.M31Exact) (w : Wspend)
    (h : Rspend pub w) : SpendRelationCore pub (toSW w) := by
  obtain ⟨hc, hrel, hval, hch, hvar, _⟩ := h
  refine ⟨hc, ⟨hrel.valid, hrel.spendable, hrel.commitment, hrel.sibling, hrel.nullifier, ?_⟩,
    hval, hch, hvar⟩
  have hm := hrel.membership
  unfold R0P.merkleRoot at hm
  rw [merkleRootAux_eq] at hm
  exact hm

/-! ## 2. `SpendRelationCore` depends on twelve fields of the public statement -/

/-- Agreement on the fields of `R0P.Public` that `SpendRelationCore` reads. -/
def CoreAgree (p q : R0P.Public AspisV8R15.ExactTowerBase.M31Exact) : Prop :=
  p.variant = q.variant ∧ p.anchor = q.anchor ∧ p.nullifier = q.nullifier ∧ p.assetId = q.assetId ∧
  p.recipient = q.recipient ∧ p.change = q.change ∧ p.withdrawalAmount = q.withdrawalAmount ∧
  p.destination = q.destination ∧ p.pool = q.pool ∧ p.deploymentDomain = q.deploymentDomain ∧
  p.fee_amount = q.fee_amount ∧ p.fee_payout_token_account = q.fee_payout_token_account

theorem spendRelationCore_congr {p q : R0P.Public AspisV8R15.ExactTowerBase.M31Exact}
    {w : SpendWitness} (hA : CoreAgree p q) (h : SpendRelationCore p w) : SpendRelationCore q w := by
  obtain ⟨hV, hAn, hN, hAs, hR, hC, hW, hD, hP, hDD, hF, hFP⟩ := hA
  obtain ⟨hc, hrel, hval, hch, hvar⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold AspisR1.PublicOptionShape.canonical AspisR1.PublicOptionShape.bindingLengths
      AspisR1.PublicOptionShape.feeCanonical at hc ⊢
    rw [← hV, ← hR, ← hW, ← hD, ← hP, ← hDD, ← hF, ← hFP]
    exact hc
  · refine ⟨hrel.valid, hrel.spendable, ?_, hrel.sibling, ?_, ?_⟩
    · rw [← hAs]; exact hrel.commitment
    · rw [← hN]; exact hrel.nullifier
    · rw [← hAn, ← hAs]; exact hrel.membership
  · rw [← hF]; exact hval
  · unfold AspisE2E.UtxoConservation.changeCommitment at hch ⊢
    rw [← hC, ← hAs]; exact hch
  · unfold AspisE2E.UtxoConservation.variantOutput AspisE2E.UtxoConservation.recipientCommitment at hvar ⊢
    rw [← hV, ← hR, ← hW, ← hAs]; exact hvar

/-! ## 3. Codec identification: the extracted statement and the Pool ledger statement -/

theorem coreAgree_withdrawal
    (p : AspisX1.aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (t : Transition) (inputs : AspisX2.pair_forest.TerminalInputsV1)
    (h : inputs.request.public = .Withdrawal (poolPoolV1WithdrawalPublicV1 p)) :
    CoreAgree (AspisR1.SemanticPublicWire.toPublic (BindPublicEmission.withdrawalWire p t))
      (terminalInputsToPublic inputs) := by
  unfold terminalInputsToPublic
  rw [h]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem coreAgree_transfer
    (p : AspisX1.aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
    (t : Transition) (inputs : AspisX2.pair_forest.TerminalInputsV1)
    (h : inputs.request.public = .PrivateTransfer (poolPoolV1PrivateTransferPublicV1 p)) :
    CoreAgree (AspisR1.SemanticPublicWire.toPublic (BindPublicEmission.transferWire p t))
      (terminalInputsToPublic inputs) := by
  unfold terminalInputsToPublic
  rw [h]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A verifier context `c` that carries the Pool encoding of the terminal request `req` and that the
oracle-`H` verifier entry accepts. -/
def RequestSubmittedAt (H : Bytes → State)
    (req : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (c : EntryContext) : Prop :=
  ∃ (requestBytes : Array U8 388#usize) (bytes : ResultBytes),
    AspisX2.aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1
      req = .ok (.Ok requestBytes) ∧
    c.data.val = requestBytes.val ∧
    AspisRefine.Stage2.entry (AspisRefine.Stage2.finish (AspisRefine.dig H))
      c.program_id c.accounts c.data c.current_slot = .ok (.Ok bytes)

theorem requestSubmittedAt_of_verifiedCallAt {H : Bytes → State}
    {inputs : AspisX2.pair_forest.TerminalInputsV1} {verified : AspisX2.pair_forest.TerminalVerifiedV1}
    {c : EntryContext} (h : VerifiedCallAt H inputs verified c) :
    RequestSubmittedAt H inputs.request c := by
  obtain ⟨rb, b, h1, h2, h3, _⟩ := h
  exact ⟨rb, b, h1, h2, h3⟩

/-- f16-hparam's per-terminal identification implies the one used here. -/
theorem requestSubmittedAt_of_terminalSubmissionAt {dc : DataCells} {lc : LamportCells}
    {H : Bytes → State} {tc : TerminalCall} {c : EntryContext}
    (h : TerminalSubmissionAt dc lc H tc c) :
    ∃ inputs : AspisX2.pair_forest.TerminalInputsV1,
      AspisX2.pair_forest.load_terminal_inputs_v1 tc.pool tc.infos tc.idata = .ok (.Ok inputs) ∧
      RequestSubmittedAt H inputs.request c := by
  obtain ⟨inputs, _, _, hload, _, hcall, _⟩ := h
  exact ⟨inputs, hload, requestSubmittedAt_of_verifiedCallAt hcall⟩

/-- **Codec identification.**  The statement parsed from the entry image of an accepted context that
carries the Pool encoding of `inputs.request` agrees with the Pool ledger statement on the fields of
`SpendRelationCore`. -/
theorem decoded_coreAgree (H : Bytes → State) (inputs : AspisX2.pair_forest.TerminalInputsV1)
    (c : EntryContext) (hsub : RequestSubmittedAt H inputs.request c)
    (input : Input) (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact)
    (himg : EntryImage c input)
    (hd : SemanticPublicWire.parsePublic input.statement.pubBytes = some decoded) :
    CoreAgree decoded (terminalInputsToPublic inputs) := by
  obtain ⟨requestBytes, bytes, henc_raw, hcdata_val, hStage⟩ := hsub
  obtain ⟨s0, pub0, proof0, hci0, _⟩ := AspisBlitzRustConvW5.entry_caller_inputs
    (AspisRefine.Stage2.finish (AspisRefine.dig H)) c.program_id c.accounts c.data c.current_slot bytes hStage
  obtain ⟨validated, hval_v, hs0, hpub_v⟩ := callerInputs_validate_eq c s0 pub0 proof0 hci0
  subst hs0
  obtain ⟨req_v, auth, scanned, _, hdec_v, _, hrecon, _⟩ :=
    validate_asq8_success_auth c.program_id c.accounts c.data c.current_slot validated hval_v
  have hstmt_eq :=
    AspisRefine.Adapter.reconstruct_asq8_statement_success req_v auth scanned.candidate_afterstate
      validated.statement hrecon
  unfold AspisRefine.Adapter.reconstructedStatement at hstmt_eq
  have hreq_map : AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalRequestV1 req_v = inputs.request :=
    AspisE2E.CodecBridge.pool_encode_verifier_decode_eq inputs.request requestBytes
      c.data req_v henc_raw hcdata_val hdec_v
  obtain ⟨s', pub', proof', hci, hinput_img⟩ := himg
  obtain ⟨val', hval', hs', hpub'⟩ := callerInputs_validate_eq _ s' pub' proof' hci
  have hval_eq : val' = validated :=
    core.result.Result.Ok.inj (Result.ok_injective (hval'.symm.trans hval_v))
  subst hval_eq
  subst hs'
  have hpub'_eq : pub' = pub0 := Result.ok_injective (hpub'.symm.trans hpub_v)
  subst hpub'_eq
  cases hreq_pub : req_v.public with
  | PrivateTransfer p_v =>
    rw [hreq_pub] at hstmt_eq
    have hpub_eq : pub' = .Transfer p_v
        (AspisRefine.Adapter.authenticatedCommon auth scanned.candidate_afterstate).lane_transition := by
      rw [hstmt_eq] at hpub_v
      simp only [AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalStatementV1.semantic_public] at hpub_v
      exact (Result.ok_injective hpub_v).symm
    rw [hpub_eq] at hinput_img
    obtain ⟨mpub, _, habs, _, _, hstmt_mpub, _⟩ := hinput_img
    rw [hstmt_mpub] at hd
    rw [emitted_transfer_decoded_eq p_v _ mpub decoded habs hd]
    apply coreAgree_transfer
    rw [← hreq_map]
    simp only [AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalRequestV1,
      AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalPaymentV1, hreq_pub]
  | Withdrawal p_v =>
    rw [hreq_pub] at hstmt_eq
    have hpub_eq : pub' = .Withdrawal p_v
        (AspisRefine.Adapter.authenticatedCommon auth scanned.candidate_afterstate).lane_transition := by
      rw [hstmt_eq] at hpub_v
      simp only [AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalStatementV1.semantic_public] at hpub_v
      exact (Result.ok_injective hpub_v).symm
    rw [hpub_eq] at hinput_img
    obtain ⟨mpub, _, habs, _, _, hstmt_mpub, _⟩ := hinput_img
    rw [hstmt_mpub] at hd
    rw [(emitted_withdrawal_decoded_eq p_v _ mpub decoded habs hd).1]
    apply coreAgree_withdrawal
    rw [← hreq_map]
    simp only [AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalRequestV1,
      AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalPaymentV1, hreq_pub]

/-! ## 4. The one extractor, its output on a campaign submission -/

/-- The campaign extractor's output on submission `r` with coins `coins` (the term whose `none` is
M-F1-3's `nodeFails`). -/
def extractOut (D : LiteralByteProtocol.Decoder) (d : Input)
    (r : Submission Bytes State EntryContext Bool) (coins : GSConcreteByteDecoderBank.RawCoins) :
    Option Wspend :=
  AspisRR.RoundKS83.extractWords (view (rustRunView d r)).2.1.1
    (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view (rustRunView d r))) coins

/-- On `¬ rustFails`, the extractor's output on every accepted submission is `some w` with `Rspend` of the
parsed statement of the submission's caller image. -/
theorem extractOut_valid_of_not_rustFails
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (runs : List (Submission Bytes State EntryContext Bool))
    (coins : GSConcreteByteDecoderBank.RawCoins)
    (hno : ¬ AspisBlitzRustEmb.rustFails D d runs coins)
    (r : Submission Bytes State EntryContext Bool) (hr : r ∈ runs) (hacc : r.reply = true) :
    ∃ (w : Wspend) (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact),
      extractOut D d r coins = some w ∧
      SemanticPublicWire.parsePublic (callerImage d r.context).statement.pubBytes = some decoded ∧
      Rspend decoded w := by
  have hnot : ¬ AspisRR.RoundKSC2.nodeFails D (rustRunView d r) coins := fun hf => hno ⟨r, hr, hf⟩
  unfold AspisRR.RoundKSC2.nodeFails at hnot
  have hview_acc : (view (rustRunView d r)).2.2 = true := hacc
  cases hex : extractOut D d r coins with
  | none =>
    exact absurd ⟨hview_acc, hex⟩ hnot
  | some w =>
    obtain ⟨decoded, hdec, hrsp⟩ := extractWords_some_valid _ _ coins w hex
    exact ⟨w, decoded, rfl, hdec, hrsp⟩

/-! ## 5. Ledger terminal events come from committed Pool terminal roots -/

theorem rootToEvent_terminal_inv {pool master : solana_pubkey.Pubkey} {mb : Array U8 32#usize}
    {r : Execution21} {lane : Fin 8} {pub : R0P.Public AspisV8R15.ExactTowerBase.M31Exact}
    (h : rootToEvent pool master mb r = some (.terminal lane pub)) :
    ∃ ix infos sg b a ok body, r = .call ix infos sg b a ok body ∧ ix.program_id = pool ∧
      ∃ tInputs : AspisX2.pair_forest.TerminalInputsV1,
        AspisX2.pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok tInputs) ∧
        terminalPoolBytes tInputs.request = mb ∧ pub = terminalInputsToPublic tInputs := by
  cases r with
  | atom _ _ => simp [rootToEvent] at h
  | seq _ _ => simp [rootToEvent] at h
  | call ix infos sg b a ok body =>
    refine ⟨ix, infos, sg, b, a, ok, body, rfl, ?_⟩
    unfold rootToEvent at h
    by_cases hP : ix.program_id = pool
    · refine ⟨hP, ?_⟩
      simp only [hP, ↓reduceIte] at h
      by_cases hDep : RootDepositWitness pool master infos ix.data.slice
      · simp only [hDep, ↓reduceDIte, Option.some.injEq] at h
        cases h
      · simp only [hDep, ↓reduceDIte] at h
        by_cases hTerm : RootTerminalWitness pool mb infos ix.data.slice
        · simp only [hTerm, ↓reduceDIte, Option.some.injEq, LedgerEvent.terminal.injEq] at h
          have hSpec := Classical.choose_spec (Classical.choose_spec hTerm)
          exact ⟨Classical.choose hTerm, hSpec.1, hSpec.2.2, h.2.symm⟩
        · simp only [hTerm, ↓reduceDIte, reduceCtorEq] at h
    · simp only [hP, ↓reduceIte, reduceCtorEq] at h

/-- Every terminal event of a projected ledger comes from a committed Pool terminal root of the sequence
whose loaded request names the master, and its public statement is that root's `terminalInputsToPublic`. -/
theorem terminal_mem_projectTxSeq {pool master : solana_pubkey.Pubkey} {mb : Array U8 32#usize}
    {ck : Nat → Nat → List (Fin 8 → List AspisRefine.BorrowFix12.Digest12)}
    {ts : List ObservedTransaction13} {lane : Fin 8}
    {pub : R0P.Public AspisV8R15.ExactTowerBase.M31Exact}
    (h : LedgerEvent.terminal lane pub ∈ projectTxSeq pool master mb ck ts) :
    ∃ t ∈ ts, t.1.committed = true ∧
      ∃ ix infos sg b a ok body, Execution21.call ix infos sg b a ok body ∈ t.1.instructions ∧
        ix.program_id = pool ∧
        ∃ tInputs : AspisX2.pair_forest.TerminalInputsV1,
          AspisX2.pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok tInputs) ∧
          terminalPoolBytes tInputs.request = mb ∧ pub = terminalInputsToPublic tInputs := by
  unfold projectTxSeq at h
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h
  cases hti : ts[i]? with
  | none => rw [hti] at hi; cases hi
  | some t =>
    rw [hti] at hi
    have htmem : t ∈ ts := List.mem_of_getElem? hti
    unfold txEvents at hi
    by_cases hc : t.1.committed = true
    · simp only [hc, ↓reduceIte] at hi
      obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hi
      cases hrj : t.1.instructions[j]? with
      | none => rw [hrj] at hj; cases hj
      | some r =>
        rw [hrj] at hj
        have hrmem : r ∈ t.1.instructions := List.mem_of_getElem? hrj
        unfold rootEvents at hj
        rcases List.mem_append.mp hj with hj | hj
        · have hr : rootToEvent pool master mb r = some (.terminal lane pub) := Option.mem_toList.mp hj
          obtain ⟨ix, infos, sg, b, a, ok, body, rfl, hP, tInputs, hL, hM, hPub⟩ :=
            rootToEvent_terminal_inv hr
          exact ⟨t, htmem, hc, ix, infos, sg, b, a, ok, body, hrmem, hP, tInputs, hL, hM, hPub⟩
        · obtain ⟨_, _, hck⟩ := List.mem_map.mp hj
          cases hck
    · simp only [hc] at hi
      cases hi

/-! ## 6. The experiment identification and the witness map; `hSpendCovers` discharged -/

/-- **Experiment identification (model premise C6), per oracle `H`, tied to the forward run.**  Every
committed Pool terminal root of the sequence `ts` whose loaded request names the master bytes `mb` has
its request among the campaign submissions `runs`, accepted by the world-`H` verifier entry.  Same kind as
M-F1-3's `NativeCampaignAligned` and f16-hparam's `TerminalsPaired`; weaker than the latter (no lane
carrier row, no result-decode clause, no distinctness). -/
def TerminalRootsSubmitted (H : Bytes → State) (pool : solana_pubkey.Pubkey) (mb : Array U8 32#usize)
    (ts : List ObservedTransaction13) (runs : List (Submission Bytes State EntryContext Bool)) : Prop :=
  ∀ t ∈ ts, t.1.committed = true →
    ∀ ix infos sg b a ok body, Execution21.call ix infos sg b a ok body ∈ t.1.instructions →
      ix.program_id = pool →
      ∀ tInputs : AspisX2.pair_forest.TerminalInputsV1,
        AspisX2.pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok tInputs) →
        terminalPoolBytes tInputs.request = mb →
        ∃ r ∈ runs, RequestSubmittedAt H tInputs.request r.context

/-- A campaign submission serving the ledger statement `pub`. -/
def Serves (H : Bytes → State) (pub : R0P.Public AspisV8R15.ExactTowerBase.M31Exact)
    (r : Submission Bytes State EntryContext Bool) : Prop :=
  ∃ inputs : AspisX2.pair_forest.TerminalInputsV1,
    terminalInputsToPublic inputs = pub ∧ RequestSubmittedAt H inputs.request r.context

/-- **The ledger witness map (T14 index map).**  At oracle `H` and coins `coins`, ledger index `i` of a
terminal event `pub` maps to the campaign submission chosen among those serving `pub`, and the witness is
the ONE campaign extractor's output on that submission (`extractOut`), projected by `toSW`.  No other
index gets a witness. -/
def extWOf (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (kV : Nat)
    (events : (Bytes → State) → List LedgerEvent)
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins) (i : Nat) : Option SpendWitness :=
  match (events H)[i]? with
  | some (.terminal _ pub) =>
    if h : ∃ r ∈ campaignRunsV D d adv kV H, Serves H pub r then
      (extractOut D d (Classical.choose h) coins).map toSW
    else none
  | _ => none

theorem campaignRunsV_reply (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (kV : Nat) (H : Bytes → State)
    (r : Submission Bytes State EntryContext Bool) (hr : r ∈ campaignRunsV D d adv kV H) :
    r.reply = rustVerdict H r.context :=
  shadow_reply_eq _ _ adv H kV [] [] [] r hr

/-- **T08 (with T03 and the T14 index map): `hSpendCovers` discharged.**  For one master's ledger
`events H = projectTxSeq pool master mb (ck H) (ts H)` and the witness map `extWOf`, the M-F1-7 premise
`SpendExtractionCoversTerminals_HVZK (BadExtractV …)` holds, from the identification premise
`TerminalRootsSubmitted` at every `H` and the adopted verifier row `ContractAny`. -/
theorem spendCovers_of_submitted (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (adv : Adversary Bytes State EntryContext) (kV : Nat)
    (pool master : solana_pubkey.Pubkey) (mb : Array U8 32#usize)
    (ck : (Bytes → State) → Nat → Nat → List (Fin 8 → List AspisRefine.BorrowFix12.Digest12))
    (ts : (Bytes → State) → List ObservedTransaction13)
    (events : (Bytes → State) → List LedgerEvent)
    (hEvents : ∀ H, events H = projectTxSeq pool master mb (ck H) (ts H))
    (hSub : ∀ H, TerminalRootsSubmitted H pool mb (ts H) (campaignRunsV D d adv kV H)) :
    SpendExtractionCoversTerminals_HVZK (BadExtractV D d adv kV) events (extWOf D d adv kV events) := by
  intro H coins hno i hi laneId pub hev
  -- the event comes from a committed Pool terminal root of the master
  have hmem : LedgerEvent.terminal laneId pub ∈ projectTxSeq pool master mb (ck H) (ts H) := by
    rw [← hEvents H, ← hev]; exact List.getElem_mem hi
  obtain ⟨t, ht, hc, ix, infos, sg, b, a, ok, body, hrmem, hP, tInputs, hL, hM, hPub⟩ :=
    terminal_mem_projectTxSeq hmem
  obtain ⟨r0, hr0, hsub0⟩ := hSub H t ht hc ix infos sg b a ok body hrmem hP tInputs hL hM
  have hex : ∃ r ∈ campaignRunsV D d adv kV H, Serves H pub r := ⟨r0, hr0, tInputs, hPub.symm, hsub0⟩
  -- the chosen submission
  obtain ⟨hr, inputs, hpubEq, hsub⟩ := Classical.choose_spec hex
  set r := Classical.choose hex with hrdef
  obtain ⟨rb, bytes, _, _, hStage⟩ := id hsub
  obtain ⟨hverdict, _, himg⟩ := stage2_entry_ok_rustVerdict_true D d ContractAny H r.context bytes hStage
  have hacc : r.reply = true := (campaignRunsV_reply D d adv kV H r hr).trans hverdict
  obtain ⟨w, decoded, hout, hd, hrsp⟩ :=
    extractOut_valid_of_not_rustFails D d (campaignRunsV D d adv kV H) coins hno r hr hacc
  have hagree := decoded_coreAgree H inputs r.context hsub (callerImage d r.context) decoded himg hd
  refine ⟨toSW w, ?_, ?_⟩
  · unfold extWOf
    rw [List.getElem?_eq_getElem hi, hev]
    simp only
    split_ifs
    show Option.map toSW (extractOut D d r coins) = some (toSW w)
    rw [hout]
    rfl
  · rw [← hpubEq]
    exact spendRelationCore_congr hagree (rspend_spendRelationCore decoded w hrsp)

/-- Per master: the M-F1-7 premise for a `MasterLedger` whose witness map is the extractor projection. -/
theorem masterLedger_spendCovers (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (adv : Adversary Bytes State EntryContext) (kV : Nat)
    {pool token system : solana_pubkey.Pubkey}
    {cellBytes : AspisX2.PoolCellBytes}
    {cellLamports : AspisX2.PoolCellLamports}
    (L : AspisE2E.AsmGlue.MasterLedger pool token system cellBytes cellLamports)
    (hExtW : L.extW = extWOf D d adv kV L.events)
    (hSub : ∀ H, TerminalRootsSubmitted H pool L.masterBytes (L.initTx H :: L.rest H)
      (campaignRunsV D d adv kV H)) :
    SpendExtractionCoversTerminals_HVZK (BadExtractV D d adv kV) L.events L.extW := by
  rw [hExtW]
  exact spendCovers_of_submitted D d ContractAny adv kV pool L.master L.masterBytes
    (fun H => AspisE2E.PoolLedgerRefinement.f16CheckpointTable (L.hF16 H))
    (fun H => L.initTx H :: L.rest H) L.events (fun _ => rfl) hSub

/-! ## 6a. The acceptance half of the identification premise follows from the restated `hProc` -/

/-- Under the restated entrypoint premise at the oracle host (`ProcAtH`, the T04 form of M-F1-6's
`hProc`), a terminal call (magic `ASQ8`) makes a world-`H` verifier call whose context carries the
request and is accepted.  What `TerminalRootsSubmitted` adds beyond this is only the identification
"that context is one of the campaign's submissions" (the experiment definition). -/
theorem requestSubmittedAt_of_procAtH (dc : DataCells) (lc : LamportCells) (H : Bytes → State)
    (env : AspisRefine.Pool.InvocationEnv7.InvocationSyscalls7)
    (pool : solana_pubkey.Pubkey) (infos : Slice AspisX2.solana_account_info.AccountInfo) (data : Slice U8)
    (hP : AspisE2E.OracleRow.ProcAtH dc lc H env pool infos data)
    (hMagic : data.val.take 4 = [65#u8, 83#u8, 81#u8, 56#u8]) :
    ∃ (inputs : AspisX2.pair_forest.TerminalInputsV1) (c : EntryContext),
      AspisX2.pair_forest.load_terminal_inputs_v1 pool infos data = .ok (.Ok inputs) ∧
      RequestSubmittedAt H inputs.request c := by
  obtain ⟨inputs, _, c, hL, hc⟩ := AspisE2E.OracleRow.verifiedCall_of_procAtH dc lc H env pool infos data hP hMagic
  exact ⟨inputs, c, hL, requestSubmittedAt_of_verifiedCallAt hc⟩

/-- f16-hparam's identification premise implies the one used here: if every committed Pool terminal root
of the master is listed among the world-`H` terminal calls `tcs` (same pool, accounts and data) and
`TerminalsPaired dc lc H tcs runs` holds, then `TerminalRootsSubmitted H pool mb ts runs`.  The paired
contexts are campaign submissions with verdict true (`terminalCampaignAligned_of_paired`). -/
theorem terminalRootsSubmitted_of_paired (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (dc : DataCells) (lc : LamportCells) (H : Bytes → State)
    (pool : solana_pubkey.Pubkey) (mb : Array U8 32#usize)
    (ts : List ObservedTransaction13) (runs : List (Submission Bytes State EntryContext Bool))
    (tcs : List TerminalCall)
    (hListed : ∀ t ∈ ts, t.1.committed = true →
      ∀ ix infos sg b a ok body, Execution21.call ix infos sg b a ok body ∈ t.1.instructions →
        ix.program_id = pool →
        ∀ tInputs : AspisX2.pair_forest.TerminalInputsV1,
          AspisX2.pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok tInputs) →
          terminalPoolBytes tInputs.request = mb →
          ∃ tc ∈ tcs, tc.pool = pool ∧ tc.infos = infos ∧ tc.idata = ix.data.slice)
    (hP : TerminalsPaired dc lc H tcs runs) :
    TerminalRootsSubmitted H pool mb ts runs := by
  obtain ⟨ctxs, hAl, h2, _⟩ := terminalCampaignAligned_of_paired D d ContractAny dc lc H tcs runs hP
  intro t ht hc ix infos sg b a ok body hmem hPr tInputs hL hM
  obtain ⟨tc, htc, hpool, hinfos, hdata⟩ := hListed t ht hc ix infos sg b a ok body hmem hPr tInputs hL hM
  obtain ⟨c, hcmem, hsub⟩ := forall₂_mem_left h2 tc htc
  obtain ⟨r, hr, hrc, _⟩ := hAl c hcmem
  obtain ⟨inputs', hL', hreq⟩ := requestSubmittedAt_of_terminalSubmissionAt hsub
  rw [hpool, hinfos, hdata] at hL'
  have hi : inputs' = tInputs := core.result.Result.Ok.inj (Result.ok_injective (hL'.symm.trans hL))
  subst hi
  exact ⟨r, hr, by rw [hrc]; exact hreq⟩

/-! ## 6b. Non-vacuity of the identification premise (relative) -/

/-- With the adversary that submits one context `c` (`constAdv c`, one submission, no reads), the
identification premise holds at every oracle `H` at which `c` carries the request of every committed Pool
terminal root of the master and is accepted (`RequestSubmittedAt H req c`).  Relative: exhibiting such an
`H` needs an accepting oracle-host terminal run (f16-hparam 15.6). -/
theorem terminalRootsSubmitted_constAdv (D : LiteralByteProtocol.Decoder) (d : Input)
    (c : EntryContext) (H : Bytes → State) (pool : solana_pubkey.Pubkey) (mb : Array U8 32#usize)
    (ts : List ObservedTransaction13)
    (req : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (hReq : ∀ t ∈ ts, t.1.committed = true →
      ∀ ix infos sg b a ok body, Execution21.call ix infos sg b a ok body ∈ t.1.instructions →
        ix.program_id = pool →
        ∀ tInputs : AspisX2.pair_forest.TerminalInputsV1,
          AspisX2.pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok tInputs) →
          terminalPoolBytes tInputs.request = mb → tInputs.request = req)
    (hc : RequestSubmittedAt H req c) :
    TerminalRootsSubmitted H pool mb ts (campaignRunsV D d (constAdv c) 1 H) := by
  intro t ht hcm ix infos sg b a ok body hmem hP tInputs hL hM
  refine ⟨_, List.mem_singleton_self _, ?_⟩
  rw [hReq t ht hcm ix infos sg b a ok body hmem hP tInputs hL hM]
  exact hc

end AspisE2E.Close

/-! ## 7. The native headline with `hSpendCovers` discharged -/

namespace AspisE2E.Close.Headline

open Aeneas Aeneas.Std AspisX2
open AspisRefine AspisRefine.Stage2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.Pool.VaultCons
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected AspisRefine.NativeSol
open AspisR1 OraclePortStoredExperimentC4 SpendRelation
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open FS FS2
open AspisBlitzRustCampW2 AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisBlitzRustEmb AspisBlitzRustFinal
open AspisE2E.UtxoConservation AspisE2E.CampaignConservation AspisE2E.CostK
open AspisE2E.F16BoundCorollary AspisE2E.PoolLedgerRefinement
open AspisE2E.NativeJoin AspisE2E.SplJoin
open AspisE2E.AsmGlue AspisE2E.AsmGlue.Class AspisE2E.AsmGlue.Custody AspisE2E.Assembly.DS
open AspisE2E.Assembly
open AspisE2E.Close (TerminalRootsSubmitted extWOf masterLedger_spendCovers)

/-- **End-to-end funds theorem for native SOL pools, tier U, with `hSpendCovers` discharged.**

Statement and conclusion are those of `AspisE2E.Assembly.e2e_funds_theorem_native`; the single change is
that the open premise `hSpendCovers` (T03, T08, T14) is replaced by
* `hExtW` (definition of the experiment's ledger witness map: each master's `extW` is the projection
  `extWOf` of the one campaign extractor), and
* `hSubmitted` (experiment identification C6, per `H`, on the forward run: every committed Pool terminal
  root of the master has its request among the campaign submissions, accepted at `H`).
`hSpendCovers` is derived by `masterLedger_spendCovers` (uses the adopted row `ContractAny`). -/
theorem e2e_funds_theorem_native_closed
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (adv : Adversary Bytes State EntryContext) (kV Q : Nat)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H kV [] [] ≤ Q)
    (g : Bytes → State)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (rows : DoubleSpendRowsE2E pool token system cellBytes cellLamports)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (before after : (Bytes → State) → PhysicalAccountState)
    (hSeq : ∀ H, Transactions13 (ts H) (before H) (after H))
    (natives : List NativeVaultSpec)
    (hClass : ∀ H, ∀ t ∈ ts H, TxClassE2E H pool system cellBytes cellLamports rows.createExecute
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost natives
      (campaignRunsV D d adv kV H) t)
    (hNatRent : ∀ nv ∈ natives, 0 < nv.rentMin)
    (hNatInit : ∀ nv ∈ natives, ∀ H, NativeVaultShape pool (before H nv.vaultKey) ∧
      nv.rentMin ≤ (before H nv.vaultKey).copied_lamports.val)
    (masters : List (MasterLedger pool token system cellBytes cellLamports))
    (hSuffix : ∀ L ∈ masters, ∀ H, ∃ pre, ts H = pre ++ (L.initTx H :: L.rest H))
    -- replaces `hSpendCovers`:
    (hExtW : ∀ L ∈ masters, L.extW = extWOf D d adv kV L.events)
    (hSubmitted : ∀ L ∈ masters, ∀ H, TerminalRootsSubmitted H pool L.masterBytes
      (L.initTx H :: L.rest H) (campaignRunsV D d adv kV H))
    (Q_P kP Q_P_tot : Nat)
    (hAcct : AspisE2E.PoolCostF.QueryAccountAll Q_P kP Q_P_tot)
    (collFound : CampaignSample → Prop)
    (hP2Coll : Poseidon2CR3Bound (campaignMassPair (domV D d adv kV) g) Q_P_tot epsP2Coll collFound)
    (hReduceColl : ∀ L ∈ masters, ∀ H coins,
      SeqPoseidon2Collision (L.events H) (L.extW H coins) → collFound (H, coins))
    (zeroPreFound : CampaignSample → Prop)
    (hZeroPre : NoteCommitmentZeroPreimageBound (campaignMassPair (domV D d adv kV) g) Q_P_tot
      epsZeroPreimage zeroPreFound)
    (hReduceZero : ∀ L ∈ masters, ∀ H coins,
      SeqNoteCommitmentZeroPreimage (L.events H) (L.extW H coins) → zeroPreFound (H, coins))
    (K : Nat) (hkV : kV ≤ K) (hkP : kP ≤ K) (hK : 1 ≤ K) :
    (∀ H, ∀ m : solana_pubkey.Pubkey,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (ts H)).Nodup) ∧
    (∀ nv ∈ natives, ∀ H, NativeVaultShape pool (after H nv.vaultKey) ∧
      nv.rentMin ≤ (after H nv.vaultKey).copied_lamports.val) ∧
    campaignMass (domV D d adv kV) g
      (E2EFundsBadNative D d adv kV pool token system cellBytes cellLamports ts before after
        natives masters) ≤
      e2eBoundSlack Q Q_P K :=
  e2e_funds_theorem_native D d ContractAny ContractReserve adv kV Q budget g pool token system
    cellBytes cellLamports hChunks rows ts before after hSeq natives hClass hNatRent hNatInit
    masters hSuffix
    (fun L hL => masterLedger_spendCovers D d ContractAny adv kV L (hExtW L hL) (hSubmitted L hL))
    Q_P kP Q_P_tot hAcct collFound hP2Coll hReduceColl zeroPreFound hZeroPre hReduceZero K hkV hkP hK

end AspisE2E.Close.Headline

#print axioms AspisE2E.Close.rspend_spendRelationCore
#print axioms AspisE2E.Close.spendRelationCore_congr
#print axioms AspisE2E.Close.decoded_coreAgree
#print axioms AspisE2E.Close.extractOut_valid_of_not_rustFails
#print axioms AspisE2E.Close.terminal_mem_projectTxSeq
#print axioms AspisE2E.Close.spendCovers_of_submitted
#print axioms AspisE2E.Close.masterLedger_spendCovers
#print axioms AspisE2E.Close.requestSubmittedAt_of_terminalSubmissionAt
#print axioms AspisE2E.Close.requestSubmittedAt_of_procAtH
#print axioms AspisE2E.Close.terminalRootsSubmitted_of_paired
#print axioms AspisE2E.Close.terminalRootsSubmitted_constAdv
#print axioms AspisE2E.Close.Headline.e2e_funds_theorem_native_closed
