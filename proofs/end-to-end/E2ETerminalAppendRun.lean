import E2ETerminalAppendBridge
import E2ESplCustodyBridge

/-!
# E2ETerminalAppendRun — `AppendOK` for the verifier's authenticated lane snapshot and candidate
# afterstate, from a Pool-to-verifier `RunContext19`

Current pin only (`AspisX1` before the HVZK `copy_residual` change).  The conclusion is stated
for the verifier's OWN objects (`auth.live_snapshot`, `scanned.candidate_afterstate`) and the
decoded verifier request.  Identifying these with the Pool's `inputs.lane` and
`result.verified_afterstate` is NOT done here (see the fourth-pass section of
`docs/end-to-end/E2E-F16-RESULT.md`).
-/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.TerminalAppendRun

open Aeneas Aeneas.Std
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment
open AspisR1 OraclePortStoredExperimentC4 SpendRelation
open AspisBlitzRustConv AspisBlitzRustConvW5
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisE2E.CheckpointRoots AspisRefine.PoolHash3.Cert AspisRefine.Payment.Codecs
open AspisE2E.Verifier AspisE2E.Custody AspisE2E.TerminalAppend
open AspisE2E.MerkleForest AspisE2E.ForestBase AspisE2E.LeafTreeCore
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12

attribute [local instance] Classical.propDecidable

/-- Output pair digest of a verifier request (`AspisX1` types). -/
def pairOfX1
    (req : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1) :
    Digest12 :=
  match req.public with
  | .PrivateTransfer p => poolCompress p.recipient_commitment p.change_commitment
  | .Withdrawal p => poolCompress p.change_commitment zeroDigest

theorem terminalOutputPairDigest_codec
    (req : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1) :
    terminalOutputPairDigest (AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalRequestV1 req) =
      pairOfX1 req := by
  unfold terminalOutputPairDigest pairOfX1 AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalRequestV1
  cases req.public <;> rfl

/-- **Verifier-side append facts for an accepted terminal run (current pin).**
From a Pool-to-verifier `RunContext19`, the verifier's acceptance (`rustVerdict`), the entry image
and the extracted `Rspend decoded w`, the verifier's authenticated lane snapshot `auth.live_snapshot`
and the proof-supplied candidate afterstate `scanned.candidate_afterstate` satisfy `AppendOK` for the
output pair of the decoded verifier request.  Nothing is said about the Pool's own `inputs.lane`
or `result.verified_afterstate`. -/
theorem runContext19_verifier_append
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
      (scanned : AspisX1.r1_pool_adapter.ScannedAsqaProof),
      AspisX1.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1 c.data =
        .ok (.Ok req_v) ∧
      AppendOK ⟨auth.live_snapshot.next_pair_index.val, zeroDigest, frontierAt auth.live_snapshot.frontier⟩
        (pairOfX1 req_v)
        scanned.candidate_afterstate.next_pair_index.val scanned.candidate_afterstate.next_root
        scanned.candidate_afterstate.next_frontier := by
  have hverdict := runContext19_rustVerdict_true D ContractAny ContractReserve dc lc run c hrc H runtime
  unfold rustVerdict at hverdict
  obtain ⟨input', hRA⟩ := of_decide_eq_true hverdict
  have hAB : AppendBinding decoded := hr.2.2.2.2.2
  obtain ⟨_, _, _, _, ix, infos, returned, owned, current, bytes, _,
    _, _, _, _, hacc, howned, _, hceq⟩ := hrc
  subst hceq
  obtain ⟨owned', current', _, _, req_v, validated, pub_v, _, _, howned', _, _, _, hdec_v, hval_v, hpub_v, _, _, _, _, _, _⟩ :=
    concrete_result dc lc ix infos returned hacc
  have hop : (owned', current') = (owned, current) :=
    Result.ok_injective (howned'.symm.trans howned)
  cases hop
  obtain ⟨req_v', auth, scanned, _, hdec_v', _, hrecon, _⟩ :=
    AspisRefine.Adapter.validate_asq8_success ix.program_id owned ix.data.slice current validated hval_v
  have hreq_eq : req_v' = req_v :=
    core.result.Result.Ok.inj (Result.ok_injective (hdec_v'.symm.trans hdec_v))
  subst hreq_eq
  refine ⟨req_v', auth, scanned, hdec_v, ?_⟩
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

/-- The residual identification obligations between the verifier's objects and the Pool's:
the verifier's authenticated live snapshot is the Pool's `lane.tree`, and the proof-supplied
candidate afterstate is the afterstate the Pool decoded from the verifier's return data.
NOT proved in this pass; named so that the remaining gap is exactly these five equalities. -/
def AppendLinks (lane : Lane12)
    (after : AspisX2.aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1)
    (auth : AspisX1.r1_pool_adapter.AuthenticatedAsq8Accounts)
    (scanned : AspisX1.r1_pool_adapter.ScannedAsqaProof) : Prop :=
  lane.tree.next_leaf_index.val = auth.live_snapshot.next_pair_index.val ∧
  frontierAt lane.tree.frontier = frontierAt auth.live_snapshot.frontier ∧
  after.next_pair_index.val = scanned.candidate_afterstate.next_pair_index.val ∧
  after.next_root = scanned.candidate_afterstate.next_root ∧
  after.next_frontier = scanned.candidate_afterstate.next_frontier

theorem appendOK_congr (prev prev' : IncrTree Digest12 20) (h1 : prev.nextIdx = prev'.nextIdx)
    (h2 : prev.frontier = prev'.frontier) (pair : Digest12) (idx : Nat) (root : Digest12)
    (nf : Frontier12) :
    AppendOK prev pair idx root nf = AppendOK prev' pair idx root nf := by
  unfold AppendOK
  rw [h1, h2]

theorem terminalAppendVerified_of_appendOK_and_links
    (lane : Lane12)
    (req : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (after : AspisX2.aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1)
    (req_v : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (auth : AspisX1.r1_pool_adapter.AuthenticatedAsq8Accounts)
    (scanned : AspisX1.r1_pool_adapter.ScannedAsqaProof)
    (hreq : AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalRequestV1 req_v = req)
    (hOK : AppendOK ⟨auth.live_snapshot.next_pair_index.val, zeroDigest, frontierAt auth.live_snapshot.frontier⟩
        (pairOfX1 req_v)
        scanned.candidate_afterstate.next_pair_index.val scanned.candidate_afterstate.next_root
        scanned.candidate_afterstate.next_frontier)
    (hlinks : AppendLinks lane after auth scanned) :
    TerminalAppendVerified lane req after := by
  obtain ⟨h1a, h1b, h2a, h2b, h2c⟩ := hlinks
  rw [terminalAppendVerified_iff_appendOK, ← hreq, terminalOutputPairDigest_codec,
    h2a, h2b, h2c,
    appendOK_congr (toIncrTree lane.tree) ⟨auth.live_snapshot.next_pair_index.val, zeroDigest,
      frontierAt auth.live_snapshot.frontier⟩ (by simpa [toIncrTree] using h1a)
      (by simpa [toIncrTree] using h1b)]
  exact hOK

/-- **Fourth-pass composite (current pin).**  For a Pool-to-verifier `RunContext19` whose verifier
accepted and whose extracted `Rspend decoded w` exists, the Pool's request equals the decoded verifier
request, `AppendOK` holds for the verifier's own lane snapshot and candidate afterstate, and
`TerminalAppendVerified inputs.lane inputs.request after` follows from `AppendLinks`, the five
identification equalities that are NOT proved here. -/
theorem runContext19_terminalAppendVerified_modulo_links
    (D : LiteralByteProtocol.Decoder)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (dc : DataCells) (lc : LamportCells)
    (run : PaymentRun19) (c : EntryContext) (input : Input)
    (inputs : AspisX2.pair_forest.TerminalInputsV1)
    (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact) (w : Wspend)
    (hload : AspisX2.pair_forest.load_terminal_inputs_v1 run.program run.accounts run.data = .ok (.Ok inputs))
    (hrc : RunContext19 dc lc run c)
    (H : Bytes → AspisV8R19.SourceDuplexStep.State) (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (himg : EntryImage c input)
    (hd : SemanticPublicWire.parsePublic input.statement.pubBytes = some decoded)
    (hr : Rspend decoded w) :
    ∃ (req_v : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
      (auth : AspisX1.r1_pool_adapter.AuthenticatedAsq8Accounts)
      (scanned : AspisX1.r1_pool_adapter.ScannedAsqaProof),
      AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalRequestV1 req_v = inputs.request ∧
      AppendOK ⟨auth.live_snapshot.next_pair_index.val, zeroDigest, frontierAt auth.live_snapshot.frontier⟩
        (pairOfX1 req_v)
        scanned.candidate_afterstate.next_pair_index.val scanned.candidate_afterstate.next_root
        scanned.candidate_afterstate.next_frontier ∧
      ∀ after : AspisX2.aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1,
        AppendLinks inputs.lane after auth scanned →
        TerminalAppendVerified inputs.lane inputs.request after := by
  obtain ⟨req_v, auth, scanned, hdec_v, hOK⟩ :=
    runContext19_verifier_append D ContractAny ContractReserve dc lc run c input decoded w hrc H runtime himg hd hr
  obtain ⟨inputs', _, _, _, ix, _, _, _, _, _, requestBytes,
    hload', _, henc, hdata_val, _, _, _, hceq⟩ := hrc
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
  have hreq_map : AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalRequestV1 req_v = inputs'.request :=
    AspisE2E.CodecBridge.pool_encode_verifier_decode_eq inputs'.request requestBytes
      c.data req_v henc_raw hcdata_val hdec_v
  exact ⟨req_v, auth, scanned, hreq_map, hOK, fun after hl =>
    terminalAppendVerified_of_appendOK_and_links inputs'.lane inputs'.request after req_v auth scanned
      hreq_map hOK hl⟩

#print axioms terminalAppendVerified_of_appendOK_and_links
#print axioms runContext19_terminalAppendVerified_modulo_links
#print axioms runContext19_verifier_append

end AspisE2E.TerminalAppendRun
end
