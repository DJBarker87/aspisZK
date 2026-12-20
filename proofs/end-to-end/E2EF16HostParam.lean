import E2EExtractionCampaign

/-!
# E2EF16HostParam — M-F1-6 terminal append per oracle `H` over the H-parametric host

Ninth pass (`f16-hparam`).  The eighth pass proved the terminal append (`TerminalAppendVerified`) for the
REAL Pool host (`verifyTrace`, opaque `invoke_for_return_data_v1`) at the real hash `accH`, and named
`TerminalCampaignAligned` as an underived premise.  Here:

1. `terminalAppendVerified_of_verifiedCallAt`: the per-terminal core, for EVERY `H` (no
   `RuntimeSha256Value.digest H`, no `ContractReserve`): if a verifier context `c` received the Pool-encoded
   request and `Stage2.entry (finish (dig H))` accepted it with result bytes whose decode is the Pool's
   authenticated value (`VerifiedCallAt`), then the extractor output at `c` and the lane carrier row at `c`
   give the correct lane append.
2. `oracle_verify_call`: a successful Pool `verify_terminal_v1` over the H-parametric host
   `oracleTerminalHost dc lc H` (the M-F1-3 host) produces such a context.
3. `terminalCampaignAligned_of_paired`: from the per-terminal experiment identification (each committed
   world-`H` terminal's verifier call is a distinct campaign submission; the model premise of the same kind as
   M-F1-3's `NativeCampaignAligned`), `TerminalCampaignAligned` is DERIVED, with `rustVerdict H c = true` proved
   and `k ≥` number of committed terminals proved.
4. `terminal_append_except_prob(_with_kappa)`: except on the M-F1-3 event `rustFails` (same mass, no second
   event), every committed world-`H` terminal's afterstate is the correct lane append.

Not done here (named in the doc): the tree invariant per `H`.  The M-F1-6 sequence semantics
(`processAt7`, `processTraceAt7`, `RuntimeFaithfulPool33`, `RootClassF16P`) fixes the Solana host.
-/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.F16HostParam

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
open AspisE2E.CheckpointRoots AspisE2E.MerkleForest AspisE2E.ForestBase AspisE2E.LeafTreeCore
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.Payment.Codecs

attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean R0C.V3.hitsChain3 GenericNoHit.hitFrom
  LiteralClassifier.bad AspisAcceptance.bad AspisR33.exp AspisR33.transcriptR33

/-! ## 1. Small facts -/

theorem to_vec_u8_deref (s : Slice U8) (v : alloc.vec.Vec U8)
    (h : alloc.slice.Slice.to_vec core.clone.CloneU8 s = .ok v) :
    alloc.vec.Vec.deref v = s := by
  have hs := alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s (fun x _ => rfl)
  rw [h] at hs
  have hsv : s = v.slice := (Aeneas.Std.WP.spec_ok v).mp hs
  rw [hsv]
  apply Slice.ext
  simp only [alloc.vec.Vec.deref, Slice.from_val]
  rfl

theorem finish_emit (inst : aspis_core.digest.Digest32 Unit)
    (s : Statement) (pub : Join.Public) (proof : Slice U8) (out : ResultBytes)
    (h : AspisRefine.Stage2.finish inst s pub proof = .ok (.Ok out)) :
    r1_pool_adapter.emit_result s = .ok (.Ok out) := by
  unfold AspisRefine.Stage2.finish at h
  rw [AspisRefine.Parser.bind_eq_ok_iff] at h
  obtain ⟨r, _, h⟩ := h
  cases r with
  | Err e =>
    simp only [core.result.Result.map_err,
      P.Insts.CoreOpsFunctionFnOnceTupleErrorProgramError.call_once,
      bind_tc_eq, Aeneas.Std.bind_assoc] at h
    rw [AspisRefine.Parser.bind_eq_ok_iff] at h
    obtain ⟨mapped, _, h⟩ := h
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok u =>
    simpa [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] using h

theorem shadow_length
    (V : EntryContext → Program Bytes State Bool) (R : EntryContext → Bool)
    (adv : Adversary Bytes State EntryContext) (H : Bytes → State) (n : Nat)
    (own full : Log Bytes State) (hist : List (EntryContext × Bool)) :
    (shadow V R adv H n own full hist).length = n := by
  induction n generalizing own full hist with
  | zero => rfl
  | succ n ih => simp only [shadow, List.length_cons, ih]

theorem campaignRuns_length (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat) (H : Bytes → State) :
    (campaignRuns D d adv k H).length = k :=
  shadow_length _ _ adv H k [] [] []

theorem shadow_reply_eq
    (V : EntryContext → Program Bytes State Bool) (R : EntryContext → Bool)
    (adv : Adversary Bytes State EntryContext) (H : Bytes → State)
    (n : Nat) (own full : Log Bytes State) (hist : List (EntryContext × Bool))
    (r : Submission Bytes State EntryContext Bool)
    (hr : r ∈ shadow V R adv H n own full hist) :
    r.reply = R r.context := by
  induction n generalizing own full hist with
  | zero => cases hr
  | succ n ih =>
    unfold shadow at hr
    simp only [List.mem_cons] at hr
    rcases hr with rfl | htail
    · rfl
    · exact ih _ _ _ htail

theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → ∀ a ∈ l1, ∃ b ∈ l2, R a b
  | _, _, .nil => fun a ha => by cases ha
  | _, _, .cons hab h => fun a ha => by
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact ⟨_, List.mem_cons.mpr (Or.inl rfl), hab⟩
    · obtain ⟨b, hb, hr⟩ := forall₂_mem_left h a ha'
      exact ⟨b, List.mem_cons.mpr (Or.inr hb), hr⟩

theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → ∀ b ∈ l2, ∃ a ∈ l1, R a b
  | _, _, .nil => fun b hb => by cases hb
  | _, _, .cons hab h => fun b hb => by
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact ⟨_, List.mem_cons.mpr (Or.inl rfl), hab⟩
    · obtain ⟨a, ha, hr⟩ := forall₂_mem_right h b hb'
      exact ⟨a, List.mem_cons.mpr (Or.inr ha), hr⟩

/-! ## 2. The per-`H` core -/

/-- Context-level verifier call at oracle `H`: `c` carries the Pool encoding of `inputs.request`, the
oracle-`H` verifier entry accepts `c`, and the decode of its result bytes is the Pool's authenticated value. -/
def VerifiedCallAt (H : Bytes → State) (inputs : AspisX2.pair_forest.TerminalInputsV1)
    (verified : AspisX2.pair_forest.TerminalVerifiedV1) (c : EntryContext) : Prop :=
  ∃ (requestBytes : Array U8 388#usize) (bytes : ResultBytes),
    AspisX2.aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1
      inputs.request = .ok (.Ok requestBytes) ∧
    c.data.val = requestBytes.val ∧
    AspisRefine.Stage2.entry (AspisRefine.Stage2.finish (AspisRefine.dig H))
      c.program_id c.accounts c.data c.current_slot = .ok (.Ok bytes) ∧
    AspisX2.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_result_v1
      (Array.to_slice bytes) = .ok (.Ok verified.authenticated.value)

/-- Lane carrier row at ONE context (the unadopted row of `LANE-BYTES-SHARED.md`, same content as
`SharedCtx`, stated on the Pool's account slice). -/
def SharedLane (infos : Slice AspisX2.solana_account_info.AccountInfo) (c : EntryContext) : Prop :=
  ∀ ai2 la, Slice.index_usize infos 2#usize = .ok ai2 →
    Slice.index_usize c.accounts 3#usize = .ok la → LaneBytesShared ai2 la

/-- **Per-`H` core.**  No `RuntimeSha256Value.digest H`, no `ContractReserve`. -/
theorem terminalAppendVerified_of_verifiedCallAt
    (D : LiteralByteProtocol.Decoder)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (H : Bytes → State)
    (pool : solana_pubkey.Pubkey) (infos : Slice AspisX2.solana_account_info.AccountInfo) (idata : Slice U8)
    (inputs : AspisX2.pair_forest.TerminalInputsV1) (verified : AspisX2.pair_forest.TerminalVerifiedV1)
    (result : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalResultV1)
    (c : EntryContext)
    (hload : AspisX2.pair_forest.load_terminal_inputs_v1 pool infos idata = .ok (.Ok inputs))
    (hAuth : AspisX2.pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value verified.authenticated =
      .ok result)
    (hcall : VerifiedCallAt H inputs verified c)
    (hExtract : ExtractedCtx c)
    (hshared : SharedLane infos c) :
    TerminalAppendVerified inputs.lane inputs.request result.verified_afterstate := by
  obtain ⟨requestBytes, bytes, henc_raw, hcdata_val, hStage, hdecode⟩ := hcall
  obtain ⟨input, decoded, w, himg, hd, hr⟩ := hExtract
  obtain ⟨hverdict, _, _⟩ := stage2_entry_ok_rustVerdict_true D input ContractAny H c bytes hStage
  unfold rustVerdict at hverdict
  obtain ⟨input', hRA⟩ := of_decide_eq_true hverdict
  have hAB : AppendBinding decoded := hr.2.2.2.2.2
  -- the verifier entry at `c`: validated statement, public and emitted result
  obtain ⟨s0, pub0, proof0, hci0, hnext⟩ := AspisBlitzRustConvW5.entry_caller_inputs
    (AspisRefine.Stage2.finish (AspisRefine.dig H)) c.program_id c.accounts c.data c.current_slot bytes hStage
  obtain ⟨validated, hval_v, hs0, hpub_v⟩ := callerInputs_validate_eq c s0 pub0 proof0 hci0
  subst hs0
  have hemit := finish_emit (AspisRefine.dig H) validated.statement pub0 proof0 bytes hnext
  obtain ⟨_, hencR, _⟩ := AspisRefine.Adapter.emit_result_success validated.statement bytes hemit
  obtain ⟨req_v, auth, scanned, _, hdec_v, _, hrecon, _, pl, ol, sl, hauthEq⟩ :=
    validate_asq8_success_auth c.program_id c.accounts c.data c.current_slot validated hval_v
  have hstmt_eq :=
    AspisRefine.Adapter.reconstruct_asq8_statement_success req_v auth scanned.candidate_afterstate
      validated.statement hrecon
  unfold AspisRefine.Adapter.reconstructedStatement at hstmt_eq
  -- AppendOK, as in `runContext19_verifier_append_ext`, at oracle `H`
  have hOK : AppendOK ⟨auth.live_snapshot.next_pair_index.val, AspisRefine.PoolHash2.zeroDigest, frontierAt auth.live_snapshot.frontier⟩
      (pairOfX1 req_v)
      scanned.candidate_afterstate.next_pair_index.val scanned.candidate_afterstate.next_root
      scanned.candidate_afterstate.next_frontier := by
    obtain ⟨s', pub', proof', hci, hinput_img⟩ := himg
    obtain ⟨val', hval', hs', hpub'⟩ := callerInputs_validate_eq _ s' pub' proof' hci
    have hval_eq : val' = validated :=
      core.result.Result.Ok.inj (Result.ok_injective (hval'.symm.trans hval_v))
    subst hval_eq
    subst hs'
    have hpub'_eq : pub' = pub0 := Result.ok_injective (hpub'.symm.trans hpub_v)
    subst hpub'_eq
    unfold pairOfX1
    cases hreq_pub : req_v.public with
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
  have hcand : (AspisRefine.Adapter.statementResult validated.statement).verified_afterstate =
      scanned.candidate_afterstate := by
    rw [hstmt_eq]
    cases hreq_pub' : req_v.public <;> simp only [hreq_pub'] <;> rfl
  -- request identification
  have hreq_map : AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalRequestV1 req_v = inputs.request :=
    AspisE2E.CodecBridge.pool_encode_verifier_decode_eq inputs.request requestBytes
      c.data req_v henc_raw hcdata_val hdec_v
  -- lane identification
  obtain ⟨hn, hf⟩ := lane_links_of_shared_bytes pool infos idata inputs c.program_id pl c.accounts ol sl auth hload
    (by exact hauthEq) hshared
  -- result identification
  have hres : result = verified.authenticated.value := by
    unfold AspisX2.pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value at hAuth
    exact (Result.ok_injective hAuth).symm
  have hrt := AspisRefine.Payment.Codecs.result_codec_roundtrip _ _ hencR
  have hval : verified.authenticated.value =
      AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalResultV1
        (AspisRefine.Adapter.statementResult validated.statement) :=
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

/-! ## 3. The H-parametric host produces a `VerifiedCallAt` context -/

/-- A successful Pool `verify_terminal_v1` over the H-parametric host `oracleTerminalHost dc lc H` (the M-F1-3
host: literal Pool dispatch code, CPI replaced by `Stage2.entry (finish (dig H))` on the snapshot
`paymentOwnedEntry (paymentCpiEntry dc lc cpiInfos)`) produces a verifier context with `VerifiedCallAt H`,
whose accounts and slot are that snapshot. -/
theorem oracle_verify_call
    (dc : DataCells) (lc : LamportCells) (H : Bytes → State)
    (pool : solana_pubkey.Pubkey) (infos : Slice AspisX2.solana_account_info.AccountInfo)
    (inputs : AspisX2.pair_forest.TerminalInputsV1) (layout : AspisX2.pair_forest.PairForestSpendLayoutV1)
    (slot : U64) (verified : AspisX2.pair_forest.TerminalVerifiedV1) (host1 : Unit)
    (hver : AspisX2.pair_forest.verify_terminal_v1 (oracleTerminalHost dc lc H)
      pool infos inputs layout slot () = .ok (.Ok verified, host1)) :
    ∃ c : EntryContext, VerifiedCallAt H inputs verified c ∧
      ∃ cpiInfos : Slice AspisX2.solana_account_info.AccountInfo,
        paymentOwnedEntry (paymentCpiEntry dc lc cpiInfos) = .ok (c.accounts, c.current_slot) := by
  obtain ⟨_, master, checkpoint, lane, registry, verifier, proof, verifierCheckpoint,
      authenticated, _, _, _, hHost, _, hauth⟩ :=
    AspisRefine.Pool.verify_terminal_calls (oracleTerminalHost dc lc H)
      pool infos inputs layout slot () host1 verified hver
  dsimp only [oracleTerminalHost] at hHost
  obtain ⟨rPlan, hPlan, hHost⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hHost
  cases rPlan with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_ok] at hHost
  | Ok plan =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hHost
    obtain ⟨⟨rInv, _⟩, hInv, hHost⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hHost
    have hInvEq : rInv = .Ok authenticated := congrArg Prod.fst (Result.ok_injective hHost)
    rw [hInvEq] at hInv
    obtain ⟨requestBytes, hEnc, hCopy⟩ :=
      AspisRefine.Pool.plan_encodes_request pool master checkpoint lane
        inputs.master.verifier_policy registry verifier proof verifierCheckpoint
        inputs.request slot plan hPlan
    have hBytesVal : plan.request_bytes.slice.val = requestBytes.val := by
      have hc := congrArg Slice.val (AspisRefine.Pool.byte_vector_copy _ _ hCopy)
      simpa only [Array.to_slice, Slice.from_val] using hc
    obtain ⟨metas, cpiInfos, retProg, retData, nextRt, hCall, _, hdec⟩ :=
      AspisE2E.ForwardAdapter.runtime_acceptance_decode (oracleVerifierRuntime dc lc H)
        plan proof master checkpoint lane registry verifier verifierCheckpoint () () authenticated hInv
    dsimp only [oracleVerifierRuntime] at hCall
    obtain ⟨p, hp, hCall⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCall
    obtain ⟨rStage, hStage, hCall⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCall
    cases rStage with
    | Err _ =>
      simp only [Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hCall
    | Ok bytes =>
      dsimp only at hCall
      obtain ⟨vec, hvec, hCall⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCall
      have hpair := Result.ok_injective hCall
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, Option.some.injEq] at hpair
      have hData : retData = vec := hpair.1.2.symm
      subst hData
      have hderef := to_vec_u8_deref (Array.to_slice bytes) retData hvec
      refine ⟨⟨plan.selected_verifier, p.1, plan.request_bytes.slice, p.2⟩,
        ⟨requestBytes, bytes, hEnc, hBytesVal, hStage, ?_⟩, cpiInfos, hp⟩
      rw [hauth, ← hderef]
      exact hdec

/-! ## 4. World-`H` committed terminals, the experiment identification, derived alignment -/

/-- A Pool terminal call as recorded in a world-`H` run: account slice, instruction data, slot and the layout
the Pool's `prepare` step produced. -/
structure TerminalCall where
  pool : solana_pubkey.Pubkey
  infos : Slice AspisX2.solana_account_info.AccountInfo
  idata : Slice U8
  slot : U64
  layout : AspisX2.pair_forest.PairForestSpendLayoutV1

/-- Conclusion per terminal at oracle `H`: the H-host analogue of `TerminalRootAppendSound`
(the antecedents are the forward run with `oracleTerminalHost dc lc H` in place of `verifyTrace`). -/
def TerminalAppendSoundH (dc : DataCells) (lc : LamportCells) (H : Bytes → State) (tc : TerminalCall) : Prop :=
  ∀ (inputs : AspisX2.pair_forest.TerminalInputsV1) (verified : AspisX2.pair_forest.TerminalVerifiedV1)
    (host1 : Unit)
    (result : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalResultV1),
    AspisX2.pair_forest.load_terminal_inputs_v1 tc.pool tc.infos tc.idata = .ok (.Ok inputs) →
    AspisX2.pair_forest.verify_terminal_v1 (oracleTerminalHost dc lc H)
      tc.pool tc.infos inputs tc.layout tc.slot () = .ok (.Ok verified, host1) →
    AspisX2.pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value verified.authenticated = .ok result →
    TerminalAppendVerified inputs.lane inputs.request result.verified_afterstate

/-- The world-`H` terminal `tc` succeeded (its forward run over `oracleTerminalHost dc lc H` returned a
verified result) and `c` is a verifier context of that call (`VerifiedCallAt`), with the lane carrier row at `c`. -/
def TerminalSubmissionAt (dc : DataCells) (lc : LamportCells) (H : Bytes → State)
    (tc : TerminalCall) (c : EntryContext) : Prop :=
  ∃ (inputs : AspisX2.pair_forest.TerminalInputsV1) (verified : AspisX2.pair_forest.TerminalVerifiedV1)
    (host1 : Unit),
    AspisX2.pair_forest.load_terminal_inputs_v1 tc.pool tc.infos tc.idata = .ok (.Ok inputs) ∧
    AspisX2.pair_forest.verify_terminal_v1 (oracleTerminalHost dc lc H)
      tc.pool tc.infos inputs tc.layout tc.slot () = .ok (.Ok verified, host1) ∧
    VerifiedCallAt H inputs verified c ∧ SharedLane tc.infos c

/-- Experiment identification (the model premise C6, of the kind of `NativeCampaignAligned`): the committed
world-`H` terminals, in order, are paired with DISTINCT campaign submissions (a sublist of `runs`), each
submission's context being a verifier context of its terminal's call. -/
def TerminalsPaired (dc : DataCells) (lc : LamportCells) (H : Bytes → State)
    (tcs : List TerminalCall) (runs : List (Submission Bytes State EntryContext Bool)) : Prop :=
  ∃ rs : List (Submission Bytes State EntryContext Bool), rs.Sublist runs ∧
    List.Forall₂ (fun tc r => TerminalSubmissionAt dc lc H tc r.context) tcs rs

/-- Every successful world-`H` forward run has a context satisfying the call part of `TerminalSubmissionAt`
(so the identification premise names a context that exists). -/
theorem terminal_has_call_ctx (dc : DataCells) (lc : LamportCells) (H : Bytes → State) (tc : TerminalCall)
    (inputs : AspisX2.pair_forest.TerminalInputsV1) (verified : AspisX2.pair_forest.TerminalVerifiedV1)
    (host1 : Unit)
    (hver : AspisX2.pair_forest.verify_terminal_v1 (oracleTerminalHost dc lc H)
      tc.pool tc.infos inputs tc.layout tc.slot () = .ok (.Ok verified, host1)) :
    ∃ c, VerifiedCallAt H inputs verified c := by
  obtain ⟨c, hc, _⟩ := oracle_verify_call dc lc H tc.pool tc.infos inputs tc.layout tc.slot verified host1 hver
  exact ⟨c, hc⟩

/-- A successful world-`H` terminal HANDLER (`process_pair_forest_terminal_with_host_v1` over
`oracleTerminalHost dc lc H`, as in M-F1-3's `OracleNativeTxClass`) yields a `TerminalCall` with a successful
forward run and a verifier context. -/
theorem handler_terminal_call {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
    (dc : DataCells) (lc : LamportCells) (H : Bytes → State)
    (pool : solana_pubkey.Pubkey) (infos : Slice AspisX2.solana_account_info.AccountInfo)
    (idata : Slice U8) (slot : U64) (rent : AspisX2.solana_rent.Rent)
    (runtime runtimeOut : R) (hostOut : Unit)
    (hEntry : AspisX2.pair_forest.process_pair_forest_terminal_with_host_v1
      inst (oracleTerminalHost dc lc H) pool infos idata slot rent runtime () =
      .ok (.Ok (), runtimeOut, hostOut)) :
    ∃ (layout : AspisX2.pair_forest.PairForestSpendLayoutV1) (inputs : AspisX2.pair_forest.TerminalInputsV1)
      (verified : AspisX2.pair_forest.TerminalVerifiedV1) (host1 : Unit) (c : EntryContext),
      AspisX2.pair_forest.load_terminal_inputs_v1 pool infos idata = .ok (.Ok inputs) ∧
      AspisX2.pair_forest.verify_terminal_v1 (oracleTerminalHost dc lc H)
        pool infos inputs layout slot () = .ok (.Ok verified, host1) ∧
      VerifiedCallAt H inputs verified c := by
  obtain ⟨inputs, layout, verified, host1, hLoad, hVer⟩ :=
    terminal_entrypoint_verify_call inst (oracleTerminalHost dc lc H)
      pool infos idata slot rent runtime runtimeOut () hostOut hEntry
  obtain ⟨c, hc, _⟩ := oracle_verify_call dc lc H pool infos inputs layout slot verified host1 hVer
  exact ⟨layout, inputs, verified, host1, c, hLoad, hVer, hc⟩

/-- Per terminal: the experiment identification plus the extractor output at that context give the per-`H`
append conclusion (determinism of `load` and `verify_terminal_v1` transfers it to every forward-run binding). -/
theorem appendSoundH_of_submission (D : LiteralByteProtocol.Decoder)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (dc : DataCells) (lc : LamportCells) (H : Bytes → State) (tc : TerminalCall) (c : EntryContext)
    (hsub : TerminalSubmissionAt dc lc H tc c) (hEx : ExtractedCtx c) :
    TerminalAppendSoundH dc lc H tc := by
  obtain ⟨inputs0, verified0, h0, hload0, hver0, hcall, hsh⟩ := hsub
  intro inputs verified host1 result hload hver hAuth
  have hi : inputs = inputs0 := core.result.Result.Ok.inj (Result.ok_injective (hload.symm.trans hload0))
  subst hi
  have hp := Result.ok_injective (hver.symm.trans hver0)
  have hv : verified = verified0 := core.result.Result.Ok.inj (congrArg Prod.fst hp)
  subst hv
  exact terminalAppendVerified_of_verifiedCallAt D ContractAny H tc.pool tc.infos tc.idata inputs verified
    result c hload hAuth hcall hEx hsh

/-- **`TerminalCampaignAligned` derived.**  From the identification premise, the contexts of the paired
submissions are campaign submissions with `rustVerdict H c = true` (proved from the oracle-`H` acceptance),
there is one per committed terminal, and their number is at most the number of submissions. -/
theorem terminalCampaignAligned_of_paired (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (dc : DataCells) (lc : LamportCells) (H : Bytes → State)
    (tcs : List TerminalCall) (runs : List (Submission Bytes State EntryContext Bool))
    (hP : TerminalsPaired dc lc H tcs runs) :
    ∃ ctxs : List EntryContext,
      TerminalCampaignAligned H ctxs runs ∧
      List.Forall₂ (fun tc c => TerminalSubmissionAt dc lc H tc c) tcs ctxs ∧
      tcs.length ≤ runs.length := by
  obtain ⟨rs, hsub, h2⟩ := hP
  refine ⟨rs.map (fun r => r.context), ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
    obtain ⟨tc, _, hts⟩ := forall₂_mem_right h2 r hr
    obtain ⟨_, _, _, _, _, ⟨_, bytes, _, _, hStage, _⟩, _⟩ := hts
    exact ⟨r, hsub.subset hr, rfl,
      (stage2_entry_ok_rustVerdict_true D d ContractAny H r.context bytes hStage).1⟩
  · have hmap : List.Forall₂ (fun tc c => TerminalSubmissionAt dc lc H tc c) tcs (rs.map (fun r => r.context)) := by
      clear hsub
      induction h2 with
      | nil => exact List.Forall₂.nil
      | cons hab _ ih => exact List.Forall₂.cons hab ih
    exact hmap
  · rw [h2.length_eq]; exact hsub.length_le

/-- On `¬ rustFails` (the M-F1-3 event), every paired committed world-`H` terminal's afterstate is the correct
lane append. -/
theorem terminals_appendSound_of_not_rustFails (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (dc : DataCells) (lc : LamportCells) (adv : Adversary Bytes State EntryContext) (k : Nat)
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins)
    (tcs : List TerminalCall)
    (hP : TerminalsPaired dc lc H tcs (campaignRuns D d adv k H))
    (hno : ¬ AspisBlitzRustEmb.rustFails D d (campaignRuns D d adv k H) coins) :
    ∀ tc ∈ tcs, TerminalAppendSoundH dc lc H tc := by
  obtain ⟨ctxs, hAl, h2, _⟩ := terminalCampaignAligned_of_paired D d ContractAny dc lc H tcs _ hP
  have hEx := extractedCtx_of_not_rustFails D d H ctxs (campaignRuns D d adv k H) coins hAl
    (fun r hr => shadow_reply_eq _ _ adv H k [] [] [] r hr) hno
  intro tc htc
  obtain ⟨c, hc, hsub⟩ := forall₂_mem_left h2 tc htc
  exact appendSoundH_of_submission D ContractAny dc lc H tc c hsub (hEx c hc)

/-! ## 5. Composed corollary: same event, same mass as M-F1-3 -/

def terminalAppendBad (dc : DataCells) (lc : LamportCells)
    (tcs : (Bytes → State) → List TerminalCall)
    (H : Bytes → State) (_coins : GSConcreteByteDecoderBank.RawCoins) : Prop :=
  ¬ ∀ tc ∈ tcs H, TerminalAppendSoundH dc lc H tc

/-- Same space as `e2eNativeDebitsFailureMass` and `extractionFailureMass`. -/
def terminalAppendFailureMass
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat)
    (dc : DataCells) (lc : LamportCells)
    (tcs : (Bytes → State) → List TerminalCall) (g : Bytes → State) : ℚ :=
  mean (fun h : {q // q ∈ embDomainF AspisBlitzRustConvW15.callerFilter2 D d adv k} → State =>
    mean (fun coins : GSConcreteByteDecoderBank.RawCoins =>
      indicator (terminalAppendBad dc lc tcs
        (extendWith (embDomainF AspisBlitzRustConvW15.callerFilter2 D d adv k) h g) coins)))

theorem terminal_append_failure_le_rustCampaignMass
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (adv : Adversary Bytes State EntryContext) (k : Nat)
    (dc : DataCells) (lc : LamportCells)
    (tcs : (Bytes → State) → List TerminalCall)
    (hPaired : ∀ H, TerminalsPaired dc lc H (tcs H) (campaignRuns D d adv k H))
    (g : Bytes → State) :
    terminalAppendFailureMass D d adv k dc lc tcs g ≤ AspisBlitzRustFinal.rustCampaignMass D d adv k g := by
  unfold terminalAppendFailureMass AspisBlitzRustFinal.rustCampaignMass rustCampaignMassF
  refine mean_mono fun h => mean_mono fun coins => ?_
  set H := extendWith (embDomainF AspisBlitzRustConvW15.callerFilter2 D d adv k) h g
  have hImp : terminalAppendBad dc lc tcs H coins →
      AspisBlitzRustEmb.rustFails D d (campaignRuns D d adv k H) coins := by
    intro hBad
    by_contra hNo
    exact hBad (terminals_appendSound_of_not_rustFails D d ContractAny dc lc adv k H coins (tcs H)
      (hPaired H) hNo)
  unfold indicator
  split_ifs with h1 h2
  · exact le_refl 1
  · exact absurd (hImp h1) h2
  · exact zero_le_one
  · exact le_refl 0

/-- **Composed corollary (absorbed bound).**  For every oracle `H`, at most `k` committed world-`H` terminals
are paired; and except with probability `(Q + k) / 2^100` over `(H, coins)` (the M-F1-3 bound, on the M-F1-3
event `rustFails`, nothing added), every committed world-`H` terminal's afterstate is the correct lane append. -/
theorem terminal_append_except_prob
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat) (hk : 1 ≤ k)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q)
    (dc : DataCells) (lc : LamportCells)
    (tcs : (Bytes → State) → List TerminalCall)
    (hPaired : ∀ H, TerminalsPaired dc lc H (tcs H) (campaignRuns D d adv k H))
    (g : Bytes → State) :
    (∀ H, (tcs H).length ≤ k) ∧
    terminalAppendFailureMass D d adv k dc lc tcs g ≤ ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 := by
  refine ⟨fun H => ?_, le_trans (terminal_append_failure_le_rustCampaignMass D d ContractAny adv k dc lc tcs hPaired g)
    (rust_campaign_soundness_strict_d4 D d ContractAny ContractReserve adv k Q hk budget g)⟩
  obtain ⟨_, _, _, hlen⟩ := terminalCampaignAligned_of_paired D d ContractAny dc lc H (tcs H) _ (hPaired H)
  rw [campaignRuns_length] at hlen
  exact hlen

/-- Unabsorbed form: `(Q + k) / 2^100 + kappa (Q + 1111 k)`. -/
theorem terminal_append_except_prob_with_kappa
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat) (hk : 1 ≤ k)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q)
    (dc : DataCells) (lc : LamportCells)
    (tcs : (Bytes → State) → List TerminalCall)
    (hPaired : ∀ H, TerminalsPaired dc lc H (tcs H) (campaignRuns D d adv k H))
    (g : Bytes → State) :
    terminalAppendFailureMass D d adv k dc lc tcs g ≤
      ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 + BinCombinedMerkleCollision.kappa (Q + k * 1111) :=
  le_trans (terminal_append_failure_le_rustCampaignMass D d ContractAny adv k dc lc tcs hPaired g)
    (AspisBlitzRustClean.rust_campaign_soundness_final D d ContractAny ContractReserve adv k Q hk budget g)

/-! ## 6. Non-vacuity at a single terminal (`ts = [t]`), relative -/

/-- The adversary that submits the fixed context `c` and reads nothing. -/
def constAdv (c : EntryContext) : Adversary Bytes State EntryContext := fun _ _ => .done c

theorem constAdv_ownReads (c : EntryContext) (V : EntryContext → Program Bytes State Bool)
    (H : Bytes → State) (n : Nat) (own : Log Bytes State) (hist : List (EntryContext × Bool)) :
    ownReads V id (constAdv c) H n own hist = 0 := by
  induction n generalizing own hist with
  | zero => rfl
  | succ n ih => simp [ownReads, constAdv, eval, ih]

theorem campaignRuns_constAdv_one (D : LiteralByteProtocol.Decoder) (d : Input) (c : EntryContext)
    (H : Bytes → State) :
    ∃ r, campaignRuns D d (constAdv c) 1 H = [r] ∧ r.context = c := by
  exact ⟨_, rfl, rfl⟩

/-- The committed-terminal list of the single-terminal witness: `[tc]` at the oracles where `tc` is a world-`H`
terminal call with verifier context `c`, else `[]`. -/
def singleTcs (dc : DataCells) (lc : LamportCells) (tc : TerminalCall) (c : EntryContext) :
    (Bytes → State) → List TerminalCall :=
  fun H => if TerminalSubmissionAt dc lc H tc c then [tc] else []

/-- **Non-vacuity (relative).**  For one terminal call `tc` and one context `c`, with `k = 1`, `Q = 0`, the
adversary `constAdv c` and `tcs H := [tc]` exactly when `TerminalSubmissionAt dc lc H tc c` (else `[]`),
every premise of `terminal_append_except_prob` other than the adopted rows `ContractAny`, `ContractReserve` holds,
and at any `H1` with `TerminalSubmissionAt dc lc H1 tc c` the list is `[tc]`.  The one premise not exhibited
is such an `H1`: an accepting oracle-host run of a concrete terminal (seventh pass, `NotExhausted`). -/
theorem nonvacuous_single_terminal (D : LiteralByteProtocol.Decoder) (d : Input)
    (dc : DataCells) (lc : LamportCells) (tc : TerminalCall) (c : EntryContext) :
    (1 ≤ 1) ∧
    (∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id (constAdv c) H 1 [] [] ≤ 0) ∧
    (∀ H, TerminalsPaired dc lc H (singleTcs dc lc tc c H) (campaignRuns D d (constAdv c) 1 H)) ∧
    (∀ H1, TerminalSubmissionAt dc lc H1 tc c → singleTcs dc lc tc c H1 = [tc]) := by
  refine ⟨le_refl 1, fun H V => by simp [constAdv_ownReads], fun H => ?_,
    fun H1 h1 => by simp [singleTcs, h1]⟩
  obtain ⟨r, hr, hrc⟩ := campaignRuns_constAdv_one D d c H
  rw [hr]
  by_cases hs : TerminalSubmissionAt dc lc H tc c
  · refine ⟨[r], List.Sublist.refl _, ?_⟩
    simp only [singleTcs, hs, ite_true]
    exact List.Forall₂.cons (by rw [hrc]; exact hs) List.Forall₂.nil
  · refine ⟨[], List.nil_sublist _, ?_⟩
    simp only [singleTcs, hs, ite_false]
    exact List.Forall₂.nil

#print axioms to_vec_u8_deref
#print axioms finish_emit
#print axioms terminalAppendVerified_of_verifiedCallAt
#print axioms oracle_verify_call
#print axioms handler_terminal_call
#print axioms appendSoundH_of_submission
#print axioms terminalCampaignAligned_of_paired
#print axioms terminals_appendSound_of_not_rustFails
#print axioms terminal_append_failure_le_rustCampaignMass
#print axioms terminal_append_except_prob
#print axioms terminal_append_except_prob_with_kappa
#print axioms nonvacuous_single_terminal

end AspisE2E.F16HostParam
end
