# Round 3 complete theorem statements

## AspisSamplerCanonical.lean:8 — bind_ok_inv

```lean
theorem bind_ok_inv {α β : Type} (p : Result α) (f : α → Result β) (b : β)
    (h : Aeneas.Std.bind p f = .ok b) : ∃ a, p = .ok a ∧ f a = .ok b
```

## AspisSamplerCanonical.lean:16 — scalar_sample_canonical

```lean
theorem scalar_sample_canonical (b : DigestBytes) (nz : Bool) :
    ∃ q, (if nz then sampler.gamma_sample b else sampler.ordinary_sample b) = .ok q ∧ CanonE q
```

## AspisSamplerCanonical.lean:27 — qm31_sample_canonical

```lean
theorem qm31_sample_canonical (b : DigestBytes) :
    CanonQM31 (SamplerValues.raw4 (SamplerValues.digits4 b))
```

## AspisSamplerCanonical.lean:39 — scalar_canonical

```lean
theorem scalar_canonical {H : Type} (D : aspis_core.digest.Digest32 H)
    (t : transcript.Transcript H) (row : U8) (payload : Slice U8) (nz : Bool)
    (q : aspis_core.field.wide_exact.WideExact) (t' : transcript.Transcript H)
    (h : transcript.Transcript.scalar D t row payload nz = .ok (q,t')) : CanonE q
```

## AspisSamplerCanonical.lean:55 — scalar_k_canonical

```lean
theorem scalar_k_canonical {H : Type} (D : aspis_core.digest.Digest32 H)
    (t : transcript.Transcript H) (row : U8) (payload : Slice U8)
    (q : aspis_core.field.QM31) (t' : transcript.Transcript H)
    (h : transcript.Transcript.scalar_k D t row payload = .ok (q,t')) : CanonQM31 q
```

## AspisPreparedSamplerFacts.lean:7 — second_alpha_canonical

```lean
theorem second_alpha_canonical {H : Type} (D : aspis_core.digest.Digest32 H)
    (t : transcript.Transcript H) (v : verifier.View)
    (q : aspis_core.field.wide_exact.WideExact) (t' : transcript.Transcript H)
    (h : verifier.second_alpha D t v = .ok (q,t')) : CanonE q
```

## AspisPreparedSamplerFacts.lean:26 — prepared_end_canonical

```lean
theorem prepared_end_canonical {H : Type} (D : aspis_core.digest.Digest32 H)
    (v : verifier.View) (t : transcript.Transcript H) (row : U8)
    (g k a0 a1 : aspis_core.field.wide_exact.WideExact)
    (cg : CanonE g) (ck : CanonE k) (c0 : CanonE a0) (c1 : CanonE a1)
    (s : PreparedSamples)
    (h : preparedSampleEnd D v t row g k a0 a1 = .ok (.Ok s)) :
    CanonE s.gamma ∧ CanonE s.kappa ∧ CanonE s.alpha0 ∧ CanonE s.alpha1 ∧ CanonQM31 s.rho
```

## AspisPreparedSamplerFacts.lean:45 — prepared_samples_canonical

```lean
theorem prepared_samples_canonical {H : Type} (D : aspis_core.digest.Digest32 H)
    (sem : r1_semantic.Verified H) (v : verifier.View) (hash : H)
    (s : PreparedSamples) (h : preparedSamples D sem v hash = .ok (.Ok s)) :
    CanonE s.gamma ∧ CanonE s.kappa ∧ CanonE s.alpha0 ∧ CanonE s.alpha1 ∧ CanonQM31 s.rho
```

## AspisPreparedSamplerFacts.lean:64 — SamplerFact_gamma

```lean
theorem SamplerFact_gamma {H : Type} (D : aspis_core.digest.Digest32 H)
    (sem : r1_semantic.Verified H) (v : verifier.View) (hash : H)
    (s : PreparedSamples) (h : preparedSamples D sem v hash = .ok (.Ok s)) :
    CanonE s.gamma
```

## AspisPreparedSamplerFacts.lean:69 — SamplerFact_kappa

```lean
theorem SamplerFact_kappa {H : Type} (D : aspis_core.digest.Digest32 H)
    (sem : r1_semantic.Verified H) (v : verifier.View) (hash : H)
    (s : PreparedSamples) (h : preparedSamples D sem v hash = .ok (.Ok s)) :
    CanonE s.kappa
```

## AspisPreparedSamplerFacts.lean:74 — SamplerFact_alpha0

```lean
theorem SamplerFact_alpha0 {H : Type} (D : aspis_core.digest.Digest32 H)
    (sem : r1_semantic.Verified H) (v : verifier.View) (hash : H)
    (s : PreparedSamples) (h : preparedSamples D sem v hash = .ok (.Ok s)) :
    CanonE s.alpha0
```

## AspisPreparedSamplerFacts.lean:79 — SamplerFact_alpha1

```lean
theorem SamplerFact_alpha1 {H : Type} (D : aspis_core.digest.Digest32 H)
    (sem : r1_semantic.Verified H) (v : verifier.View) (hash : H)
    (s : PreparedSamples) (h : preparedSamples D sem v hash = .ok (.Ok s)) :
    CanonE s.alpha1
```

## AspisPreparedSamplerFacts.lean:84 — SamplerFact_rho

```lean
theorem SamplerFact_rho {H : Type} (D : aspis_core.digest.Digest32 H)
    (sem : r1_semantic.Verified H) (v : verifier.View) (hash : H)
    (s : PreparedSamples) (h : preparedSamples D sem v hash = .ok (.Ok s)) :
    CanonQM31 s.rho
```

## AspisPreparedCanonicalRefine.lean:8 — prepared_new_refines_canonical

```lean
theorem prepared_new_refines_canonical (H : Oracle) (sem : r1_semantic.Verified Unit)
    (hsem : CanonSem sem) (v : verifier.View) (ys : Fin 29 → WideExact)
    (hlen : 928 ≤ v.y1.val.length)
    (hbytes : ∀ l : Fin 29, AspisR1.FoldedLeafCodec.decodeWide
      (codecModelBytes (fieldChunk v.y1 l.val)) = some (ys l))
    (hinactive : CanonE v.inactive)
    (scratch : Array aspis_core.field.wide_exact.WideExact 29#usize) :
    (do let r ← verifier.Prepared.new (dig H) sem v () scratch; preparedObserve r) =
      (do let r ← preparedSamples (dig H) sem v ()
          .ok (match r with | .Err e => .Err e | .Ok s => .Ok (preparedModelValue sem v ys s)))
```

## AspisAdapterScan.lean:10 — afterstate_bytes

```lean
theorem afterstate_bytes : POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES = .ok 688#usize
```

## AspisAdapterScan.lean:14 — proof_bytes

```lean
theorem proof_bytes : aspis_r1_cost_probe.verifier.candidate.one_tx.format.PROOF_BYTES =
    .ok 55815#usize
```

## AspisAdapterScan.lean:17 — slice_eq_of_ne_false

```lean
theorem slice_eq_of_ne_false (a b : Slice U8)
    (h : core.cmp.impls.PartialEqShared.ne
      (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) a b = .ok false) :
    a.val = b.val
```

## AspisAdapterScan.lean:36 — scan_proof_buffer_success

```lean
theorem scan_proof_buffer_success (bytes : Slice U8) (s : r1_pool_adapter.ScannedAsqaProof)
    (h : r1_pool_adapter.scan_proof_buffer bytes = .ok (.Ok s)) :
    bytes.val.length = 56503 ∧ s.proof_length = 55815#usize ∧
    decode_pool_v1_pair_verified_afterstate_v1 (afterstatePrefix bytes) = .ok (.Ok s.candidate_afterstate) ∧
    (∃ encoded, encode_pool_v1_pair_verified_afterstate_v1 s.candidate_afterstate = .ok (.Ok encoded) ∧
      encoded.val = (afterstatePrefix bytes).val) ∧ bytes.val[696]? = some 2#u8
```

## AspisAdapterScan.lean:116 — scan_proof_buffer_wrong_length

```lean
theorem scan_proof_buffer_wrong_length (bytes : Slice U8) (h : bytes.val.length ≠ 56503) :
    r1_pool_adapter.scan_proof_buffer bytes =
      .ok (.Err solana_program_error.ProgramError.InvalidAccountData)
```

## AspisAdapterEmit.lean:22 — emit_result_success

```lean
theorem emit_result_success (statement : PoolV1PairForestTerminalStatementV1)
    (bytes : Array U8 792#usize)
    (h : r1_pool_adapter.emit_result statement = .ok (.Ok bytes)) :
    validate_pool_v1_pair_forest_terminal_result_against_statement_v1 statement
      (statementResult statement) = .ok (.Ok ()) ∧
    encode_pool_v1_pair_forest_terminal_result_v1 (statementResult statement) = .ok (.Ok bytes) ∧
    bytes.val.length = 792
```

## AspisAdapterStatement.lean:46 — asq8_common_refines

```lean
theorem asq8_common_refines (a : r1_pool_adapter.AuthenticatedAsq8Accounts)
    (c : PoolV1PairVerifiedAfterstateV1) :
    r1_pool_adapter.asq8_common a c = .ok (authenticatedCommon a c)
```

## AspisAdapterStatement.lean:50 — transfer_statement_box_success

```lean
theorem transfer_statement_box_success (common : PoolV1PairForestTerminalCommonV1)
    (p : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
    (s : PoolV1PairForestTerminalStatementV1)
    (h : r1_pool_adapter.transfer_statement_box common p = .ok (.Ok s)) :
    s = .PrivateTransfer common p
```

## AspisAdapterStatement.lean:66 — withdrawal_statement_box_success

```lean
theorem withdrawal_statement_box_success (common : PoolV1PairForestTerminalCommonV1)
    (p : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (s : PoolV1PairForestTerminalStatementV1)
    (h : r1_pool_adapter.withdrawal_statement_box common p = .ok (.Ok s)) :
    s = .Withdrawal common p
```

## AspisAdapterStatement.lean:82 — reconstruct_asq8_statement_success

```lean
theorem reconstruct_asq8_statement_success (request : PoolV1PairForestTerminalRequestV1)
    (a : r1_pool_adapter.AuthenticatedAsq8Accounts) (c : PoolV1PairVerifiedAfterstateV1)
    (s : PoolV1PairForestTerminalStatementV1)
    (h : r1_pool_adapter.reconstruct_asq8_statement request a c = .ok (.Ok s)) :
    s = reconstructedStatement request a c
```

## AspisAdapterStatement.lean:110 — reconstructed_payout

```lean
theorem reconstructed_payout (request : PoolV1PairForestTerminalRequestV1)
    (a : r1_pool_adapter.AuthenticatedAsq8Accounts) (c : PoolV1PairVerifiedAfterstateV1) :
    statementPayout (reconstructedStatement request a c) = requestStatement request
```

## AspisAdapterStatement.lean:115 — semantic_public_payout

```lean
theorem semantic_public_payout (s : PoolV1PairForestTerminalStatementV1) :
    (do let p ← PoolV1PairForestTerminalStatementV1.semantic_public s
        Result.ok (semanticPayout p)) = .ok (statementPayout s)
```

## AspisAdapterValidate.lean:10 — validate_asq8_success

```lean
theorem validate_asq8_success (program : solana_pubkey.Pubkey)
    (accounts : Slice r1_pool_adapter.owned.OwnedAccount) (data : Slice U8)
    (current_slot : core.result.Result U64 solana_program_error.ProgramError)
    (v : r1_pool_adapter.ValidatedAsqa)
    (h : r1_pool_adapter.owned.validate_asq8 program accounts data current_slot = .ok (.Ok v)) :
    ∃ request auth scanned proofData,
      decode_pool_v1_pair_forest_terminal_request_v1 data = .ok (.Ok request) ∧
      r1_pool_adapter.scan_proof_buffer proofData = .ok (.Ok scanned) ∧
      r1_pool_adapter.reconstruct_asq8_statement request auth scanned.candidate_afterstate = .ok (.Ok v.statement) ∧
      v.proof_length = scanned.proof_length
```

## AspisAdapterValidate.lean:85 — request_statement_fields

```lean
theorem request_statement_fields (request : PoolV1PairForestTerminalRequestV1) :
    (requestStatement request).pool = (payoutRequest request).pool ∧
    (requestStatement request).deployment = (payoutRequest request).deployment ∧
    (requestStatement request).destination =
      (if (payoutRequest request).withdrawal then some (payoutRequest request).destination else none) ∧
    (requestStatement request).amount = (payoutRequest request).amount
```

## AspisAdapterValidate.lean:94 — validated_statement_payout

```lean
theorem validated_statement_payout (program : solana_pubkey.Pubkey)
    (accounts : Slice r1_pool_adapter.owned.OwnedAccount) (data : Slice U8)
    (slot : core.result.Result U64 solana_program_error.ProgramError)
    (v : r1_pool_adapter.ValidatedAsqa)
    (h : r1_pool_adapter.owned.validate_asq8 program accounts data slot = .ok (.Ok v)) :
    ∃ request, decode_pool_v1_pair_forest_terminal_request_v1 data = .ok (.Ok request) ∧
      statementPayout v.statement = requestStatement request
```

## AspisAdapterValidate.lean:106 — validated_proof_length

```lean
theorem validated_proof_length (program : solana_pubkey.Pubkey)
    (accounts : Slice r1_pool_adapter.owned.OwnedAccount) (data : Slice U8)
    (slot : core.result.Result U64 solana_program_error.ProgramError)
    (v : r1_pool_adapter.ValidatedAsqa)
    (h : r1_pool_adapter.owned.validate_asq8 program accounts data slot = .ok (.Ok v)) :
    v.proof_length = 55815#usize
```

## AspisAdapterEntry.lean:11 — stage2_owned_success

```lean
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
      r1_pool_adapter.emit_result validated.statement = .ok (.Ok bytes)
```

## AspisAdapterEntry.lean:78 — semantic_public_payout_success

```lean
theorem semantic_public_payout_success (s : PoolV1PairForestTerminalStatementV1) (p : r0.Public)
    (h : PoolV1PairForestTerminalStatementV1.semantic_public s = .ok p) :
    semanticPayout p = statementPayout s
```

## AspisAdapterEntry.lean:89 — stage2_e1

```lean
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
      encode_pool_v1_pair_forest_terminal_result_v1 (statementResult validated.statement) = .ok (.Ok bytes)
```

## AspisAdapterReturn.lean:9 — stage2_success_owned

```lean
theorem stage2_success_owned (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (bytes : Array U8 792#usize)
    (h : r1_pool_adapter.owned.stage2 program accounts data = .ok (.Ok bytes)) :
    ∃ owned slot, r1_pool_adapter.owned.stage2_owned program owned data slot = .ok (.Ok bytes)
```

## AspisAdapterReturn.lean:53 — process_some_stage2

```lean
theorem process_some_stage2 (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (bytes : Array U8 792#usize)
    (h : r1_pool_adapter.process program accounts data = .ok (.Ok (some bytes))) :
    r1_pool_adapter.owned.stage2 program accounts data = .ok (.Ok bytes)
```

## AspisAdapterReturn.lean:101 — instruction_emits_buffer

```lean
theorem instruction_emits_buffer (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (bytes : Array U8 792#usize)
    (hp : r1_pool_adapter.process program accounts data = .ok (.Ok (some bytes)))
    (h : process_r1_cost_probe_instruction program accounts data = .ok (.Ok ())) :
    pool_route.admitted data = .ok true ∧ set_return_data_v1 (Array.to_slice bytes) = .ok ()
```

## AspisAdapterReturn.lean:120 — returned_statement_result

```lean
theorem returned_statement_result (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (bytes : Array U8 792#usize)
    (hp : r1_pool_adapter.process program accounts data = .ok (.Ok (some bytes)))
    (h : process_r1_cost_probe_instruction program accounts data = .ok (.Ok ())) :
    ∃ owned slot request validated pub proofData proofSlice,
      r1_pool_adapter.owned.stage2_owned program owned data slot = .ok (.Ok bytes) ∧
      decode_pool_v1_pair_forest_terminal_request_v1 data = .ok (.Ok request) ∧
      r1_pool_adapter.owned.validate_asq8 program owned data slot = .ok (.Ok validated) ∧
      PoolV1PairForestTerminalStatementV1.semantic_public validated.statement = .ok pub ∧
      semanticPayout pub = requestStatement request ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
        proofData {start := 688#usize, «end» := 56503#usize} = .ok proofSlice ∧
      aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
        SolanaDigest.Insts.Aspis_coreDigestDigest32 pub proofSlice () = .ok (.Ok ()) ∧
      encode_pool_v1_pair_forest_terminal_result_v1 (statementResult validated.statement) = .ok (.Ok bytes) ∧
      set_return_data_v1 (Array.to_slice bytes) = .ok () ∧ bytes.val.length = 792
```
