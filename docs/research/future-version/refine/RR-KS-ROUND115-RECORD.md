# RR-KS round 115: commitment before query

Proved `AspisRR.RoundKS115.commit_before_query : AspisRR.RoundKS114.CommitBeforeQuery`, discharging the unchanged round-114 proposition. Commitment frames at rows 0, 2 and 30 precede the row-31 query frame in first-read order on accepted nodeC runs outside the existing targeted-hit event and within the existing read budget. The D4 campaign theorem remains open in its campaign lane; recovery stability and row-31 recovery belong to rr-ksh. No additional event, charge or adversary restriction is introduced.

Obligation advanced: the D4 campaign theorem's commitment-to-query order premise. This is a model theorem, not source-to-model refinement or a campaign theorem. The real program and any bit figure are out of scope.

The nodeC model concerns item-29 emission 6e52deafce8 derived from c88da9f6fbd, with lexical call-graph check c00a8de6d66. The emission is not a pin of record; fixtures and devnet deployment remain outstanding. Measured P is 1520 for transfer and 1524 for withdrawal.

## Established chain

1. `sampler_exit` identifies each state-carrying address with a member of the sampler's evaluation log. Row 0 uses initialization, row-zero absorb, advance; ordinary rows use absorb, advance; row 26 uses absorb, advance, reseed. The exit's oracle value equals the row's returned state. Squeeze reads remain in the actual log but are not needed in the target chain.
2. `accepted_messages` derives the constructor schedule from acceptance and the existing parser alignment. `actual_row_exit` identifies those addresses with the ACTUAL `chainR33` logs row by row for every row below 31, and identifies the exit value with the next prefix state. `actual_entry_target` includes the first absorb of row 31's query sampler.
3. `adjacent_before` appends the next row's actual frame to each target chain and applies `AspisRR.RoundKS111.target_chain_before`. Its read premises come from the second conjunct of `AspisRR.RoundKS114.accepted_path_and_transcript_reads`; the next frame uses that theorem's first conjunct. This covers ordinary advance/absorb, the row-26 reseed, and the row-30 to row-31 query transition.
4. `rows_before` composes adjacent first-read orders by `before_trans`. `commit_before_query` instantiates it at `frameRow k` for each of the three trees, with no change to `CommitBeforeQuery`.

## Full statements and hypotheses

All declarations below are in `AspisRR.RoundKS115`. The abbreviations `rowPrefix` and `frame`, defined in `AspisRRKS115Actual.lean:19` and `:23`, denote the actual literal-protocol prefix and the nodeC run's `frameFromView` respectively.

`sampler_exit` is a generic sampler lemma. Its hypotheses are the address/payload capacity bound, the sampler's constructor schedule and exclusion of the query row; they are discharged for actual rows by `accepted_messages` and the row bound. It establishes log membership and output state, not first-read order.

`lean/refine/AspisRRKS115Sampler.lean:25`:

```lean
theorem sampler_exit {M Cv : Type} {L : Nat} (p : Params M Cv L)
    (hD : 5 ≤ p.D) (H : Bytes → State) (row : Nat)
    (P : UnifiedSampler.Prefix M Cv L) (m : TranscriptView.Message M)
    (valid : UnifiedSampler.messageValid row m) (notQuery : row ≠ 31) :
    let s := ProgramSamplerMap.map Addr.toBytes (UnifiedSampler.samp p hD row P m)
    ∃ a mid b, firstCell s = some a ∧
      AspisRR.RoundKS111.targetChain H a (mid ++ [b]) ∧
      (∀ x ∈ a :: (mid ++ [b]), x ∈ (eval H s.toProgram).1.map Prod.fst) ∧
      (eval H s.toProgram).2.2 = H b
```

`lean/refine/AspisRRKS115Actual.lean:29`:

```lean
theorem accepted_messages (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (row : Nat) (bound : row < 33) :
    UnifiedSampler.messageValid row (LiteralTranscript.erase ((input P H).proof row))
```

Acceptance is its only run hypothesis; the row bound selects the established first 33 rows. No constructor restriction is imposed on the prover.

`lean/refine/AspisRRKS115Actual.lean:57`:

```lean
theorem actual_row_exit (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (row : Nat) (bound : row < 31) :
    ∃ mid b, AspisRR.RoundKS111.targetChain H (frame D P H row) (mid ++ [b]) ∧
      (∀ x ∈ frame D P H row :: (mid ++ [b]),
        x ∈ (eval H (chainR33 (pr D) (input P H).stored H
          (input P H).statement (input P H).proof row).toProgram).1.map Prod.fst) ∧
      UnifiedSampler.stateOf SelectedTranscriptParams.params
        (LiteralTranscript.erasePrefix (rowPrefix D P H (row+1))) = H b
```

Acceptance and a row below 31 suffice. Its read conclusion is membership in the actual chain log, and its state equality concerns the next actual prefix. It does not yet assert first-read order.

`lean/refine/AspisRRKS115Adjacent.lean:17`:

```lean
theorem payload_entry_target {M Cv : Type} {L : Nat} (p : Params M Cv L)
    (hD : 5 ≤ p.D) (row : Nat) (positive : row ≠ 0)
    (T : UnifiedSampler.Prefix M Cv L) (m : M) :
    AspisRR.RoundKS60.nodeCTarget 4
      ((firstCell (ProgramSamplerMap.map Addr.toBytes
        (UnifiedSampler.samp p hD row T (.payload m)))).getD []) =
      some (UnifiedSampler.stateOf p T)
```

This generic byte-layout fact assumes only the named capacity bound and a positive row. It covers the ordinary, reseed and query sampler entries; the payload is arbitrary.

`lean/refine/AspisRRKS115Adjacent.lean:38`:

```lean
theorem actual_entry_target (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (row : Nat) (positive : row ≠ 0) (bound : row < 33) :
    AspisRR.RoundKS60.nodeCTarget 4 (frame D P H row) =
      some (UnifiedSampler.stateOf SelectedTranscriptParams.params
        (LiteralTranscript.erasePrefix (rowPrefix D P H row)))
```

Acceptance and a positive row below 33 supply the payload schedule. It establishes the existing prefix selector at the actual frame, not a new collision target.

`lean/refine/AspisRRKS115Adjacent.lean:72`:

```lean
theorem adjacent_before (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable
      (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q)
      emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1)
    (row : Nat) (bound : row < 31) :
    Before (eval H (HitMass.original D (decision separatedNode) P)).1
      (frame D P H row) (frame D P H (row+1))
```

The run premises are exactly acceptance, the first-read budget and exclusion of the existing targeted-hit event. The row bound selects transitions into rows at most 31. Consistency is supplied by `FS.eval_consistent`; no separate consistency premise is retained.

`lean/refine/AspisRRKS115Order.lean:16`:

```lean
theorem rows_before (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable
      (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q)
      emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1)
    (lo hi : Nat) (order : lo < hi) (bound : hi ≤ 31) :
    Before (eval H (HitMass.original D (decision separatedNode) P)).1
      (frame D P H lo) (frame D P H hi)
```

The same run premises are retained. The numerical bounds select any strict pair of rows through 31; the conclusion is first-read order, not merely row-index order.

`lean/refine/AspisRRKS115Commit.lean:11`:

```lean
theorem commit_before_query : AspisRR.RoundKS114.CommitBeforeQuery
```

The full proposition is the existing `AspisRR.RoundKS114.CommitBeforeQuery` in `AspisRRKS114Statement.lean:17`. It universally quantifies decoder, prover, oracle, initial state and budget. Its only run premises remain acceptance, the first-read budget and exclusion of `AllAddressCollision.bad iv nodeCTarget Q`; it concludes the stated order for every tree. There are no named hypotheses awaiting discharge and no dependency on a result from another parallel lane.

## Validation and handoff

Five final focused X20 compiles exit 0, in dependency order: sampler, actual-chain identification, adjacent-row order, row composition, final proposition. All eight public theorem audits report exactly `[propext, Classical.choice, Quot.sound]`. Prior-round objects were reused; no unchanged dependency or complete regression was rebuilt. Every attempt ran in its own capped scope with MemoryHigh 6 GiB, MemoryMax 8 GiB and MemorySwapMax 0, using the prescribed single-threaded Lean settings. The ordered search path, committed path-list hash, exact source revisions and hashes, exit status, wall time, peak RSS, swap and axiom output for all nine attempts are in `RR-KS-ROUND115-RECEIPTS.json`.

The initial sampler attempt failed on under-specified bounded addresses and a recursive list rewrite; the replacement specifies those addresses and uses list-constructor rewrites. Three actual-chain attempts failed on local syntax/projection elaboration or broad contradiction search. The final proof uses explicit constructor-local eliminations, avoiding evaluation of the accepted run. No limit was raised. Failed attempts are retained in the receipts and are not evidence for the final theorem.

Landing check exits 0.

Stopped after the sole round-115 item: the exact `CommitBeforeQuery` proposition is discharged. The rr-ksh lane can replace its `CommitBeforeQuery` hypothesis with `AspisRR.RoundKS115.commit_before_query`; its recovery work is not repeated here. Selected-word alignment, single-pass separate-mass transport and the D4 campaign theorem remain with their assigned lanes. No background job remains. Status: target not yet established.
