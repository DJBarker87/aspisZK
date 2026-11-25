No new event or undischarged premise; `capMax` and `verifierCharge40` are unchanged. Proved `decodes_rows_low_iv0` for every row 1–30 and the full join `decodes_rows_all_iv0` for rows 0–39, at `iv0 := SelectedTranscriptParams.params.iv`. No decoding row remains open at iv0. The downstream single-pass and campaign specialisations, and implementation refinement, are not claimed by these theorems.

# RR-KSH round 6: generic low-row closure

Obligation: discharge the remaining decoding component of the D4 campaign theorem. The lead's 12:50 update replaces the earlier interim hash-work request. This is a model decoding result; the real program and any bit figure are out of scope.

Read `RR-KSH-ROUND5-RECORD.md` first; no round-6 record existed. Reused round 5's final-row theorem without repeating its proof or compile. Fetched and merged the current rr-ksw, rr-ksp, rr-ksc and rr-ks branches; the required future-version merge was already included. Fetched the row-worker branches again immediately before starting the generic low-row compile; their recorded range results had not changed. No earlier source was edited. Cross-lane imported sources were compiled only into this lane's overlay when their objects were absent from the approved search path.

The decoder is the shared `RoundKSW4.NodeDec`, exactly `NodeDecOf RoundKS23.node`. This is the same node function used by `wordsFromRun` and `decision separatedNode`. No interface definition, name, type or argument order was repaired. Neither the legacy decoder nor a new classifier event replaces the specified decoder.

## Statements and coverage

All new theorems are in namespace `AspisRR.RoundKSH6`. With the namespace opens of their sources, their full signatures are:

```lean
-- AspisRRKSH6Low.lean:24
theorem decodes_low_r1_iv0 :
    DecodesRowsDecAt (decR1 AspisRR.RoundKS23.node)
      SelectedTranscriptParams.params.iv 1 31

-- AspisRRKSH6Low.lean:121
theorem decodes_rows_low_iv0 :
    DecodesRowsDecAt NodeDec SelectedTranscriptParams.params.iv 1 31

-- AspisRRKSH6Join.lean:12
theorem decodes_rows_early_iv0 :
    DecodesRowsDecAt NodeDec SelectedTranscriptParams.params.iv 0 31

-- AspisRRKSH6Join.lean:21
theorem decodes_rows_all_iv0 :
    DecodesRowsDecAt NodeDec SelectedTranscriptParams.params.iv 0 40
```

There are no theorem parameters beyond the quantified inputs and four premises already in `DecodesRowsDecAt`. The generic proof covers the entire requested largest class, namely every `1 ≤ n < 31`: ordinary advance/absorb rows, commitment rows 2 and 30, and reseed row 26. No exceptional row or structural premise remains. Row 0 is reused from `RoundKSW4.decodes_row_zero`; rows 31–32 from `RoundKSP4.decodes_query_NodeDec_protocol_iv`; rows 33–39 from `RoundKSH5.decodes_rows_final_iv0`. The final join uses `RoundKS118.decodes_rows_split_join`.

For clarity, the full interface expanded at the last theorem is:

```lean
∀ (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (Q : Nat),
    let run := eval H (HitMass.original D (decision separatedNode) (canon P))
    let i := input (canon P) H
    let w := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view run)
    run.2.2 = true → firstReads emptyTable run.1 ≤ Q →
    ¬ hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
      AspisRR.RoundKS60.nodeCTarget Q) emptyTable run.1 →
    ¬ BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv Q run →
    ∀ n a, 0 ≤ n → n < 40 →
      firstCell (chainR33 (pr D) i.stored H i.statement (enrich w i).proof n) = some a →
      ∃ own pend g,
        NodeDec a (tableBefore emptyTable run.1 a) = some (own, pend, g) ∧
        bfollow g (traceFrom run.1 a) own pend (tableBefore emptyTable run.1 a) =
          some (transcriptR33 (pr D) i.stored H i.statement (enrich w i).proof n,
            effectiveMessage D i.stored H i.statement (enrich w i).proof n,
            (eval H (chainR33 (pr D) i.stored H i.statement (enrich w i).proof n).toProgram).2)
```

## Proof and premises

Generalised the raw completion/follow argument of `AspisRRKSP4Follow.lean:52` from the two query rows to an arbitrary low R1 row. Reused `original_split_r1` to retain the whole prover prefix and extend following to the complete run. The first-cell read gives the same table before that address in the R1 prefix and full run. Budget monotonicity gives the prefix budget. The combined collision exclusion implies the prefix raw exclusion by exactly the definitional bridge recorded in round 5; neither a fixed-IV exclusion nor a trailing-state exclusion is added as a premise.

`RWireRawLiteralDecoderCompletion.decodes_erased_and_follows` supplies the erased parser and follow for that row. `RWireRawFullPublicSelection.at_first_cell` supplies public selection. `RoundKSW4.nodeC_restore_through31` supplies the exact enriched output, after `frame_eq_first` identifies the selected address. Mapping restoration over the completed raw background function gives `decR1`'s follow. `NodeDecOf_of_success` gives the specified `NodeDec` dispatch. There is no equality assumption about future commitment words.

The only retained interface premises are actual canonical nodeC acceptance, the first-read budget, exclusion of the existing nodeC targeted event, and exclusion of the existing combined collision event. Format, validity and tag 2 are derived from acceptance and those existing exclusions by `accepted_clean_shapes`. Following, word restoration and address alignment are proved using the imported theorems; none is assumed. No premise constrains the submitted proof or oracle queries. Unconditional recovery remains a proved dependency, not a named conditional target hypothesis.

## Validation

`RR-KSH-ROUND6-RECEIPTS.json` records 24 focused, exit-0 compiles: 22 imported dependency modules absent from the approved search path and the two new source modules, all in dependency order. The low-row module compiled before the full join. No compile failed, and no unchanged compile was repeated. Each of the four new theorems reports exactly `[propext, Classical.choice, Quot.sound]`. Total recorded compile wall time is 54.81 seconds; maximum recorded peak RSS is 4,434,608 KiB; swap is zero. Each compile used MemoryHigh 6 GiB, MemoryMax 8 GiB and MemorySwapMax 0. Each receipt identifies the committed source revision and source hash, attempt, target, metrics, axioms, relative ordered `LEAN_PATH`, and committed X20 path-list hash. All read-only overlays and existing round-5 objects were reused by reference. No package-wide replay ran. No background job remains. landing check exits 0.

Scope remains the nodeC model corresponding to source `c88da9f6fbd`, emission record `6e52deafce8`, and lexical call-graph record `c00a8de6d66`, which were inspected. Its binary node input is the 66-byte `0x12 || left || 0xFF || right` layout. The lexical inventory is not a Lean source refinement or pin of record; fixtures and devnet deployment are outside this result. The measured public lengths are 1520 for transfer and 1524 for withdrawal. No campaign coefficient is recomputed or changed here.

Stopped after the generic closure and full 0–39 decoding join at iv0. The next deliverable is the concrete single-pass and campaign specialisation using this full decoding theorem. Status: target not yet established.
