# RR-KSP round 3

Proved p1–p3 for every `iv`, conditional on the exact row-decoding interface. No new event or additional premise was introduced into the single-pass assembly. The unconditional decoding obligation remains open; p4, `RecoveryAt31 → DecodesRowsNodeCAt iv 31 33`, is not yet proved. Obligation advanced: the D4 campaign theorem, by delivering the single-pass interface consumed by lane rr-ksc. These are model theorems, not source-to-model refinements.

Read round 2 and continued at its first-read decoding boundary. No round 3 record existed. Merged `origin/future-version` (already current), fetched rr-ksw, then merged its frame results and the subsequently available `AspisRRKSW3Statement.lean` at c098d509a4d. The exact shared definitions are imported from `AspisRR.RoundKSW3`; no fallback definitions or argument repairs were needed. The shared module and its two lane dependencies were compiled into this lane's own overlay. Dependency objects were reused by reference.

The interface fixes the actual canonical nodeC run and its nodeC-recovered words. `DecodesRowsNodeCAt iv lo hi` quantifies over every decoder, prover, oracle and read budget, assumes acceptance, that budget, and exclusion of the existing targeted-hit and combined-collision events, then requires `decFinal` and `bfollow` at the table before the row frame's first read. Neither log membership alone nor a restriction on submitted inputs or queries is substituted for decoding.

The established theorem statements follow. The namespaces opened in the source are used here; `DecodesRowsNodeCAt` and `SinglePassNodeCAt` mean the shared round 3 definitions.

`lean/refine/AspisRRKSP3Statement.lean:19`:

```lean
theorem single_pass_iff : AspisRR.RoundKSP2.SinglePassNodeC ↔ ∀ iv, SinglePassNodeCAt iv
```

`lean/refine/AspisRRKSP3Join.lean:19`:

```lean
theorem decodes_rows_join (iv : State)
    (early : DecodesRowsNodeCAt iv 0 33) (late : DecodesRowsNodeCAt iv 33 40) :
    DecodesRowsNodeCAt iv 0 40
```

`lean/refine/AspisRRKSP3Assembly.lean:20`:

```lean
theorem enriched_reads (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (n : Nat) (a : Bytes) (hn : n < 40)
    (hf : firstCell (chainR33 (pr D) (input (canon P) H).stored H
      (input (canon P) H).statement
      (enrich (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D
        (view (eval H (HitMass.original D (decision separatedNode) (canon P)))))
        (input (canon P) H)).proof n) = some a) :
    a ∈ (eval H (HitMass.original D (decision separatedNode) (canon P))).1.map Prod.fst
```

`lean/refine/AspisRRKSP3Assembly.lean:45`:

```lean
theorem single_pass_of_decodes (iv : State) (decodes : DecodesRowsNodeCAt iv 0 40) :
    SinglePassNodeCAt iv
```

`lean/refine/AspisRRKSP3Assembly.lean:85`:

```lean
theorem single_pass_nodeC_of_decodes (decodes : ∀ iv, DecodesRowsNodeCAt iv 0 40) :
    AspisRR.RoundKSP2.SinglePassNodeC
```

`lean/refine/AspisRRKSP3Assembly.lean:90`:

```lean
theorem single_pass_selected_iv_of_decodes
    (decodes : DecodesRowsNodeCAt SelectedTranscriptParams.params.iv 0 40) :
    SinglePassNodeCAt SelectedTranscriptParams.params.iv
```

`single_pass_iff` checks the round 2 definition is unchanged and equivalent to the pointwise interface. `decodes_rows_join` splits at row 33. `enriched_reads` is unconditional for rows below 40, by the existing actual-frame read theorem and `FinalDecoding.chain_enriched`. `single_pass_of_decodes` uses the exact enriched view `(run.1, ((i.statement, (enrich w i).proof), true))`: `hit_implies_chain` contradicts the clean branch's excluded classifier event, and `nodeC_clean_failure` then supplies the existing `2^-126` term. Rejection has failure observable zero. The two collision indicators and the classifier indicator remain separate.

The only conditional hypothesis in p2 is `DecodesRowsNodeCAt iv 0 40`, explicitly required by the lead correction. Lane rr-ksw discharges rows 0–32 and lane rr-ksh rows 33–39. p1 takes the two corresponding row-range hypotheses; p3 universally quantifies the same hypothesis. The fixed-iv corollary needs it only at `SelectedTranscriptParams.params.iv`. The helper `enriched_reads` assumes only its row bound and displayed first-cell identity. The equivalence has no hypotheses.

`AspisRRKS3Campaign.lean:86` and `AspisRRKS17Collision.camp_collision_mass` use only the campaign's own `SelectedTranscriptParams.params.iv`; those proofs do not use another iv.

Validation: focused X20 compiles and axiom audits are in `RR-KSP-ROUND3-RECEIPTS.json`. The first assembly attempt exited 1 at the default heartbeat bound while unifying the transcript-hit application; no successful top theorem was emitted by that attempt. Its replacement keeps the large composed model definitions locally opaque and exits 0 at the same resource limits. All established top theorems report only `propext`, `Classical.choice`, `Quot.sound`. No package replay or unchanged regression was run.

The result is scoped to the nodeC model against the node-tag-20261123 emission: source c88da9f6fbd, extraction 6e52deafce8, lexical call-graph check c00a8de6d66. The 66-byte node layout is `0x12 || left || 0xFF || right`. This is not a pin of record; fixtures and devnet deployment remain open. Measured public lengths are 1520 for transfer and 1524 for withdrawal. The real program and any bit figure are out of scope. No campaign figure is claimed, and the ask/honest route-mass obligation remains with the campaign lane.

Status: target not yet established.
