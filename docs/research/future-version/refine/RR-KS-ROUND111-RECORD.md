# RR-KS round 111: commitment row positions

Proved: the three commitment rows precede the query row, and the selected target of each commitment frame contains its committed root in an accepted nodeC run. Open: the intervening transcript-read chronology, path-before-frame, prior-read classification, the separate-mass single-pass theorem and the campaign theorem. These model results advance the D4 campaign theorem contract obligation; they do not establish it.

The model concerns item-29 emission 6e52deafce8 derived from c88da9f6fbd. Call-graph check c00a8de6d66 is lexical, not a Lean proof. This emission is not a pin of record; fixtures and devnet deployment remain outstanding. The measured P is 1520 for transfer and 1524 for withdrawal. The real program and any bit figure are out of scope. Deployed-verifier refinement remains paused.

`lean/refine/AspisRRKS111CommitRow.lean:15` defines `commitRow k` as `OraclePortReachedRootsC6.frameRow k`, selecting rows 0, 2 and 30. `OraclePortSelectedDraft.queries` decodes the query index from the challenge in row 31. In `lean/refine/AspisRRKS111CommitRow.lean:17`:

```lean
theorem commitRow_le_query (k : Fin 3) : commitRow k ≤ 31
```

This model theorem has no hypotheses. It proves the positional inequality, not first-read ordering.

In `lean/refine/AspisRRKS111CommitRow.lean:20`:

```lean
theorem commitment_target (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (p : Parsed) (q : Fin 22 → Fin 262144)
    (parsed : parseReachedS (input P H).stored (reached40 D P H) = some p)
    (query : queries (take33 (reached40 D P H)) = some q) (k : Fin 3) :
    BinRawByteCollisionTargets.pred (OraclePortReachedRootsC6.selectors k)
      (RawCutWordsFromView.frameFromView D
        (view (AspisRR.RoundKS71R33.run40 separatedNode D P H)) (commitRow k)) =
      some (committedRoot p k.val)
```

This model theorem reuses round 71: the selectors are trailing for trees 0 and 1 and offset 38 for tree 2. The acceptance hypothesis identifies the run, and the parse and query hypotheses identify its outputs; none restricts adversary submissions or queries. It is not a source refinement and does not prove chronology of reads. For rows before a tree's commitment row the prior-read alternative remains a genuine possibility because that tree is not yet committed; the campaign's query row is later. The theorem needed to eliminate that alternative at and after the commitment row remains open.

The focused X20 compile exits 0; its source hash, resource receipt and axiom audits are in `RR-KS-ROUND111-RECEIPTS.json`. Earlier objects are reused. Landing check exits 0.

Stopped in item (a): the root position and query-row inequality are established, but the prefix-chain and intervening sampler-read order are not. Next prove the chain through every intermediate absorb, advance and squeeze read, then path-before-frame and the round 106 recovery theorem without its prior-read arm. Selected-word alignment, separate-mass single-pass transport and the ASK/honest-read campaign bound remain open. Status: target not yet established.
