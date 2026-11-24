# RR-KS round 91: enriched hit chain

Proved: at an enriched transcript hit, the bad row has a charged first address and its entire sampler chain is identical before and after enrichment. Open: decoder and following-chain alignment with the bad event, averaging and transport of separate masses, the ASK/honest-read split, and campaign_D4 with its figure. This model theorem advances the D4 campaign theorem obligation; it does not establish that theorem.

The model is considered against item-29 emission 6e52deafce8 derived from c88da9f6fbd. The call-graph check c00a8de6d66 is lexical, not a Lean proof. This emission is not a pin of record: fixtures and devnet deployment remain outstanding. Measured public byte lengths are 1520 for transfer and 1524 for withdrawal. The real program and any bit figure are out of scope. Deployed-verifier refinement remains paused.

`lean/refine/AspisRRKS91Chain.lean:15`:

```lean
theorem enriched_hit_chain (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (w : Words)
    (hit : GenericNoHit.hitFrom (AspisAcceptance.bad AspisOneTx.decodePairS)
      (eval H (canon P)).2.statement []
      (transcriptR33 (pr D) (eval H (canon P)).2.stored H
        (eval H (canon P)).2.statement
        (RawCutTranscriptRun.proof w (eval H (canon P)).2.proof) 40).rounds) :
    let i := (eval H (canon P)).2
    let rs := (transcriptR33 (pr D) i.stored H i.statement
      (RawCutTranscriptRun.proof w i.proof) 40).rounds
    ∃ n, ∃ hn : n < rs.length,
      AspisAcceptance.bad AspisOneTx.decodePairS
        ⟨i.statement, rs.take n⟩ (rs[n]'hn).1 (rs[n]'hn).2 ∧
      n < 40 ∧ ∃ a,
      firstCell (chainR33 (pr D) i.stored H i.statement i.proof n) = some a ∧
      a ∈ (eval H (ChargePrefix.charged D P)).1.map Prod.fst ∧
      chainR33 (pr D) i.stored H i.statement (RawCutTranscriptRun.proof w i.proof) n =
        chainR33 (pr D) i.stored H i.statement i.proof n
```

The only hypothesis is a transcript hit; the decoder, prover, oracle and words are arbitrary. This adds no restriction on submissions or queries. Equality of the sampled chain does not establish that the decoder reconstructs the enriched prefix and message, or that the resulting classifier is bad. The focused X20 compile exits 0; its receipt records the source hash, resource use and axiom audit. Existing dependency objects were reused. Landing check exits 0.

Stopped within item 2 before the decoder/following-chain connection. The next step is to align the nodeC-recovered words with the charged decoder's reconstructed prefix and message and prove the corresponding bad event; then average and transport the separate masses. Status: target not yet established.
