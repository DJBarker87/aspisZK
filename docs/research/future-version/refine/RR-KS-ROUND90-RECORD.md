# RR-KS round 90: enriched hit row read

Proved: an enriched transcript hit identifies a bad row whose first address is in the charged prefix. Open: show that decoder and following-chain data at that address yield the same bad event, average and transport the single-pass failure-or-collision bound with separate masses, and establish the ASK/honest-read split, campaign_D4, and its figure. This model theorem advances the D4 campaign theorem obligation; it does not establish that theorem.

The model is considered against item-29 emission 6e52deafce8 derived from c88da9f6fbd. The call-graph check c00a8de6d66 is lexical, not a Lean proof. This emission is not a pin of record: fixtures and devnet deployment remain outstanding. Measured public byte lengths are 1520 for transfer and 1524 for withdrawal. The real program and any bit figure are out of scope. Deployed-verifier refinement remains paused.

## Statement

`lean/refine/AspisRRKS90HitRead.lean:16`:

```lean
theorem enriched_hit_has_read (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (w : Words)
    (hit : GenericNoHit.hitFrom (AspisAcceptance.bad AspisOneTx.decodePairS)
      (eval H (canon P)).2.statement []
      (transcriptR33 (pr D) (eval H (canon P)).2.stored H
        (eval H (canon P)).2.statement
        (RawCutTranscriptRun.proof w (eval H (canon P)).2.proof) 40).rounds) :
    let rs := (transcriptR33 (pr D) (eval H (canon P)).2.stored H
      (eval H (canon P)).2.statement
      (RawCutTranscriptRun.proof w (eval H (canon P)).2.proof) 40).rounds
    ∃ n, ∃ hn : n < rs.length,
      AspisAcceptance.bad AspisOneTx.decodePairS
        ⟨(eval H (canon P)).2.statement, rs.take n⟩ (rs[n]'hn).1 (rs[n]'hn).2 ∧
      n < 40 ∧ ∃ a,
      firstCell (chainR33 (pr D) (eval H (canon P)).2.stored H
        (eval H (canon P)).2.statement
        (RawCutTranscriptRun.proof w (eval H (canon P)).2.proof) n) = some a ∧
      a ∈ (eval H (ChargePrefix.charged D P)).1.map Prod.fst 
```

This model theorem permits arbitrary decoder, prover, oracle and enrichment words. Its sole hypothesis is the transcript hit whose consequence it identifies; it imposes no restriction on submissions or queries. The existence of the corresponding read does not establish decoder correctness, a following-chain match, a source refinement, or a campaign probability bound. The focused compile exits 0; the receipt records its source hash, resource and axiom audit. Existing dependency objects were reused. Landing check exits 0.

Stopped within item 2 at identification of the hit row's charged address. Next connect that specific row's decoder and following-chain result to its bad event, then average and transport the separate masses. Status: target not yet established.
