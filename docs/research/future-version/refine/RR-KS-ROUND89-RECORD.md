# RR-KS round 89: enriched row starts

Proved: for arbitrary recovered words, the first cell of each of the 40 enriched transcript rows occurs in the charged trace and in the projected execution trace. Open: show that the decoder and following chain cover the enriched transcript hit; average and transport the single-pass failure-or-collision bound with separate masses; prove the ASK/honest-read split, campaign_D4, and the requested campaign figure. These model lemmas advance the D4 campaign theorem obligation but do not establish it.

The model is considered against item-29 emission 6e52deafce8 derived from c88da9f6fbd. The call-graph check c00a8de6d66 is lexical, not a Lean proof. This emission is not a pin of record: fixtures and devnet deployment remain outstanding. Measured public byte lengths are 1520 for transfer and 1524 for withdrawal. The real program and any bit figure are out of scope. Deployed-verifier refinement remains paused.

## Statements

`lean/refine/AspisRRKS89Read.lean:15`:

```lean
theorem enriched_first_read (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (w : Words) (n : Nat) (a : Bytes) (hn : n < 40)
    (hf : firstCell (chainR33 (pr D) (eval H (canon P)).2.stored H
      (eval H (canon P)).2.statement (RawCutTranscriptRun.proof w (eval H (canon P)).2.proof) n) = some a) :
    a ∈ (eval H (ChargePrefix.charged D P)).1.map Prod.fst
```

`lean/refine/AspisRRKS89Prefix.lean:15`:

```lean
theorem enriched_first_in_projected (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P : Prover) (H : Bytes → State) (w : Words) (n : Nat) (a : Bytes) (hn : n < 40)
    (hf : firstCell (chainR33 (pr D) (eval H (canon P)).2.stored H
      (eval H (canon P)).2.statement (RawCutTranscriptRun.proof w (eval H (canon P)).2.proof) n) = some a) :
    a ∈ (eval H (HitMass.projected D d P)).1.map Prod.fst
```

Both statements are model lemmas, with arbitrary decoder, prover, oracle and enrichment words; the second also permits an arbitrary terminal decision. The only hypotheses are the row index bound and the equality identifying its first cell. They impose no restriction on adversary submissions or queries. They establish address membership, not a decoder-first hit, extraction bound, source refinement, or campaign theorem. The focused compiles exit 0; the receipts include source hashes, resource and axiom audits. Existing dependency objects were reused. Landing check exits 0.

Stopped within item 2 at row-start coverage. Next establish nodeC-compatible decoding and following of these starts, then the hit inclusion, averaging and transport. Status: target not yet established.
