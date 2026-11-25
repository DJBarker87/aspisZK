Proved: the enriched row-start frame equals the actual row-start frame and its oracle answer occurs in the actual nodeC log, unconditionally; the requested implication from `RecoveryAt31` follows. Open: transfer the enriched hit's classifier predicate, including its enriched prefix, to the actual-log classifier and connect the decoder's complete `choose`/`wordsFromMaps` output to the selected map. This advances the D4 campaign theorem contract obligation; it does not establish the campaign theorem.

`lean/refine/AspisRRKSW2Statement.lean:16` defines `EnrichedFramesActual`: for every decoder, prover, oracle, initial state and budget, if the canonical nodeC run accepts, satisfies its first-read budget and avoids the existing targeted-hit and combined-collision events, then for every row below 40 there is a frame that is both the first cell of the enriched row sampler and the first cell of the actual row sampler, with `(frame, H frame)` in the actual run log. The enriched words are exactly `wordsFromRun RoundKS23.node D (view run)` and the enriched input is `enrich w (input (canon P) H)`.

```lean
def EnrichedFramesActual : Prop :=
  ∀ (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (iv : State) (Q : Nat),
    let run := eval H (HitMass.original D (decision separatedNode) (canon P))
    let i := input (canon P) H
    let w := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view run)
    run.2.2 = true → firstReads emptyTable run.1 ≤ Q →
    ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable run.1 →
    ¬ BinCombinedMerkleCollision.Coll iv Q run →
    ∀ row, row < 40 → ∃ frame,
      firstCell (chainR33 (pr D) i.stored H i.statement (enrich w i).proof row) = some frame ∧
      firstCell (chainR33 (pr D) i.stored H i.statement i.proof row) = some frame ∧
      (frame, H frame) ∈ run.1

```

`lean/refine/AspisRRKSW2Frames.lean:14` proves `enriched_frames_actual : EnrichedFramesActual`. The frame equality follows from `FinalDecoding.chain_enriched`, independently of the recovered words; the log membership follows from round 105 and oracle consistency. The proposition retains acceptance, budget and event exclusions for the stated interface, but the proof does not use them. It does not equate the transcript messages, prefixes or rounds lists, nor prove a classifier hit. This is a model theorem, not a source-to-model refinement.

`lean/refine/AspisRRKSW2Frames.lean:33` proves `recovery_implies_enriched_frames_actual : RoundKSW1.RecoveryAt31 → EnrichedFramesActual`. The sole cross-lane hypothesis is round 1's exact row-31 recovery proposition, assigned to lane (a); it is unnecessary for this frame result. The theorem introduces no new adversary restriction, probability term or charge. Round 1's selected-table-map result remains conditional on that hypothesis; this round does not prove the full decoder output bridge.

These model results concern item-29 emission 6e52deafce8 derived from c88da9f6fbd. Its binary parent and merged loop use the 66-byte node layout; call-graph check c00a8de6d66 is lexical, not a Lean proof. The emission is not a pin of record: fixtures and devnet deployment remain outstanding. The real program and any bit figure are out of scope.

Focused X20 compiles and the axiom audits are recorded in `RR-KSW-ROUND2-RECEIPTS.json`. Earlier dependency objects are reused. Landing check exits 0.

Stopped before the decoder output and classifier-predicate bridges and before the single-pass and campaign theorems. The row-31 recovery hypothesis remains assigned to lane (a). Status: target not yet established.
