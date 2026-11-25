# RR-KS round 114: accepted-run reads and order interface

Proved: accepted nodeC path inputs, actual transcript-chain reads, and the row frames through row 32 are read in the evaluation log. Defined and published the commitment-to-query order proposition; its proof and identification of the intermediate selector-link addresses remain open. This model work advances the D4 campaign theorem contract obligation; it does not establish the campaign theorem.

The model concerns item-29 emission 6e52deafce8 derived from c88da9f6fbd. Call-graph check c00a8de6d66 is lexical, not a Lean proof. This emission is not a pin of record; fixtures and devnet deployment remain outstanding. Measured P is 1520 for transfer and 1524 for withdrawal. The real program and any bit figure are out of scope.

`lean/refine/AspisRRKS114Reads.lean:19` states:

```lean
theorem accepted_path_and_transcript_reads (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true) :
    (∀ row, row < 33 →
      Read (eval H (HitMass.original D (decision separatedNode) P)).1
        (RawCutWordsFromView.frameFromView D
          (view (AspisRR.RoundKS71R33.run40 separatedNode D P H)) row)) ∧
    (∀ row, row < 40 → ∀ a,
      a ∈ (eval H (chainR33 (pr D) (input P H).stored H
        (input P H).statement (input P H).proof row).toProgram).1.map Prod.fst →
      Read (eval H (HitMass.original D (decision separatedNode) P)).1 a) ∧
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ kind, kind < 3 → ∀ pos, pos < 22 →
        ∃ path : Path (BinMultiproof.slots 18 (index q kind pos)),
          AspisRR.RoundKS23.fold path (H (leaf p kind pos)) H = committedRoot p kind ∧
          ∀ a ∈ leaf p kind pos :: AspisRR.RoundKS23.trace path (H (leaf p kind pos)) H,
            Read (eval H (HitMass.original D (decision separatedNode) P)).1 a
```

This model theorem assumes acceptance, with no query restriction. It collects the already established accepted path reads and all actual transcript-chain reads for rows below 40, together with frame reads for rows below 33. It does not identify the individual intermediate selector-link addresses with those chain reads or establish first-read order. Earlier objects are reused.

`lean/refine/AspisRRKS114Statement.lean:17` defines the following proposition for the rr-ksh lane:

```lean
def CommitBeforeQuery : Prop :=
  ∀ (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (iv : State) (Q : Nat),
    (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true →
    firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q →
    ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
      (eval H (HitMass.original D (decision separatedNode) P)).1 →
    ∀ k : Fin 3,
      Before (eval H (HitMass.original D (decision separatedNode) P)).1
        (RawCutWordsFromView.frameFromView D
          (view (AspisRR.RoundKS71R33.run40 separatedNode D P H))
          (OraclePortReachedRootsC6.frameRow k))
        (RawCutWordsFromView.frameFromView D
          (view (AspisRR.RoundKS71R33.run40 separatedNode D P H)) 31)
```

The proposition universally quantifies the decoder, prover, oracle, initial state and budget. Its premises are acceptance, the read budget, and absence of the named targeted-hit event. It is a statement, not a proof; lane rr-ksh uses it as an explicit hypothesis pending discharge here. No new adversary restriction or charge is introduced.

The focused X20 compiles exit 0; source hashes, resource receipts and axiom audits are in `RR-KS-ROUND114-RECEIPTS.json`. Landing check exits 0.

Stopped within item (a1): the abstract link addresses still need to be matched to the actual chain logs. Item (a2), the proof of `CommitBeforeQuery`, remains open. Recovery stability and row-31 recovery have moved to lane rr-ksh. The next step is to establish the actual adjacent-row chain links, including the row-26 reseed and row-31 query transition, and apply `target_chain_before`. Selected-word alignment, separate-mass single-pass transport and the ASK/honest-read D4 campaign theorem remain open in their respective lanes. Status: target not yet established.
