# RR-KS round 74

Proved: accepted nodeC authentication paths have level-indexed reads in the terminal log, and their trace length equals the number of path slots. Open: indexing the actual commitment cut, constructing its comparison path, recovery of committed values, word alignment, failure-or-collision transport and the campaign theorem. This advances the D4 campaign theorem obligation; it does not discharge cut recovery.

The results are model theorems, not source refinements. They concern nodeC corresponding to the 66-byte node layout in the item-29 extraction at 6e52deafce8. The lexical call-graph check at c00a8de6d66 is not a Lean proof. Fixtures and devnet deployment remain outstanding; this extraction is not a pin of record. The real program and any bit figure are out of scope.

`AspisRR.RoundKS74.trace_length` (lean/refine/AspisRRKS74Index.lean:19) states:

```lean
{slots : List (Fin 2)} → (path : Path slots) → (v : State) → (H : Bytes → State) →
  (AspisRR.RoundKS23.trace path v H).length = slots.length
```

It has no propositional hypotheses. It counts trace positions; it does not identify an indexed cut.

`AspisRR.RoundKS74.accepted_indexed_terminal_reads` (lean/refine/AspisRRKS74Index.lean:25) states:

```lean
(D : LiteralByteProtocol.Decoder) → (P : Prover) → (H : Bytes → State) →
  (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true →
  ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
    queries (take33 (reached40 D P H)) = some q ∧
    ∀ kind, kind < 3 → ∀ pos, pos < 22 →
      ∃ path : Path (BinMultiproof.slots 18 (index q kind pos)),
        AspisRR.RoundKS23.fold path (H (leaf p kind pos)) H = committedRoot p kind ∧
        ∀ j : Fin (AspisRR.RoundKS23.trace path (H (leaf p kind pos)) H).length,
          Read (eval H (HitMass.original D (decision separatedNode) P)).1
            ((AspisRR.RoundKS23.trace path (H (leaf p kind pos)) H).get j)
```

Its hypotheses are model acceptance and the indices' bounds, as in round 29; the decoder, prover and oracle are arbitrary. It indexes the accepted path, not the actual commitment cut. No query or submission restriction is imposed.

The successful focused compile and its axioms audit are recorded in RR-KS-ROUND74-RECEIPTS.json. The first attempt used the wrong Lean toolchain and failed on an incompatible object header; the successful attempt selected the X20 toolchain. Existing dependencies were reused. No campaign bound or campaign figure was established. The deployed-verifier refinement remains paused. Next: index actual cut node reads by level and position, construct and authenticate the cut comparison path, then recover the committed values.

Landing check exits 0. Status: target not yet established.
