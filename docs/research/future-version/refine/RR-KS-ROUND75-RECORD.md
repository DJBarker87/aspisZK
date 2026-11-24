# RR-KS round 75

Proved: an accepted nodeC path has a lookup entry at every trace level in the actual commitment cut, unless the nodeC target event occurs. Open: identifying the lookup children with the path children, constructing the independent comparison path, recovering committed values, word alignment, failure-or-collision transport and campaign_D4. This advances the D4 campaign theorem obligation; it does not discharge cut recovery.

These are model theorems for nodeC corresponding to the 66-byte node layout in the item-29 extraction at 6e52deafce8. The call-graph check at c00a8de6d66 is lexical, not a Lean proof. Fixtures and devnet deployment are outstanding; the extraction is not a pin of record. The real program and any bit figure are out of scope. Deployed-verifier refinement remains paused.

`AspisRR.RoundKS75.trace_node` (lean/refine/AspisRRKS75Table.lean:17) states:

```lean
theorem trace_node {slots : List (Fin 2)} (path : Path slots)
    (v : State) (H : Bytes → State) (a : Bytes)
    (ha : a ∈ AspisRR.RoundKS23.trace path v H) :
    ∃ c : Children, AspisRR.RoundKS23.node c = a
```

The membership hypothesis selects a trace element. It proves that element has nodeC shape; it does not assert a query restriction.

`AspisRR.RoundKS75.accepted_cut_table` (lean/refine/AspisRRKS75Table.lean:29) states:

```lean
theorem accepted_cut_table (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ k : Fin 3, ∀ pos, pos < 22 →
        ∃ path : Path (BinMultiproof.slots 18 (index q k.val pos)),
          AspisRR.RoundKS23.fold path (H (leaf p k.val pos)) H = committedRoot p k.val ∧
          (hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
            (eval H (HitMass.original D (decision separatedNode) P)).1 ∨
          ∀ j : Fin (AspisRR.RoundKS23.trace path (H (leaf p k.val pos)) H).length,
            ∃ cs, BinMerkleTable.lookup
              (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node
                (BinRawByteCutRecovery.cut (eval H (HitMass.original D (decision separatedNode) P)).1
                  (AspisRR.RoundKS71.frames40 separatedNode D P H k)))
              (H ((AspisRR.RoundKS23.trace path (H (leaf p k.val pos)) H).get j)) = some cs)
```

The hypotheses are model acceptance and a first-read budget, plus index bounds on the tree and position. The decoder, prover and oracle are arbitrary. The lookup result is existential: the theorem does not identify the returned children, establish a level-and-position table of committed values, or construct an independent comparison path. No proposition restricts submissions or queries.

The focused compile and axioms audit are in RR-KS-ROUND75-RECEIPTS.json; dependencies were reused. Next, prove that the table walk returns the appropriate children outside a collision event, construct the comparison path and use round 40 terminal authentication to recover the committed values. Then establish the terminal arm and word alignment, failure-or-collision transport, and campaign_D4 with the adversary-read/total-read split. No campaign figure is claimed.

Landing check exits 0. Status: target not yet established.
