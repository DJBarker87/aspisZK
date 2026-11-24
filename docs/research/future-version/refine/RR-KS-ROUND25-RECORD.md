# RR-KS round 25: accepted merged checks

Proved that an accepted parameterised terminal run has a successful merged verification for each of its three trees and that each such verification's reads occur in the merged verifier log. Path construction, recovery, word alignment, failure-or-collision transport and the campaign figure remain open. The item-29 on-chain extraction caeba5ecb92 call sites are deferred pending its compiled objects on the search path. The real program and any bit figure are out of scope. This advances the clean-check transport needed for the D4 campaign theorem; it does not establish that obligation.

`AspisRR.RoundKS25.accepted_merged`, `lean/refine/AspisRRKS25Terminal.lean:18`, is a model theorem. Its full statement is:

```lean
theorem accepted_merged (node : Node) (D : LiteralByteProtocol.Decoder)
    (P : Prover) (H : Bytes → State)
    (ha : (eval H (HitMass.original D (decision node) P)).2.2 = true) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ kind, kind < 3 → (eval H (merged node p q kind)).2 = true ∧
        ∀ a, Read (eval H (merged node p q kind)).1 a →
          Read (eval H (mergedAll node p q)).1 a
```

The sole hypothesis is acceptance, the event in the requested clean-check implication. The node, decoder, prover and oracle are arbitrary; there is no restriction on adversarial submissions or queries. `kind < 3` selects the three trees; the read premise selects a read to transport. The theorem does not construct authentication paths, connect the merged log to the full experiment log, prove recovery, or refine emitted code.

The nodeC format is that of client extraction 6e52deafce8; item-29 on-chain extraction caeba5ecb92 is not a pin of record. The lexical node4 call-graph check at c00a8de6d66 is not a Lean proof. The post-binding public lengths are 1520 and 1524; fixtures and devnet deployment remain owed.

The focused X20 compile and axioms audit are recorded in `RR-KS-ROUND25-RECEIPTS.json`. Earlier compiled dependencies were reused. The next step is to parameterise the level and multiproof path-construction lemmas, derive recorded nodeC paths in the full terminal log, and connect them to recovery using round 23 authentication. Landing check exits 0.

Status: target not yet established.
