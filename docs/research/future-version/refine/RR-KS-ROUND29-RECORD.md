# RR-KS round 29: terminal-log inclusion

Proved: every accepted parameterised nodeC terminal run produces the round 28 paths with their leaf and node inputs in the full terminal log. Applying nodeC authentication to cut recovery, word alignment, failure-or-collision transport and the campaign figure remain open. This advances the D4 campaign theorem's clean-check transport obligation. Item 1 is deferred pending the X20-packaged item-29 on-chain extraction caeba5ecb92. The real program and any bit figure are out of scope. The item-29 client extraction 6e52deafce8 is not a pin of record; measured public lengths are 1520 and 1524, with fixtures and devnet deployment still owed.

These are model theorems, not source refinements. The decoder, prover, oracle and decision are arbitrary; no restriction on adversary submissions or queries is introduced. Acceptance is the event premise; the bounds select the three trees and their 22 positions. The first theorem's read premise identifies a read of the executed decision. No recovery or authentication claim is made here.

`docs/research/future-version/lean/refine/AspisRRKS29Terminal.lean:19`:

```lean
theorem decision_read (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P : Prover) (H : Bytes → State) (a : Bytes)
    (read : Read (eval H (d (input P H).stored (reached40 D P H) (terminal40 P H))).1 a) :
    Read (eval H (HitMass.original D d P)).1 a
```

`docs/research/future-version/lean/refine/AspisRRKS29Terminal.lean:31`:

```lean
theorem accepted_paths_terminal (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ kind, kind < 3 → ∀ pos, pos < 22 →
        ∃ path : Path (BinMultiproof.slots 18 (index q kind pos)),
          AspisRR.RoundKS23.fold path (H (leaf p kind pos)) H = committedRoot p kind ∧
          ∀ a ∈ (leaf p kind pos :: AspisRR.RoundKS23.trace path (H (leaf p kind pos)) H),
            Read (eval H (HitMass.original D (decision separatedNode) P)).1 a
```

The focused compile and axiom audit are in RR-KS-ROUND29-RECEIPTS.json; existing X20 dependency objects were reused. The landing check exits 0.

Next: construct the corresponding nodeC cut-recovery path and apply round 23 authentication, then transport word alignment and failure-or-collision. Status: target not yet established.
