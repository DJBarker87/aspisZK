# RR-KS round 65

Proved: the reverse of a nodeC path trace is a linked child chain, and an accepted terminal run admits propagation of its path reads through a commitment cut, conditional on the top input being in that cut, or a nodeC child collision. Open: proving the top input is in the actual commitment cut, recovering committed values, composing terminal authentication, word alignment and failure-or-collision transport, and the D4 campaign theorem. This is model-level progress on the D4 campaign theorem obligation, not a source refinement.

The conditional implication in the terminal conclusion is not a proof that its antecedent holds. No proposition restricting adversary submissions or queries is a theorem premise; the first-read budget is retained. The real program and any bit figure are out of scope. The deployed-verifier refinement remains paused.

The nodeC format is compared with the item-29 client emission recorded at `6e52deafce8` (source `c88da9f6fbd`): 0x12, left, 0xFF, right. The four-child absence is a lexical call-graph finding at `c00a8de6d66`, not a Lean proof. Measured P is 1520 for transfer and 1524 for withdrawal; fixtures and the devnet deployment remain outstanding, so this emission is not a pin of record.

## Statements

`lean/refine/AspisRRKS65Chain.lean:10`:

```lean
theorem linked_append_child (H : Bytes → State) (xs : List Bytes) (parent child : Bytes)
    (h : linked H (xs ++ [parent]))
    (step : ∃ (l r : State) (j : Fin 2), parent = AspisRR.RoundKS9.nodeC 255 l r ∧
      H child = if j = 0 then l else r) :
    linked H (xs ++ [parent, child])
```

`lean/refine/AspisRRKS65Chain.lean:24`:

```lean
theorem reverse_path_linked (H : Bytes → State) :
    ∀ {slots : List (Fin 2)} (path : Path slots) (leaf : Bytes),
      linked H ((leaf :: AspisRR.RoundKS23.trace path (H leaf) H).reverse)
```

`lean/refine/AspisRRKS65Terminal.lean:19`:

```lean
theorem accepted_path_cut_propagation (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ kind, kind < 3 → ∀ pos, pos < 22 →
        ∃ path : Path (BinMultiproof.slots 18 (index q kind pos)),
          AspisRR.RoundKS23.fold path (H (leaf p kind pos)) H = committedRoot p kind ∧
          ∀ frame : Bytes,
            (∀ a ∈ ((leaf p kind pos :: AspisRR.RoundKS23.trace path (H (leaf p kind pos)) H).reverse).take 1,
              Read (BinRawByteCutRecovery.cut (eval H (HitMass.original D (decision separatedNode) P)).1 frame) a) →
            hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
              (eval H (HitMass.original D (decision separatedNode) P)).1 ∨
            ∀ a ∈ (leaf p kind pos :: AspisRR.RoundKS23.trace path (H (leaf p kind pos)) H),
              Read (BinRawByteCutRecovery.cut (eval H (HitMass.original D (decision separatedNode) P)).1 frame) a
```

`linked_append_child` assumes an already linked prefix and its stated final child relation; it is a generic helper. `reverse_path_linked` has no hypotheses beyond its universally quantified hash, path and leaf. `accepted_path_cut_propagation` assumes acceptance and the first-read budget; its top-input condition occurs in the conclusion, and no actual-cut starting condition is established. Its collision event is the round 60 nodeC child event. All three are model results.

The two focused successful compiles and their axiom audits are in `RR-KS-ROUND65-RECEIPTS.json`; existing dependency objects were reused. Next: derive the top-input cut condition from the actual commitment-frame root and the corresponding collision event, then construct a recorded comparison path and apply `terminal_auth`. The split-read D4 campaign bound remains open. landing check exits 0.

Status: target not yet established.
