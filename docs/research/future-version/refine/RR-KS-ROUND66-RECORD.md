# RR-KS round 66: terminal chain propagation

Proved a model-level terminal-log instance of nodeC child-chain propagation. Actual commitment-cut recovery, terminal failure-or-collision transport, and the D4 campaign theorem remain open. Obligation advanced: the D4 campaign theorem, through nodeC commitment recovery.

The theorem below derives oracle-log consistency and path-read inclusion from the accepted evaluation. It retains acceptance and a first-read budget. The quantified chain must be linked, included in the accepted path's inputs, and have its first input in the cut; these are local conditions on the chain and cut, not restrictions on adversary submissions or queries. Constructing that chain and establishing its first input for the actual commitment cut remain open. It does not recover committed values or prove a source refinement.

`lean/refine/AspisRRKS66Propagation.lean:20` (full statement):

```lean
theorem terminal_chain_in_cut_or_collision
    (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ kind, kind < 3 → ∀ pos, pos < 22 →
        ∃ path : Path (BinMultiproof.slots 18 (index q kind pos)),
          AspisRR.RoundKS23.fold path (H (leaf p kind pos)) H = committedRoot p kind ∧
          ∀ (frame : Bytes) (chain : List Bytes),
            AspisRR.RoundKS63.linked H chain →
            (∀ a ∈ chain, a ∈ (leaf p kind pos :: AspisRR.RoundKS23.trace path (H (leaf p kind pos)) H)) →
            (∀ a ∈ chain.take 1, Read (cut (eval H (HitMass.original D (decision separatedNode) P)).1 frame) a) →
            hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
              (eval H (HitMass.original D (decision separatedNode) P)).1 ∨
            ∀ a ∈ chain, Read (cut (eval H (HitMass.original D (decision separatedNode) P)).1 frame) a
```

The result concerns the nodeC model for the node-tag emission recorded at 6e52deafce8, with its lexical call-graph check at c00a8de6d66. It does not establish a pin of record; fixtures and the devnet deploy remain open. The real program and any bit figure are out of scope. The campaign read split and its numerical figure remain open; no campaign claim follows from this helper.

Validation: the focused compile is recorded in RR-KS-ROUND66-RECEIPTS.json; dependencies were reused. The landing check exits 0.

Next: construct the linked reversed path and show its root-side input is in the actual commitment cut, then recover the cut path and compose with terminal authentication. Continue to the terminal failure-or-collision theorem and the campaign theorem with capMax charged only to adversary reads. Status: target not yet established.
