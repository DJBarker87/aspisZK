# RR-KS round 40: terminal path authentication

Proved a model-level authentication consequence for accepted nodeC terminal openings and a separately recorded comparison path. Open: ordered source-to-model refinement and its caller invariant, deployed-verifier separation, construction of the comparison path from the cut, word alignment, failure-or-collision transport, and the campaign figure. This advances the D4 campaign theorem obligation. The real program and any bit figure are out of scope.

The target emission is the item-29 pin of record: source `3f7ef8d44b9`, on-chain emission `caeba5ecb92`, X20-packaged at `14bd4af052e`; devnet run 7b passed. The call-graph check `c00a8de6d66` is lexical, not a Lean proof. Measured P is 1520 for transfer and 1524 for withdrawal.

`AspisRRKS40Terminal.lean:18` states:

```lean
theorem terminal_auth (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ kind, kind < 3 → ∀ pos, pos < 22 →
        ∃ path : Path (BinMultiproof.slots 18 (index q kind pos)),
          AspisRR.RoundKS23.fold path (H (leaf p kind pos)) H = committedRoot p kind ∧
          ∀ (other : Path (BinMultiproof.slots 18 (index q kind pos))) (b : Bytes),
            RecordedInputs H (eval H (HitMass.original D (decision separatedNode) P)).1
              (b :: AspisRR.RoundKS23.trace other (H b) H) →
            AspisRR.RoundKS23.fold other (H b) H = committedRoot p kind →
            (leaf p kind pos = b ∧
              AspisRR.RoundKS23.trace path (H (leaf p kind pos)) H =
                AspisRR.RoundKS23.trace other (H b) H) ∨
              BinCombinedMerkleCollision.Coll iv Q (eval H (HitMass.original D (decision separatedNode) P)) 
```

Acceptance is the event being analyzed. The first-read budget bounds the full terminal log for the existing collision event. The comparison path must have the same slots, a recorded leaf and node trace in that log, and the same root; these are structural conditions on the comparison object, not restrictions on adversary submissions or queries. This theorem does not construct that path or establish cut recovery. It uses no external axiom or platform-width hypothesis. Its axioms are `propext`, `Classical.choice`, and `Quot.sound`.

Round 39's compiled counterexample rules out the unrestricted refinement requested in item 1; the corrected candidate needs ordered live indices and array/list correspondence, established from the caller. Value equality alone does not establish trace equality. The theorem here does not close item 1 or the terminal cut-recovery construction in item 2.

The focused item-29 X20 compile is recorded in `RR-KS-ROUND40-RECEIPTS.json`; the ordered search path is `RR-KS-ROUND40-LEAN-PATH.txt`. Earlier objects were reused. landing check exits 0.

Stopped at item 2: the terminal authentication consequence is proved, but the cut comparison path remains to be constructed. Item 3 was not reached.

Status: target not yet established.
