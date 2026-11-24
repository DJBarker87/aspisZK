# RR-KS round 23: nodeC path authentication

Proved injectivity of the nodeC input and authentication of two recorded nodeC paths under the existing collision alternative. Clean-check transport, the on-chain verifier call sites, word alignment, failure-or-collision transport and the campaign figure remain open. This model result advances the D4 campaign theorem obligation; it does not establish it.

`AspisRR.RoundKS23.node_injective` (lean/refine/AspisRRKS23Auth.lean:18):

```lean
theorem node_injective : Function.Injective node
```

`AspisRR.RoundKS23.path_authentication` (lean/refine/AspisRRKS23Auth.lean:39):

```lean
theorem path_authentication {O : Type} (iv : State) (Q : Nat)
    (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    {slots : List (Fin 2)} (lp rp : Path slots) (l r : State)
    (lr : RecordedInputs H v.1 (trace lp l H))
    (rr : RecordedInputs H v.1 (trace rp r H))
    (root : fold lp l H = fold rp r H) :
    (l = r ∧ trace lp l H = trace rp r H) ∨ BinCombinedMerkleCollision.Coll iv Q v
```

`AspisRR.RoundKS23.leaf_path_authentication` (lean/refine/AspisRRKS23Auth.lean:74):

```lean
theorem leaf_path_authentication {O : Type} (iv : State) (Q : Nat)
    (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    {slots : List (Fin 2)} (lp rp : Path slots) (a b : Bytes)
    (lr : RecordedInputs H v.1 (a :: trace lp (H a) H))
    (rr : RecordedInputs H v.1 (b :: trace rp (H b) H))
    (root : fold lp (H a) H = fold rp (H b) H) :
    (a = b ∧ trace lp (H a) H = trace rp (H b) H) ∨ BinCombinedMerkleCollision.Coll iv Q v
```

These are model theorems. `node` is `0x12 || bytes(left) || 0xFF || bytes(right)`; `fold` and `trace` use that input at each path step. The paths share the exact slot list. The hypotheses require a consistent containing log, its first-read budget, inclusion of each path input and equal roots; the leaf theorem also requires the two leaf reads in that log. These describe the compared execution and the charged collision event, not a restriction on adversarial submissions or queries. The result does not show that accepted merged multiproofs produce the paths or that the existing recovery and clean-check construction uses nodeC. Those are the next obligations.

The format corresponds to the client emission at 6e52deafce8 and item-29 on-chain extraction caeba5ecb92, not a pin of record. The call-graph check at c00a8de6d66 is lexical, not a Lean proof. The on-chain call-site proof was not reached. Measured public lengths are 1520 and 1524; fixtures and devnet deployment remain outstanding. The real program and any bit figure are out of scope.

The focused X20 compile and axioms are in RR-KS-ROUND23-RECEIPTS.json; its path-list hash refers to RR-KS-ROUND17-LEAN-PATH.txt. The landing check exits 0.

Status: target not yet established.
