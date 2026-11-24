# RR-KS round 28: nodeC recorded paths

Proved: every accepted nodeC terminal run produces, for each of the three trees and each of its 22 queried positions, a path using round 23's nodeC fold and trace, reaching the committed root; its leaf and node inputs occur in the actual three-tree merged verifier log. The link from that log to the full terminal log, the application of round 23 authentication to recovery, word alignment, failure-or-collision transport and campaign_D4 remain open. Item 1 is deferred pending the X20-packaged item-29 on-chain extraction caeba5ecb92. This advances the D4 campaign theorem's clean-check transport obligation. The real program and any bit figure are out of scope. The item-29 client extraction 6e52deafce8 is not a pin of record; measured public lengths are 1520 and 1524, with fixtures and devnet deployment still owed.

These are model theorems, not source refinements. Acceptance is the event premise; no restriction on adversary submissions or queries is introduced. The construction's membership, successful execution, index and position hypotheses describe the execution or select its live entries. The arbitrary node, oracle, decoder and prover remain unrestricted. The two nodeC equalities identify the path operations with round 23's definitions; they do not themselves invoke its authentication theorem. Recorded reads here are in the merged verifier log, not yet shown in the full terminal log.

`docs/research/future-version/lean/refine/AspisRRKS28Level.lean:23`:

```lean
theorem level_lift (node : (Fin 2 → State) → Bytes) (H : Bytes → State) (fuel : Nat) (live : Live) (nodes : Bytes)
    (next : Live) (remaining : Bytes) (enough : live.length ≤ fuel)
    (success : (eval H (level node fuel live nodes)).2 = some (next,remaining))
    (i : Nat) (v : State) (member : (i,v) ∈ live) :
    Lift node H i v next (eval H (level node fuel live nodes)).1
```

`docs/research/future-version/lean/refine/AspisRRKS28Levels.lean:24`:

```lean
theorem levels_path (node : (Fin 2 → State) → Bytes) (H : Bytes → State) (h : Nat) (live : Live) (nodes : Bytes)
    (next : Live) (remaining : Bytes)
    (success : (eval H (levels node h live nodes)).2 = some (next,remaining))
    (i : Nat) (v : State) (member : (i,v) ∈ live) :
    ∃ path : Path (BinMultiproof.slots h i),
      (i / 2^h,fold node path v H) ∈ next ∧
      ∀ a ∈ trace node path v H, Read (eval H (levels node h live nodes)).1 a
```

`docs/research/future-version/lean/refine/AspisRRKS28Paths.lean:19`:

```lean
theorem inPlace_path (node : Node) (n : Nat) (H : Bytes → State) (root : State) (live : Live) (nodes : Bytes)
    (accepted : (eval H (inPlace node n root live nodes)).2 = true)
    (i : Nat) (v : State) (member : (i,v) ∈ live) :
    ∃ path : Path (BinMultiproof.slots 18 i), fold node path v H = root ∧
      ∀ a ∈ trace node path v H, Read (eval H (inPlace node n root live nodes)).1 a
```

`docs/research/future-version/lean/refine/AspisRRKS28Paths.lean:34`:

```lean
theorem merged_path (node : Node) (H : Bytes → State) (p : Parsed)
    (q : Fin 22 → Fin 262144) (kind pos : Nat) (member : pos ∈ sortedAll q kind)
    (accepted : (eval H (merged node p q kind)).2 = true) :
    ∃ path : Path (BinMultiproof.slots 18 (index q kind pos)),
      fold node path (H (leaf p kind pos)) H = committedRoot p kind ∧
      ∀ a ∈ (leaf p kind pos :: trace node path (H (leaf p kind pos)) H),
        Read (eval H (merged node p q kind)).1 a
```

`docs/research/future-version/lean/refine/AspisRRKS28Accepted.lean:17`:

```lean
theorem fold_nodeC {slots : List (Fin 2)} (path : Path slots) (v : State) (H : Bytes → State) :
    fold separatedNode path v H = AspisRR.RoundKS23.fold path v H
```

`docs/research/future-version/lean/refine/AspisRRKS28Accepted.lean:23`:

```lean
theorem trace_nodeC {slots : List (Fin 2)} (path : Path slots) (v : State) (H : Bytes → State) :
    trace separatedNode path v H = AspisRR.RoundKS23.trace path v H
```

`docs/research/future-version/lean/refine/AspisRRKS28Accepted.lean:29`:

```lean
theorem accepted_nodeC_paths (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ kind, kind < 3 → ∀ pos, pos < 22 →
        ∃ path : Path (BinMultiproof.slots 18 (index q kind pos)),
          AspisRR.RoundKS23.fold path (H (leaf p kind pos)) H = committedRoot p kind ∧
          ∀ a ∈ (leaf p kind pos :: AspisRR.RoundKS23.trace path (H (leaf p kind pos)) H),
            Read (eval H (mergedAll separatedNode p q)).1 a
```

The focused compiles and axiom audits are in RR-KS-ROUND28-RECEIPTS.json; existing X20 dependency objects were reused. The landing check exits 0.

Next: prove merged-log inclusion in the terminal log and transport cut recovery to nodeC, then apply round 23 authentication and continue through word alignment and failure-or-collision. Status: target not yet established.
