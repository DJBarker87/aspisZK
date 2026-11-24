# RR-KS round 27: terminal success at nodeC

Proved: accepted parameterised merged trees reach their committed roots in the level program, including all three trees in an accepted nodeC terminal run. The nodeC path construction, terminal-log inclusion, recovery, word alignment, failure-or-collision transport and campaign figure remain open. Item 1 is deferred pending the X20-packaged item-29 on-chain extraction caeba5ecb92. This advances the D4 campaign theorem's clean-check transport obligation. The real program and any bit figure are out of scope. The item-29 client extraction 6e52deafce8 is not a pin of record; the measured public lengths are 1520 and 1524.

These are model theorems, not source refinements. The existential nodes in the terminal statements are the nodes selected by the verifier proof, but the displayed statements do not identify those bytes or establish recorded paths. Acceptance is the event premise, not a restriction on adversarial submissions or queries. No additional oracle or structural premise is introduced.

`docs/research/future-version/lean/refine/AspisRRKS27Terminal.lean:17`:

```lean
theorem inPlace_success (node : Node) (n : Nat) (H : Bytes → State)
    (root : State) (live : Live) (nodes : Bytes)
    (accepted : (eval H (inPlace node n root live nodes)).2 = true) :
    (eval H (levels node 18 live nodes)).2 = some ([(0,root)],[])
```

`docs/research/future-version/lean/refine/AspisRRKS27Merged.lean:16`:

```lean
theorem merged_success (node : Node) (H : Bytes → State) (p : Parsed)
    (q : Fin 22 → Fin 262144) (kind : Nat)
    (accepted : (eval H (merged node p q kind)).2 = true) :
    ∃ live nodes, (eval H (hashLeaves p q kind (sortedAll q kind) [])).2 = some live ∧
      (eval H (levels node 18 live nodes)).2 = some ([(0,committedRoot p kind)],[])
```

`docs/research/future-version/lean/refine/AspisRRKS27Accepted.lean:16`:

```lean
theorem accepted_nodeC_terminal (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ kind, kind < 3 → ∃ live nodes,
        (eval H (hashLeaves p q kind (sortedAll q kind) [])).2 = some live ∧
        (eval H (levels separatedNode 18 live nodes)).2 =
          some ([(0,committedRoot p kind)],[])
```

`inPlace_success` assumes only acceptance of the parameterised in-place check. `merged_success` assumes only acceptance of that merged tree. `accepted_nodeC_terminal` assumes acceptance of the terminal run; its decoder, prover and oracle are arbitrary. Bounds on `kind` select the three trees. No path existence, log inclusion, recovery, or campaign bound follows from these results alone.

The three focused compiles and their axiom audits are recorded in RR-KS-ROUND27-RECEIPTS.json. Earlier X20 objects were reused. The landing check exits 0.

Next: transport the level path invariant to nodeC, prove the full trace is recorded in the terminal log, and connect it to a nodeC recovery procedure and round 23 authentication. Then transport word alignment and the existing failure-or-collision event before deriving the campaign figure. Status: target not yet established.
