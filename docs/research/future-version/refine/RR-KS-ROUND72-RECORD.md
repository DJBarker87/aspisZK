# RR-KS round 72: cut path authentication

Proved: an accepted nodeC path is in its actual commitment cut and authenticates any separately supplied terminal-recorded path at the same root, or the relevant targeted-hit or Merkle-collision event occurs. Constructing the indexed committed comparison path and recovering its values remain open. This model theorem advances the D4 campaign theorem obligation; it does not establish it.

`AspisRR.RoundKS72.accepted_cut_auth`, `docs/research/future-version/lean/refine/AspisRRKS72CutAuth.lean:20`, states in its source namespace and opens:

```lean
theorem accepted_cut_auth (D : LiteralByteProtocol.Decoder) (P : Prover)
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
          (∀ a ∈ (leaf p k.val pos :: AspisRR.RoundKS23.trace path (H (leaf p k.val pos)) H),
              Read (BinRawByteCutRecovery.cut (eval H (HitMass.original D (decision separatedNode) P)).1
                (AspisRR.RoundKS71.frames40 separatedNode D P H k)) a) ∧
          ∀ (other : Path (BinMultiproof.slots 18 (index q k.val pos))) (b : Bytes),
            RecordedInputs H (eval H (HitMass.original D (decision separatedNode) P)).1
              (b :: AspisRR.RoundKS23.trace other (H b) H) →
            AspisRR.RoundKS23.fold other (H b) H = committedRoot p k.val →
            (leaf p k.val pos = b ∧ AspisRR.RoundKS23.trace path (H (leaf p k.val pos)) H =
              AspisRR.RoundKS23.trace other (H b) H) ∨
              BinCombinedMerkleCollision.Coll iv Q (eval H (HitMass.original D (decision separatedNode) P)))
```

The hypotheses are acceptance and the first-read query-count budget. The comparison-path implications assume that path's inputs are recorded in the terminal log and its fold equals the committed root; those facts are not established for a committed comparison path here. The decoder, prover, oracle, initial state and budget parameter are arbitrary. No submission or query content restriction is assumed. This is a model theorem, not source refinement.

Validation: the focused compile and axiom audit are recorded in `RR-KS-ROUND72-RECEIPTS.json`; existing dependency objects were reused. The audit reports only propext, Classical.choice and Quot.sound. No full manifest replay was run.

Scope: nodeC models the node-tag emission recorded at `6e52deafce8`, with input `0x12 || left || 0xFF || right`. The emission is not a pin of record: fixtures and devnet deployment remain owed. The four-child reachability check at `c00a8de6d66` is lexical, not a Lean proof. Measured public-byte lengths are 1520 for transfer and 1524 for withdrawal. The real program and any bit figure are out of scope. Deployed-verifier refinement is paused, not dropped.

Next: construct the indexed comparison path from the actual commitment cut, prove its inputs are in the terminal log and apply authentication to recover the committed values. Then finish word alignment, the terminal and single-pass failure-or-collision transport, and the split-read nodeC D4 campaign theorem. The deployed-verifier refinement follows.

Landing check exits 0.

Status: target not yet established.
