# RR-KS round 70: prediction into a nodeC cut

Proved: the top input of an accepted nodeC path is in the commitment cut or the nodeC targeted-hit event occurs, provided a recorded frame predicts the path root; the entire path then lies in the cut or that event occurs. The actual commitment frame and its prediction property have not been established here. Actual-cut recovery, terminal authentication, word alignment, failure-or-collision transport and campaign_D4 remain open. Obligation advanced: the D4 campaign theorem at nodeC, with the adversary-read and total-read split still owed.

These are model theorems, not source-to-model refinements. They apply to the nodeC layout matching the node-tag extraction at 6e52deafce8: `0x12 || left || 0xFF || right`. The call-graph check at c00a8de6d66 is lexical, not a Lean proof. The measured P values are 1520 for transfer and 1524 for withdrawal. Fixtures and the devnet deploy remain owed; this extraction is not a pin of record. The real program and any bit figure are out of scope. The deployed-verifier refinement remains paused.

The accepted theorem assumes acceptance and the first-read query budget. Its frame-specific premises say that the frame was read and that its nodeC target equals the committed root; these have not been discharged for the actual commitment frame. They are local structural premises, not an adversary restriction. The supporting generic theorem additionally assumes its path reads occur in the log; the accepted theorem derives those reads from round 29. No separate consistency or linked-chain assumption remains in the accepted theorem.

The statements below use the namespace openings in their respective source files.

`AspisRRKS70Top.lean:16`:

```lean
theorem top_output {slots : List (Fin 2)} (path : Path slots)
    (child : Bytes) (H : Bytes → State) :
    H (top path child H) = AspisRR.RoundKS23.fold path (H child) H
```

`AspisRRKS70Top.lean:24`:

```lean
theorem top_mem {slots : List (Fin 2)} (path : Path slots)
    (child : Bytes) (H : Bytes → State) :
    top path child H ∈ child :: AspisRR.RoundKS23.trace path (H child) H
```

`AspisRRKS70Prediction.lean:12`:

```lean
theorem take_one_append_singleton {α : Type} (xs : List α) (a : α) (h : xs ≠ []) :
    (xs ++ [a]).take 1 = xs.take 1
```

`AspisRRKS70Prediction.lean:18`:

```lean
theorem top_in_head {slots : List (Fin 2)} (path : Path slots)
    (child : Bytes) (H : Bytes → State) :
    top path child H ∈ ((AspisRR.RoundKS23.trace path (H child) H).reverse ++ [child]).take 1
```

`AspisRRKS70Prediction.lean:30`:

```lean
theorem path_top_in_cut_or_hit {O : Type} {B : Nat}
    (P : Program Bytes State O) (H : Bytes → State) (iv : State)
    (pred : Fin B → Bytes → Option State) (Q : Nat) (j : Fin B) (frame child : Bytes)
    {slots : List (Fin 2)} (path : Path slots)
    (budget : firstReads emptyTable (eval H P).1 ≤ Q)
    (reads : ∀ a ∈ child :: AspisRR.RoundKS23.trace path (H child) H,
      Read (eval H P).1 a)
    (frameRead : Read (eval H P).1 frame)
    (target : pred j frame = some (AspisRR.RoundKS23.fold path (H child) H)) :
    (∀ a ∈ ((AspisRR.RoundKS23.trace path (H child) H).reverse ++ [child]).take 1,
      Read (BinRawByteCutRecovery.cut (eval H P).1 frame) a) ∨
    hitsBad (AllAddressCollision.bad iv pred Q) emptyTable (eval H P).1
```

`AspisRRKS70Chain.lean:14`:

```lean
theorem accepted_path_prediction (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ kind, kind < 3 → ∀ pos, pos < 22 →
        ∃ path : Path (BinMultiproof.slots 18 (index q kind pos)),
          AspisRR.RoundKS23.fold path (H (leaf p kind pos)) H = committedRoot p kind ∧
          ∀ (frame : Bytes) (j : Fin 5),
          Read (eval H (HitMass.original D (decision separatedNode) P)).1 frame →
          AspisRR.RoundKS60.nodeCTarget j frame = some (committedRoot p kind) →
          hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
            (eval H (HitMass.original D (decision separatedNode) P)).1 ∨
          ∀ a ∈ leaf p kind pos :: AspisRR.RoundKS23.trace path (H (leaf p kind pos)) H,
            Read (BinRawByteCutRecovery.cut
              (eval H (HitMass.original D (decision separatedNode) P)).1 frame) a
```

Validation: the three focused compiles exited 0; their source hashes, revisions, resource figures, search paths and axiom audits are in `RR-KS-ROUND70-RECEIPTS.json`. Earlier lane objects were reused. The prediction module was recompiled after adding an axiom query; the chain compile used the preceding proof-identical prediction object.

Next: identify the actual commitment frame and prove its read and target facts, use the established path-cut theorem to recover committed values and compose terminal_auth, then prove the terminal arm of item 2 and continue the transport. landing check exits 0.

Status: target not yet established.
