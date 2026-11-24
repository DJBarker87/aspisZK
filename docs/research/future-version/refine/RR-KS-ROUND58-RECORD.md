# RR-KS round 58

Proved: an accepted nodeC model run has recorded terminal authentication paths, and each such path authenticates a recorded comparison path or produces a collision. Open: identification of the actual commitment cut, recovery of its committed values, the failure-or-collision transport, and the D4 campaign bound. This advances the terminal authentication obligation of the D4 campaign theorem; it does not establish that theorem.

The theorem is a model result, not a source refinement. The relevant client emission is the node-tag extraction at `6e52deafce8`, from `c88da9f6fbd`, with lexical call-graph check `c00a8de6d66`. Its binary parent uses `0x12 || left || 0xFF || right`; the call-graph check is not a Lean proof. The measured public lengths are 1520 and 1524. Fixtures and devnet deployment remain outstanding, so this emission is not a pin of record. The real program and any bit figure are out of scope. The deployed-verifier refinement remains paused.

`AspisRR.RoundKS58.accepted_recorded_auth` (`lean/refine/AspisRRKS58Terminal.lean:19`) has the following full statement:

```lean
theorem accepted_recorded_auth (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ kind, kind < 3 → ∀ pos, pos < 22 →
        ∃ path : Path (BinMultiproof.slots 18 (index q kind pos)),
          AspisRR.RoundKS23.fold path (H (leaf p kind pos)) H = committedRoot p kind ∧
          (∀ a ∈ (leaf p kind pos :: AspisRR.RoundKS23.trace path (H (leaf p kind pos)) H),
            Read (eval H (HitMass.original D (decision separatedNode) P)).1 a) ∧
          ∀ (other : Path (BinMultiproof.slots 18 (index q kind pos))) (b : Bytes),
            RecordedInputs H (eval H (HitMass.original D (decision separatedNode) P)).1
              (b :: AspisRR.RoundKS23.trace other (H b) H) →
            AspisRR.RoundKS23.fold other (H b) H = committedRoot p kind →
            (leaf p kind pos = b ∧
              AspisRR.RoundKS23.trace path (H (leaf p kind pos)) H =
                AspisRR.RoundKS23.trace other (H b) H) ∨
              BinCombinedMerkleCollision.Coll iv Q (eval H (HitMass.original D (decision separatedNode) P))
```

Its hypotheses are acceptance of the parameterised nodeC model run and the first-read count budget Q. The remaining quantified variables are arbitrary. Acceptance is the event under analysis and the count bound is the permitted query budget. The comparison-path recorded-input and root conditions are antecedents of the comparison conclusion, not constraints on adversary submissions or queries. This does not show that the actual commitment cut satisfies them.

The earlier scoped heartbeat repairs and their successful compiles are recorded in `RR-KS-ROUND57-RECEIPTS.json`. The new compile and its axiom audit are in `RR-KS-ROUND58-RECEIPTS.json`; prior objects were reused. The next step is to connect the actual commitment cut to indexed layers and establish its start, root, and terminal-log reads, before transporting the failure-or-collision theorem and the campaign figure with the required own-read/total-read split.

landing check exits 0

Status: target not yet established.
