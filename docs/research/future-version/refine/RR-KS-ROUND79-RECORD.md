# RR-KS round 79: nodeC word alignment and terminal arm

Proved: the binary run-word builder is parameterized by node address; its 40-row compiler replay is stable; at nodeC it agrees with round 78's actual-cut words on accepted runs; and the accepted terminal arm yields the R33 checks or a collision event. Open: probability transport, the single-pass failure-or-collision theorem with separate masses, and campaign_D4 with the Q/Z read split. This advances the D4 campaign theorem obligation; it does not establish it.

These are model theorems. The node layout corresponds to item-29 emission 6e52deafce8; call-graph check c00a8de6d66 is lexical, not a Lean proof. This emission is not a pin of record: fixtures and devnet deployment remain outstanding. Measured public byte lengths are 1520 for transfer and 1524 for withdrawal. The real program and any bit figure are out of scope. Deployed-verifier refinement remains paused.

The helper's frame and cut equalities are structural hypotheses about two views, discharged for compiler replay in the next theorem. The replay theorem has no additional hypotheses. Alignment assumes acceptance and the displayed parse and query results; these are intermediate facts extracted from acceptance. The terminal theorem assumes acceptance and a first-read budget. It adds no restriction on submitted proofs or queries. The two collision events have not been assigned masses here.

The four focused compiles exit 0; receipts record source hashes and axiom audits. Dependencies are reused from X20. Landing check exits 0.

## Statements

### words_eq_of_cuts

`lean/refine/AspisRRKS79Words.lean:31`

```lean
theorem words_eq_of_cuts (node : Children → Bytes) (D : LiteralByteProtocol.Decoder)
    (v w : RawCutProverCompiler.RunView)
    (frames : ∀ i ∈ [0, 2, 30], frameFromView D v i = frameFromView D w i)
    (cuts : ∀ i ∈ [0, 2, 30], BinRawByteCutRecovery.cut v.1 (frameFromView D w i) =
      BinRawByteCutRecovery.cut w.1 (frameFromView D w i)) :
    wordsFromRun node D v = wordsFromRun node D w
```

### words_compiled_eq_original

`lean/refine/AspisRRKS79Replay.lean:15`

```lean
theorem words_compiled_eq_original (node : Children → Bytes)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) (H : Bytes → State) :
    wordsFromRun node D (eval H (RawCutProverCompiler.experiment
      (AspisRec40.Decision.compiled D d (wordsFromRun node D) P) (V D d))) =
    wordsFromRun node D (eval H (RawCutProverCompiler.experiment P (V D d)))
```

### nodeC_words_align

`lean/refine/AspisRRKS79Align.lean:15`

```lean
theorem nodeC_words_align (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (p : Parsed) (q : Fin 22 → Fin 262144)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (hp : parseReachedS (input P H).stored (reached40 D P H) = some p)
    (hq : queries (take33 (reached40 D P H)) = some q) :
    wordsFromRun AspisRR.RoundKS23.node D
      (view (eval H (HitMass.original D (decision separatedNode) P))) =
      AspisRR.RoundKS78.cutWords D P H p
```

### accepted_nodeC_checks_or_collision

`lean/refine/AspisRRKS79Terminal.lean:17`

```lean
theorem accepted_nodeC_checks_or_collision (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      (hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
          (eval H (HitMass.original D (decision separatedNode) P)).1 ∨
       BinCombinedMerkleCollision.Coll iv Q (eval H (HitMass.original D (decision separatedNode) P)) ∨
       Nonempty (AspisChecksR33 (reached40 D P H).statement
        (reword (wordsFromRun AspisRR.RoundKS23.node D
          (view (eval H (HitMass.original D (decision separatedNode) P))))
          (typedRows p q (reached40 D P H)))))
```

Next: transport the probability law to the parameterized builder, prove the separate failure and collision masses, then campaign_D4 with adversary reads Z charged at capMax and total reads Q only in collision terms. No campaign figure is established. Status: target not yet established.
