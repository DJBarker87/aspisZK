# RR-KSP round 2

The exact requested `SinglePassNodeC` interface compiled and was pushed. The actual first frame is read in the actual run, and, conditional on `EnrichedFramesActual`, so is each enriched first frame. The requested implication `EnrichedFramesActual → SinglePassNodeC` remains open. These are model results advancing the D4 campaign theorem; neither is a source-to-model refinement or the campaign theorem.

The frame statement below is the local fallback: `AspisRRKSW2Statement.lean` was absent on the fetched lane branch. It states equality of first cells for all rows of an accepted run outside both collisions, with the same oracle `H`. Its discharge belongs to lane rr-ksw. It does not assume a classifier hit. No restriction on submitted values or queries is introduced.

`lean/refine/AspisRRKSP2Statement.lean:18` fixes the self-contained interface for the campaign lane, retaining arbitrary `iv`:

```lean
def SinglePassNodeC : Prop :=
  ∀ (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (iv : State) (Q : Nat),
    firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q →
    let run := eval H (HitMass.original D (decision separatedNode) (canon P))
    let w := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view run)
    AspisRR.RoundKS83.failureObservable (input (canon P) H).statement w run.2.2 ≤
      indicator (hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable run.1) +
      indicator (BinCombinedMerkleCollision.Coll iv Q run) +
      indicator (hitsChain3 AspisRows40.FinalStarts.decFinal (classifier40 AspisOneTx.decodePairS) emptyTable run.1) +
      1/(2:ℚ)^126

```

`lean/refine/AspisRRKSP2Frames.lean:18` gives the alignment obligation and the two model lemmas with their full statements:

```lean
def EnrichedFramesActual : Prop :=
  ∀ (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (iv : State) (Q : Nat),
    let run := eval H (HitMass.original D (decision separatedNode) (canon P))
    let i := input (canon P) H
    let w := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view run)
    run.2.2 = true →
    ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable run.1 →
    ¬ BinCombinedMerkleCollision.Coll iv Q run →
    ∀ n, n < 40 →
      firstCell (chainR33 (pr D) i.stored H i.statement (enrich w i).proof n) =
        firstCell (chainR33 (pr D) i.stored H i.statement i.proof n)

theorem actual_frame_read (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (n : Nat) (hn : n < 40) :
    ∃ a, firstCell (chainR33 (pr D) (input (canon P) H).stored H
      (input (canon P) H).statement (input (canon P) H).proof n) = some a ∧
      a ∈ (eval H (HitMass.original D (decision separatedNode) (canon P))).1.map Prod.fst := by
  exact AspisRR.RoundKS105.actual_frame_exists40 separatedNode D (canon P) H n hn

theorem enriched_frame_read (align : EnrichedFramesActual)
    (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (iv : State) (Q : Nat)
    (accept : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true)
    (hc : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
      (eval H (HitMass.original D (decision separatedNode) (canon P))).1)
    (hb : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (HitMass.original D (decision separatedNode) (canon P))))
    (n : Nat) (hn : n < 40) :
    ∃ a, firstCell (chainR33 (pr D) (input (canon P) H).stored H
      (input (canon P) H).statement
      (enrich (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D
        (view (eval H (HitMass.original D (decision separatedNode) (canon P)))))
        (input (canon P) H)).proof n) = some a ∧
      a ∈ (eval H (HitMass.original D (decision separatedNode) (canon P))).1.map Prod.fst := by
  obtain ⟨a, ha, hr⟩ := actual_frame_read D P H n hn
  exact ⟨a, (align D P H iv Q accept hc hb n hn).trans ha, hr⟩

```

`actual_frame_read` uses only the displayed row bound. `enriched_frame_read` additionally assumes the named alignment, acceptance and absence of the two displayed events. These hypotheses do not establish the target implication. The frame's membership in the log does not itself establish the `decFinal` decoding and `bfollow` result at the table before its first read. `AspisR33.CleanRun.hit_implies_chain` explicitly requires `Decodes40`; the generic existing decoding results concern a different run and use `SelectedTranscriptParams.params.iv`. The nodeC decoder/cut lookup correspondence and first-read decoding on the actual log remain to be assembled. No new event was added, and no numerical charge for a possible additional event has been established. Arbitrary `iv` has not been discharged for the desired implication; fixing it has not been shown sufficient either.

The ask/honest split and route mass, separate averaged masses, the conditional single-pass theorem, and campaign figure remain open. No bit figure is claimed. The result concerns the model against the node-tag-20261123 emission at 6e52deafce8. The call-graph check at c00a8de6d66 is lexical, not a Lean proof; the emission is not a pin of record. Fixtures and devnet deployment remain open. The measured P values are 1520 for transfer and 1524 for withdrawal. The real program and any bit figure are out of scope.

Focused X20 compiles and axiom audits are recorded in `RR-KSP-ROUND2-RECEIPTS.json`; existing dependency objects were reused. The landing check exits 0.

Status: target not yet established.
