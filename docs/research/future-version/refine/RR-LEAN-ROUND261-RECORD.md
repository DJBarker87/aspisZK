Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

`Round261.classifier_hit_row_witness`, in `lean/refine/AspisRR261RowWitness.lean:21`, is a model theorem on the existing recorded single-pass experiment. Its full statement is:

```lean
theorem classifier_hit_row_witness (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) (H : Bytes → State)
    (ha : (eval H (AspisR33.FailureBound.expE D P)).2.2 = true)
    (hc : ¬ RecordedBinaryExperimentBin.binaryCollision (Q+1111)
      (eval H (AspisR33.FailureBound.expE D P)))
    (hit : GenericNoHit.hitFrom (AspisAcceptance.bad AspisOneTx.decodePairS)
      (eval H (AspisR33.FailureBound.expE D P)).2.1.1 []
      (AspisR33.FailureBound.rounds40 D P H (eval H (AspisR33.FailureBound.expE D P)))) :
    ∃ a, AspisRR.Round219.ForgedStartData D P H a ∧
      ∃ (j : Nat) (u : State), (eval H (AspisR33.rowsR33 (AspisR33.pr D) (eval H (canon P)).2.stored
        (eval H (AspisR33.ChargePrefix.charged D P)).2.1.2 40 0
        ⟨(eval H (AspisR33.ChargePrefix.charged D P)).2.1.1, []⟩)).1[j]? = some (a,u)
```

The hypotheses are the existing uniform read-count budget, acceptance, exclusion of the existing collision event, and the classifier hit being analyzed. The decoder, prover, submitted data, queries and oracle are arbitrary. The proof combines round 219's decoded first-cell witness with round 223's verifier-row membership. It does not connect this single-pass experiment to a selected `genNK` prefix, show a hit predicate at the row answer, establish a campaign bound, or refine the real program.

The focused X20 compile and axiom audit are recorded in `RR-LEAN-ROUND261-RECEIPTS.json`; the ordered search path is `RR-LEAN-ROUND261-LEAN-PATH.txt`. The successful audit lists propext, Classical.choice and Quot.sound. Landing check exits 0.

Item 1 remains partial. The next step is to construct the selected-prefix recorded run and transport its acceptance, collision exclusion, budget, stored input and row log, then connect the decoded follow/classifier witness to the first-reader answer event and apply `Round257.forged_row_answer_union`. Item 2 remains open: adaptive first-hit mass and the verifier-pass charge aggregation with excluded-event masses and symbolic route mass. Item 3 remains open because that bound is unavailable. The terminal-arm transport, stored-arm routing and END attachments remain open. The real program and any bit figure are out of scope.

Status: target not yet established.
