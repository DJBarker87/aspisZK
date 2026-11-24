Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

`AspisRR.Round264.classifier_row_oracle_answer` (`lean/refine/AspisRR264Row.lean:18`) is a model theorem. Its full statement is:

```lean
theorem classifier_row_oracle_answer (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) (H : Bytes → State)
    (ha : (eval H (AspisR33.FailureBound.expE D P)).2.2 = true)
    (hc : ¬ RecordedBinaryExperimentBin.binaryCollision (Q+1111)
      (eval H (AspisR33.FailureBound.expE D P)))
    (hit : GenericNoHit.hitFrom (AspisAcceptance.bad AspisOneTx.decodePairS)
      (eval H (AspisR33.FailureBound.expE D P)).2.1.1 []
      (AspisR33.FailureBound.rounds40 D P H (eval H (AspisR33.FailureBound.expE D P)))) :
    ∃ a, AspisRR.Round219.ForgedStartData D P H a ∧
      ∃ (j : Nat), (eval H (AspisR33.rowsR33 (AspisR33.pr D) (eval H (canon P)).2.stored
        (eval H (AspisR33.ChargePrefix.charged D P)).2.1.2 40 0
        ⟨(eval H (AspisR33.ChargePrefix.charged D P)).2.1.1, []⟩)).1[j]? = some (a,H a)
```

For an accepted collision-free single-pass run with a classifier hit, the forged-start witness from round 261 is read by the rows with answer `H a`. The hypotheses are the existing uniform prover read-count budget, acceptance, collision exclusion and classifier hit. The decoder, prover, oracle, submitted data and queries are unrestricted. This is not a source refinement, a hit predicate on the answer, a selected-prefix charged-table alignment, or a probability law.

The X20 attempts and axiom audit are in `RR-LEAN-ROUND264-RECEIPTS.json`; the ordered search path is `RR-LEAN-ROUND264-LEAN-PATH.txt`. The successful audit lists propext, Classical.choice and Quot.sound. Imported results are reused. The first two attempts failed during elaboration; the source changed before each next attempt. Landing check exits 0.

Item 1 remains partial: align the selected replay's charged table and follow-hit with the raw selected row, apply `forged_row_answer_union`, and include the bank allowance. Item 2 remains open: prove the origin-weighted first-hit law directly on the `genNK` lazy law, aggregate adversary and verifier charges, and include excluded-event masses and symbolic route mass. Item 3 remains open because the campaign bound is unavailable. Round 160's pre-sampling law concerns a fixed injective address inventory; its application to the missing-label event still needs the inventory and event attachments, including the stored arm's routing. Terminal-arm transport and END attachments remain open. The real program and any bit figure are out of scope.

Status: target not yet established.
