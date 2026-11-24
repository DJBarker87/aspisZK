Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

`Round260.accepted_failure_le_aspis_hit_add_bank`, in `lean/refine/AspisRR260Checks.lean:20`, is a pointwise model theorem:

```lean
theorem accepted_failure_le_aspis_hit_add_bank (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) (H : Bytes → State)
    (ha : (eval H (AspisR33.exp D P)).2.2 = true)
    (hc : ¬ RecordedBinaryExperimentBin.binaryCollision (Q+1111) (eval H (AspisR33.exp D P))) :
    failureMass (eval H (AspisR33.exp D P)) ≤
      indicator (GenericNoHit.hitFrom (AspisAcceptance.bad AspisOneTx.decodePairS)
        (eval H (AspisR33.exp D P)).2.1.1 []
        (AspisR33.FailureBound.rounds40 D P H (eval H (AspisR33.exp D P)))) + 1/(2:ℚ)^126
```

The decoder, prover and oracle are arbitrary. The hypotheses are a uniform trace-length budget, acceptance and the exclusion of the existing collision event. No hypothesis constrains submitted or queried values. The proof uses the established 40-round acceptance checks, word alignment and `clean_core`: when the Aspis classifier has no hit, these yield both terminal checks and no terminal classifier hit. Round 258 then supplies the bank allowance. The hit case uses the unit bound. This is not a source refinement or a selected-genNK-prefix theorem.

The failed second attempt exposed the distinction between the 40-round Aspis checks and the terminal checks: `clean_core` derives the latter using absence of the Aspis classifier hit. The theorem therefore retains the Aspis hit, which is the event consumed by the forged-start argument. This is not a counterexample to the requested campaign statement.

The X20 compile receipts and ordered search path are `RR-LEAN-ROUND260-RECEIPTS.json` and `RR-LEAN-ROUND260-LEAN-PATH.txt`. The successful axiom audit lists only propext, Classical.choice and Quot.sound. Landing check exits 0.

Item 1 remains partial: attach the accepted selected genNK prefix to an appropriate single-pass recorded run, transport its collision and read budgets, convert the Aspis hit to an eligible forged-row hit, and apply round 257's address union. Item 2 remains open: prove the adaptive first-hit mass law and aggregate verifier charges and excluded-event masses. Item 3 remains open because the campaign bound is unavailable. The terminal-arm transport, stored-arm routing and END attachments remain open. The real program and any bit figure are out of scope.

Status: target not yet established.
