Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

`Round258.failure_le_bank_of_checks_noHit`, in `lean/refine/AspisRR258Bank.lean:21`, is a pointwise model theorem. Its full statement is:

```lean
theorem failure_le_bank_of_checks_noHit (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (run : RawCutProverCompiler.RunView)
    (checks : LiteralAcceptanceTerminal.Checks run.2.1.1
      ((LiteralByteProtocol.protocol D).transcript H run.2.1.1
        (RawCutTranscriptRun.proof (wordsFromRun run) run.2.1.2) 33).rounds)
    (hno : ¬ GenericNoHit.hitFrom LiteralClassifier.bad run.2.1.1 []
      ((LiteralByteProtocol.protocol D).transcript H run.2.1.1
        (RawCutTranscriptRun.proof (wordsFromRun run) run.2.1.2) 33).rounds) :
    failureMass run ≤ 1/(2:ℚ)^126
```

The decoder, oracle and run are arbitrary. The checks and no-hit hypotheses are the intermediate conditions used by round 224's extractor argument; neither has been discharged for a selected genNK submission here. Under those conditions the extractor's failure event is included in its bank-abort event, whose existing bound supplies the allowance. This is a model theorem, not a real-program refinement, and it does not establish accepted redirect to eligible forged-row hit or bound the probability of a campaign win. It does not constrain adversarial submissions or queries.

The X20 receipts and ordered search path are `RR-LEAN-ROUND258-RECEIPTS.json` and `RR-LEAN-ROUND258-LEAN-PATH.txt`. The first attempt exited before reading a source because the source was placed outside the compiler's source directory; the revised source compiled in the second attempt. The successful axiom audit lists only propext, Classical.choice and Quot.sound. Landing check exits 0.

Item 1 remains partial: derive the checks and no-hit interface for a selected genNK prefix, connect a classifier hit to an eligible forged row and the round 257 paid-address union, and compose the bank-abort allowance. Item 2 remains open: prove the adaptive first-hit mass law and aggregate verifier-pass charges, including excluded-event masses. Item 3 remains open because the campaign bound is unavailable. The real program and any bit figure are out of scope.

Status: target not yet established.
