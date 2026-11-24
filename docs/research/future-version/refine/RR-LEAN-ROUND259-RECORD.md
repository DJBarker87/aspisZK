Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

`Round259.failure_le_hit_add_bank`, in `lean/refine/AspisRR259BankHit.lean:20`, is a pointwise model theorem. Its full statement is:

```lean
theorem failure_le_hit_add_bank (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (run : RawCutProverCompiler.RunView)
    (checks : LiteralAcceptanceTerminal.Checks run.2.1.1
      ((LiteralByteProtocol.protocol D).transcript H run.2.1.1
        (RawCutTranscriptRun.proof (wordsFromRun run) run.2.1.2) 33).rounds) :
    failureMass run ≤ indicator (GenericNoHit.hitFrom LiteralClassifier.bad run.2.1.1 []
      ((LiteralByteProtocol.protocol D).transcript H run.2.1.1
        (RawCutTranscriptRun.proof (wordsFromRun run) run.2.1.2) 33).rounds) + 1/(2:ℚ)^126
```

The decoder, oracle and run are arbitrary. The sole hypothesis `checks` is the terminal-check condition already used by the extractor argument in round 258. It is not a restriction on submissions or queries. The theorem combines round 258's no-hit bank-abort bound with the unit bound when a classifier hit occurs. It does not establish the checks for a selected `genNK` submission, convert the classifier hit into an eligible forged-row hit, or prove a campaign probability bound. It is a model result, not a real-program refinement.

The X20 receipts and ordered search path are `RR-LEAN-ROUND259-RECEIPTS.json` and `RR-LEAN-ROUND259-LEAN-PATH.txt`. Attempt 1 failed before Lean started; attempt 2 used an incompatible toolchain; attempt 3 reached the default heartbeat limit. The successful attempt uses the pinned toolchain and treats the same definitions as irreducible as round 258. Its axiom audit lists only propext, Classical.choice and Quot.sound. Landing check exits 0.

Item 1 remains partial: establish the checks for each selected `genNK` prefix, turn its classifier hit into an eligible forged-row hit, apply round 257's paid-address union, and connect the resulting bound to the campaign win event. Item 2 remains open: prove the adaptive first-hit mass law and aggregate verifier charges and excluded-event masses. Item 3 remains open because the campaign bound is unavailable. The terminal-arm transport, stored-arm routing and END attachments remain open. The real program and any bit figure are out of scope.

Status: target not yet established.
