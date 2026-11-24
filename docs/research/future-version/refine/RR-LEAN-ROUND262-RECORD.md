Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

`AspisRR.Round262.replayProver_eval` (`lean/refine/AspisRR262Replay.lean:20`) is a model theorem. Its full statement is:

```lean
theorem replayProver_eval (before : List (Bytes × State)) (inp : Input) (H : Bytes → State)
    (consistent : ∀ a u, (a,u) ∈ before → u = H a) :
    eval H (replayProver before inp) = (before, inp)
```

The consistency hypothesis says the recorded answers are oracle answers. It is derived for the campaign prefix in the theorem below; it does not restrict adversarial queries or submissions.

`AspisRR.Round262.replayProver_budget` (`lean/refine/AspisRR262Replay.lean:35`) is a model theorem. Its full statement is:

```lean
theorem replayProver_budget (before : List (Bytes × State)) (inp : Input) (H : Bytes → State) :
    (eval H (replayProver before inp)).1.length = before.length
```

`AspisRR.Round262.selected_prefix_replay` (`lean/refine/AspisRR262Replay.lean:41`) is a model theorem. Its full statement is:

```lean
theorem selected_prefix_replay {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ∃ bs : List KBlk,
      (run H (genNK tape C D)).1 = bs.flatMap KBlk.log ∧
      ∀ (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool),
        bs = pre ++ KBlk.sub L inp ok V :: post →
        let before := pre.flatMap KBlk.log ++ L
        eval H (replayProver before inp) = (before, inp) ∧
        ∀ H', (eval H' (replayProver before inp)).1.length = before.length
```

The block equality selects a submission and imposes no restriction on the campaign. The theorem constructs a replay from that observed prefix and input. It preserves the selected log and input at the observed oracle and has the stated uniform read-count bound. The replay itself depends on the observed oracle through the prefix and input; this does not construct a fixed adaptive prover or establish a probability-law transport. It does not yet transport the recorded acceptance, collision exclusion, or verifier row log. It does not establish the desired attachment, a campaign bound, or source refinement.

The focused X20 compile and axiom audit are recorded in `RR-LEAN-ROUND262-RECEIPTS.json`; the ordered search path is `RR-LEAN-ROUND262-LEAN-PATH.txt`. The successful audit lists propext, Classical.choice and Quot.sound. Imported results are reused. Landing check exits 0.

Item 1 remains partial: complete `attach_selected_prefix`, including acceptance, collision exclusion, budget, input and row log, then connect the classifier hit to the eligible forged-row answer and apply `Round257.forged_row_answer_union`. The observed-run dependence above must not be treated as an adaptive law. Item 2 remains open: adaptive first-hit mass, verifier charges and excluded-event masses with symbolic route mass. Item 3 remains open because the campaign bound is unavailable. The terminal-arm transport, stored-arm routing and END attachments remain open. The real program and any bit figure are out of scope.

Status: target not yet established.
