Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`; the terminal-arm target is not proved. The honest-read route mass has not been bounded through `NodeInert` / `mu_ev`; its size in units of 2^-100 per honest call and comparison with 0.152 per submission are unestablished.

All new results are model-level helpers, not source refinements. The premise `hi` says the evaluated segment has no submission; it is a case condition on an execution, not a restriction on adversary queries or submissions. Other variables are universally quantified.

`lean/refine/AspisRR317Exhausted.lean:15`:

```lean
theorem originSegment_exhausted_add {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (C : CampNK n k) (j : Nat) (h : History) (i : Nat) (H : Bytes → State)
    (hi : (originEval H (originSegment sample code nc pc D C j h i)).2 = none)
    (m : Nat) :
    originEval H (originSegment sample code nc pc D C j h (i+m)) =
      originEval H (originSegment sample code nc pc D C j h i)
```

The evaluated segment remains unchanged at any later index. This does not establish the campaign-wide count inequality.

`lean/refine/AspisRR317Replay.lean:17`:

```lean
theorem exhausted_replay_add {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (C : CampNK n k) (j : Nat) (h : History) (i : Nat) (H : Bytes → State)
    (hi : (originEval H (originSegment sample code nc pc D C j h i)).2 = none)
    (m : Nat) :
    (originEval H (replayOrigin
      ((originEval H (originSegment sample code nc pc D C j h i)).1.map Prod.snd)
      (originSegment sample code nc pc D C j h (i+m)))).1 = []
```

Replay after the complete exhausted prefix emits no further marked reads. This does not establish that every actual campaign prefix satisfies the replay premise.

The merged `AspisRRKSC5Final.lean` compiled in the X20 overlay; `single_pass_final` and `campaign_split_final` require no single-pass hypothesis. The split theorem still requires read and ask budgets. The new helper proofs and the imported final theorem have only the accepted standard axioms. Compile receipts, including unsuccessful attempts, are in `RR-LEAN-ROUND276-RECEIPTS.json`.

Remaining in order: establish the campaign-prefix invariant and telescope `segmentAsks ≤ askReads`, then apply `AdvBudgetNK`; derive or refute the interleaved `routeMassDec` bound through the round 224 route and quantify it; prove the per-submission and summed freshness comparisons and compose `RR_end_NK` using the split theorem with budget premises only. The real program and any bit figure are out of scope.

Landing check exits 0.

Status: target not yet established.
