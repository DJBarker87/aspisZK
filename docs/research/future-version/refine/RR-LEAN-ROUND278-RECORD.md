Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

Round 278 proves model lemmas on the concrete block cut and the `genNK` visit trace. It does not establish source refinement or the campaign bound. The real program and any bit figure are out of scope.

`AspisRR.Round278.blockRoots_cut_subset` (lean/refine/AspisRR278Produced.lean:20):

```lean
∀ (bs : List KBlk) (x : State),
  x ∈ blockRoots (cut bs) → x ∈ blockRoots bs
```

The implication premise is membership in the cut's honest-visit roots. The conclusion is membership in the full block list's honest-visit roots. There are no restrictions on submissions or queries.

`AspisRR.Round278.genNK_cut_roots_subset` (lean/refine/AspisRR278Produced.lean:29):

```lean
∀ {n k : Nat} (tape : Nat → State) (C : CampNK n k)
  (D : LiteralByteProtocol.Decoder) (H : Bytes → State),
  ∃ bs : List KBlk,
    (run H (genNK tape C D)).2.2.2 = bs.flatMap KBlk.vis ∧
    ∀ x, x ∈ blockRoots (cut bs) →
      x ∈ ((run H (genNK tape C D)).2.2.2.flatMap fun w =>
        (Round47.drawn w.publicInput w.history w.call).roots)
```

The membership implication is the only premise beyond the campaign parameters and types; it is a structural statement, with no constraint on submissions or queries. It identifies cut roots with roots in the actual campaign visit trace. It does not yet identify these lists with the `RootSplit` produced-root function of a submission run.

The first attempt used a different Lean toolchain and exited 1 before checking the proof. The second exited 1 because the campaign outcome has type `OutcomeK` while `Round47.own` expects an `Outcome × Bool` trace. The third used the actual visit list and exited 0. All compile receipts, including source hashes, resource data and axiom audits, are in `RR-LEAN-ROUND276-RECEIPTS.json`.

Remaining, in order: connect the concrete visit roots to the submission-level produced-root function; establish per-submission KSFailure correspondence; prove and sum the FreshKS inequality; construct `prodNK` at `RoundKS2.Adv` and prove its submission, oracle-answer and cut-read correspondence. The campaign mass, split read-budget interface, and sep bound remain open. The KS campaign type is `List (Bytes × State) → List (Input × Bool) → Prover`; it imposes no submission or query restriction. No change to `t` is made.

landing check exits 0

Status: target not yet established.
