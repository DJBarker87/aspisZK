Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

# Round 233

Item 1 is partial. `AspisRR233PrefixOwner.lean:16` proves this model theorem:

```lean
theorem prefix_simulator_owner {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ∃ bs : List KBlk,
      (run H (genNK tape C D)).1 = bs.flatMap KBlk.log ∧
      (run H (genNK tape C D)).2.2.1 = bs.flatMap KBlk.orig ∧
      ∀ (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool),
        bs = pre ++ KBlk.sub L inp ok V :: post →
        ∀ i, i < plenK pre →
        (run H (genNK tape C D)).2.2.1[i]? = some VisitTrace.Origin.simulator →
        ∃ (before between : List KBlk) (S CL : List (Bytes × State)) (w : Invocation SRun),
          pre = before ++ KBlk.call S CL w :: between ∧
          plenK before ≤ i ∧ i < plenK before + (S.length + CL.length) ∧
          S.length ≤ i - plenK before ∧
          w ∈ pre.flatMap KBlk.vis ∧
          w.publicInput = Round155.fixedPublic ∧
          w.history.replies.length = (before.filter KBlk.isCall).length ∧
          w.call = callRecN tape H w.history (before.filter KBlk.isCall).length
```

The theorem locates a simulator-origin read strictly before a selected submission in a preceding call block, identifies that call's visit in the prefix, and gives its public input, reply count and call. It uses `prefix_call_visit`. Its parameters are a campaign, decoder, oracle and tape. The block equality selects a submission in the actual run; the index and simulator-origin conditions identify a read in its preceding prefix. They do not constrain submissions or queries. The result is a model helper, not a source refinement, binding theorem, or probability bound.

The prefix-local honest/forged binding still requires connecting this owner to the simulator chain classification and the selected accepted verifier rows. The five-case first-read theorem and the once-only charge for an earlier verifier pass remain open. Round 226's `repeat_second_pass_first_read_verifier` is the previously compiled counterexample to the four-case port; no new counterexample is claimed.

Item 2 is not delivered: `ProverFirstPaid` and the FreshKS bound for `genNK` linked to `kScore_le` and `genNK_once_blocks` remain open. Item 3 is not delivered: the sep campaign theorem and numerical comparisons remain open. No premise or earlier theorem was changed, and `t` was not redefined. The real program and any bit figure are out of scope.

The X20 compiles and axiom audits are in `RR-LEAN-ROUND233-RECEIPTS.json`; the ordered path list is `RR-LEAN-ROUND233-LEAN-PATH.txt`. The first attempt lacked a dependency object; the dependency was compiled from its committed source before the successful attempt. Raised limits: none.

Landing check exits 0.

Status: target not yet established.
