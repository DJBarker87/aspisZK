# RR-SALT round 123: terminal candidate query split

Proved that an actual one-call terminal candidate is an oracle answer at a logged address, and that either the submission queried that address and received that answer, or changing only that address preserves the submission view and output. Actual hidden-label exposure or absence, the conditional law, the terminal mass bounds, RR_end_R3 and the size table remain open. Out of scope: the real program; any bit figure.

Obligation note: this model result advances RR obligation 15 toward obligation 13; neither is closed.

`AspisRR.RoundSalt123.terminal_candidate_query_split` (AspisRRSalt123Terminal.lean:20):

```lean
theorem terminal_candidate_query_split (D : R3Data) (dec : LiteralByteProtocol.Decoder)
    (K : Bytes → State) (Pr : Program Bytes State Input)
    (arm : Round56.Semantic dec
      (run K (genI nodeC D (tapeOf (n := 1) RoundSalt106.seeds)
        (RoundSalt107.campaign Pr) dec)) (fun p _ kind v id t =>
      RoundSalt94.preimageAt nodeC dec
        (run K (genI nodeC D (tapeOf (n := 1) RoundSalt106.seeds)
          (RoundSalt107.campaign Pr) dec)) p kind v id t)) :
    let z := run K (genI nodeC D (tapeOf (n := 1) RoundSalt106.seeds)
      (RoundSalt107.campaign Pr) dec)
    ∃ (id : CommitmentId) (k : Nat) (input : Bytes) (label : State) (address : Bytes),
      (RoundSalt95.terminalReads dec z)[k]? = some (VisitTrace.Origin.verifier,input) ∧
      (address,label) ∈ z.1 ∧ label = K address ∧
      label ∉ Round132.shownFor z.2.2.2 id ∧ label ∈ Round153.byteCandidates input ∧
      ((address ∈ (submissionView K Pr).map Prod.fst ∧
          label ∈ (submissionView K Pr).map Prod.snd) ∨
       (∀ L : Bytes → State, (∀ a, a ≠ address → K a = L a) →
          submissionView K Pr = submissionView L Pr ∧ (eval K Pr).2 = (eval L Pr).2))
```

All data, oracle and submission program arguments are arbitrary. The `arm` hypothesis is the existing terminal semantic event, not a restriction on submissions or queries. The condition on `L` specifies the oracle change in the conclusion; it does not restrict the adversary. The queried branch establishes exposure of this candidate's answer in the submission view conditional on the key being queried; it does not establish that the branch occurs, or is impossible. The other branch gives pointwise invariance, not the conditional uniformity law. This is a model theorem, not a source refinement.

Items 1–3 remain done at model whole-visit level; item 4 is partial, item 5 is done at public replay level, item 6 is partial, item 7 is done for its current one-call premises, item 8 is partial, and items 9–10 are open. The distinct-seed collision still needs a birthday charge. Round 107's kernel-memory failure was not rerun; round 108's outer-campaign characteristic equality is its replacement.

Stopped before deciding actual hidden-label exposure or absence. Next identify whether the queried branch can occur for a terminal witness, or charge it as an event, then prove the conditional distribution and apply the window bound. The focused X20 compile and axioms audit are in RR-SALT-ROUND123-RECEIPTS.json; earlier objects were reused. Landing check exits 0.

Status: target not yet established.
