# RR-SALT round 124: terminal leaf salt witness

Proved that a one-call terminal semantic witness retains an actual historical leaf, its same-instance hidden label, and the leaf address ending in that leaf's salt; the submission either queried that address or is invariant under changes confined to it. The salt's absence from the submission view, the queried-branch mass, conditional window mass, birthday charge, RR_end_R3 and the size table remain open. Out of scope: the real program; any bit figure.

Obligation note: this model theorem advances RR obligation 15 toward obligation 13; neither is closed.

`AspisRR.RoundSalt124.terminal_leaf_salt` (AspisRRSalt124Terminal.lean:20):

```lean
theorem terminal_leaf_salt (D : R3Data) (dec : LiteralByteProtocol.Decoder)
    (K : Bytes → State) (Pr : Program Bytes State Input)
    (arm : Round56.Semantic dec
      (run K (genI nodeC D (tapeOf (n := 1) RoundSalt106.seeds)
        (RoundSalt107.campaign Pr) dec)) (fun p _ kind v id t =>
      RoundSalt94.preimageAt nodeC dec
        (run K (genI nodeC D (tapeOf (n := 1) RoundSalt106.seeds)
          (RoundSalt107.campaign Pr) dec)) p kind v id t)) :
    let z := run K (genI nodeC D (tapeOf (n := 1) RoundSalt106.seeds)
      (RoundSalt107.campaign Pr) dec)
    ∃ (id : CommitmentId) (v : Invocation SRun) (t : Tree) (event : Nat) (l : Leaf),
      Round56.LeafRead z v event t l ∧ l.instanceId = id ∧
      l.label ∉ Round132.shownFor z.2.2.2 id ∧
      Round123.seedSuffix l.address = bytes l.salt ∧
      (l.address ∈ (submissionView K Pr).map Prod.fst ∨
       ∀ L : Bytes → State, (∀ a, a ≠ l.address → K a = L a) →
          submissionView K Pr = submissionView L Pr ∧ (eval K Pr).2 = (eval L Pr).2)
```

The data, decoder, oracle and submission program are arbitrary. The sole hypothesis `arm` is the existing terminal semantic event; it does not constrain the adversary. The oracle-agreement condition is in the conclusion. This is a model theorem, not a source refinement. Non-visibility applies to the label in the same-instance shown set, not to the salt in the submission view; neither independent uniformity conditioned on that view nor a probability bound follows. A query to this leaf address has its salt in the suffix, but the theorem does not show that the salt is unseen. The finite pre-sampling law of round 160 does not by itself supply that conditional view independence.

Items 1–3 remain done at model whole-visit level; item 4 is partial, item 5 is done at public replay level, item 6 is partial, item 7 is done for its current one-call premises, item 8 is partial, and items 9–10 are open. The distinct-seed collision needs a birthday charge. Round 107's kernel-memory failure was not rerun; round 108's outer-campaign characteristic equality is its replacement. A subsequent attempt to attach the derivation coordinate directly to the terminal witness reached the kernel memory limit; split the witness extraction and coordinate attachment into smaller lemmas before trying again, without raising limits.

Stopped at the structural terminal leaf witness: next retain its selected visit and saved event, attach the bounded derivation coordinate, then establish whether the salt is hidden from the actual submission view or account for exposure, before any adaptive probability claim. The focused X20 compile and axioms audit are in RR-SALT-ROUND124-RECEIPTS.json; earlier objects were reused. Landing check exits 0.

Status: target not yet established.
