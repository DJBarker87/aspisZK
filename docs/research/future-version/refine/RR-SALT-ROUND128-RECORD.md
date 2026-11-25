# RR-SALT round 128: swap and recursive tree values

Proved the swapped leaf-answer identity and propagation of equal leaf answers to every nodeC tree value when swapped addresses do not alias internal node addresses. The actual honest-stage simulation, one-call and campaign couplings, lazy-oracle law, salt-guess bound, attachment of the seed-collision charge, RR_end_R3 and size table remain open. Out of scope: the real program; any bit figure.

Obligation note: these model lemmas advance RR obligation 15 toward obligation 13. They are not source refinements or probability bounds.

`AspisRR.RoundSalt128.swap_leaf_answer` (AspisRRSalt128Tree.lean:15):

```lean
theorem swap_leaf_answer (H : Bytes → State) (a b : Bytes) :
    (H ∘ Equiv.swap a b) b = H a
```

It has no hypotheses. It transfers the old answer at `a` to `b` under the swapped oracle.

`AspisRR.RoundSalt128.swap_tree_values` (AspisRRSalt128Tree.lean:21):

```lean
theorem swap_tree_values (H : Bytes → State) (a b : Bytes)
    (leaf leaf' : Nat → Leaf)
    (leaf_answers : ∀ i, (H ∘ Equiv.swap a b) (leaf' i).address = H (leaf i).address)
    (node_unaffected : ∀ n i,
      nodeC (value nodeC leaf H n (2*i)) (value nodeC leaf H n (2*i+1)) ≠ a ∧
      nodeC (value nodeC leaf H n (2*i)) (value nodeC leaf H n (2*i+1)) ≠ b) :
    ∀ n i, value nodeC leaf' (H ∘ Equiv.swap a b) n i = value nodeC leaf H n i
```

The explicit `leaf_answers` and `node_unaffected` hypotheses are intermediate structural conditions, not proved properties of the installed stage. They do not constrain an adversary's submissions or queries. The lemma propagates equal leaf hashes to all recursive values, including the root. It does not prove leaf correspondence, log renaming, opened outputs, the real stage, or a bound on alias cases. The hypotheses are not shown on the one-call game. The next proof must establish the stage-specific leaf correspondence and address alias handling before composing the result with round 127's submission lemma. No counterexample to the full requested stage statement is claimed here.

At c88da9f6fbd, the seed-reference search identifies the four production derivation readers in `state_only_entropy.rs:683-701`, `:706-725`, `:730-748`, and `:775-807`. They hash the same domain, binding, nonce, tag, index and seed form; the selected attempt binding differs, and `v6_onefold_prover.rs:949-961` selects Pool V1 or spend by fingerprint. Under the lead ruling these readers are salt derivations, not exposures. Different bindings give different oracle addresses; coincident outputs are accounted for by the oracle-collision charge. The remaining references concern storage, sampling, reservation and tests. Round 2's existing `nz_attempt_seeds_not_injective` gives `4*n*(8*n-1)/(2^256-1)`; it has not been attached to the endpoint.

Items 1–3 remain done at model whole-visit level; item 4 is partial, item 5 is done at public replay level, item 6 is partial, item 7 is done for its current one-call premises, item 8 is partial, and items 9–10 remain open. Round 107's memory failure was not rerun. The round 128 compile and axiom audit are in RR-SALT-ROUND128-RECEIPTS.json. Landing check exits 0.

Status: target not yet established.
