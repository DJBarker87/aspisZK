# RR-SALT round 129

Proved a sufficient domain-byte challenge separation condition and a case split for unchanged inputs under an address swap. The public-replay factorisation, a joint satisfier, honest-stage coupling A1, one-call and campaign couplings A2–A3, lazy-oracle law, B, C, D and size table remain open. Out of scope: the real program; any bit figure.

Obligation note: these model lemmas advance RR obligation 15 toward obligation 13. They are not source refinements or probability bounds.

`AspisRR.RoundSalt129.ChalSeparated` (AspisRRSalt129Separation.lean:15) requires `∀ m k x y, (D.chal m k x y).head? = some 17`. It is a structural condition on honest data, not on submissions or queries. The two theorems are:

```lean
theorem challenge_ne_leaf (D : R3Data) (hc : ChalSeparated D)
    (m k : Nat) (x y : State) (l : Leaf) : D.chal m k x y ≠ l.address

theorem challenge_ne_deriv (D : R3Data) (hc : ChalSeparated D)
    {n : Nat} (seeds : Fin (8*n) → NZ)
    (i : Fin (Fintype.card (DerivIndex n))) (m k : Nat) (x y : State) :
    D.chal m k x y ≠ derivAddress D seeds i
```

The only hypothesis is the named domain-byte condition, justified by the disjoint first bytes of model leaves and derivation frames. No seed distinctness is needed. `taggedData_separated` at line 41 proves `ChalSeparated (taggedData D)` for every `D`; its challenge is `[17] ++ bytes x ++ bytes y`. This is a model construction and is not a joint satisfier: its other fields remain arbitrary. It is not an identification of the pinned challenge encoding. The existing pinned squeeze grammar in AspisRRObligationS3Fixed.lean:13–18 uses a 32-byte state followed by `01`, so the leading-byte condition has not been shown for that grammar. A length-based condition may be needed for the actual instance.

`AspisRR.RoundSalt129.unchanged_leaf_swap_cases` (AspisRRSalt129Alias.lean:13) has no hypotheses:

```lean
theorem unchanged_leaf_swap_cases (H : Bytes → State) (a b x : Bytes) :
    (H ∘ Equiv.swap a b) x = H x ∨
      ((x = a ∨ x = b) ∧ H a ≠ H b)
```

`AspisRR.RoundSalt129.old_alias_changes` (line 33) states:

```lean
theorem old_alias_changes (H : Bytes → State) (a b : Bytes)
    (different : H a ≠ H b) : (H ∘ Equiv.swap a b) a ≠ H a
```

The hypothesis `different` makes the swap effect explicit; it is not an adversary restriction. These lemmas are generic input-level facts, not the stage correspondence or a proof that the alias branch is charged. The leaf address omits position (LeafInstance.lean:16–27); the next proof must connect equal leaf inputs at distinct coordinates to the already charged oracle-collision event, accounting for all affected stages, or otherwise handle them. The equal-address case cannot simply be ignored.

The c88da9f6fbd source inspection found profile-21, profile-22, spend and Pool V1 derivation readers in state_only_entropy.rs:683–807; each hashes the seed in a salt-derivation frame, with the Pool wrapper calling its digest variant. They are classified as derivations under the lead ruling, not seed exposures. Seed construction, moves and test reads appear at lines 106–116, 295–402, 461–648 and 2416–3906. This classification does not prove source-to-model correspondence.

Round 128's challenge-alias and round 127's arbitrary-callback counterexamples remain valid. The required joint model instance D0 is not constructed. Identifying the pinned prover's code with an R3Data satisfying the necessary premises is an OPEN instance obligation: it must meet challenge separation in the actual frame shape and the public-replay factorisation, together with any additional structural conditions established as necessary. The payW interface must also be addressed if the swap reaches it.

Items 1–3 remain done at model whole-visit level; item 4 is partial, item 5 is done at public replay level, item 6 is partial, item 7 is done for its prior one-call premises but not the new premises, item 8 is partial, and items 9–10 remain open. Round 107's memory failure was not rerun. The first round-129 launch exited before Lean because the source was outside the lane's source directory; after correcting its location, focused compilations succeeded. Receipts are in RR-SALT-ROUND129-RECEIPTS.json; the existing RR-SALT-ROUND1-LEAN-PATH.txt is the path-list file. Landing check exits 0.

Status: target not yet established.
