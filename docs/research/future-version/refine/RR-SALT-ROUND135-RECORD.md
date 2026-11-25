# RR-SALT round 135

Proved the replacement-leaf alias implication for the swapped oracle, and its collision-free corollary. A1 for the honest stage, equality of the two oracle laws, public replay, D0, A2, A3 and the composed RR end bound remain open. Out of scope: the real program; any bit figure.

Obligation note: this model result advances RR obligation 15 toward obligation 13; it is not a source refinement or a composed security bound.

`AspisRRSalt135Alias.lean:14`, `replacement_alias_collision`, says for `i ≠ j`, if each of two leaf salts is the answer at its own derivation address under `H ∘ Equiv.swap a b`, an equality between their `famAddr` inputs implies `¬ Function.Injective t ∨ SaltOutputCollision D t (H ∘ Equiv.swap a b)`. `AspisRRSalt135Alias.lean:27`, `replacement_ne_other_leaf`, negates that equality given injective seeds and absence of the swapped-world salt-output collision. The axioms audits are in the source. The complete statements follow. The salt at `i` is the swapped-world answer; there is no condition on its value. The two answer-identification premises must still be instantiated for the actual coupled stage, including the replacement. The result does not establish that the coupled oracle has the lazy-oracle law, nor that the stage outputs and log agree. It places no condition on adversary submissions or queries.

```lean
theorem replacement_alias_collision {n : Nat} (D : R3Data)
    (t : Fin (8*n) → NZ) (H : Bytes → State) (a b : Bytes)
    (i j : Fin (Fintype.card (DerivIndex n))) (hij : i ≠ j)
    (f g : Nat) (pay pay' : Nat → Bytes) (sal sal' : Nat → State) (u v : Nat)
    (hi : sal u = (H ∘ Equiv.swap a b) (derivAddress D t i))
    (hj : sal' v = (H ∘ Equiv.swap a b) (derivAddress D t j))
    (halias : famAddr f pay sal u = famAddr g pay' sal' v) :
    ¬ Function.Injective t ∨ RoundSalt131.SaltOutputCollision D t (H ∘ Equiv.swap a b) :=

theorem replacement_ne_other_leaf {n : Nat} (D : R3Data)
    (t : Fin (8*n) → NZ) (H : Bytes → State) (a b : Bytes)
    (ht : Function.Injective t)
    (hc : ¬ RoundSalt131.SaltOutputCollision D t (H ∘ Equiv.swap a b))
    (i j : Fin (Fintype.card (DerivIndex n))) (hij : i ≠ j)
    (f g : Nat) (pay pay' : Nat → Bytes) (sal sal' : Nat → State) (u v : Nat)
    (hi : sal u = (H ∘ Equiv.swap a b) (derivAddress D t i))
    (hj : sal' v = (H ∘ Equiv.swap a b) (derivAddress D t j)) :
    famAddr f pay sal u ≠ famAddr g pay' sal' v := by
```

For the requested two-world exclusion, the intended union bound is twice the round 133 combined bound, once the swapped-world law is proved. In units of 2^-100 the two individual charges, including that factor, are approximately 6.2e-46 and 4.4e-34 at n = 1, and 7.8e-34 and 4.8e-22 at n = 2^20, for seed and salt-output collisions respectively. This factor-two probability step is not proved here and these terms are not yet attached to `RR_end_R3`.

The focused compile and axioms audit are recorded in `RR-SALT-ROUND135-RECEIPTS.json`; no limit was raised. Next, identify the replacement and the remaining actual stage leaves with the corresponding swapped-world derivation answers, combine the alias result with structural separation and the tree recursion, then prove log/output transport for A1. Public-replay factorisation, the jointly satisfying model instance D0, A2, A3, and the lazy-oracle and end-bound composition follow. Identifying the pinned prover data with an instance satisfying those structural premises remains an open instance obligation. Item status otherwise remains as in round 134. Landing check exits 0.

Status: target not yet established.
