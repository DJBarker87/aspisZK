# RR-SALT round 131

Proved the named salt-output collision bound in the installed uniform-value experiment and an alias-to-collision implication. The event is a new term for the RR-SALT end bound, `choose(24 n * 262144, 2) / 2^256`, conditional on distinct seeds; incorporating it into the END experiment and end bound remains open. Public-replay factorisation, A1–A3, the joint satisfier and the remaining probability bounds remain open. Out of scope: the real program; any bit figure.

Obligation note: these model results advance RR obligation 15 toward obligation 13; they are not source refinements or a composed probability bound.

`SaltOutputCollision D t H` (AspisRRSalt131Collision.lean:18) means that two distinct derivation addresses of the campaign receive equal answers under `H`. The compiled statements in namespace `AspisRR.RoundSalt131` are:

```lean
theorem derivation_inputs_distinct {n : Nat} (D : R3Data) (t : Fin (8*n) → NZ)
    (ht : Function.Injective t) : Function.Injective (derivAddress D t)

theorem installed_collision_iff {n : Nat} (D : R3Data) (t : Fin (8*n) → NZ)
    (ht : Function.Injective t) (v : Fin (Fintype.card (DerivIndex n)) → State)
    (H : Bytes → State) :
    SaltOutputCollision D t (complete (Round102.install (derivAddress D t) v emptyTable) H) ↔
      ¬ Function.Injective v

theorem installed_collision_mass {n : Nat} (D : R3Data) (t : Fin (8*n) → NZ)
    (ht : Function.Injective t) (H : Bytes → State) :
    mean (fun v : Fin (Fintype.card (DerivIndex n)) → State =>
      if SaltOutputCollision D t (complete (Round102.install (derivAddress D t) v emptyTable) H)
      then (1 : ℚ) else 0) ≤
      ((Fintype.card (DerivIndex n)).choose 2 : ℚ) / (2 : ℚ)^256

theorem leaf_alias_collision {n : Nat} (D : R3Data) (t : Fin (8*n) → NZ)
    (H : Bytes → State) (i j : Fin (Fintype.card (DerivIndex n))) (hij : i ≠ j)
    (f g : Nat) (pay pay' : Nat → Bytes) (sal sal' : Nat → State) (u v : Nat)
    (hi : sal u = H (derivAddress D t i))
    (hj : sal' v = H (derivAddress D t j))
    (halias : famAddr f pay sal u = famAddr g pay' sal' v) :
    ¬ Function.Injective t ∨ SaltOutputCollision D t H

theorem derivation_count (n : Nat) : Fintype.card (DerivIndex n) = 24*n*262144
```

The first three statements are at AspisRRSalt131Collision.lean:24,29,52; the last two are at AspisRRSalt131Alias.lean:12,25. Distinct seeds are the named seed-collision complement, already charged by round 2. Address distinctness uses the existing address-format injection. The mass theorem uses the existing uniform-vector birthday theorem, and holds for every background oracle. Round 17's `genR3_event_presampling` gives the lazy END law for observation events; transporting this particular oracle-wide event into a suitable extended END observation remains to be proved. Thus the displayed theorem is not yet an unconditional END-event mass theorem. The leaf implication requires the displayed distinct coordinates and equality of each salt to its derivation answer; the latter identification for actual stage leaves is still an obligation, not a restriction on the adversary.

With `M = 24 n * 262144`, the new charge in units of `2^-100` is `M(M-1)/2^157`. At `n = 1` it is approximately `2.16667084305 × 10^-34` units; at `n = 2^20` it is approximately `2.38228016415 × 10^-22` units. These are arithmetic evaluations of the conditional installed bound, not an established final security bound.

The c88da9f6fbd `leaf_salt_seed` search was repeated: reads at `state_only_entropy.rs:700,724,747,807` are the derivations classified in the prior lead ruling; construction, moves and tests are at lines 106–116, 295–402, 461–648 and 2416–3906. This does not establish source-to-model correspondence.

Stopped after the installed collision bound and the conditional alias bridge. The next step is to prove the extended lazy-oracle event law and stage-coordinate identification, then public-replay factorisation and its swap invariance, A1, a joint D0, A2 and A3. The identification of the pinned prover with an `R3Data` satisfying the real squeeze frame and public-replay factorisation, and any further structural premises including payW if reached, remains an OPEN instance obligation. Items 1–3 remain done at model whole-visit level; item 4 partial, item 5 done at public replay level, item 6 partial, item 7 done only for its earlier one-call premises, item 8 partial, and items 9–10 open. Round 107's memory failure was not rerun. Focused compile receipts are in RR-SALT-ROUND131-RECEIPTS.json. Landing check exits 0.

Status: target not yet established.
