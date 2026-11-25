# RR-SALT round 130

Cross-stage leaf aliases force a salt-output collision, but their inclusion in an already charged event is unproved; a possible separate union bound for at most M = 24 n · 262144 independently sampled salts is choose(M, 2)/2^256, conditional on distinct derivation inputs and the required sampling law, and is not proved or added here. Proved the real squeeze-frame separations and the alias-to-equal-salts implication. Public-replay factorisation, the joint satisfier, A1–A3, the probability bounds and the size table remain open. Out of scope: the real program; any bit figure.

Obligation note: these model lemmas advance RR obligation 15 toward obligation 13; they are not source refinements or a composed probability bound.

`ChalSeparatedReal D` (AspisRRSalt130Separation.lean:15) says `∀ m k x y, ∃ s : State, D.chal m k x y = bytes s ++ [1]`. The pinned squeeze grammar has 32 state bytes followed by 01: `crates/aspis-core/src/transcript.rs:243,381–385` at c88da9f6fbd. This is a structural premise on honest data, not on the adversary. The actual state function and its identification with `D.chal` are not proved.

The compiled statements, all in namespace `AspisRR.RoundSalt130`, are:

```lean
theorem challenge_ne_leaf (D : R3Data) (hc : ChalSeparatedReal D)
    (m k : Nat) (x y : State) (l : Leaf) : D.chal m k x y ≠ l.address

theorem challenge_ne_deriv (D : R3Data) (hc : ChalSeparatedReal D)
    {n : Nat} (seeds : Fin (8*n) → NZ)
    (i : Fin (Fintype.card (DerivIndex n))) (m k : Nat) (x y : State) :
    D.chal m k x y ≠ derivAddress D seeds i

theorem realChallengeData_shape (D : R3Data) : ChalSeparatedReal (realChallengeData D)

theorem leaf_alias_salts (f g : Nat) (pay pay' : Nat → Bytes)
    (sal sal' : Nat → State) (u v : Nat)
    (equal : famAddr f pay sal u = famAddr g pay' sal' v) : sal u = sal' v
```

The separation theorems are at lines 18 and 24, and the model construction at lines 35–40. Their only substantive hypothesis is the displayed frame property. The 33-byte squeeze frame is shorter than a leaf, which includes a tag and a 32-byte salt, and than the 138-byte salt-derivation frame. `realChallengeData` is a model instance of the squeeze shape for any other data, not the requested joint satisfier. Identifying the pinned prover with an `R3Data` satisfying all necessary premises remains an OPEN instance obligation: the actual squeeze frame, public-replay factorisation, and any further structural conditions needed for coupling must be discharged, including payW if reached by the swap.

The alias theorem is in AspisRRSalt130Alias.lean:10. It has only the displayed equality hypothesis and applies across families, stages and calls. It proves equality of the salt values, not distinctness of derivation inputs, an oracle collision event, or its mass. Round 2's `nz_attempt_seeds_not_injective` bounds repeated seeds by `4n(8n-1)/(2^256-1)`; distinct seeds do not prevent two random-oracle outputs from colliding. Round 13's `nonInj_mass` concerns within-stage duplicates. Coverage of cross-stage or cross-call aliases by existing charged events has not been established. The tentative larger union bound above is neither a proved result nor a claim that an additional charge is necessary.

The c88da9f6fbd seed-reader classification from round 129 was checked again: the spend, profile-21, profile-22 and Pool V1 readers in `state_only_entropy.rs:683–807` derive salts; seed construction, moves and test reads are at lines 106–116, 295–402, 461–648 and 2416–3906. The prior lead ruling classifies these as derivations, not exposures. This is not source-to-model correspondence.

Stopped after S1 and the salt consequence of an alias in S3. S2, the charged-event inclusion, A1, the required joint D0, A2, A3, lazy-oracle transport, B, C transport, D and size table are not established. Items 1–3 remain done at model whole-visit level; item 4 is partial, item 5 is done at public replay level, item 6 partial, item 7 done only for its earlier one-call premises, item 8 partial, and items 9–10 open. Round 107's memory failure was not rerun. Focused compile receipts are in RR-SALT-ROUND130-RECEIPTS.json. Landing check exits 0.

Status: target not yet established.
