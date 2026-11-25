# RR-SALT round 138

Proved a model acceptance factorisation and equality of stopping indices and attempt counts under it. Stage and history pairing, `honest_stage_swap`, the doubled bound, public replay, D0, A2, A3 and the composed bound remain open. Out of scope: the real program; any bit figure.

Obligation note: these model lemmas advance RR obligation 15 toward obligation 13; they are not a source refinement or a composed security theorem.

## Pinned-source retry fact finding

At pin `c88da9f6fbd`, the explicit first-good gate is passed schedules, not leaf salts. `crates/aspis-prover/src/state_only_spend.rs:1018-1025` contains:

```rust
|schedules| {
    let evaluation = evaluate_spend_candidate_schedules_host(schedules)
        .map_err(|_| SpendGoodSelectionError)?;
    Ok(evaluation.selected_selector.map(usize::from))
},
) {
    Ok(candidate) => Ok(SpendAttemptBuild::Candidate(candidate)),
    Err(StateOnlySpendBuildError::NoGoodQuerySchedule) => Ok(SpendAttemptBuild::Retry),
```

The loop at `state_only_good_spend.rs:554-562` uses `SpendAttemptBuild::Retry => continue` and accepts a candidate when `decide(&candidate)` is true. The latter callback reads `candidate.pow_valid` (`state_only_spend.rs:1028`); this accumulates transcript grinding checks at lines 714-717, 818-821 and 861-862. Schedule evaluation checks query coordinates and rank predicates (`state_only_good_spend.rs:219-255, 278-285, 315-322`).

Salts enter the first tree (`state_only_spend.rs:582-598`):

```rust
scratch.c1_salts = derive_salts(
    &reserved,
    context,
    hash,
    CIRCLE_C1_LAYER0_TAG,
    scratch.c1_leaves.len(),
)?;
let c1_tree = build_state_only_private_merkle_tree(
    hash,
    17,
    CIRCLE_C1_LAYER0_TAG,
    SPEND_C1_VALUE_WIDTH,
    &scratch.c1_values,
    &scratch.c1_salts,
)?;
let c1_root = c1_tree.root();
absorb_round_root(&mut transcript, 0, &c1_root);
```

Later salted roots are likewise absorbed at lines 839-849; candidate schedules are derived from the resulting prefix at lines 869-884. The salt derivation at `state_only_entropy.rs:740-748` is:

```rust
let attempt_binding = spend_private_attempt_binding(hash, &self.precommit_binding, context);
Ok(hash(&[
    LEAF_SALT_DOMAIN,
    &attempt_binding,
    &self.mask_nonce,
    &[tree_tag],
    &leaf_index.to_le_bytes(),
    self.leaf_salt_seed.as_ref(),
]))
```

Thus the explicit retry and acceptance gate reads no leaf salt or salt-only non-oracle function directly; its schedule and proof-of-work inputs can depend on salts through oracle computations. This is a source inspection, not a formal noninterference proof. It does not justify declaring the production decision independent of the salt or of the oracle. The seed readers classified in round 137 remain derivations, not seed exposures.

## Model result and limitation

`AspisRRSalt3Run.lean:99-101` passes only salt-derivation answers to `acc`. There is no schedule or other non-derivation component in that argument. `AspisRRSalt138Acc.lean:15-19` projects the argument to `Unit` and defines `AccSaltFree D` as factorisation through that projection. It permits dependence on call index `m` and attempt index `k` only. It is a premise on honest-code data, not the adversary.

Full statements:

```lean
theorem acc_salt_free (D : R3Data) (h : AccSaltFree D)
    (m k : Nat) (a b : List State) : D.acc m k a = D.acc m k b

theorem accIdx_salt_free (D : R3Data) (h : AccSaltFree D)
    (m : Nat) (s s' : CallSeeds) (x y : History) :
    accIdx D.P D.acc m s x = accIdx D.P D.acc m s' y

theorem nAttempts_salt_free (D : R3Data) (h : AccSaltFree D)
    (t t' : RTape) (x y : History) (hl : x.replies.length = y.replies.length) :
    nAttempts D t x = nAttempts D t' y
```

These are at `AspisRRSalt138Acc.lean:21,27,35`. They prove equality of the selected index and count for any pair of histories with the same call index; they do not prove equality of the execution histories or stage outputs. The hypotheses are `AccSaltFree` and, for the last theorem, equal reply counts; neither constrains adversarial submissions or queries. The receipt records the focused compile and axioms audits.

A model instance D0 satisfying `ChalSeparatedReal`, public-replay factorisation and `AccSaltFree` has not been constructed. Identifying the pinned prover with data satisfying these premises remains an open instance obligation. In particular, the current model's unit projection cannot represent a gate that reads the transcript-derived schedule. This mismatch must be resolved or justified by a source-to-model argument; the factorisation alone is not that argument.

The attempt count equality is only the first step toward pairing the actual stages and histories. The full `honest_stage_swap` statement has not been written or submitted, so no residual Lean goals for it are available. No Y2 bound or doubled figures are proved here. The next deliverable is the stage/history pairing and full A1 statement, with the production gate mismatch kept visible.

Landing check exits 0.

Status: target not yet established.
