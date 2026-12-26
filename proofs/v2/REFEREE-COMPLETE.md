# Referee report: fresh-wallet completeness (COMPLETE.md, complete/)

Verdict: ACCEPT-WITH-FIXES.

The retry-exhaustion bound and the prover-to-verifier acceptance theorem are both genuine compiled results on the V2-PIN-5 translations, and the numbers are arithmetically correct. The headline row nevertheless reads as stronger than the theorems support: one probabilistic cost (non-injectivity of the oracle on the honest query list) is not charged, the two halves of `v2_fresh_wallet_completeness` are not composed into one probability statement, the verifier is run against a recorded handler and not against the hash itself, one premise (`TransitionOK`) can be removed, and COMPLETE.md contradicts itself about whether item 2 is established. None of these invalidates a Lean proof; each changes what may be claimed.

Reviewed commit: `ac893034c1c` (source hashes of `RetryBound`, `FreshComplete`, `HonestAccept`, `CompleteV2` equal those in `complete/runs.tsv`; `pin_check5.sh` passed 38/38).

## 1. What is proved

`fresh_driver_noPublication_bound` is a statement about the oracle-parameterised translation `driver` of `prove_f5w24_with_master_seed` (pinned prover `6dd16b61`). Over a lazily sampled oracle on the finite key universe `freshTable` and a uniform master seed, the probability that `Retry5.isFailure (driver ...)` holds is at most `(897443/10^7)^8 + 8/2^70 + 620901/10^45 + 2^-211`. `fresh_driver_exhausted_bound` bounds `AttemptsExhausted` alone. `driver_eq_pinned_prover` links `driver` to the pinned function under `HostOracle`/`FastOracle`, which are hypotheses on `H` and rest on two opaque externs.

`honest_prover_attempt_verified` and `honest_prover_driver_verified` are about the translated verifier `verify_unobserved_with_slices` (`323ccaad`) and the translated prover. The acceptance conclusion is `verify_unobserved_with_slices (pureDispatch (recordedHandler z)) ... = ok (Ok ())` for `z = honestTrace H L i`, obtained through the biconditional `verify_iff_model_recorded_pure` and `ModelAccepted`.

`ModelAccepted` is not trivially true. It is the existential `WireAcceptance` (`OnlineV2.accepted`, `StopsMinimal`, `NodesOrd`) over a recorded log, and the same biconditional gives the converse direction, so a vacuous `ModelAccepted` would make the real verifier accept everything. The acceptance claim is therefore about the real translated verifier and the real translated prover, with two qualifications: the hash is supplied as a recorded handler (fix 3), and the prover is the oracle-parameterised `driver`, tied to the pinned function only in `driver_eq_pinned_prover`. `honest_prover_driver_verified_native` instantiates this correctly.

The overall statement is a completeness bound in the random-oracle model for one honest payment with a fresh wallet. It is not a soundness, privacy or campaign statement, and COMPLETE.md says so.

## 2. Premises

| Premise | Class | Comment |
|---|---|---|
| `pay.fingerprints = pinnedFingerprints` | metadata, statement-level | Holds for honestly built payments (`HonestInputPrecondition10.fingerprints` carries it). |
| `valid : ValidTrace` | witness, model | Existence is the honest-witness premise used throughout the privacy work. |
| `TransitionOK u.pub` | derivable | See below. |
| `hpub_ex` | derivable for the honest builder | Follows from `Builder.input a D ⟨logical (raw t), valid⟩ = ⟨Builder.pub a, t⟩` and `Bridge9.lean` when `u` is the honest input. |
| `hcols` | derivable for the honest builder | Column specification of `Client.build`; the same builder lemma family. |
| `HonestDeviceAllocations lo hi` | Rust-library row | `FreshInsert`, `Box27`, `Reserve` (262,144-byte limit) and two `SharedLoPoints.new` successes. `try_reserve_exact` is an opaque extern, so it cannot be proved from definitions; it is a named adopted-style row. |
| `VerifierAllocations` | Rust-library row | Reservations of 120, 64 and 60 elements; same status. |
| `CommonCaller pub_v o pay.data pay.envelope` | caller-side interface | Byte agreement, `StatementValid`, `StatementMatch`. |

Joint satisfiability: I did not find one witness covering all premises together. The pieces exist separately: `Satisfier10.lean` builds the honest builder inputs for `realPay`/`realArgs` (and keeps the allocation rows as hypotheses), and `funds11/NonVacuity.lean` proves `CommonCaller` for two concrete payments. A sketch of a joint witness: take `pay = realPay`, `u = Builder.input pay D valid`, `pub_v := (Builder.pub pay)` with `o := some slices` as in `funds11/NonVacuity.lean`, and discharge `hfp`, `hpub_ex`, `hcols`, `htrans` from the builder lemmas; the two allocation rows remain hypotheses, consistent but not provable. This sketch is not compiled. Fix 5 asks for it.

`TransitionOK` can be removed in the way CLIENTPROOF10 did, with one change to the statement. `Transition10.transitionOK_builder_pub` proves `TransitionOK (Builder.pub p)` for every `p : Wire.PublicPayment` from `p.valid`. In `CompleteV2`, `u : InputPair` is arbitrary and `hpub_ex` constrains only `encode_public_bytes`, which does not carry the transition metadata, so `TransitionOK u.pub` cannot be derived from the present premises. Replacing `(u : InputPair) (htrans) (hpub_ex) (hcols)` by `u := Builder.input pay D valid` (or the hypothesis `u.pub = Builder.pub pay`) removes `htrans`, `hpub_ex` and probably `hcols`, and keeps the theorem a statement about the honest wallet. This is a different theorem, not a weakened one: the quantifier over `u` becomes a definition.

## 3. Oracle non-injectivity is not charged

`honest_prover_driver_verified` and the second half of `v2_fresh_wallet_completeness` assume `Set.InjOn H {k | k ∈ honestKeys L i}` for each `H`. No theorem bounds the probability that this fails under the fresh oracle, and the headline probability statement does not mention it. The list `honestKeys L i` depends on `H` through `L`, so the argument is adaptive, but a lazy-sampling union bound applies. At most 1,631 distinct keys are queried (`honest_keys_length_bound`), giving at most `C(1631,2) = 1,329,265` pairs. Each pair collides with probability at most `1/|range|`. With `Digest = Fin 10 → M31`, the range is `(2^31 - 1)^10`, about `2^310`, so the added term is at most `2^-289.6`. If the intended oracle is a 256-bit digest the term is at most about `2^-235.6`. Either value is negligible next to `4.2078 × 10^-9`, but the headline should include it, because without it the combined event "publishes and the proof is accepted" has no stated probability. Recommended form: `P(no publication or verifier rejects) ≤ pFail + C(1631,2)/|range|`, proved by a pairwise union bound over the oracle lazy-sampling law (`hinj` fails only on a collision among the keys of the winning attempt).

## 4. Retry-bound arithmetic

I recomputed: `897443/10^7 = 0.0897443`; its eighth power is `4.2077991 × 10^-9`, below `42078/10^13`; adding `8/2^70 = 6.78 × 10^-21` and `620901/10^45 + 2^-211 = 6.2 × 10^-40` gives `4.20779912 × 10^-9`, still below `42078/10^13` and below `4208/10^12`; total about `2^-27.82`; the ratio to `33/10000` is about 784,258. These agree with the text and with the Lean statements. The dominant per-attempt term is the line-node rank miss `188190/(2^21 - 20) = 0.0897368`; the remaining `7.5 × 10^-6` is consistent with the trace-polynomial and extension-field terms. Four points need correction.

* The bound `rejectRate^8` multiplies eight conditional rejection rates; the Lean proof of independence across attempts is in `check12_exhaustion_bound` and I did not find a gap, but the text should say it is a product of per-attempt conditional bounds under the fresh oracle.
* The `8/2^70` term is a union bound over eight attempts of the non-retrying scan error, which is correct; the text calls the total "the same as 4.2078 × 10^-9", which is true only after rounding up.
* The coupling allowance `620901/10^45 + 2^-211` is the privacy distance of the real campaign from the model, imported from CLIENTPROOF10. Its use as a completeness-side additive term is acceptable only if it bounds the total variation distance for the event `isFailure (driver ...)`. The theorem states it as proved; the prose should say which total variation statement it instantiates.
* V1 comparison: `CpAlignFinalAdopted` bounds `P(outcome = exhausted) ≤ 33/10000` in a lazy model of the V1 prover, with allocation, entropy-failure and library rows as hypotheses. The V2 quantity comparable to it is `pExh`, `< 42078/10^13`. The V2 `pFail` bound is a slightly broader event (it adds scan errors), and it assumes the master seed is uniform, so it does not model `getrandom` failure, which V1 models through its `failure` input. The ratio 784,000 therefore compares different parameters, different random models and different failure inventories; it is not a like-for-like improvement factor and should be labelled as a ratio of two proved upper bounds.

## 5. Axioms (focused rerun)

I compiled a one-file `#print axioms` module importing `CompleteV2` against the existing clean-replay object directory for this branch (same source hashes), in its own `systemd-run --user --scope` with `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `lean -j1 -M7000`. Exit 0, wall 2.15 s, peak RSS 5,078,596 KiB, swap 0, no `sorryAx`. Results:

* `check12_cost_formula`, `check12_exhaustion_bound`, `check12_noPublication_bound`: `propext`, `Classical.choice`, `Quot.sound` only.
* `fresh_driver_noPublication_bound`, `fresh_driver_exhausted_bound`, `honest_prover_attempt_verified`, `honest_prover_driver_verified`, `v2_fresh_wallet_completeness`: the three logical axioms plus 16 opaque Aeneas externs (`TryReserveError`, `Array`/`Box`/`BoxArray`/`Pair`/`Slice` comparison, conversion and `Debug` instances, `Vec.into_boxed_slice`, `Vec.try_reserve_exact`, `BTreeSet`, `BTreeSet.insert`, `BTreeSet` default).
* `driver_eq_pinned_prover`, `honest_prover_driver_verified_native`: the same 16 plus `aspis_prover.host_hashv` and `speed_kernels.sha256_fast.sha256` (21 axioms in all with the logical three).

These agree with COMPLETE.md and with the `CompleteV2.log` of the original run. `complete/axioms.tsv` contains no rows for `honest_*` or `v2_fresh_wallet_completeness`, so the release evidence for item 2 exists only in a log on the host; see fix 6.

## Numbered fixes

1. Charge the oracle-collision cost. Add a theorem bounding `P(¬ InjOn H (honestKeys L i))` by `C(1631,2)/|range|` over the fresh oracle, and state the headline as a bound on "no accepted publication", not only on "no publication". Until then COMPLETE.md and the `CompleteV2` docstring must say the acceptance half is conditional on `hinj`.
2. Compose the two halves. State, as one probability inequality, that the driver publishes and the emitted bytes are accepted by the translated verifier with probability at least `1 - pFail - collision term`. At present part 3 is a universally quantified implication over `(H, s, i)` that does not mention the probability space of part 1.
3. State the verifier hash interface exactly. The acceptance conclusion uses `pureDispatch (recordedHandler z)`. Add a lemma, or an explicit sentence, that for the honest `H` the recorded handler agrees with the real hash dispatch on every query the verifier makes (the content of `CleanTrace Q z`), so that the claim is about the verifier running on the hash and not on a replayed log.
4. Remove `TransitionOK` by specialising `u` to the honest builder input (`u.pub = Builder.pub pay`) and using `transitionOK_builder_pub`; derive `hpub_ex` and `hcols` the same way if the builder lemmas apply. State the before and after.
5. Provide one compiled joint satisfier of all remaining premises for a concrete payment (builder input, `CommonCaller` from `funds11/NonVacuity.lean`, allocation rows as named hypotheses), as `Satisfier10.lean` does for the privacy theorem. Until then, satisfiability is a sketch.
6. Repair the evidence and prose. COMPLETE.md opens with "Item 2 is established" and later says item 2 is "not compiled", lists "missing obligations" and states that "no statement of item 2 is claimed"; the paragraph "Progress this session" is a change log. Rewrite section 2 to the final state, say "23 modules" (the table has 23 module rows, not 22), add `#print axioms` rows for every `CompleteV2`/`HonestAccept` theorem to `complete/axioms.tsv`, record the source revision in `runs.tsv` as the final commit, and reword the V1 comparison as in section 4. The `CompleteV2` docstring also says "zero `solana_hash` axioms": keep, but note the 16 externs and the two hash externs for the native statement.
7. Carry the scope sentences into the headline docstring: random-oracle model with uniform master seed, no entropy failure, one payment, allocation rows and `CommonCaller` as hypotheses. The coupling term must name the total variation statement it instantiates.

Target status: the security target is untouched by this row. Fixes 1 to 3 are required before the row may be recorded as "fresh-wallet publication and acceptance proved"; with fixes 4 to 7 the row is closed as a completeness result in the random-oracle model.
