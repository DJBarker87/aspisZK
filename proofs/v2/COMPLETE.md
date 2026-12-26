# Fresh-wallet completeness on V2-PIN-5 (parity row D11)

To bound the probability that a fresh wallet publishes a proof the verifier accepts, we need three results.

* Proved: the retry-exhaustion and non-publication bound for the translated prover (section 2).
* Proved: pointwise prover-to-verifier acceptance on the hash itself, and one composed probability inequality for "no accepted publication" (sections 3 and 4).
* Not proved: a numerical bound on two events that the composed inequality carries as exact terms, `HonestCollision` and `SeedRejected` (section 5). Until they are bounded, no total below 1 is established for the accepted-publication event.

Pin and replay. `bash docs/v2-128/pin_check5.sh .` passed 38 of 38 checks. The Lean work uses the V2-PIN-5 translations (`AspisV2/Funs.lean` 323ccaad, `AspisV2Prover/Funs.lean` 6dd16b61). `complete/` has 23 modules (22 from the first completeness work plus `ComposedComplete`), all recompiled in one clean replay in an empty object directory (exit 0 for each; the 22 earlier source hashes are unchanged), listed with exit status, wall time, peak RSS, swap and source hash in [complete/runs.tsv](complete/runs.tsv). Each module was compiled with `lean -j1 -M7000` in its own `systemd-run --user --scope` with `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, into a fresh object directory. `complete/cone_complete.py` builds the dependent cone.

## 1. Scope

The statements are about one payment from a fresh wallet, in the random-oracle model, with a uniform 32-byte master seed. The oracle is a table uniform on the finite key set `freshTable`; keys outside the table answer 0. There is no entropy failure (the seed is uniform; `getrandom` failure is not modelled). They are not soundness, privacy, campaign, double-spend or custody statements. Hypotheses that remain: `HonestDeviceAllocations lo hi` (the heap-allocation contracts, including the 262,144-byte reserve limit and two `SharedLoPoints.new` successes; `Vec.try_reserve_exact` is an opaque extern, so these cannot be proved from definitions), `VerifierAllocations` (reservations of 120, 64 and 60 elements), `CommonCaller pub_v o pay.data pay.envelope` (byte agreement, `StatementValid`, `StatementMatch`), `pay.fingerprints = pinnedFingerprints`, a valid trace `valid`, and, for an arbitrary prover input `u`, the three premises `TransitionOK u.pub`, `hpub_ex`, `hcols`.

## 2. Retry-exhaustion and non-publication bound

Source: [complete/RetryBound.lean](complete/RetryBound.lean) (symbolic) and [complete/FreshComplete.lean](complete/FreshComplete.lean) (transport to the translated prover).

* `check12_single_attempt_bounds`: the rejection rate of one attempt is below 897443 / 10^7; the scan error is at most 1 / 2^70.
* `check12_exhaustion_bound`: the probability that eight attempts all reject is a product of eight per-attempt conditional rejection bounds under the fresh oracle, below `(897443/10^7)^8 < 42078 / 10^13`.
* `check12_noPublication_bound`: no publication is at most `(897443/10^7)^8 + 8/2^70` (the second term is a union bound over eight attempts of the non-retrying scan error).
* `fresh_driver_noPublication_bound`: for `driver`, the oracle-parameterised translation of `prove_f5w24_with_master_seed`, the probability over the fresh table and uniform seed that `Retry5.isFailure` holds is at most `(897443/10^7)^8 + 8/2^70 + (620901/10^45 + 1/2^211)`. Exactly: the bound is below `42078 / 10^13` (about 4.2078 x 10^-9, 2^-27.8). Each rounding is stated in Lean as an inequality; the unrounded sum is about 4.20779912 x 10^-9.
* The coupling allowance `620901/10^45 + 1/2^211` is the privacy-side distance of the real campaign from the model (`Fifteen.wallet`, `Close`). It enters as the total-variation bound for the test `isNonPublished` applied to the first payment outcome of `freshFirstClient`, which is the test the theorem applies.
* `fresh_driver_exhausted_bound`: the probability of `.Err .AttemptsExhausted` is below `42078 / 10^13`.
* `driver_eq_pinned_prover`: `driver H ...` equals the pinned prover when `H` agrees with the host hash and fast SHA-256 oracles.

Dominant per-attempt term: the line-node rank miss `188190/(2^21 - 20) = 0.0897368`. Arithmetic rechecked by the referee: `0.0897443^8 = 4.2077991 x 10^-9`.

## 3. Acceptance on the hash

Source: [complete/CompleteV2.lean](complete/CompleteV2.lean), [complete/HonestAccept.lean](complete/HonestAccept.lean) and the honest-trace chain (`HonestTrace` ... `PhaseFinal`).

* `honest_keys_length_bound`: an honest attempt queries at most 1,631 distinct keys (at most 3 x 21 x 22 = 1,386 Merkle queries and at most 245 transcript queries).
* `honest_prover_attempt_verified` / `honest_prover_driver_verified`: for a live non-aborting attempt `i` and an oracle `H` injective on `honestKeys L i`, `driver` returns `(out, ranks, idx i)`, the bytes satisfy `TopIff.ModelAccepted` on `honestTrace H L i`, and `verify_unobserved_with_slices (pureDispatch (recordedHandler z))` returns `Ok ()`. `ModelAccepted` is the existential `WireAcceptance`; the biconditional `verify_iff_model_recorded_pure` gives the converse direction, so it is not vacuous.
* `recorded_agrees_with_hash` ([complete/ComposedComplete.lean](complete/ComposedComplete.lean), referee fix 3): if the verifier accepts under `recordedHandler z`, with `z` consistent and sound for `H`, then it accepts under `pureDispatch (oracle H)`, every query it makes is recorded in `z` with the value of `H`, and `recordedHandler z p = oracle H p` on every such query. The pointwise statement `driver_accepted_of_not_failure` therefore concludes acceptance by the translated verifier running on the hash `pureDispatch (oracle (block . H))`, not on a replayed log.

## 4. Composed probability statement (referee fixes 2 and 3)

`composed_noAcceptedPublication_le` ([complete/ComposedComplete.lean](complete/ComposedComplete.lean)). With `AcceptedPublication` the event that `driver` returns `.ok (.Ok (out, ranks, k))` and `verify_unobserved_with_slices (pureDispatch (oracle (block . H))) pub_v o (Vec.deref out) sv = ok (Ok ())`, over the fresh table and uniform seed (`coins U nMax`):

`Pr[not AcceptedPublication] <= (897443/10^7)^8 + 8/2^70 + (620901/10^45 + 1/2^211) + Pr[SeedRejected] + Pr[HonestCollision]`.

`HonestCollision` is: some attempt `i` has `H` not injective on `honestKeys L i`. `SeedRejected` is: some attempt has `ok i = false` in the honest coin bundle (an unusable expanded seed). The pointwise step `driver_accepted_of_not_failure` shows that outside `isFailure`, `SeedRejected` and `HonestCollision` the publication is accepted. `SeedRejected` is needed because the coupling relation `Matches` carries no information about the real driver in the model branch `failedSeed`; the prior text did not mention it. The union bound is `chance_le_three`.

## 5. What is not proved

* A numerical bound on `Pr[HonestCollision]`. The referee's estimate is `C(1631,2)/|range|` with `|range| = (2^31 - 1)^10` (about 2^-289.6), or about 2^-235.6 for a 256-bit digest; this estimate is not a Lean theorem. A proof needs an adaptive (lazy-sampling) birthday argument over the log of `fill`, which is causal in the answered digests, and a proof that every key an honest attempt asks lies in the table `freshTable`. The table is `Classical.choose` of a set covering all retry keys, so a union bound over the table itself is useless; and keys outside the table all answer 0, so the covering claim is needed for the statement to be true at all. The union over eight attempts also gives `8 x C(1631,2)` in place of `C(1631,2)`.
* A numerical bound on `Pr[SeedRejected]`; it needs the same uniformity argument on the keys that derive the expansion words.
* Removal of `TransitionOK`, `hpub_ex`, `hcols` (referee fix 4). `transitionOK_builder_pub` is in `clientproof10/Transition10.lean`, whose import cone (`ArithTerminal`, `ClientPublic`, the `ext10` externals) is not compiled in the cone of `complete/`, and no compiled objects for it exist on the build host. Specialising `u := Builder.input pay D valid` is a change of theorem (the quantifier over `u` becomes a definition), not a weakening; it has not been done.
* A joint satisfier compiled for the remaining premises (referee fix 5). The sketch is `Satisfier10.lean` for the builder inputs of `realPay`/`realArgs` and `funds11/NonVacuity.lean` for `CommonCaller`; it needs the same cone as fix 4, and the allocation rows stay hypotheses. Satisfiability of the premises together is therefore a sketch, not a compiled result.

## 6. Axioms

Per theorem in [complete/axioms.tsv](complete/axioms.tsv). `RetryBound` theorems use only `propext`, `Classical.choice`, `Quot.sound`. The `FreshComplete`, `CompleteV2` and `ComposedComplete` theorems (except `recorded_agrees_with_hash`) additionally depend on 16 opaque Aeneas externs for Rust standard-library functions (`TryReserveError`, `Array`/`Box`/`BoxArray`/`Pair`/`Slice` comparison, conversion and `Debug` instances, `Vec.into_boxed_slice`, `Vec.try_reserve_exact`, `BTreeSet`, `BTreeSet.insert`, `BTreeSet` default). `driver_eq_pinned_prover` and `honest_prover_driver_verified_native` add `aspis_prover.host_hashv` and `speed_kernels.sha256_fast.sha256`. The theorems stated with `pureDispatch` depend on no `solana_hash` axiom. No `sorryAx`. No axiom was added.

## 7. Comparison with V1

V1's `CpAlignFinalAdopted` bounds `P(outcome = exhausted) <= 33/10000` in a lazy model of the V1 prover, with allocation, entropy-failure and library rows as hypotheses. The V2 quantity of the same kind is `pExh < 42078 / 10^13`. The ratio of the two proved upper bounds is about 784,000. It compares two upper bounds on different parameters, different random models (V2 assumes a uniform master seed, so `getrandom` failure is not modelled, whereas V1 models it through its `failure` input) and different failure inventories (the V2 non-publication bound also includes scan errors). It is not a like-for-like improvement factor.

## Before and after

Before: the headline `v2_fresh_wallet_completeness` was two separate claims, a probability bound on `isFailure` and a universally quantified implication whose hypothesis `Set.InjOn` and whose verifier handler `recordedHandler` had no stated probability or hash meaning. After: one probability inequality (section 4) on the hash, with the two uncharged events named. `v2_fresh_wallet_completeness` is unchanged and still has the implication form; read it together with section 4.

## Reproduction and failures

Receipts: `complete/runs.tsv`; reproduce with `complete/cone_complete.py`. An earlier job, `HonestStops`, was killed at the 7000 MB Lean limit (7,168,576 KiB). It was not rerun unchanged: the kernel defeq checks that unfolded `replies`, `challenges` and `Online.stops` were replaced by generic lemmas (`scanState`, `challenge_word_eq`, `challenge_circle_eq`, `earliest_eq_min'_of_nonempty`, `earliest_excluded_iff`, `honest_unpack_eq`).
