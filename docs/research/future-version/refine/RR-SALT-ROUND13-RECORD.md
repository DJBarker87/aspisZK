# RR-SALT round 13: the salt law along one call of genR3, the masses of the two salt events, and one call's NodeHit averaged over its derivation answers

Status: target not yet established. Redirect resistance of observed proofs: not established.

Pin of record for the wallet and client source: 881b95545d0 (no source is read or changed in this round).

## What was proved, what stays open

Three new modules, X20 environment, every `#print axioms` is `propext`, `Classical.choice`, `Quot.sound` or a subset; no axiom, no `sorry`, no `native_decide`, no raised limit. No earlier file is edited; earlier objects are reused by reference.

Proved (call level, over the salts of one call):

* The salt law of the leaf-cache chain. For every cache log `vl` with at most `n` entries, every offset `s0`, state `y` with `y.s = s0` and every number of stages `k`, the mean over `k` independent uniform salt vectors (each in `Fin 2^18 → State`) of round 12's chain of `SaltHit` along the sampled chain of one call is at most `Bk n k = sum_{j<k} (n + j * 2^19 + 1) * 2^18 / 2^256` (`chain_mass`). The cache grows inside the call: every stage appends at most one stage-program read and the `2^19 - 1` entries of its tree log, so the count is `n + j * 2^19 + 1` at stage `j`, not `n`. Cross-stage coincidences (a stage salt equal to the suffix of an earlier stage's leaf address) are inside this count.
* Event (ii). The mean over `24` independent uniform salt vectors of the sum over the `24` stages of the indicator that the stage's `2^18` salts are not pairwise distinct is at most `24 * C(2^18, 2) / 2^256` (`nonInj_mass`).
* One call's NodeHit with no open residual chain. For every background history `h0`, tape with pairwise distinct derivation addresses, cache log `vl` with at most `q` entries and node tag other than `0x10`, the mean over the salt matrix `ω` of the mass that some tree stage of the call, run on `h0` with its derivation answers replaced by `ω`, is non-fresh, is at most `nodeTotal q + Bk q 24 + 24 * C(2^18, 2) / 2^256 + 24 * PalT / 2^256` (`R3_call_nodehit_mean`). The stopping attempt is handled by padding: the `3 * nAttempts <= 24` stages are bounded by the padded chain of 24 stages (`ChainL_mono`, `stages_le`).

Open:

* Item 1, the staged-oracle bridge for `genR3` at the level of the experiment, is NOT delivered. `R3_call_nodehit_mean` holds for a background history and a cache log that are fixed while the call's derivation answers are averaged. That the real experiment's history and cache log before the call do not depend on those answers, apart from the seed-collision and first-read events, is not proved for `genR3`. Two parts of it are named:
  (a) the real cache log contains the call's own sampler reads, whose values are the salts, so `vl` is not independent of `ω` in its values. The chain depends on `vl` only through the set of 32-byte suffixes of its keys (the indicator reads suffixes; the stage-program answer enters only the payload prefix of addresses). This invariance (`ChainL` equal for two logs with the same suffix set) is argued, not compiled. It is the first lemma needed to apply the call-level bound to the real cache log.
  (b) the view-independence for `genR3`, the analogue of round 9's `Wref_congr` / `touch_to_ref` and round 193's `seed_independent_view` for the run with value-level payload words: the prefix before the call is a function of the other calls' coordinates until a derivation or leaf address of the call is queried. Not compiled; rounds 193 to 199 and 9 give the route, and the seed-touch term is `genR2_touch_free`'s.
* Item 3 (the campaign chain for `genR3` and the sum over `n` calls) is not reached. The sums below are per-call terms added over `n` calls with round 11's cache growth, not a campaign theorem.

Corrected form of item 2 as worded. "At most (cache size) * (number of stage salts) / |salt carrier|" is replaced by the compiled `Bk q 24`, because the cache of a call grows by up to `2^19` entries per stage; with `n` the cache size at the start of the call the first stage matches the brief's form. "C(stage salts, 2) / |salt carrier|" is read with stage salts `= 2^18` per stage, summed over the `24` stages. No counterexample was needed.

## Statements

* `chain_mass` (`AspisRRSalt13Chain.lean`:298): `mean (fun ω : Fin k → Om1 => ChainL D m (salS s0 ω) k y vl) ≤ Bk n k` for `y.s = s0`, `vl.length ≤ n`. Proof by induction on `k`: split the first coordinate (`mean_fin_succ`), fix the first stage's address (`ChainL_congr`, `mean_samples_rw`), move the average over the remaining coordinates through the stage program and the cells (`lazyMean_mean`, `mean_comm`), apply the hypothesis at the next stage, and bound the first stage by `one_stage` (`AspisRRSalt13Chain.lean`:170, a union bound over `|keys| * 2^18` pairs, each `1/2^256` by `uniform_seed_guess`).
* `LeafS_eq_ChainL`, `addrC_eq_addrS` (`AspisRRSalt13Chain.lean`:108, 83): round 12's `LeafS` and `addrC` are `ChainL` and `addrS` at the salts `stSal D tape h m` of the history.
* `nonInj_mass` (`AspisRRSalt13Law.lean`:138), from `nonInj_stage` (104) and round 10's `vf_not_inj`.
* `DerivInj`, `derivInj_of_seeds` (`AspisRRSalt13Call.lean`:35, 38): the `24 * 2^18` derivation addresses of a call are distinct as soon as the attempt seeds `tape m 0 .. tape m 7` are pairwise distinct. The failure is the seed-collision event of rounds 7 and 196, charged there, not here.
* `ovTable`, `hOv`, `stSal_ov` (55, 70, 100): the history with its table overridden at the derivation addresses by `ω` has exactly the salts `ω` at the first `24` stages.
* `R3_call_nodehit_mean` (`AspisRRSalt13Call.lean`:154): as stated above. It composes round 12's `R3_call_nodehit_salt` pointwise with `chain_mass` and `nonInj_mass`.

## Terms in units of 2^-100

Per-call terms added over `n` calls with `q_m = Q + (m - 1) * 18,874,353 + 6,291,457` (round 11's cache growth, the same `q_m` as round 12's table); exact rational arithmetic, scratch script not committed. Honest reads are charged at no more than their own cache entry; nothing is charged at `capMax`. The node and alias columns reproduce round 12's table.

| n | Q | node | leaf-cache (`Bk q 24`) | salt-collision | alias cell | sum |
|---|---|---|---|---|---|---|
| 1 | 1 | 8.5e-34 | 8.5e-34 | 9.0e-36 | 3.6e-35 | 1.7e-33 |
| 1 | 2^40 | 7.6e-29 | 7.6e-29 | 9.0e-36 | 3.6e-35 | 1.5e-28 |
| 1000 | 1 | 6.5e-28 | 6.5e-28 | 9.0e-33 | 3.6e-32 | 1.3e-27 |
| 1000 | 2^40 | 7.6e-26 | 7.6e-26 | 9.0e-33 | 3.6e-32 | 1.5e-25 |

Every entry is a multiple of 2^-100 far below 1. These are the terms of the per-call bound; they do not include the experiment-level terms (the seed-collision term, the touch term, `Outside`, the campaign-level cell alias and `FreshKS`), which are not part of this round. No bit figure is derived.

## Hypotheses

`chain_mass`, `one_stage`, `nonInj_mass`: none beyond the length bound `vl.length ≤ n`. `R3_call_nodehit_mean`: the node tag differs from `0x10`; `DerivInj D tape h0.replies.length` (distinct derivation addresses, derivable from distinct seeds by `derivInj_of_seeds`); `vl.length ≤ q`. The cache log `vl` and the background history `h0` are fixed while `ω` is averaged: this is a property of the theorem's quantifiers, and its transfer to the real experiment is the open bridge above. Nothing restricts what the adversary submits or queries.

## Obligation note

Advances RR obligation 13 (NodeHit: the probability half of one call is now closed relative to a cache log and background history that do not depend on the call's own derivation answers; the leaf-cache and salt-collision residuals of round 12 have bounds) and RR obligation 15 (the salt law of `genR3` against the lazy cache at call level). Closes none of obligations 13, 14, 15: the experiment-level independence and the campaign chain remain.

## Compiles

Search path: `RR-SALT-ROUND13-LEAN-PATH.txt` (sha256 ed26a619999cd14988f5847723380cab81b258998d696011289855ff4cad51e2, the round 12 environment, unchanged). Source revision of the compiled tree: a513a035e13 plus the new files. Cap per compile: MemoryHigh 6 GiB, MemoryMax 8 GiB, no swap. Receipts: `RR-SALT-ROUND13-RECEIPTS.json`. Each module has one check compile and one emit compile of the identical source, against the objects of the earlier modules by reference; no earlier object was recompiled. Development compiles that failed (type errors, one heartbeat timeout from unfolding `TT3` inside the induction, fixed by making `TT3` irreducible in the module) are not evidence; their replacements are the sources below.

| module | source sha256 | attempt | exit | wall | peak RSS (KiB) | swap |
|---|---|---|---|---|---|---|
| AspisRRSalt13Chain (check) | b813e224e09271559847bf34b46a5c86923ea4d43ab9346a3e4707360f791117 | rr-salt-s13-c1-d16 | 0 | 0:03.25 | 4817960 | 0 |
| AspisRRSalt13Chain (emit) | b813e224e09271559847bf34b46a5c86923ea4d43ab9346a3e4707360f791117 | rr-salt-s13-c1-e1 | 0 | 0:03.23 | 4825148 | 0 |
| AspisRRSalt13Law (check) | 146df2812ffab007fe8bc28375c964131f42181dc61472a8203195bdce2cf3b8 | rr-salt-s13-l1-d4 | 0 | 0:18.47 | 4838396 | 0 |
| AspisRRSalt13Law (emit) | 146df2812ffab007fe8bc28375c964131f42181dc61472a8203195bdce2cf3b8 | rr-salt-s13-l1-e1 | 0 | 0:28.89 | 4835120 | 0 |
| AspisRRSalt13Call (check) | f969356b1859aeb14f4a919744032409252b3296214276ec22a2283c189f67b2 | rr-salt-s13-k1-d7 | 0 | 0:05.78 | 4796332 | 0 |
| AspisRRSalt13Call (emit) | f969356b1859aeb14f4a919744032409252b3296214276ec22a2283c189f67b2 | rr-salt-s13-k1-e1 | 0 | 0:04.95 | 4817656 | 0 |

`#print axioms` (check compiles): `salS_head`: propext, Quot.sound. `ChainL_congr`, `one_stage`, `chain_mass`, `ChainL_mono`, `nonInj_mass`, `derivInj_of_seeds`, `stSal_ov`, `R3_call_nodehit_mean`: propext, Classical.choice, Quot.sound.

## Landing check

`review_landing.py HEAD origin/future-version`: landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
