# RR-SALT round 4: an exhausted call publishes nothing; the published use of the three salt families; the touch arm against the lazy oracle

Status: target not yet established. Redirect resistance of observed proofs: not established.

## What was proved, what stays open

Proved (seven new modules, all compiled in the X20 environment, axioms `propext`, `Classical.choice`, `Quot.sound` only; no earlier file changed):

1. Item 1. `genR2` (`AspisRRSalt4Code`): the real run in which a call whose eight attempts are all rejected publishes nothing. The sampler is round 3's `sampleR`, unchanged: an exhausted call still reads the three families of all eight attempts (its oracle reads are kept). The published code is `callCodeR2`: it publishes exactly when the attempt at which the sampler stopped is accepted; otherwise it returns the record of an empty run with reply `none`, reading nothing, and the game appends `none` to the replies. The structural premises of the consumer (provider, law, source budget, classification) are re-proved for the dispatching code by generic dispatch lemmas. The round 3 results that mention the published code are re-proved for it, by a congruence argument and generic statements rather than by cloning the run (list below).
2. Item 2. The pinned code quoted by file and line (below). All three families are published (22 queried positions each), so the alternative "a family never leaves the honest run" does not apply. The published use of each family is modelled at the level of oracle addresses (`AspisRRSalt4Consumers`): published salt addresses are real addresses of the accepted attempt, end in its seed, are at most `3 * 22`; the salt of every family is the oracle answer at the stopping attempt; locality of the accepted attempt and of the published salts.
3. Item 3, first piece. `lazy_touch_arm2` (`AspisRRSalt4LazyMass`): the real touch arm of `genR2` against the lazily sampled oracle, `mean_t Round154.mass (genR2 ...) (TouchObs ...) <= 8 K / (2^256 - 1)`. Counterexample to the transport as worded: `census_gap` (`AspisRRSalt4Census`): no relabelling of the oracle maps `genR2` to the model's `genN`.

Open: the N-call END for `genR2` is not assembled. The transport of the Outside sampler arm beyond the adversary arm before call `m0`, NodeHit, salt collision, LFe, ALe and FreshKS to `genR2` is not done; no exact multiplier other than the touch arm's `8` is derived here. The value-level use of families 0xf1 and 0x72 and the tree-building queries of rejected attempts are not modelled (see "What this does not establish").

## Obligation note

This advances RR obligation 15 (transport from the real per-attempt salt derivation to the model): the exhausted-call rule of the pinned prover is now in the model of the real run, the published use of the three families is located, and the touch arm is lifted from a fixed oracle to the lazy oracle for the real run. It does not advance obligations 13 and 14. The closure of obligation 15 is not claimed.

## Statements

Module `AspisRRSalt4Code` (namespace `AspisRR.RoundSalt4`; uses `AspisRR.RoundSalt3`).
* `acceptedAt` (42), `exhaustedR` (50): attempt `k` is accepted from the table; the call is exhausted when the attempt at which the loop stopped (`accIdx`) is rejected. `exhausted_iff` (93): `exhaustedR P acc tape h` holds iff every one of the eight attempts is rejected.
* `noPubCode` (115), `noPub_reply` (118): the record of an empty run with reply `none`, the record the model already uses for a non-source input. `callCodeR2` (128) is `disp (exhaustedR P acc tape) noPubCode (callCodeR P acc tape)`, with `callCodeR2_pub` (132: not exhausted, the code is `callCodeR`), `callCodeR2_nopub` (137), `callR2_eval_nopub` (142), `callR2_reply_nopub` (147: reply `none`), `callR2_reply_pub` (152: reply is the round 163 proof input).
* `exhaustedR_congr` (161), `callCodeR2_congr` (168): the code of call `m` reads the tape only at `m`; from `callCodeR_congr` and the decision's dependence on `tape m` only.
* `provider_disp` (181), `budget_disp` (192), `replays_disp` (207), `law_of_rep` (235), `classified_disp` (257): dispatch lemmas, stated for arbitrary codes `c2`, `c1` and a decision that depends on the history only. `provider_noPub` (290), `budget_noPub` (297), `classified_noPub` (301), `replays_noPub` (217), `replays_callCodeR` (221): the premises for the two branches. `callR2_provider` (322), `callR2_sourceBudget` (326), `callR2_classified` (330), `callR2_law` (334): the four structural premises for `callCodeR2`, with `callRunsR2` (318).
* `genR2` (342), `genR2_ask_first` (348). `sampler_count_gen` (355): the sampler census for ANY published code; `sampler_count_R2` (391): `n * 786433 <=` sampler-origin entries `<= n * 6291457` for `genR2`'s game.

Round 3 results: unchanged because they do not mention the code: `readList_eval`, `loopR_eval`, `sampleR_eval`, the length bounds, `sampleR_public`, `sampleR_congr`, `accIdx_coherent`, `accIdx_hxR`, `saltsR_stop`, `tapeOf` and its lemmas, round 2's `nz_*`, `adaptive_seed_guess`. Changed and re-proved for `genR2`: `callR_provider`, `callR_law`, `callR_sourceBudget`, `callR_classified` as `callR2_*`; `callR_eval` as `callR2_reply_pub` and `callR2_eval_nopub`; `callCodeR_congr` as `callCodeR2_congr`; `genR_ask_first` as `genR2_ask_first`; `sampler_count_R` as `sampler_count_R2` (by `sampler_count_gen`); `view_prefix`, `viewR_congr`, `viewR_update`, `genR_view_prefix` as the code-generic `view_prefixG`, `viewG_congr`, `viewG_update`, `genG_view_prefix`; `real_touch_arm` as `real_touch_armG` and `real_touch_arm2`.

Module `AspisRRSalt4View`. `stepCG` (30), `cG` (36), `hnG` (42), `viewG` (48): the view before call `m` of the game with an arbitrary code family `cc`. `game_call_stepG` (73), `view_prefixG` (118), `viewG_congr` (161), `viewG_update` (199), `genG_view_prefix` (212). The hypothesis `hcc` of `viewG_congr` and `viewG_update` is the congruence property of the code (`eval H (cc tape seed fixedPublic hx)` unchanged when the tape changes away from coordinate `hx.replies.length`); it is proved for `cc := callCodeR2 P acc` by `callCodeR2_congr`, not assumed.

Module `AspisRRSalt4Touch`. `view_inv_G` (32), `real_touch_armG` (46), `real_touch_arm2` (116): for every oracle `H`, campaign `C`, call `m0 < n` and count `K` with `(advEntries (viewG (callCodeR2 P acc) ...)).length <= K` for every seed vector, the mass over the `8 n` independent uniform non-zero seeds of "some adversary-origin entry before call `m0` is a real address of call `m0` (any attempt, family, leaf)" is at most `8 K / (2^256 - 1)`.

Module `AspisRRSalt4Lazy`. `isAddrR` (38), `TouchObs` (46): on the observation alone, an adversary-origin entry at position `j` is a real address of call `m0` and no earlier sampler-origin entry is. `viewG_len` (52), `stepPR_head` (72), `stepPR_len_pos` (82), `call_parts` (90), `viewG_call_ge` (111), `hit_here` (120), `view_hit_prefix` (134): the run's log is the view, then the sampler segment of call `m`, then a remainder; likewise the origin list. `touch_of_decomp` (182), `touch_obs_view` (221): a touch of the observation is a touch of the view (the first read of the sampler segment of call `m0` is a real address of call `m0`, so an adversary hit with no earlier sampler hit lies strictly before that segment).

Module `AspisRRSalt4LazyMass`. `lazy_touch_arm2` (30): for the same `C`, `D`, `m0 < n`, `K`, with the budget `(advEntries (viewG (callCodeR2 P acc) P acc (tapeOf t) H 0 C initial m0)).length <= K` for every complete oracle `H` and seed vector `t`,
`mean_t Round154.mass (genR2 P acc (tapeOf t) C D) (TouchObs P m0 (tapeOf t m0)) <= 8 K / (2^256 - 1)`.
It is `real_touch_arm2` lifted by round 195's `lazyMean_family_bound` and `touch_obs_view`. The multiplier `8` is the number of attempts of call `m0`; there is no family factor. The count `K` does not restrict what the adversary queries or submits.

Module `AspisRRSalt4Consumers`. `pubIdx` (54), `pubIdx_lt` (57), `openedAddr` (63), `publishedAddrs` (68), `publishedAddrs_length` (72: `3 * 22`), `mem_attemptInputs` (79), `published_mem` (87), `published_suffix` (95), `published_isAddrR` (104), `saltsF` (114), `saltsF_zero` (119: family 0 is what the model's code consumes), `table_at_stop` (124), `saltsF_stop` (148: the salt of any family and leaf is the oracle answer at the real address of the stopping attempt), `exhausted_stop` (158: the code's exhaustion decision is "the stopping attempt is rejected"), `saltsF_locality` (178: two histories that agree, as table answers, on all addresses of attempts up to the accepted one accept the same attempt and publish the same salts of every family).

Module `AspisRRSalt4Census`. `census_gap` (34): for `n >= 1` and every campaign, tape and oracle, the sampler-origin count of the model's `genN` game, `n * 262145`, is strictly less than that of `genR2`'s game.

## Item 2: the pinned consumers of the three families (5ab5e512c1f)

Files at the pinned commit, line numbers as there.
* Derivation of the two commitment families: `crates/aspis-r1-cost-probe/src/prover.rs` 321: `derive_private_salts(&reserved, context, hash, merkle::C1_TAG)` and `... C2_TAG`; the tags are 0x71 and 0xf1 (`crates/aspis-core/src/r0/merkle.rs` 15-16); `derive_private_salts` 411-422 (one salt per fibre, `FIBRE_COUNT = 1 << 18`, `crates/aspis-core/src/r0/mod.rs` 34), each salt from `derive_pool_v1_leaf_salt_with_digest` (`crates/aspis-prover/src/state_only_entropy.rs` 791-806, hash of the attempt binding, the mask nonce, the tag and the leaf index; the seed enters through the private attempt binding) via `derive_private_salt_step` (prover.rs 1057-1061).
* Use as leaf-hash salts: `Backend::c1`, `Backend::c2` (prover.rs 11-29) hand the salts to `Commitment::new_salted`; `host_commitment.rs` 107-116, 150-152 and `salted_leaves` 390-397 compute the leaf `private_leaf_hash_with_digest(hash, tag, bytes, salts.get(u))` (`crates/aspis-core/src/state_only_private_merkle.rs` 40-47).
* Publication of the salts of the two commitment trees: `append_query_openings` (prover.rs 587-603) appends, for each of the 22 queried fibre indices `u`, `cc1.opening_salt(u)` and `cc2.opening_salt(u)` (594-595; `host_commitment.rs` 182-187), the salt at leaf index `u` of each tree. Families 0x71 and 0xf1 are therefore published, at 22 positions each.
* Folded family 0x72: `derive_private_salts(reserved, context, hash, 0x72)` (prover.rs 456); `folded_leaves` (571-585) hashes leaf `u` with salt `u` (581); the tree root enters the transcript payload (459-462); `append_query_openings` appends `folded_salts.get(u.get()/4)` (598): the salt at leaf index `u / 4` of the folded tree, for each of the 22 queried `u`. Family 0x72 is published, at 22 positions.
* Only the accepted attempt is published: `retry_attempt` (prover.rs 949-967) continues on `Error::Rejected` (965) and returns `Error::AttemptsExhausted` at `k >= ATTEMPT_CAP` (959; `ATTEMPT_CAP = 8`, 695); the publication layer (`RealR1_publication.rs` 38-47, 51-70, 72-93) accepts only `1 <= attempts <= 8`.
* Rejection occurs after the trees are built: the folded tree is built at prover.rs 456-459 and the queries are drawn at 465 (`query_error`, 407, and `trace_guard`), `guard4::check` at 466, and `public_check` at 468-472 (725-728), each returning `Error::Rejected` through 390, 400, 407 or 725-728.

Model of the published use (what is and is not modelled):
* The model's published code has one tree with two openings and consumes family 0 (`saltsR`, round 3). `saltsF_zero` shows `saltsF` at family 0 is that consumer. The value-level use of families 0xf1 and 0x72 (the leaf hashes and node hashes of the C2 and folded trees, and the 22 openings of each of the three trees) is NOT modelled; the model has one tree and two openings.
* At the level of addresses the published use of each family is modelled: `publishedAddrs` lists, for 22 queried indices, the `3 * 22` addresses whose answers are published (`pubIdx` is `u` for families 0 and 1, `u / 4` for family 2). Each is a read of the accepted attempt's sampler segment (`published_mem`), each ends in the attempt's seed (`published_suffix`), so a query of the adversary at any published address of any family is a seed guess, covered by `lazy_touch_arm2` (its event ranges over every attempt, family and leaf) with no family factor.
* The tree-building oracle queries that a rejected attempt makes before its rejection (leaf hashes and node hashes of the three trees) are NOT in `genR` or `genR2`: the sampler segment of an attempt contains only its salt reads. This is an open modelling obligation; its effect on the events is not assessed here.

## Item 3: where it stops

* Proved: the touch arm of `genR2` against the lazily sampled oracle, with multiplier `8` (attempts) and no family factor (`lazy_touch_arm2`); the seed-collision term of round 2, `nz_attempt_seeds_not_injective`: mass of a non-injective seed vector `<= 4 n (8 n - 1) / (2^256 - 1)`.
* Counterexample to the statement as worded (`census_gap`): the transport "from `genR2` to the model's `genN` by oracle relabelling" is false as worded. A relabelling of addresses preserves log length and origin list; `genN`'s game has exactly `n * 262145` sampler-origin entries and `genR2`'s at least `n * 786433`. Corrected form: the first-danger argument of rounds 193 to 196 is carried out on `genR2` itself (pre-sample the oracle at the real addresses of the `8 n` seeds, bound the events on `genR2`'s own log), with multipliers read off the real address structure; this is not done here.
* Not done: Outside (sampler arm after call `m0`, honest entries of earlier calls, verifier), NodeHit, salt collision (`C(A, 2) / 2^256` over `A = 786432 * 8 n` distinct real addresses, not derived), LFe, ALe, FreshKS, and the N-call END for `genR2`. No term is claimed for them.

## What this does not establish

* A bit figure, or the closure of obligation 15. The real program is out of scope.
* The touch arm is for adversary-origin entries before the sampler segment of call `m0` only; entries after it, honest entries of earlier calls and the terminal verifier are not covered. The count `K` is a budget on the number of adversary entries of the view (every oracle, every seed vector), not a restriction on which queries or submissions the adversary makes.
* The decision `acc` is an arbitrary function of the answers an attempt read; the tape law (independent uniform non-zero seeds, round 2) is not part of the program.
* The three-family and 22-opening value-level structure and the rejected attempts' tree queries are not modelled (above).

## Hypotheses

`hcc` of the generic view and touch statements (proved for `callCodeR2`); the count budget `K`; `m0 < n`; `1 <= n` in `census_gap`. No other premise, no axiom, no `sorry`, no `native_decide`, no structure field carrying a conclusion.

## Proof hygiene and compile notes

Earlier attempts ran changed sources and are not receipts: `AspisRRSalt4Code` a1, a2 (the classification nesting, an `idxFrom` lemma, an implicit argument of the round 163 replay lemma); `AspisRRSalt4View` a1 to a3 (renaming leftovers); `AspisRRSalt4Touch` a1, a2 (a name clash with `Round196.tapeOf`, a missing import); `AspisRRSalt4Lazy` a1 to a10 (see below); `AspisRRSalt4LazyMass` a1, a2; `AspisRRSalt4Consumers` a1 compiled a source whose comment text was then corrected (line numbers), so a2 is the receipt. In `AspisRRSalt4Lazy`, `view_hit_prefix` failed with a kernel memory error and then a recursion-depth error before the final source; the failure was in the equality case of the call step (unifying the call index `m` with `k` inside the large game term, and `simp` on the view of a call); it was removed by stating `call_parts`, `viewG_call_ge` and `hit_here` as separate lemmas and rewriting the index before the final step. Scratch probes that isolated the failing branch were not committed.

## Landing check

`review_landing.py HEAD origin/future-version` run after the commit; exit status recorded in the handoff and the commit that follows it.

## Receipts

`RR-SALT-ROUND4-RECEIPTS.json`; path-list file `RR-SALT-ROUND4-LEAN-PATH.txt`, sha256 ed26a619999cd14988f5847723380cab81b258998d696011289855ff4cad51e2. Source revision of the compiled tree: a5f37da9ceb0229e35cf053c042c1684194adefd. Cap per compile: MemoryHigh 6 GiB, MemoryMax 8 GiB, no swap.

| module | source sha256 | attempt | exit | wall | peak RSS (KiB) | swap |
|---|---|---|---|---|---|---|
| AspisRRSalt4Code | 68b423ce2e81b96361cb1ffe0472ae2701c8ef587f1e34fa45c7f4574be7dd50 | rr-salt-s4-code-a3 | 0 | 0:02.51 | 4746768 | 0 |
| AspisRRSalt4View | a355b0ea8d76f732623810dcf47eea265f1f882550c861485579a77191a9ca33 | rr-salt-s4-view-a4 | 0 | 0:16.08 | 6458160 | 0 |
| AspisRRSalt4Touch | 1f401dd8d170d7758b1af853ebbfcfe8d413192d45eb32f032a3f8990be4cf24 | rr-salt-s4-touch-a3 | 0 | 0:03.28 | 4723748 | 0 |
| AspisRRSalt4Lazy | 2b333318a0aeec673caa9c6100a00529162717efebef3bf291da3bb15508628c | rr-salt-s4-lazy-a11 | 0 | 0:05.18 | 4742128 | 0 |
| AspisRRSalt4LazyMass | f028fb5d72862afcbdda8e53b5611028ad41eecb2a479d4b5aa899f4ba85c234 | rr-salt-s4-mass-a3 | 0 | 0:04.21 | 4730568 | 0 |
| AspisRRSalt4Consumers | 5dad4d330273ccaec1f40ad6a2b3d57af49bc4647f015f93b050605b364ee3a8 | rr-salt-s4-cons-a2 | 0 | 0:03.58 | 4734968 | 0 |
| AspisRRSalt4Census | ae90e4bca8d336e84cc6e9eaec294284fed30e187fae69df2e284edc39fc3b6a | rr-salt-s4-census-a1 | 0 | 0:04.09 | 4729408 | 0 |

The full source hashes and the `#print axioms` output of every top theorem are in the receipts file.
