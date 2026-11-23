# RR-SALT round 15: view independence for genR3, one call's NodeHit inside the genR3 experiment, the campaign sum

Status: target not yet established. Redirect resistance of observed proofs: not established.

Pin of record for the wallet and client source: 881b95545d0 (no source is read or changed in this round).

## What was proved, what stays open

Five new modules, X20 environment, every `#print axioms` is `propext`, `Classical.choice`, `Quot.sound`; no axiom, no `sorry`, no `native_decide`, no raised limit. No earlier file is edited; earlier objects are reused by reference.

Proved:

* Item 1 (delivered). For the pair (sampler `sampleR D.P D.acc tape`, code `callCodeR3 D tape`) of `genR3`: the log of `genR3` is the view before call `m`, then the sampler log of call `m`, then the log of the code of call `m` run on the history `hxS .. (histBC ..)`, then the later blocks and the verifier tail (`genR3_log_split`). The cache log before the first tree stage is therefore `view ++ sampler log` (`cacheLogR3`). Its key suffixes lie in the list `kfullR3` = (view keys) ++ (one derivation address per attempt `k < 8`) ++ (the tail key `[]`), which does not depend on the answers at call `m`'s derivation addresses (`cacheLog_sufSub`, `kfull_length`); the cache length is at most view length + 6,291,457 (`cacheLog_length`). Resampling the answers at the derivation addresses of call `m` (the oracle `ovO`, any salt matrix) leaves the view before call `m` and the history at call `m` unchanged, provided the view contains no derivation address of call `m` (`viewR3_ov`; the event `NoTouch`). The view is a function of the tape coordinates below `m` only (`viewR3_congr`, `viewR3_update`).
* Item 2 (delivered in the stated form, with `NoTouch`, global address injectivity and a view-length count as explicit conditions). `R3_experiment_call_nodehit`: for a complete oracle `H` whose view before call `m` has at most `Qv` entries and no derivation address of call `m`, the mean over the salt matrix `omega` placed at the derivation addresses of the NodeHit quantity of call `m` of `genR3` (`NodeHitCall`, computed from the run under the overridden oracle: its view, history, cache log and stage salts) is at most round 13's per-call bound at the cache size `Qv + 6,291,457`.
* Item 3 (delivered). `campaign_nodehit_mean`: with the derivation answers of all `n` calls pre-sampled (`ovAll`), the mean over all matrices of the sum over calls `m < n` of `NodeHitCall` restricted to the event `NoTouch_m` is at most the sum of the per-call bounds. The sizes of the terms at `n = 1` and `n = 1000`, `Q = 1` and `Q = 2^40` are proved in closed form (`AspisRRSalt15Num`), in units of `2^-100`, with every term far below 1.
* Satisfiability: the hypotheses of items 2 and 3 are jointly satisfiable on the one-call campaign (`sat_call_nodehit`, `sat_campaign`); global address injectivity follows from pairwise distinct attempt seeds across all calls (`derivAll_inj_of_seeds`).

Open (named, not delivered here):

* The mean of the experiment over a lazily sampled oracle outside the derivation addresses (the campaign-level lazy chain for `genR3`). The statements above hold for every fixed oracle `H` outside the derivation addresses, with the derivation answers averaged; combining them into one mean over `H` needs `1[NoTouch fails]` charged for `genR3` and a measure on `H`.
* TouchLab for `genR3` itself. The touch terms in the table are those of `genR2_touch_free` (round 10) for the shape `shapeR3`, which carries the premise `WOK` (payload table independent of the oracle) that `genR3` does not satisfy. For `genR3` only the adversary-origin arm of the seed touch is instantiated (`genR3_touch_arm`, round 4's `real_touch_armG` at `callCodeR3 D`, in the view function `viewG`); the arm for entries of earlier calls and the identity `canonG = canonS` that would carry it to `viewS` are not proved.
* The per-call view growth `18,874,353` (`6,291,457` sampler entries and `12,582,896` code entries) is an arithmetic count of the structure of `callCodeR3`; a formal length theorem for the code log is not in this round.
* No bit figure is derived.

## Corrected forms

* The brief words the cache size of item 2 as "the view-length budget plus 8 derivation reads". The bound `nodeTotal q` and `Bk q 24` count log entries, and the sampler segment has up to `8 * 786,432 + 1 = 6,291,457` entries; so `q = Qv + 6,291,457`. The number 8 enters only the KEY SUFFIX list `kfullR3` (8 attempt seeds and the tail key, `Qv + 9` keys), which is what round 14's chain depends on. No counterexample was needed: nothing requested was false as worded.
* Round 14's table charged the touch term at the cache size `q_m` ("over-counts it"). The view budget is `Q + m * 18,874,353` without the sampler's own `6,291,457` entries; the table below uses it. This lowers the touch column (for `n = 1`, `Q = 1`: `6.89e-41` against `4.33e-34`).
* `R3_experiment_call_nodehit` carries the condition `NoTouch` for call `m`: for a fixed oracle whose view contains a derivation address of call `m`, the view depends on the answers there and the override changes it. `NoTouch` is an event of the view, not a restriction on what the adversary queries; its complement is charged by the touch arms and the seed collision term.

## Statements

`AspisRRSalt15View.lean`:

* `canonS_consistent` (49): every log entry of the blocks before call `m` is an oracle answer.
* `histBC` (88), `histBC_replies` (97): the history at the start of call `m` (before its sampler) along the blocks of any (sampler, code) pair under an oracle `K`; its length is `m` when the campaign reaches call `m`.
* `canonS_split` (116): the blocks split as (blocks before call `m`) ++ (call `m`'s block, with sampler log `eval K (smp m 0)`, code log `cS .. m (histBC ..)`) :: post.
* `histBC_oracle` (153): two oracles that agree on every entry of the view before call `m` give the same `histBC`.
* `genR3_log_split` (199): `(run H (genR3 D tape C dec)).1` = view ++ sampler log of call `m` ++ log of `callCodeR3 D tape 0 fixedPublic (hxS .. (histBC ..))` ++ post blocks ++ verifier tail, for `m < n`.
* `ovO` (230), `ovO_at` (235): the oracle `K` overridden at the `24 * 2^18` derivation addresses of call `m` by `omega`; `ovO_at` needs `DerivInj`.
* `NoTouch` (250); `viewR3_ov` (255): if `NoTouch D tape m (viewS .. H C m).1` then `viewS .. (ovO D tape m H omega) C m = viewS .. H C m` and `histBC .. (ovO ..) m 0 C initial = histBC .. H m 0 C initial`, for every `omega`.
* `viewR3_congr` (278), `viewR3_update` (288): the view is invariant under tapes that agree below `m`, in particular under `Function.update tape m s`.
* `cacheLogR3` (299), `samplerKeysR3` (305), `kfullR3` (310), `loopLog_key` (315), `cacheLog_sufSub` (346), `cacheLog_length` (366), `kfull_length` (375): the cache log `view ++ sampler log`, its key-suffix containment in `kfullR3` under ANY oracle, its length at most view length + `8 * 786,432 + 1`, and `|kfullR3| = view length + 9`.

`AspisRRSalt15Call.lean`:

* `R3_call_nodehit_mean_hist` (53): round 14's `R3_call_nodehit_mean_sub` with `hOv` replaced by an arbitrary family of histories `hf` with `(hf omega).replies.length = m` and `stSal (hf omega) m s = salS 0 omega s` for `s < 3 * nAttempts (hf omega)`. Before/after: round 14 assumed `DerivInj` and ran on `hOv h0 omega`; the new theorem assumes the stage-salt equality only on the stages the call runs (compared by `ChainL_congr`, then extended to 24 stages by `ChainL_mono`), and has no `DerivInj` premise. Conclusion unchanged.
* `hxR3` (118), `NodeHitCall` (126): the history at the start of the code of call `m` under `K` and the NodeHit quantity of that call: `lazyHT D.tag TT3 emptyT 1 (midC D ..) (addrC D tape hx ..) updC (3 * nAttempts D tape hx) <0,0,0,[]> (cacheWrites (cacheLogR3 D tape C K m) emptyT) (fun _ _ => 0)` with `hx = hxR3 D tape C K m` (the arguments of `lazy_callCodeR3`).
* `hxR3_replies` (133), `nAttempts_real` (148) (`= stopIdx + 1`), `salt3_real` (177), `stSal_real` (209), `hsal_real` (246): under an oracle whose answers at the derivation addresses are `omega`, the stage salts of the call below `3 * nAttempts` are `omega`.
* `R3_experiment_call_nodehit` (263): for `m < n`, `D.tag ≠ 16`, `DerivInj D tape m`, view length at most `Qv` on `H`, `NoTouch` on the view of `H`:
  `mean_omega NodeHitCall D tape C (ovO D tape m H omega) m ≤ nodeTotal (Qv + 6291457) + (Bk (Qv + 6291457) 24 + 24 * (C(262144,2) / 2^256) + 24 * (PalT / 2^256))`.

`AspisRRSalt15Camp.lean`:

* `nhCall` (47): round 13's per-call bound as a function of the cache size; `nhCall_nonneg`.
* `derivAll` (64), `ovAll` (68), `ovExc` (74): the derivation addresses of all calls; the oracle overridden at all of them by `t : Fin n -> Fin 24 -> Om1`; the same except at call `m`.
* `ovAll_eq` (122): under injectivity of `derivAll`, `ovAll D tape K t = ovO D tape m (ovExc D tape m K t) (t m)`; `ovExc_update` (145): `ovExc` does not read `t m`.
* `noTouch_ov_iff` (156): `NoTouch` of the view of `ovO H' s` holds iff it holds for `H'`.
* `NHtot` (184); `campaign_nodehit_mean` (190): for `hg : Injective (derivAll D tape)`, `D.tag ≠ 16`, `Qv : Fin n -> Nat` and the count hypothesis "the view before call `m` has at most `Qv m` entries on every oracle",
  `mean_t NHtot D tape C H t ≤ sum_{m : Fin n} nhCall (Qv m + 6291457)`,
  where `NHtot` is the sum over `m` of `NodeHitCall` under `ovAll D tape H t`, restricted to the event that the view before call `m` has no derivation address of call `m`. The proof splits coordinate `m` of `t` with round 193's `mean_split_coord` and applies `R3_experiment_call_nodehit` to the background `ovExc m H t`.

`AspisRRSalt15Num.lean`:

* `Bk_closed` (46), `nhCall_lin` (56), `sum_nhCall` (63), `nodeSum_eq` (108), `touchSum_eq` (119): closed forms; `nhCall q` is affine in `q` with slope `12,582,888 / 2^256`.
* `totalBound n Q = nodeSum n Q + touchSum n Q + collSum n` (106), with `nodeSum` the sum of `nhCall (Q + m * grow + 6291457)`, `touchSum` the sum of `8 v / (2^256 - 1) + 6,291,456 v / 2^256` at `v = Q + m * grow`, `collSum n = C(8n,2)/(2^256 - 1) + C(6,291,456 n, 2)/2^256`, `grow = 18,874,353`. `totalBound` is arithmetic: the NodeHit part is a bound for `genR3`, the touch and collision parts are the terms of `genR2_touch_free` for the shape `shapeR3`; the numerals do not compose the two experiments.
* `num_nodeSum_*`, `num_touchSum_*`, `num_collSum_*`, `num_totalBound_*` (146 to 198): `2^100 * term <= c` at the four points, each with an explicit rational `c`.

`AspisRRSalt15Sat.lean`: `C1`, `view_C1` (the view before call 0 is empty), `derivAll_inj_one`, `derivAll_inj_of_seeds` (global injectivity from pairwise distinct seeds across calls), `sat_call_nodehit`, `sat_campaign`, `genR3_touch_arm`.

## Terms in units of 2^-100

Exact rational arithmetic (scratch script, not committed) of the closed forms above, for the sum over `m < n` of the per-call terms at the cache sizes `q_m = Q + m * 18,874,353 + 6,291,457` and view budgets `Q + m * 18,874,353`. Columns: node, leaf-cache (`Bk q 24`), salt collision, alias (the four terms of `nhCall`); touch (seed guess plus leaf guess of `genR2_touch_free`, per call); seed collision `C(8n,2)/(2^256 - 1)` and salt-vector collision `C(6,291,456 n, 2)/2^256`, each once; NodeHit total (first four columns); total (all). Honest reads are charged only at their own entry in the cache, never at capMax.

| n | Q | node | leaf-cache | salt-collision | alias | touch | seed collision | salt-vector collision | NodeHit sum | total |
|---|---|---|---|---|---|---|---|---|---|---|
| 1 | 1 | 8.49e-34 | 8.49e-34 | 9.03e-36 | 3.61e-35 | 6.89e-41 | 3.07e-46 | 2.17e-34 | 1.74e-33 | 1.96e-33 |
| 1 | 2^40 | 7.57e-29 | 7.57e-29 | 9.03e-36 | 3.61e-35 | 7.57e-29 | 3.07e-46 | 2.17e-34 | 1.51e-28 | 2.27e-28 |
| 1000 | 1 | 6.5e-28 | 6.5e-28 | 9.03e-33 | 3.61e-32 | 6.49e-28 | 3.5e-40 | 2.17e-28 | 1.3e-27 | 2.17e-27 |
| 1000 | 2^40 | 7.64e-26 | 7.64e-26 | 9.03e-33 | 3.61e-32 | 7.64e-26 | 3.5e-40 | 2.17e-28 | 1.53e-25 | 2.29e-25 |

Compiled bounds (`2^100 * term <= c`): NodeHit sum `1.8e-33`, `1.6e-28`, `1.4e-27`, `1.6e-25`; touch `6.9e-41`, `7.6e-29`, `6.5e-28`, `7.7e-26`; collisions `2.2e-34` (n = 1), `2.2e-28` (n = 1000); total `2e-33`, `2.3e-28`, `2.2e-27`, `2.3e-25` (the exact rationals are in the statements). Every entry is far below 1 unit. These are sizes of component terms. The events `NoTouch` failing and global injectivity failing, the cross-call arm of the seed touch, the touch of `genR3` itself, and the mean over the oracle outside the derivation addresses are not in the table; no bit figure is derived.

## Hypotheses

* `R3_experiment_call_nodehit`: `m < n`; `D.tag ≠ 16` (true for the node tags `0x12` and the item-29 format); `DerivInj D tape m` (follows from pairwise distinct seeds of call `m` by `derivInj_of_seeds`; failure is the seed-collision event); the view of `H` before call `m` has at most `Qv` entries (a count, not a restriction on what is queried); `NoTouch` of that view (an event of the view).
* `campaign_nodehit_mean`: `D.tag ≠ 16`; `Function.Injective (derivAll D tape)` (follows from pairwise distinct seeds across all calls, `derivAll_inj_of_seeds`; failure is the seed-collision event `C(8n,2)/(2^256 - 1)`); the count hypothesis on the view length of every call on every oracle. The event `NoTouch` is inside the summand.
* `R3_call_nodehit_mean_hist`: as round 14's theorem, with `hrep` and `hsal` in place of `DerivInj` and `hOv`.
* Nothing restricts what the adversary submits or queries; `Qv` and `K` are counts of log entries.

## Obligation note

Advances RR obligation 13 (NodeHit): the probability half of one call, and its sum over calls, now concerns the experiment `genR3` (view, history, cache log and stage salts taken from the run), for a fixed oracle outside the derivation addresses and the event `NoTouch`. Advances obligation 15 (the salt law of `genR3` against the lazy cache): the derivation answers of all calls are pre-sampled (`ovAll`, the pre-sampling of round 160 at the honest derivation addresses) and call `m`'s view is shown independent of its own answers on `NoTouch`. Closes none of obligations 13, 14, 15: the mean over the oracle outside the derivation addresses, TouchLab for `genR3`, and the complement events are open.

## Compiles

Search path: `RR-SALT-ROUND15-LEAN-PATH.txt` (sha256 ed26a619999cd14988f5847723380cab81b258998d696011289855ff4cad51e2, unchanged from rounds 13 and 14). Source revision of the compiled tree: `origin/future-version` at 23a36f74ce3d56643e2e2b95b487f2c4de9cd1b9 (merged first) plus the new files. Cap per compile: MemoryHigh 6 GiB, MemoryMax 8 GiB, no swap. Receipts: `RR-SALT-ROUND15-RECEIPTS.json`. Each module has one check compile and one emit compile of the identical source; no earlier object was recompiled. Development compiles that failed (tactic errors) are not evidence; their replacements are the sources below.

| module | source sha256 | attempt | exit | wall | peak RSS (KiB) | swap |
|---|---|---|---|---|---|---|
| AspisRRSalt15View (check) | 18862f0a13a1f4e6212d36d5ab9e8500a9f591a2b18c88e072dea19a715688b9 | rr-salt-s15-v1-d6 | 0 | 0:04.95 | 4794532 | 0 |
| AspisRRSalt15View (emit) | 18862f0a13a1f4e6212d36d5ab9e8500a9f591a2b18c88e072dea19a715688b9 | rr-salt-s15-v1-e1 | 0 | 0:03.91 | 4811348 | 0 |
| AspisRRSalt15Call (check) | 819a0a630ab17be503de0bd2c73eeeafbc0df5d9111f8e46e1d9a14c1a3b72ef | rr-salt-s15-c1-d2 | 0 | 0:02.94 | 4802012 | 0 |
| AspisRRSalt15Call (emit) | 819a0a630ab17be503de0bd2c73eeeafbc0df5d9111f8e46e1d9a14c1a3b72ef | rr-salt-s15-c1-e1 | 0 | 0:03.37 | 4812868 | 0 |
| AspisRRSalt15Camp (check) | 082c42651af521380b21ca8738a7d597f8f30f8d2d7cc6591b4d392c876f3698 | rr-salt-s15-m1-d2 | 0 | 0:02.97 | 4794844 | 0 |
| AspisRRSalt15Camp (emit) | 082c42651af521380b21ca8738a7d597f8f30f8d2d7cc6591b4d392c876f3698 | rr-salt-s15-m1-e1 | 0 | 0:03.38 | 4807984 | 0 |
| AspisRRSalt15Num (check) | 9326c4ef089c09855f7d6e512b7b6cab008af0718321437e2e112ca1caec0bcd | rr-salt-s15-n1-d3 | 0 | 0:03.58 | 4801968 | 0 |
| AspisRRSalt15Num (emit) | 9326c4ef089c09855f7d6e512b7b6cab008af0718321437e2e112ca1caec0bcd | rr-salt-s15-n1-e1 | 0 | 0:03.87 | 4816712 | 0 |
| AspisRRSalt15Sat (check) | 4882ee5f5a087e978a0f157976397c6c0af6bb5c562c866741ccf09f17f489a9 | rr-salt-s15-t3-d1 | 0 | 0:02.60 | 4780824 | 0 |
| AspisRRSalt15Sat (emit) | 4882ee5f5a087e978a0f157976397c6c0af6bb5c562c866741ccf09f17f489a9 | rr-salt-s15-t3-e1 | 0 | 0:03.55 | 4793576 | 0 |

`#print axioms` (check compiles): propext, Classical.choice, Quot.sound for `canonS_consistent`, `histBC_replies`, `canonS_split`, `histBC_oracle`, `genR3_log_split`, `ovO_at`, `viewR3_ov`, `viewR3_congr`, `viewR3_update`, `cacheLog_sufSub`, `cacheLog_length`, `kfull_length`, `R3_call_nodehit_mean_hist`, `nAttempts_real`, `stSal_real`, `hsal_real`, `R3_experiment_call_nodehit`, `ovAll_eq`, `noTouch_ov_iff`, `campaign_nodehit_mean`, `sum_nhCall`, `nodeSum_eq`, all fourteen `num_*`, `view_C1`, `derivAll_inj_one`, `derivAll_inj_of_seeds`, `sat_call_nodehit`, `sat_campaign`, `genR3_touch_arm`.

## Landing check

`review_landing.py HEAD origin/future-version`: landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
