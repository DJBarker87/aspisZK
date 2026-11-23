# RR-SALT round 16: view length, TouchLab for genR3, and one combined theorem

Status: target not yet established. Redirect resistance of observed proofs: not established.

Pin of record for the wallet and client source: 881b95545d0 (no source is read or changed in this round).

## What was proved, what stays open

Four new modules (`AspisRRSalt16Len`, `Touch`, `Comb`, `Num`), X20 environment. Every `#print axioms` is `propext`, `Classical.choice`, `Quot.sound` (the tree-length lemma needs only `propext`, `Quot.sound`); no axiom, no `sorry`, no `native_decide`, no raised limit. No earlier file is edited; earlier objects are reused by reference.

Proved:

* Item 1 (delivered). The view before call `m` of `genR3` has at most `askBlocks (blocks before call m) + m * 18,874,353` entries for every oracle (`viewR3_length_le`), with the growth derived from the definition of `callCodeR3`:
  * `eval_programT_length`: the log of the honest tree program under any oracle has exactly `T.cells` entries; `cells_TT3`: `524,287`;
  * `eval_chainC_length`: the stage chain of `callCodeR3` from stage `s`, `k` stages, has at most `k * 524,287 + ((s + k) / 3 - s / 3)` entries;
  * `callCodeR3_length_le`: the code log of one call has at most `12,582,896` entries (`nAttempts <= 8`, so at most `24` trees and `8` challenge reads);
  * `canonS_view_length`: generic in the sampler and code (entry bounds `s` and `c`): one entry per adversary block and `s + c` per call block; with `sampleR_length_le` (`6,291,457`) this gives `18,874,353` per earlier call.
  `askBlocks` counts the adversary blocks before call `m`; each is one oracle query of the adversary, and `submit` cannot occur before call `m < n`. `viewR3_length_budget` and `cacheLogR3_length_budget` take a count `Q` of such blocks: view at most `Q + m * 18,874,353`, cache at most `Q + m * 18,874,353 + 6,291,457`, which is the cache size of round 15. The arithmetic count of round 15 is now a theorem.
* Item 2 (delivered, both arms, in `viewS` form). `touch_bg_mean` (`AspisRRSalt16Touch.lean:143`): for any oracle `H` outside the derivation addresses, any fixed answers `w` at the derivation addresses of the other calls, and a bound `Qv` on the view length valid on every oracle and tape, the mass over the `8 n` uniform non-zero seeds that the view before call `m` (guarded by `GuardM`, defined below) contains a derivation address of call `m` is at most `8 Qv / (2^256 - 1)`. Statement: `mean_t [exists e in bgView D C H m w t, exists ju, derivA D (tapeOf t) m ju = e.1] <= 8 Qv / (2^256 - 1)`. There is no `WOK` premise and no premise on what the adversary submits or queries.
  * The adversary-origin arm and the earlier-calls arm are the same argument applied to different entries of one list: a derivation address of call `m`, attempt `k`, any family and leaf, ends in the seed of attempt `k` of call `m` (`derivA_suffix`), so an entry that equals one has its key suffix equal to that seed. The view does not depend on the seeds of call `m` (`bgView_inv`: via `viewR3_congr`, and `ovExc_tape` for the oracle override), so each of the eight seed coordinates lies among the first `Qv` key suffixes of the view with mass at most `Qv / (2^256 - 1)` (round 2's `adaptive_seed_guess`). An honest read of an earlier call (a sampler read, a leaf read at an address ending in a table answer, a node read, a challenge read) is charged exactly one seed-guess term, `1 / (2^256 - 1)`, its own probability of equalling a fresh seed, never `capMax`.
  * `GuardM D tape m`: the derivation addresses of the calls other than `m` are pairwise distinct. It is a property of the seeds of the other calls, so it is unchanged when a coordinate of call `m` changes; on its failure the guarded view is empty and the failure is charged to the seed-collision term in item 3. `ovExc_tape`: under `GuardM`, the background oracle `ovExc` does not read the tape at call `m`.
  * The `canonG = canonS` bridge of round 15's `genR3_touch_arm` is not needed and is not proved: the argument runs on `viewS` directly and covers all entries. `genR3_touch_arm` (round 4's `viewG`, adversary entries only) is left as it is.
* Item 3 (delivered for every fixed oracle outside the derivation addresses). `combined_touch_nodehit` (`AspisRRSalt16Comb.lean:151`): for every complete oracle `H`, campaign `C`, `D` with `D.tag != 16`, and `Qv : Fin n -> Nat` with `budget` (the view before call `m` has at most `Qv m` entries on every oracle and tape),
  `mean_t mean_w TotR3 D C H t w <= C(8n,2) / (2^256 - 1) + sum_m 8 Qv(m) / (2^256 - 1) + sum_m nhCall (Qv m + 6,291,457)`.
  Randomness: the `8 n` seeds `t` and the answers `w m : Fin 24 -> Om1` at the derivation addresses of all calls (round 160's pre-sampling at the honest derivation addresses, `ovAll`). `TotR3` is the charge sheet: `1` if `t` is not injective; otherwise the sum over `m < n` of `1` if the view before call `m` under `ovAll D tape H w` contains a derivation address of call `m` (`not NoTouch`), else `NodeHitCall` of call `m`. The three terms are the seed collision, TouchLab and NodeHit; the premises are the tag and view-length budgets. `combined_touch_nodehit_ask` takes the budgets from a count `Q` of adversary blocks before every call (`Qv m = Q + m * 18,874,353`); `combined_total` states the closed-form total `total16 n Q`.
  * Proof route: `tot_pointwise` (on injective seeds, `TotR3 <= NHtot + sum bgInd`, through `ovAll_eq`, `noTouch_ov_iff`), `tot_inner` (for fixed seeds: round 15's `campaign_nodehit_mean` plus the mean of the touch indicators), then `seeds_not_inj_gen` for the seed collision, `mean_comm` and `touch_bg_mean` for the touch terms.
* Satisfiability: `sat_combined` applies `combined_total` to the one-call campaign `C1 P` at `Q = 0` (the blocks before call `0` are empty, so `hq` holds).

Open (named, not delivered):

* The identification of the mean over a uniform oracle on the whole oracle space with the mixture over `H` outside the derivation addresses. The bound is uniform in `H`; `combined_mixture` gives it for any finite family of oracles. The oracle space is not a finite mean in this development, and the equality of the two is a product-measure argument that is not compiled here.
* The view-length theorem and the touch bound take a count of adversary blocks `Q` before every call, on every oracle and tape. It is a query-count budget, not a restriction on what is queried; a campaign that asks more than `Q` times before some call is outside the statement.
* `NodeHitCall` is not shown to be at most `1`; the charge sheet adds it as it is.
* The real program, and any bit figure: out of scope. No bit figure is derived.

## Terms in units of 2^-100

Closed forms and `norm_num` (no kernel evaluation of a sum over the calls). `total16 n Q = seedColl n + touchSum16 n Q + nodeSum n Q`, with `seedColl n = C(8n,2) / (2^256 - 1)` once, `touchSum16 n Q = sum_{m<n} 8 (Q + m * 18,874,353) / (2^256 - 1)`, `nodeSum n Q = sum_{m<n} nhCall (Q + m * 18,874,353 + 6,291,457)`. Values are the exact rationals times `2^100`, three significant digits; the compiled bound (`2^100 * term <= c`, theorems `num16_*`) is the next two-digit value up and is shown in brackets.

| n | Q | seed collision | TouchLab | NodeHit sum | total |
|---|---|---|---|---|---|
| 1 | 1 | 3.07e-46 (3.1e-46) | 8.76e-47 (8.8e-47) | 1.74e-33 (1.8e-33) | 1.74e-33 (1.8e-33) |
| 1 | 2^40 | 3.07e-46 (3.1e-46) | 9.63e-35 (9.7e-35) | 1.51e-28 (1.6e-28) | 1.51e-28 (1.6e-28) |
| 1000 | 1 | 3.50e-40 (3.6e-40) | 8.26e-34 (8.3e-34) | 1.30e-27 (1.4e-27) | 1.30e-27 (1.4e-27) |
| 1000 | 2^40 | 3.50e-40 (3.6e-40) | 9.71e-32 (9.8e-32) | 1.53e-25 (1.6e-25) | 1.53e-25 (1.6e-25) |

Every term is far below one unit. TouchLab is smaller than round 15's table entry because the touch event here is the one in the brief (a derivation address of call `m` in the view), proved by the seed argument alone; round 15's touch column added the leaf-guess term of `genR2_touch_free`, which belongs to the `WOK` shape and is not part of the `genR3` event. The salt-vector collision of that table is not a term of this theorem; the collision inside `nhCall` (`24 * C(2^18, 2) / 2^256`) is. Honest reads are charged only at their own seed-guess probability. These are sizes of the terms of one inequality; no bit figure is derived.

## Hypotheses

* `D.tag != 16` (true for the node tag `0x12` and the item-29 format).
* `budget` / `hq`: counts of view entries or adversary blocks before each call, on every oracle and tape.
* Seed distinctness is not a premise: its failure is the first term.
* Nothing restricts what the adversary submits or queries.

## Obligation note

Advances RR obligation 13 (NodeHit) and obligation 15 (the salt law of `genR3` against the lazy cache): the touch complement of `NoTouch` is bounded for `genR3` with both arms, the view length is a theorem, and TouchLab and NodeHit for all calls are one inequality over the seeds and the pre-sampled derivation answers, for every oracle outside the derivation addresses. Obligation 14 is not advanced. Closes none of 13, 14, 15: the uniform-oracle identification above is open.

## Compiles

Search path: `RR-SALT-ROUND16-LEAN-PATH.txt` (sha256 ed26a619999cd14988f5847723380cab81b258998d696011289855ff4cad51e2, unchanged from round 15). Source revision of the compiled tree: `origin/future-version` at 627da74aaff621b3609b84c1dfe1a266eb120758 (merged) plus the new files. Cap per compile: MemoryHigh 6 GiB, MemoryMax 8 GiB, no swap. Receipts: `RR-SALT-ROUND16-RECEIPTS.json`. Each module has one check compile and one emit compile of the identical source; no earlier object was recompiled. Development compiles that failed (tactic errors, a missing import, an instance mismatch closed by `convert`) are not evidence; their replacements are the sources below.

| module | source sha256 | attempt | exit | wall | peak RSS (KiB) | swap |
|---|---|---|---|---|---|---|
| AspisRRSalt16Len (check) | d024fc337b5407ef3a3aa6dbee1bc1dce98fe0463e42204ac71af6b26614abdd | rr-salt-s16-len-d3 | 0 | 0:02.78 | 4801484 | 0 |
| AspisRRSalt16Len (emit) | d024fc337b5407ef3a3aa6dbee1bc1dce98fe0463e42204ac71af6b26614abdd | rr-salt-s16-len-e1 | 0 | 0:06.27 | 4811080 | 0 |
| AspisRRSalt16Touch (check) | e0c37730e5b6c6f42d77334b360f38cf7c1e28d59ab18d697970e23a9b41845b | rr-salt-s16-touch-d2 | 0 | 0:02.71 | 4792740 | 0 |
| AspisRRSalt16Touch (emit) | e0c37730e5b6c6f42d77334b360f38cf7c1e28d59ab18d697970e23a9b41845b | rr-salt-s16-touch-e1 | 0 | 0:03.98 | 4804964 | 0 |
| AspisRRSalt16Comb (check) | 6c579d83eb6f885141879fcd539f0e65422a1c3b852788345570ee66f8f3d677 | rr-salt-s16-comb-d4 | 0 | 0:06.43 | 4806684 | 0 |
| AspisRRSalt16Comb (emit) | 6c579d83eb6f885141879fcd539f0e65422a1c3b852788345570ee66f8f3d677 | rr-salt-s16-comb-e1 | 0 | 0:05.76 | 4819384 | 0 |
| AspisRRSalt16Num (check) | d45e5abdc2cc976533bbc7458ecd953b4d6a5a45780b31ebd1d28f43487c6dce | rr-salt-s16-num-d2 | 0 | 0:04.63 | 4785876 | 0 |
| AspisRRSalt16Num (emit) | d45e5abdc2cc976533bbc7458ecd953b4d6a5a45780b31ebd1d28f43487c6dce | rr-salt-s16-num-e1 | 0 | 0:08.69 | 4803348 | 0 |

`#print axioms` (check compiles): `propext`, `Classical.choice`, `Quot.sound` for `eval_chainC_length`, `callCodeR3_length_le`, `canonS_view_length`, `viewR3_length_le`, `viewR3_length_budget`, `cacheLogR3_length_budget`, `ovExc_tape`, `bgView_inv`, `touch_bg_mean`, `inj_derivAll`, `tot_pointwise`, `tot_inner`, `combined_touch_nodehit`, `combined_mixture`, `combined_touch_nodehit_ask`, `touchSum16_eq`, `rhs_eq_total16`, `combined_total`, `sat_combined` and all sixteen `num16_*`; `propext`, `Quot.sound` for `eval_programT_length`.

## Landing check

`review_landing.py HEAD origin/future-version`: landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
