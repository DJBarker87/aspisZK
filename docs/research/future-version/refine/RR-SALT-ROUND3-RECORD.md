# RR-SALT round 3: the real run as a model program, and seed independence for it

Status: target not yet established. Redirect resistance of observed proofs: not established.

## What was proved, what stays open

Proved (four new modules, all compiled in the X20 environment, axioms `propext`, `Classical.choice`, `Quot.sound` only):

1. Item 1, the real run as a model program (`AspisRRSalt3Run`, `AspisRRSalt3Coherence`). `genR` is `VisitTrace.experiment` over `VisitTrace.game`, as round 196's `genN` is, with a new sampler `sampleR` and new published code `callCodeR`, for the unchanged campaign type `Round196.CampN` (honest calls and hash queries in any order, then a submission). Each call runs up to eight attempts; each attempt has its own seed, public binding and mask nonce; each attempt reads the real 138-byte salt addresses of all three families (tags 0x71, 0xf1, 0x72) at all 262144 leaf positions; the call stops at the first accepted attempt (acceptance is an arbitrary function `acc` of the answers read), the eighth attempt being the last whatever its outcome.
2. Item 2, seed independence for `genR`, discharging the premise of `adaptive_seed_guess` for the real run (`AspisRRSalt3View`, `AspisRRSalt3Seed`): the view of the real game before call `m0` is a function of the tape, a prefix of the game's log, and is invariant under every seed coordinate of call `m0` (any of its eight attempts). With it, `real_touch_arm`: for a fixed oracle, a budget `K` on the number of adversary-origin entries before call `m0`, the mass over `8n` independent uniform non-zero seeds of "some adversary-origin entry before call `m0` is a real salt address of call `m0` (any attempt, family, index)" is at most `8 K / (2^256 - 1)`.

Open: item 3 (transport of Outside, NodeHit, salt collision, LFe, ALe, FreshKS from `genR` to `genN` with `8n` seeds and the family coordinate, and the N-call END for `genR`) was not started; see "Where this stops".

## Obligation note

This advances RR obligation 15 (transport from the real per-attempt salt derivation to the model): the real run now exists as a program of the model (the missing object named in round 2), and the seed independence for it is proved rather than assumed. It does not advance obligations 13 and 14. No term of the N-call END is derived for `genR`; the closure of obligation 15 is not claimed.

## Statements

Module `AspisRRSalt3Run` (namespace `AspisRR.RoundSalt3`).
* `PubData`, `CallSeeds`, `RTape`, `AccFn` (lines 52 to 63): public per-attempt binding and nonce; the seeds of one call; the seeds of every attempt of every call; the acceptance function of attempt `k` of call `m` on the answers it read.
* `addrR` (66), `famInputs` (69), `attemptInputs` (73), `attemptInputs_length` (76: `786432 = 3 * 262144`), `addrR_suffix` (81: every real address ends in its attempt's seed, `Round123.seedSuffix (addrR ...) = bytes (s k)`).
* `readList`, `readList_eval` (89, 93); `loopR` (101), `loopLog` (114), `loopR_eval` (122): the attempt loop and its log by the same recursion.
* `sampleR` (138), `sampleR_eval` (142): `eval H (sampleR P acc tape m s) = (loopLog P acc m (tape m) H 0 7 ++ [([], H [])], fixedPublic)`. `sampleR_length_le` (180) `<= 8 * 786432 + 1`, `sampleR_length_ge` (188) `>= 786432 + 1`, `sampleR_public` (196), `sampleR_congr` (201: the sampler of call `m` reads only `tape m`).
* `idxFrom` (210), `accIdx` (219), `saltsR` (224), `callCodeR` (231), `callRunsR` (235): the code reads its leaf salts from the table at the family-0 address of the accepted attempt, the accepted attempt being recomputed from the table.
* `callR_provider` (238), `callR_law` (243), `callR_sourceBudget` (254), `callR_classified` (259): the structural premises of the consumer, as `callN_*` of round 196, instances of the generic round 163 lemmas. `callR_eval` (286), `saltsR_congr` (296), `callCodeR_congr` (303: the code of call `m` reads only `tape m`).
* `genR` (317), `genR_ask_first` (323).
* `sampler_count_R` (330): for every campaign, tape, acceptance function, oracle and history, `n * 786433 <= (sampler-origin entries) <= n * 6291457`.

Module `AspisRRSalt3Coherence`.
* `idxFrom_congr` (56), `loopLog_consistent` (76), `loopLog_cover` (98).
* `accIdx_coherent` (130), `accIdx_hxR` (161): after the sampler segment, the table-recomputed accepted attempt of the code equals the attempt where the sampler stopped (`stopIdx`), for every oracle, tape, acceptance function and history. This closes a gap between two computations of the same index.
* `saltsR_stop` (168): the salt of position `i` read by the code is `H (addrR P m (tape m) (stopIdx ...) 0 i)`.

Module `AspisRRSalt3View`.
* `viewR` (60): log and origin list of the real game before the sampler segment of call `m`, by recursion on the campaign (helpers `hxR`, `cR`, `hnR`, `stepPR`, `stepCR`). `game_call_step` (84): one honest call of the game in the step functions. `view_prefix` (128), `genR_view_prefix` (211): the view is a prefix of the game's log and origin list, for every campaign, tape, acceptance function, oracle and history. `viewR_congr` (170), `viewR_update` (203): tapes agreeing on calls below `m` give the same view; the view before call `m` is invariant under the whole seed vector of call `m`.

Module `AspisRRSalt3Seed`.
* `tapeOf` (40): the tape of the real run from `t : Fin (8 n) -> NZ` (seed of attempt `k` of call `m` is `t (8 m + k)`). `tapeOf_update_ne` (55), `view_inv_real` (70): the `inv` premise of `adaptive_seed_guess` for the real run.
* `real_touch_arm` (79), as stated above; hypotheses: `m0 < n` and the count budget `budget` (the length of the adversary-origin entry list of the view is at most `K` for every seed vector). It constrains neither the adversary's queries nor its submission.

## What this does not establish

* The model's published code has one tree family and consumes the salts of family 0 only. Families 1 and 2 are read by the sampler (their addresses are in the log and the table, which is what the touch arm needs) but have no consumer in the published code: the consumers of families 1 and 2 are not modelled.
* The real tape law (independent uniform non-zero seeds) is not part of the program; the rejection draw of a zero seed is represented by that law, as in round 2. `acc` is an arbitrary function of the answers read; a call whose eight attempts are all rejected continues with attempt 7 (the model has no failing call).
* `real_touch_arm` is for a fixed complete oracle `H`. The interchange of the tape mean with the lazily sampled oracle (round 195's step for `genN`) was not redone for `genR`. The event concerns adversary-origin entries before call `m0`; it is not the whole Outside event (honest entries of earlier calls, the entries after call `m0`, and the terminal arm are not covered). The sum over calls `m0` is not formalised here.
* Nothing relates `genR` to `genN`. No equality of laws, no relabelling, no END term.
* The eight attempts are drawn as a block of independent seeds before the run (a superset of the seeds ever drawn); the view invariance above is in fact for the whole seed vector of call `m0`, which is stronger than invariance under one attempt's seed.

## Where this stops

Item 3 was not started: it needs the oracle relabelling between the real addresses (call, attempt, family, index) and the model's addresses with `8n` seeds, the shared-seed dependence across the three families against the model's independent coordinates, and the first-danger argument of rounds 200 to 210 instantiated for `genR`. None of that is claimed. The next deliverable is the relabelling statement for the sampler segment of one attempt (`attemptInputs` against the model's `inputsN`), then the transport of the NodeHit and salt-collision events with explicit multipliers. No counterexample was found; no statement of the brief was found false.

Expected multipliers from round 2 (not re-derived, not proved here): at most 8 on the seed-guess terms (proved for the adversary-origin touch arm only: `real_touch_arm`), up to 3 on label-address terms (not derived).

## Proof hygiene

No axiom, `sorry`, `native_decide` or new hypothesis field. No earlier file changed. Scratch compiles of a copy of the view module with `sorry` placed to isolate a kernel memory failure were not committed; the failure was in rewriting with the structural equation of `CampN.toAdv` by `simp` and was removed by stating `toAdv_call` and `game_call_step` as separate lemmas.

## Landing check

`review_landing.py HEAD origin/future-version` run once; exit status recorded in the handoff.

## Receipts

`RR-SALT-ROUND3-RECEIPTS.json`; path-list file `RR-SALT-ROUND3-LEAN-PATH.txt`, sha256 ed26a619999cd14988f5847723380cab81b258998d696011289855ff4cad51e2. Source revision of the compiled tree: c07369abc1f2200b3ac6ce96bcc78f81238978d3. Cap per compile: MemoryHigh 6 GiB, MemoryMax 8 GiB, no swap.

| module | source sha256 | attempt | exit | wall | peak RSS (KiB) | swap |
|---|---|---|---|---|---|---|
| AspisRRSalt3Run | 768e66c43c476d1ab0e736091519d8286cdf2c61ebcdf4208d3e5c1465d429f0 | rr-salt-s3-run-a3 | 0 | 0:03.72 | 4922492 | 0 |
| AspisRRSalt3View | 01bd1ff48805313a23fa43a32ae5dc31c5724885c87d58b59e4ae844dc9a11f4 | rr-salt-s3-view-a9 | 0 | 0:09.87 | 6458512 | 0 |
| AspisRRSalt3Seed | 4929c27c31864c769f0a430b415e9f6a1f81f7b2311fde511db56ef5551381fb | rr-salt-s3-seed-a2 | 0 | 0:02.29 | 4745492 | 0 |
| AspisRRSalt3Coherence | 6d28af9532d9e09b790df7435b9fefbf36d20666c39938e4207fe305ab8a05e2 | rr-salt-s3-coh-a3 | 0 | 0:02.02 | 4738316 | 0 |

Earlier attempts (run a1, a2; view a1 to a8; seed a1; coherence a1, a2) ran changed sources (a missing `List.append_nil`; a kernel memory failure in `view_prefix` before the `toAdv_call` and `game_call_step` split; the replacement of the `find?` form of `accIdx` by `idxFrom`, after which run a3, view a9 and seed a2 were the first compiles of the final sources). Seed a1 compiled against the earlier run object; seed a2 is the receipt. `#print axioms` output for every top theorem is in the receipts file.
