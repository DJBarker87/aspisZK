# RR-SALT round 7: the fresh-salt inventory of the real run; `CampaignShape2`; the seed collision and the derivation-address touch stated once over a shape

Status: target not yet established. Redirect resistance of observed proofs: not established.

Pin of record for the wallet and client source: 881b95545d0. No client or prover source is read or changed in this round.

## What was proved, what stays open

Proved (all compiled in the X20 environment; `#print axioms` = `propext`, `Classical.choice`, `Quot.sound` for every theorem named below):

1. `AspisRR.RoundSalt7.shapeR2_inventory` (`AspisRRSalt7Inventory.lean:151`): `ShapeInventory (shapeR2 P acc n)`, for every `P`, `acc`, `n`. For every good tape `t`, campaign `C` and decoder `D`, `Round160.FreshSaltInventory` holds for the experiment of `shapeR2` (which is `genR2 P acc (tapeOf t) C D`, `shapeR2_gen`), with the flat address map `(call m, attempt k, position p) -> addrR P m (tapeOf t m) k 0 p` of all eight attempts and the coordinate `(instanceId of call m, C1, p)`. Its content: every honest save is a leaf of some call `m < n` whose salt is the oracle answer at the family-0 address of the attempt at which the sampler stopped (the accepted attempt when the call publishes), and that address with its answer is in the log. Ingredients, both new here: `canonG_call_hist` (`:44`; every call block of the canonical blocks of any published-code family carries the sampler segment and the history of one call index `k'` with `k <= k' < k + n`, and the code's call record) and `saved_exactR2` (`:89`; the statement of the first sentence for one honest save of `genR2`, with `m < n`, position below `262144`, tree `C1`, the instance of call `m`, `stopIdx <= 7`, the salt, and log membership). An exhausted call contributes no save: its record is the empty run (`callR2_eval_nopub`), so `Saved` is false. Rejected attempts save nothing: the published code reads only the stopping attempt's salts (`saltsR_stop`). Nothing constrains what the adversary submits or queries; no probability is bounded.
2. `CampaignShape2` (`AspisRRSalt7Shape2.lean:53`): `CampaignShape` extended by an address layout, seed fields, a salt rule, a call-record shape and a sampler-log field (listed below); `shapeN2 n` (`:299`, for `genN`) and `shapeR2' P acc n` (`:191`, for `genR2`) are instances; `shapeN2_gen`, `shapeR2'_gen` identify their experiments with `genN (extTape t)` and `genR2 P acc (tapeOf t)`. Every field of both instances is an earlier theorem of rounds 3 to 6 or a short proof from them.
3. Two links of the terminal chain, stated once over `CampaignShape2` (`AspisRRSalt7Seeds.lean`), then instantiated:
   * Seed collision (round 196's `seeds_not_injective`). `seeds_not_inj_gen` (`:68`): `N` independent uniform seeds in a finite non-empty carrier `A` are pairwise distinct except with mass `C(N,2) / |A|` at most. `shape2_good_of_inj` (`:180`): an injective seed vector is a good tape. `shape2_seed_collision` (`:193`): the mass of the bad tapes of any `CampaignShape2` is at most `C(nSeed,2) / |Car|`. Instances: `genN_seed_collision` (`:305`): `C(n,2) / 2^256` (`nSeed = n`, one seed per call; this is round 196's number). `genR2_seed_collision` (`:319`): `4 n (8 n - 1) / (2^256 - 1)` = `C(8n,2) / (2^256 - 1)` (`nSeed = 8 n`: eight attempts per call, one non-zero seed per attempt, the three families of an attempt share its seed, so there is no family factor; this is round 2's `nz_attempt_seeds_not_injective`).
   * Derivation-address touch (the seed half of round 199's touch event, `coord_guess`). `adaptive_guess_gen` (`:123`) is round 2's `adaptive_seed_guess` over any carrier with an injective read-out; `TouchSeed` (`:208`) is the event that some entry of the view before call `m`, of any origin, has as its input a derivation address of call `m` (`S.derive t m i`, `i < nAddr`); `shape2_touch` (`:211`): for every oracle `H`, campaign `C`, call `m < n` and count budget `K` on the length of that view, its mass is at most `nAtt * K / |Car|`. Instances: `genN_touch` (`:335`): `K / 2^256`; `genR2_touch` (`:353`): `8 K / (2^256 - 1)`, over the family-0 derivation addresses of all eight attempts, for a fixed complete oracle.

Open:

* `TouchLab` (round 198) is NOT restated. It is the event that the view contains a hidden LEAF address `LA (w p)` of call `m` on the staged oracle (derivation answers and hidden labels pre-sampled), with the label carrier of rounds 197 and 198. For `genR2` it needs the value-level trees of families 1 and 2, their hidden-label addressing (which is attempt- and family-indexed) and the staged oracle on them; those are not modelled (`AspisRRSalt4Consumers` has the addresses only). The half of round 199's touch event that is restated is the seed-address half.
* `genR2_touch` counts the family-0 derivation addresses (the field `derive`); round 3's `real_touch_arm` counts all three families of all attempts (adversary-origin entries only). The bound is the same; the events differ.
* The generic use of the salt rule, call-record and sampler-log fields: nothing downstream consumes them yet. The next deliverable is a generic `saved_exact` over any `CampaignShape2` (from `cd_pub`, `cd_nopub`, `callRec_events`, `salt_stop`, `smp_mem`), which would give `ShapeInventory` for every shape at once and turn `saved_block` and the consumers marked "generic with salts and sampler log" in `RR-SALT-ROUND6-TABLE.tsv` into theorems over the shape. After it: the average over tapes of the END bound over `genR2` (round 207's `RR_end_N_of_fresh` restated over a shape, with `nSeed` and `nAtt` in the collision and touch terms), and the lazy-oracle interchange for the generic touch (round 4's `lazy_touch_arm2` is its `genR2` instance for the derivation addresses).
* The chain's remaining `genN`-specific components (the staged oracle `Kst`, `tauEquiv`, `hiddenN`, the label carrier) and the real program are out of scope; no bit figure is claimed.

## Obligation note

This round advances RR obligation 14 (the fresh-salt inventory of the real run: `ShapeInventory` for `genR2` is proved, so the END partition `shape_end_le` for the real run no longer takes it as an unproved premise) and obligation 15 (transport to the real per-attempt derivation: `CampaignShape2` and two terminal-chain links stated once for both runs). It closes none of obligations 13, 14, 15: the END bound for `genR2` still needs the terminal and outside estimates (the label-freshness arm, `TouchLab`, for the real run) and the average over tapes.

## `CampaignShape2` fields (added to `CampaignShape`)

It is not a hypothesis of any security theorem and has no field stating a probability or a security conclusion.

* Layout: `nAtt`; `nAddr_eq : nAddr = nAtt * 262144`; `layout : pos i = i % 262144 /\ att i = i / 262144` for `i < nAddr`; `coord_eq : coord a i = ((baseN a).instanceId, C1, pos i)`.
* Seeds: `Car` (with `Fintype`, `Nonempty`, a default), `nSeed`, `tapeEquiv : Tape ≃ (Fin nSeed -> Car)`, `seedVal : Car -> State` (injective), `seedCoord a k` (coordinate of attempt `k` of call `a`; `seedCoord_lt`, `seedCoord_inj`), `seedAt_eq` (the seed an address carries is the value of its coordinate), `slot_local` (the slot of call `j` is determined by the seeds at the coordinates `seedCoord j k`).
* Salt rule and call record: `salts`, `pub`, `callRec`, `stop`; `stop_lt`; `salts_local`; `cd_pub` (a publishing call has the published log of `salts` and the record `callRec`); `cd_nopub` (otherwise an empty log and the empty run with reply `none`); `callRec_events` (the events of the record's private run are those of the model's `jointRun` at those salts); `salt_stop` (after the sampler segment, the salt at position `i` is the oracle answer at the address of position `i` of attempt `stop`).
* Sampler log: `smp_mem` (that address with its answer is in the sampler's log).

`shapeN2`: one attempt per call, tape `Fin n -> State`, `Car = State`, `pub` always true, `stop = 0`. `shapeR2'`: eight attempts, tape `Fin (8 n) -> NZ`, `pub t hx = not exhaustedR`, `stop = stopIdx`.

## Hypotheses

None added. `shapeR2_inventory` has the premises of `ShapeInventory` (a good tape, any campaign and decoder). `shape2_touch` takes a count budget `K` on the view (the premise round 195's `arms_bound` and round 199's `touch_mass` use); no statement restricts what the adversary submits or queries. No axiom, no `sorry`, no `native_decide`, no structure field carrying a probability or a security conclusion.

## Proof hygiene and compile notes

`AspisRRSalt7Inventory` a1 to a5: a missing import; a `rw` that the type `(shapeR2 P acc n).Tape` blocked (replaced by `show` and `Equiv.symm_apply_apply`); recursion depth at structure-valued `rfl` (the same cause as round 6's; replaced by `injection` on the invocation fields). `AspisRRSalt7Shape2` a1 to a4: the same recursion depth at goals that mention `(shapeR2 P acc n).smp t` under a not-yet-built structure; replaced by stand-alone lemmas stated on `Fin (8 n) -> NZ` and `Fin n -> State` (`r2_salt_stop'`, `n_salt_stop'`, ...) and `simp only [shapeR2]` projections. The two `set_option maxRecDepth 4000 in` lines of the first compiled form of `AspisRRSalt7Shape2` were removed once the stand-alone lemmas were in place (compiled again as `rr-salt-s7-sh2-a7`, `AspisRRSalt7Seeds` rebuilt against the new object as `rr-salt-s7-seeds-a4`); the file has no raised limit. One compile of an unchanged `AspisRRSalt7Shape2` (`rr-salt-s7-sh2-a6`, an edit command that did not apply) is not used as evidence. Peak resident set of every compile below 4.9 GiB, under the 8 GiB cap.

Reused, not recompiled: every module of rounds 1 to 6 and of RR-LEAN, by reference (objects of the lane's own earlier rounds and of the main RR lane's overlay, read only). `AspisRRSalt6ShapeR2` and `AspisRRSalt6ShapeN` were compiled in round 6 as checks (no object was kept); here each was emitted once, from the unchanged source, to give the new modules an object to import (sha256 equal to the round 6 receipt).

## Landing check

`review_landing.py HEAD origin/future-version`: exit status recorded in the commit message and the handoff that follow it.

## Receipts

`RR-SALT-ROUND7-RECEIPTS.json`; path-list file `RR-SALT-ROUND7-LEAN-PATH.txt` (sha256 ed26a619999cd14988f5847723380cab81b258998d696011289855ff4cad51e2, the same environment as round 6). Source revision of the compiled tree: e60a6f992be (the merge of origin/future-version into the round 6 tree) plus the new files. Cap per compile: MemoryHigh 6 GiB, MemoryMax 8 GiB, no swap.

| module | source sha256 | attempt | kind | exit | wall | peak RSS (KiB) | swap |
|---|---|---|---|---|---|---|---|
| AspisRRSalt6ShapeR2 | 1a1d05c874413dd3a28ac352225a9d683aba3fa8299b6ecaa5dc5499b83bed22 | rr-salt-s7-shaper2-emit-a1 | emit | 0 | 0:02.96 | 4728552 | 0 |
| AspisRRSalt6ShapeN | 8689b754a14a94fdb3f09ab0cd57833de133f787b41942fc87451056faab5ba8 | rr-salt-s7-shapen-emit-a1 | emit | 0 | 0:03.57 | 4755048 | 0 |
| AspisRRSalt7Inventory | 011825d5b3a81a5a2ec0a75df032825d5e0f9a0f32c0fbaa128b8700e782a109 | rr-salt-s7-inv-a6 | check | 0 | 0:02.88 | 4730932 | 0 |
| AspisRRSalt7Inventory | same | rr-salt-s7-inv-emit-a1 | emit | 0 | 0:02.71 | 4728956 | 0 |
| AspisRRSalt7Shape2 | 5d61f39d18ebc26f8d5f2003ef5dd422e19765e584933860704f9eb254e64ecf | rr-salt-s7-sh2-a7 | check | 0 | 0:07.21 | 4781484 | 0 |
| AspisRRSalt7Shape2 | 5d61f39d18ebc26f8d5f2003ef5dd422e19765e584933860704f9eb254e64ecf | rr-salt-s7-sh2-emit-a2 | emit | 0 | 0:07.17 | 4799244 | 0 |
| AspisRRSalt7Seeds | 33b898a46e38374929135132347b6f250da49285c21a369da867b478ccd9e39c | rr-salt-s7-seeds-a4 | check | 0 | 0:07.40 | 4782760 | 0 |

Out of scope: the real program; any bit figure.
Status: target not yet established.
