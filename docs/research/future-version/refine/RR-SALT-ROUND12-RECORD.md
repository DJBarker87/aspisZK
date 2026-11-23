# RR-SALT round 12: OthK split into its two causes, the per-call NodeHit bound for genR3 with the residual stated at the salts

Status: target not yet established. Redirect resistance of observed proofs: not established.

Pin of record for the wallet and client source: 881b95545d0 (no source is read or changed in this round).

## What was proved, what stays open

Four new modules, X20 environment, every `#print axioms` is `propext`, `Classical.choice`, `Quot.sound` or a subset; no axiom, no `sorry`, no `native_decide`, no raised limit. No earlier file is edited; earlier objects are reused by reference.

Item 1 (b), the in-tree alias: delivered and closed for the cell-level part. Item 1 (a), the leaf address already in the cache: reduced to an exact event of the salts; its mass is NOT bounded. Item 1, "per-call NodeHit with no residual": NOT delivered; the per-call bound is stated with the salt-level residual (below). Item 2 (campaign-level chain, sum over the n calls): NOT delivered. Item 3: NOT reached.

Delivered:

* `AspisRRSalt12Alias.lean`. Round 205/206's alias link at every node tag. `mem_log_keysT` (line 56), `keys_casesT` (79), `dup_vallT` (101), `alias_badT` (181) are `mem_log_keys`, `keys_cases`, `dup_vall`, `alias_bad` for `logT τ`. The third structural premise of round 206 (no leaf address of 65 bytes) is replaced by the weaker `StructOK τ T a` (line 52): `a` injective on the leaves of `T`, and no leaf address equal to a node address `nodeAddrT τ l r` of any `l r`. `alias_stage_mass` (243): for `StructOK τ TT3 a`, the mass over the independent cells of the perfect tree `TT3` with nothing installed that an address occurs twice in the tree log (`ALe`, line 46) is at most `PalT / 2^256`, `PalT = 524287 * 524286 / 2` (pairs of the 524287 vertices, each with a fresh cell: `emptyT_fc`, `emptyT_ic`, round 206's `bad_mass`). No dependence on `a`, the tag or the cache. `alias_stage_mass_free` (269): with no premise, the mass is at most `(if StructOK then 0 else 1) + PalT / 2^256`; this is the corrected form: when the leaf addresses are not injective the alias occurs with mass 1 whatever the cells, so the bound must carry that indicator. `not_fresh_decompT` (288): with nothing installed, a log that is not `PartialFresh` at the cache of a log `vlog` has a node address of the tree that is a key of `vlog`, or a leaf address of the tree that is a key of `vlog`, or `ALe`.
* `AspisRRSalt12Oth.lean`. `LeafC` (line 68) and `StructC` (81): the chains, along the sampled chain of a call, of the indicator "a leaf address of the stage is a key of the log before it (plus the stage program's reads)" (`LeafIn`, 64) and of the indicator that `StructOK` fails for the stage's leaf addresses. `OthK_le_gen` / `OthK_le` (135, 239): `OthK k y vl <= LeafC k y vl + StructC k y vl + k * (PalT / 2^256)` for `TT3`, every tag, program, address function and update. `R3_call_nodehit` (260): for every `D`, tape, history `h`, cache log `vl` with `|vl| <= q`, the mass that some tree stage of one call is non-fresh is at most `nodeTotal q + (LeafC .. + StructC .. + 24 * (PalT / 2^256))`, with `LeafC`, `StructC` taken at the call's own `midC`, `addrC`, `updC` and `3 * nAttempts` stages. `R3_call_nodehit_after` (281): the same averaged over an arbitrary prefix program `Pre` of at most `Qp` view entries, with `nodeTotal (|vl0| + Qp)` and the two chains averaged. No `OthK` occurs on the right.
* `AspisRRSalt12Salt.lean`. The residual restated at the salts. A leaf address of the real run is `[0x10, tag f] ++ pay u ++ bytes (σ u)` with `σ = stageSalt D tape h m y`, a function of the stage index `y.s` and the table of the history `h` only. `leafIn_saltHit` (133): a leaf address of a stage that is a key of the log forces a stage salt to be the 32-byte suffix of a key (`SaltHit`, 120). `structOK_of_inj` (142): for `D.tag ≠ 16` the leaf addresses of a stage are injective on the leaves, and none is a node address, as soon as the stage's salts are injective on the leaves. `LeafC_le_LeafS`, `StructC_le_SaltInjS` (170, 181) and `R3_call_nodehit_salt` (195): the per-call bound with `LeafS` (the chain of `SaltHit`) and `SaltInjS` (the chain of "the stage salts are not injective on the leaves") in place of `LeafC`, `StructC`, for `D.tag ≠ 16`. `IndC_stage_index`, `SaltInjS_eq` (210, 247): `SaltInjS` is the plain sum over the call's stages of `saltNonInj`, the indicator that the salts of the stage are not injective; it depends on no tree cell, no log and no read.
* `AspisRRSalt12Count.lean`. `leafC_one` (27): if the cache log `vl` contains a leaf address of the call's first tree (family 0 of attempt 0), then `LeafC` of the call is at least 1. So the residual is not zero for a fixed cache log at a fixed history, and no bound without the law of the salts can hold. This is the reason the leaf-cache part needs the salts' law against the cache (the leaf-cache part of `TouchLab`), not a bound that holds for every cache log.

Reading of the corrected forms. "The per-call NodeHit bound with no residual" is false as worded for a fixed history and every cache log: `leafC_one` shows the residual is at least 1 for a cache log holding a leaf address of the call, and in that case the first tree stage is not fresh (a key already in the cache is written again); the equality of the left side with 1 is not compiled in this round. A bound must average over the seeds and the derivation answers. The nearby true statements compiled here are `R3_call_nodehit` and `R3_call_nodehit_salt`, whose residual is exactly: (i) the mass that a stage salt equals the suffix of a key of the log before the stage (`LeafS`); (ii) the mass that the `2^18` salts of a stage are not pairwise distinct (`SaltInjS`, an explicit sum over at most 24 stages). Neither is bounded here. They are events of the table of the history, i.e. of the sampler's answers at the call's derivation addresses, against the lazily sampled cache of the prefix; bounding them is the staged-oracle bridge (round 160's `salt_log_law` route, rounds 8 to 10's `TouchLab3` and `vf_not_inj`) for `genR3`, which is not done. The bridge cannot be taken from `genR2_touch_free`: that theorem is about the staged oracle `Kst3` and carries `WOK`.

Not delivered, named:

* the campaign-level chain for `genR3` (padding to 24 stages or a stopping-time form) and the sum of the per-call bound over the `n` calls;
* the bound on `LeafS` and `SaltInjS` (the sampler law), hence the statement `genR2_touch_free` over `genR3`, hence the combined TouchLab + NodeHit term;
* the model's reply, the real program and the other events of the end experiment (`Outside`, salt collision across calls, `ALe` at the campaign level, `FreshKS`).

Out of scope (as briefed): the real program; any bit figure.

## Terms in units of 2^-100

Only the terms with a proved bound are tabulated. `nodeTotal` is round 11's (per call, `q_m = Q + (m-1) c + 6,291,457`, `c = 18,874,353`); the alias cell term is `24 * PalT / 2^256` per call (exact rational arithmetic, scratch script not committed). The leaf-cache term (`LeafS`) and the salt-collision term (`SaltInjS`) have no proved bound: not tabulated.

| n | Q | node term, all n calls | alias cell term, all n calls | sum of the two |
|---|---|---|---|---|
| 1 | 1 | 8.5e-34 | 3.6e-35 | 8.8e-34 |
| 1 | 2^40 | 7.6e-29 | 3.6e-35 | 7.6e-29 |
| 1000 | 1 | 6.5e-28 | 3.6e-32 | 6.5e-28 |
| 1000 | 2^40 | 7.6e-26 | 3.6e-32 | 7.6e-26 |

Every entry is a multiple of 2^-100 far below 1. No honest read is charged at `capMax`; the prefix budget `Qp` counts the whole view before the call's first tree. These two columns are not the NodeHit bound of a call: the residual chains are open. No bit figure is derived.

## Hypotheses

`alias_stage_mass`: `StructOK τ TT3 a`. `alias_stage_mass_free`, `OthK_le`, `R3_call_nodehit`: none. `R3_call_nodehit_after`: the prefix budget `Qp`. `structOK_of_inj`, `R3_call_nodehit_salt`: `D.tag ≠ 16` (the node tag differs from the leaf tag `0x10`; for `D.tag = 16`, use `R3_call_nodehit`). Nothing restricts what the adversary submits or queries beyond the count.

## Obligation note

Advances RR obligation 13 (NodeHit: the in-tree alias part is closed at the cell level; the cache part of the probability half is reduced to events of the salts) and RR obligation 15 (the per-call decomposition of the real run's tree stages at a parametric node tag). Closes none of obligations 13, 14, 15.

## Compiles

Search path: `RR-SALT-ROUND12-LEAN-PATH.txt` (sha256 ed26a619999cd14988f5847723380cab81b258998d696011289855ff4cad51e2, the round 11 environment, unchanged). Source revision of the compiled tree: cbdaadacd0f plus the new files. Cap per compile: MemoryHigh 6 GiB, MemoryMax 8 GiB, no swap. Receipts: `RR-SALT-ROUND12-RECEIPTS.json`. Each module has one check compile and one emit compile of the identical source, against the objects of the earlier modules by reference; no earlier object was recompiled. Earlier development compiles of `Oth` (type errors, then a heartbeat timeout from unfolding `TT3` inside the induction, fixed by proving the induction for an abstract tree) and of `Salt` (two tactic fixes) are not evidence; their replacements are the compiled sources below.

| module | source sha256 | attempt | exit | wall | peak RSS (KiB) | swap |
|---|---|---|---|---|---|---|
| AspisRRSalt12Alias (check) | 17874374c5cec56f3a670a0ddb84ae00a71db0cb9909251f577c7e2748f61d2a | rr-salt-s12-a1-d1 | 0 | 0:07.51 | 4799300 | 0 |
| AspisRRSalt12Alias (emit) | 17874374c5cec56f3a670a0ddb84ae00a71db0cb9909251f577c7e2748f61d2a | rr-salt-s12-a1-e1 | 0 | 0:06.79 | 4811848 | 0 |
| AspisRRSalt12Oth (check) | c0d0459df91c79707d7990a3cf3ed3e3d4955284e76bb9aa41e48aaa4f2d0b9d | rr-salt-s12-o1-d4 | 0 | 0:06.55 | 4811096 | 0 |
| AspisRRSalt12Oth (emit) | c0d0459df91c79707d7990a3cf3ed3e3d4955284e76bb9aa41e48aaa4f2d0b9d | rr-salt-s12-o1-e1 | 0 | 0:07.30 | 4824664 | 0 |
| AspisRRSalt12Salt (check) | d04cd07fd97bb9f5d22f547bd2020a541436ce23a1eb745fb5d4820caf1a7a24 | rr-salt-s12-s1-d4 | 0 | 0:04.67 | 4798212 | 0 |
| AspisRRSalt12Salt (emit) | d04cd07fd97bb9f5d22f547bd2020a541436ce23a1eb745fb5d4820caf1a7a24 | rr-salt-s12-s1-e1 | 0 | 0:05.31 | 4811680 | 0 |
| AspisRRSalt12Count (check) | 71a1f0a83617cf7d6ffbf03b111be339225568d04d512563aa9ebabb7498818a | rr-salt-s12-k1-d1 | 0 | 0:04.04 | 4783216 | 0 |
| AspisRRSalt12Count (emit) | 71a1f0a83617cf7d6ffbf03b111be339225568d04d512563aa9ebabb7498818a | rr-salt-s12-k1-e1 | 0 | 0:04.02 | 4791552 | 0 |

`#print axioms` (check compiles): `mem_log_keysT` propext, Quot.sound; `keys_casesT` propext; `dup_vallT`, `TT3_leaves_length`, `emptyT_fc` propext, Quot.sound; `alias_badT`, `alias_stage_mass`, `alias_stage_mass_free`, `not_fresh_decompT`, `OthK_le_gen`, `OthK_le`, `R3_call_nodehit`, `R3_call_nodehit_after`, `IndC_mono`, `LeafC_eq`, `leafIn_saltHit`, `structOK_of_inj`, `LeafC_le_LeafS`, `StructC_le_SaltInjS`, `R3_call_nodehit_salt`, `IndC_stage_index`, `SaltInjS_eq`, `leafC_one`: propext, Classical.choice, Quot.sound.

## Landing check

`review_landing.py HEAD origin/future-version` (head 22655cb8eb1): landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
