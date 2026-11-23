# RR-SALT round 14: cache-value invariance of the leaf-cache chain, and one call's NodeHit with the real cache log

Status: target not yet established. Redirect resistance of observed proofs: not established.

Pin of record for the wallet and client source: 881b95545d0 (no source is read or changed in this round).

## What was proved, what stays open

Two new modules, X20 environment, every `#print axioms` is `propext`, `Classical.choice`, `Quot.sound`; no axiom, no `sorry`, no `native_decide`, no raised limit. No earlier file is edited; earlier objects are reused by reference.

Proved:

* Item 1 (delivered). The leaf-cache chain `ChainL` of round 13 depends on the cache log only through the set of 32-byte suffixes of its keys. `ChainL_suf` (`AspisRRSalt14Inv.lean`:196): if `SufEq (vl.map Prod.fst) (vl2.map Prod.fst)` and the two start states have the same stage index and roots, `ChainL D m σ k y vl = ChainL D m σ k y2 vl2`, for every `k`, `σ`, call `m`, and every program data `D`. `ChainL_vals` (250): two logs with the same list of keys and arbitrary values give the same chain. This is the stated form of item 1 (same keys, any values) and a little stronger (same suffix set).
* The monotone form. `ChainL_sub` (308): if the key suffixes of `vl` are contained in those of `vl2`, then `ChainL ... vl <= ChainL ... vl2`. It is needed because the keys of the call's own sampler reads, which are in the real cache log, depend on the stopping attempt and hence on the derivation answers; their suffixes are contained in the suffixes of the reads of all eight attempts.
* Item 2, first part (delivered). `R3_call_nodehit_mean_sub` (`AspisRRSalt14Call.lean`:44). For `h0`, `tape` with `DerivInj`, node tag not `0x10`, any family of cache logs `vlf : (Fin 24 -> Om1) -> List (Bytes x State)` and any list `kfull` of keys with `SufSub ((vlf ω).map fst) kfull` for every `ω`, `|vlf ω| <= q` and `|kfull| <= q`: the mean over the salt matrix `ω` of one call's NodeHit event (the `lazyHT` quantity of round 13, run on `h0` with its derivation answers replaced by `ω`, cache `cacheWrites (vlf ω) emptyT`) is at most `nodeTotal q + Bk q 24 + 24 C(2^18,2)/2^256 + 24 PalT/2^256`, the bound of round 13. Before/after: round 13's `R3_call_nodehit_mean` took one fixed log `vl`; the new theorem lets the log carry the call's own sampler reads (values `ω`, attempts up to the stopping attempt), the only structural addition being the containment of key suffixes in a fixed list and the length bounds.

Not delivered (stop point):

* Item 2, the view independence for `genR3`: that the real experiment's cache log and history before call `m` have the form required by `R3_call_nodehit_mean_sub` (the part of the log before the call's sampler reads does not depend on `ω`, apart from the seed-touch and first-read events), and the application of the call-level mean inside `genR3`'s own mean. The analogues of round 9's `touch_to_ref`, round 193's `seed_independent_view` and `mean_split_coord` for the value-level run `genR3` (the prefix program of a call in `VisitTrace.game`, the sampler `sampleR` with its adaptive stopping, then the code `callCodeR3`) were read but not started. Nothing in this round is a statement about `genR3`'s experiment: `R3_call_nodehit_mean_sub` is a statement about a prefix-independent cache family and a background history.
* Item 3, the campaign sum over `n` calls and the combined TouchLab + NodeHit theorem. Not started; it depends on item 2.

## The corrected form, and why no counterexample was needed

The brief words item 1 as "the chain depends on the cache log only through its set of keys". As worded this holds, and holds for the set of key suffixes. The point that needs care is that the chain reads the VALUE of a cache entry in one place, the stage program's read of the challenge address; with a cached value the next tree's leaf-address payload differs from the one under a fresh sample. The proof shows the rest of the chain is insensitive to that: the indicator reads leaf addresses only through their 32-byte suffix, which is the stage salt, and the tree samples of two address functions with equal suffixes are identified by `trEquiv` (identity on the cells). So a cached value and a fresh uniform value give the same mass. No hypothesis on the challenge function `chal` or the payload words `payW` is used.

## Statements

* `SufSub k k2`, `SufEq` (`AspisRRSalt14Inv.lean`:43, 47): every key of `k` has a key of `k2` with the same 32-byte suffix; both directions.
* `trS`, `trEquiv`, `trS_log` (96, 116, 123): the bijection of the sample spaces `PartialTree.Samples a emptyT T` and `... a' ...` that is the identity on cells; roots are equal, logs are related entrywise with equal key suffixes and equal values when `a` and `a'` have equal suffixes at every index.
* `lazy_mid_inv`, `lazy_mid_le` (170, 294): the lazy read of the stage program at a cache is the same (resp. at most) when the continuation does not depend on the read value.
* `ChainL_suf` (196), `ChainL_vals` (250), `ChainL_sub` (308): as above. By induction on the number of stages: the first stage's lazy read (`lazy_mid_inv`), the indicator (`saltHit_iff`), the tree mean transported along `trEquiv` (`mean_equiv`), the induction hypothesis at the next stage with the log extended by the stage-program view and the tree log (`SufEq.append`, `sufEq_of_forall2`).
* `R3_call_nodehit_mean_sub` (`AspisRRSalt14Call.lean`:44): as above; round 13's proof with the pointwise bound taken at `vlf ω`, then `ChainL_sub` to the fixed log `kfull` with dummy values, then round 13's `chain_mass` and `nonInj_mass`.

## Terms in units of 2^-100

Arithmetic of the stated per-call terms, summed over `n` calls with `q_m = Q + (m - 1) * 18,874,353 + 6,291,457` (round 11's cache growth, as in rounds 12 and 13); exact rational arithmetic, scratch script not committed. Columns: node, leaf-cache (`Bk q 24`), salt-collision, alias cell: round 13's per-call terms. Touch: round 9's `genR2_touch_mass3` term `8 q_m/(2^256-1) + 6,291,456 q_m/2^256` per call (the same `q_m` used as the view budget, which over-counts it). Seed collision `C(8n,2)/(2^256-1)` and salt-vector collision `C(6,291,456 n, 2)/2^256`: once per experiment (round 10's `genR2_touch_free`). Honest reads are charged at no more than their own cache entry; nothing is charged at `capMax`.

| n | Q | node | leaf-cache | salt-collision | alias | touch | seed collision | salt-vector collision | sum |
|---|---|---|---|---|---|---|---|---|---|
| 1 | 1 | 8.49e-34 | 8.49e-34 | 9.03e-36 | 3.61e-35 | 4.33e-34 | 3.07e-46 | 2.17e-34 | 2.39e-33 |
| 1 | 2^40 | 7.57e-29 | 7.57e-29 | 9.03e-36 | 3.61e-35 | 7.57e-29 | 3.07e-46 | 2.17e-34 | 2.27e-28 |
| 1000 | 1 | 6.50e-28 | 6.50e-28 | 9.03e-33 | 3.61e-32 | 6.50e-28 | 3.50e-40 | 2.17e-28 | 2.17e-27 |
| 1000 | 2^40 | 7.64e-26 | 7.64e-26 | 9.03e-33 | 3.61e-32 | 7.64e-26 | 3.50e-40 | 2.17e-28 | 2.29e-25 |

Every entry is a multiple of 2^-100 far below 1. The sums are arithmetic of component bounds. They are NOT a campaign theorem: the experiment-level independence (item 2) and the sum over calls (item 3) are not compiled, and the `Outside`, campaign-level cell alias and `FreshKS` terms are not in the table. No bit figure is derived.

## Hypotheses

`ChainL_suf`, `ChainL_vals`, `ChainL_sub`: none beyond the stated relations between the two logs and start states. `R3_call_nodehit_mean_sub`: node tag differs from `0x10`; `DerivInj D tape h0.replies.length` (derivable from distinct seeds by round 13's `derivInj_of_seeds`; failure is the seed-collision event of rounds 7 and 196); `SufSub ((vlf ω).map fst) kfull` for every `ω`; `|vlf ω| <= q`; `|kfull| <= q`. The cache family and the background history `h0` are fixed in their dependence as stated: whether the real experiment's pre-call log has this form is the open item 2. Nothing restricts what the adversary submits or queries; `q` is a count of log entries.

## Obligation note

Advances RR obligation 13 (NodeHit): the probability half of one call now holds for a cache log that carries the call's own sampler reads, so round 13's open item (a) is closed; item (b) (view independence for `genR3`) stays open. Advances obligation 15 (the salt law of `genR3` against the lazy cache) at call level only. Closes none of obligations 13, 14, 15.

## Compiles

Search path: `RR-SALT-ROUND14-LEAN-PATH.txt` (sha256 ed26a619999cd14988f5847723380cab81b258998d696011289855ff4cad51e2, unchanged from round 13). Source revision of the compiled tree: the merge of the round 13 review with the current `origin/future-version`, plus the new files. Cap per compile: MemoryHigh 6 GiB, MemoryMax 8 GiB, no swap. Receipts: `RR-SALT-ROUND14-RECEIPTS.json`. Each module has one check compile and one emit compile of the identical source; no earlier object was recompiled. Development compiles that failed (tactic errors) are not evidence; their replacements are the sources below.

| module | source sha256 | attempt | exit | wall | peak RSS (KiB) | swap |
|---|---|---|---|---|---|---|
| AspisRRSalt14Inv (check) | 9c4dcc595c1e432d457dc0cf30304d2d214d7d657e909ece8ec448df808dc2a0 | rr-salt-s14-i1-d5 | 0 | 0:03.85 | 4801148 | 0 |
| AspisRRSalt14Inv (emit) | 9c4dcc595c1e432d457dc0cf30304d2d214d7d657e909ece8ec448df808dc2a0 | rr-salt-s14-i1-e1 | 0 | 0:03.81 | 4813432 | 0 |
| AspisRRSalt14Call (check) | 05571556fa95cc5a39d907b1a7712d9f1db3fd3b923ade185f29da57dd57b075 | rr-salt-s14-k1-d3 | 0 | 0:05.01 | 4793684 | 0 |
| AspisRRSalt14Call (emit) | 05571556fa95cc5a39d907b1a7712d9f1db3fd3b923ade185f29da57dd57b075 | rr-salt-s14-k1-e1 | 0 | 0:03.93 | 4800200 | 0 |

`#print axioms` (check compiles): `ChainL_suf`, `ChainL_vals`, `ChainL_sub`, `R3_call_nodehit_mean_sub`: propext, Classical.choice, Quot.sound.

## Landing check

`review_landing.py HEAD origin/future-version`: landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
