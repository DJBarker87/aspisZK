# RR-SALT round 11: genR3 (every attempt, all three families, parametric node tag); the call as a lazy chain; the node-address half of NodeHit

Status: target not yet established. Redirect resistance of observed proofs: not established.

Pin of record for the wallet and client source: 881b95545d0 (no source is read or changed in this round).

## What was proved, what stays open

Three new modules, X20 environment. Every `#print axioms` is `propext`, `Classical.choice`, `Quot.sound` or a subset; no axiom, no `sorry`, no `native_decide`. No earlier file is edited; the earlier rounds' objects are reused by reference.

Item 1 (delivered). `genR3` and the tree laws at a parametric node tag.

* `AspisRRSalt11TreeT.lean`: `programT τ` (round 176's tree program with node address `nodeAddrT τ`), `logT τ` (round 178's partial-sample log), `product_lawT`, `tree_at_cacheT`, `tree_at_cache_badT`, `lazyHT` / `sampHT`, `chain_lawHT` (round 201's `chain_lawH`). `programT_default` and `logT_default`: at `τ = 0x12` they are the earlier program and log. The proofs are those of rounds 178, 179 and 201 with the tag substituted. The only hypothesis on the installed table is that it has no entry at a node address of tag `τ`.
* `AspisRRSalt11Code.lean`: `genR3 D tape C dec` is `VisitTrace.experiment` over `VisitTrace.game` with the sampler `sampleR` of round 3 UNCHANGED and the new published code `callCodeR3`. The code recomputes the stopping attempt `a = accIdx ..` from the table and runs attempts `0 .. a` in order (`nAttempts D tape h = a + 1 <= 8`, `nAttempts_le`). Attempt `k` is the tree of family 0, the tree of family 1, the read of the challenge address, the tree of family 2 (`midC`, `addrC`, `updC`: stage `s = 3k + f`). Every tree is the perfect height-18 tree `TT3` over `famAddr f pay salt` with salts the table answers at the attempt's own derivation addresses (`salt3`), internal nodes read at `nodeAddrT D.tag`. An exhausted call reads all eight attempts' trees and returns `none`; any other call returns `pubF`. The free data `R3Data` (per-attempt public data and acceptance, the node tag, the challenge address `chal m k r0 r1`, the payload words `payW m k f earlier u`, the reply `pubF m seeds a log`) are arbitrary functions: payload words depend on the oracle only through the call's own chain (the roots and challenge obtained earlier in the same attempt), so no `WOK`-style premise occurs in anything below. `genR3_ask_first`, `callCodeR3_congr` (the code of call `m` reads the tape only at coordinate `m`), `erase_genR3`.

Item 2 (call level delivered; campaign level NOT delivered).

* `chainProg` / `lazyGT` / `lazy_chainProg` (generic): the program of a chain of tree stages and its lazy law as round 201's `lazyG` with the tag. `lazy_callCodeR3`: for every `D`, tape, history, score and table, the lazy law of the code of one call is `lazyGT` over its `3 * nAttempts` stages. `lazyGT_le_split` and `R3_call_split`: the run of one call is at most the fresh chain plus the non-fresh mass, for any score at most 1.
* Not done: the decomposition of the whole campaign (adversary reads, honest calls and the terminal verifier, the analogue of round 201's `genN_chain` over `St`, `midS`, `runS`). Because a call has between 3 and 24 tree stages depending on the stopping attempt, the number of stages of the campaign is data dependent, so round 201's fixed-length chain does not transfer verbatim; it needs stages that may skip the tree. `R3_call_node_after` below avoids the need for the campaign chain for this one event by taking an arbitrary prefix program.

Item 3 (the node-address half proved; the rest named, not proved).

* `nodeHit_partialT` (round 201's `nodeHit_partial` at every tag, same hypotheses and term `Q * 262143 / 2^256`): by `nodeInputsPT_eq_map`, the node addresses at tag `τ` are the node addresses at tag `0x12` with the first byte replaced, and every node address begins with `0x12`, so a list of `Q` addresses at tag `τ` maps to a list of `Q` addresses at tag `0x12`. `node_sample_mean`: the same for a sampled tree with nothing installed (`emptyT`), every tag: a fixed list of at most `Q` addresses contains a node address with mass at most `Q * 262143 / 2^256`.
* `chain_node_bound` / `chain_node_bound_lazy` (generic over `mid`, `addr`, `upd`, any tag, any tree with 262143 internal nodes; hypothesis: every stage program reads at most `mu` addresses on every complete oracle, a query-count budget): for `vl` the log before the first stage, `|vl| <= q`, the mass that some stage of the chain is not fresh is at most `sum_{j<k} nbT(q + mu + j (mu + cells)) + OthK k y vl`, where `nbT n = n * 262143 / 2^256`. `OthK` is the mass, along the sampled chain, of the first non-fresh stage whose failure is NOT a node address of the tree in the cache before it (concrete definition at `Node.lean:174`: a leaf address in the cache, or an address twice in the stage's own log, as in round 205's `not_fresh_decomp`, not ported here).
* `R3_call_node` (every `D`, tape, history, cache log `vl` with `|vl| <= q`): the mass that some tree stage of one call of `genR3` is non-fresh is at most `nodeTotal q + OthK ..`, with `nodeTotal q = (24 (q + 1) + 524288 * 276) * 262143 / 2^256` (24 stages, each stage program one read, each tree log 524287 entries). `R3_call_node_after`: the same averaged over an arbitrary prefix program `Pre` (adversary reads, earlier honest calls, the sampler of this call) whose view has at most `Qp` entries on every complete oracle: at most `nodeTotal (|vl0| + Qp) + ` the averaged `OthK`. Statement read in full: the left side is `lazyMean Pre (cacheWrites vl0 empty)` of the call's `lazyHT` with value 1 on a non-fresh stage and cache `cacheWrites p.1 (cacheWrites vl0 empty)`; no hypothesis on the call's data `D`, its tape, or the history `hh p`; the only hypothesis is the budget `Qp`.
* The node half does not depend on the seeds: the node answers are the sampled cells (the lazy chain), averaged by `chain_lawHT`, and the term is `Qp`-linear. The seeds enter through the leaf addresses (salts), hence through `OthK`, whose leaf-cache part is the `TouchLab` / `LFe` event of rounds 9, 10 and 206 and whose in-tree alias part is round 206's `alias_mass`; neither is restated for `genR3` here.
* Counterexample check: no stated item was false as worded. Round 10's `nodeHit_const_mass` (a fixed background oracle) is the reason the node answers are averaged through the chain; the bound above is exactly that average. No tag-distinctness (`τ ≠ 0x10`, `τ ≠ 0x61`) is assumed; a node address equal to a leaf address would be a failure inside `OthK`.

Open, and where this round stopped:

* the campaign-level chain for `genR3` (variable stage count) and its use for the full experiment;
* `OthK`: the leaf-cache part (`TouchLab` for `genR3`, the staged-oracle bridge) and the in-tree alias part, for `genR3`;
* `genR2_touch_free` still carries `WOK`; its restatement over `genR3` (whose payload is chain-dependent) is not done; the `WOK`-free statement in this round is the node half;
* the remaining events of the end experiment for the real census (`Outside`, salt collision, `ALe`, `FreshKS`);
* the model's reply is an arbitrary function `pubF` of the call's reads and seeds, and acceptance is a function of the sampler's answers (as in `genR2`); the real program and the round 163 published code of `genR2` are out of scope.

Out of scope (as briefed): the real program; any bit figure.

## Terms in units of 2^-100

Per call, `nodeTotal q / 2^-100` with `q` the number of entries before the call's first tree: `q_m = Q + (m-1) c + 6,291,457`, `c = 18,874,353` entries per honest call at most (6,291,457 sampler, 12,582,888 tree reads, 8 challenge reads), `Q` the adversary's query count. Exact rational arithmetic (scratch script, not committed). Only the node half; `OthK` is not bounded.

| n | Q | node term of the first call | node term, all n calls |
|---|---|---|---|
| 1 | 1 | 8.5e-34 | 8.5e-34 |
| 1 | 2^40 | 7.6e-29 | 7.6e-29 |
| 1000 | 1 | 8.5e-34 | 6.5e-28 |
| 1000 | 2^40 | 7.6e-29 | 7.6e-26 |

Each entry is a multiple of 2^-100 far below 1. The term is linear in `Q` and in the number of honest calls ahead of the call. No honest read is charged at `capMax`; the budget `Qp` counts the whole view before the call's first tree, honest reads included, at about 2^-233 each. No bit figure is derived.

## Hypotheses

`R3_call_node`: none beyond `|vl| <= q`. `R3_call_node_after`: the prefix budget `Qp`. `chain_node_bound`: `internal T = 262143` (proved for `TT3`: `TT3_internal`, `TT3_cells`) and the stage-program read budget `mu` (`midC_budget`: 1). Nothing restricts what the adversary submits or queries beyond the count.

## Obligation note

Advances RR obligation 15 (transport to the real per-attempt derivation: the real run's program with every attempt, all three families, the real node tag as a parameter, chain-dependent payloads) and RR obligation 13 (NodeHit: the probability half, node-address part, averaged through the lazy chain). Closes none of obligations 13, 14, 15.

## Compiles

Search path: `RR-SALT-ROUND11-LEAN-PATH.txt` (sha256 ed26a619999cd14988f5847723380cab81b258998d696011289855ff4cad51e2, the round 10 environment). Source revision of the compiled tree: 2e0830248f9 plus the new files. Cap per compile: MemoryHigh 6 GiB, MemoryMax 8 GiB, no swap. Receipts: `RR-SALT-ROUND11-RECEIPTS.json`. Each module has one check compile and one emit compile of the identical source, against the objects of the earlier modules by reference; no earlier object was recompiled. Intermediate development compiles of `Code` and `Node` (type errors in the first drafts: a missing open, a `simp` that made no progress, a final `linarith` that needed `nbT` unfolded) are not evidence; their replacements are the compiled sources below.

| module | source sha256 | attempt | exit | wall | peak RSS (KiB) | swap |
|---|---|---|---|---|---|---|
| AspisRRSalt11TreeT (check) | d13bb7b72f69252dee20e44bbcf1c01ad52631a2eb5d9325b5c09c2228ee4b59 | rr-salt-s11-t1-d1 | 0 | 0:02.26 | 4787580 | 0 |
| AspisRRSalt11TreeT (emit) | d13bb7b72f69252dee20e44bbcf1c01ad52631a2eb5d9325b5c09c2228ee4b59 | rr-salt-s11-t1-e1 | 0 | 0:02.44 | 4797200 | 0 |
| AspisRRSalt11Code (check) | 0f24ab51273a6646ce27870547b3873ca90aceaaef6b8367c1857d83678d35a1 | rr-salt-s11-c1-d7 | 0 | 0:02.25 | 4786808 | 0 |
| AspisRRSalt11Code (emit) | 0f24ab51273a6646ce27870547b3873ca90aceaaef6b8367c1857d83678d35a1 | rr-salt-s11-c1-e2 | 0 | 0:02.24 | 4801488 | 0 |
| AspisRRSalt11Node (check) | f1f2d9fb461c8cf85881d5811b9f11640ea6c64b9ec3affd3815eb3a9210989f | rr-salt-s11-n1-d9 | 0 | 0:03.15 | 4816016 | 0 |
| AspisRRSalt11Node (emit) | f1f2d9fb461c8cf85881d5811b9f11640ea6c64b9ec3affd3815eb3a9210989f | rr-salt-s11-n1-e2 | 0 | 0:03.60 | 4822052 | 0 |

`#print axioms` of the main theorems (check compiles): `programT_default` propext, Quot.sound; `logT_default` propext; `chain_lawHT`, `lazy_chainProg`, `lazy_callCodeR3`, `erase_genR3`, `callCodeR3_congr`, `genR3_ask_first`, `nodeHit_partialT`, `node_sample_mean`, `chain_node_bound`, `chain_node_bound_lazy`, `lazyGT_le_split`, `R3_call_split`, `R3_call_node`, `R3_call_node_after`: propext, Classical.choice, Quot.sound.

## Landing check

`review_landing.py HEAD origin/future-version` (head 903bc93e981): landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
