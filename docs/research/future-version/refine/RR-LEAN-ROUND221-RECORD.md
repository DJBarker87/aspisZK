Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`, through round 170's `RR_end_collision_partition` as applied to `genN`.
Terminal-arm target: NOT established. Round 217's `RR_end_N_comp_F` remains the strongest proved terminal-arm statement. This round delivers item 1 only (the mass of `DomainPrefixAnswer`). Items 2 and 3 are not delivered; `RR_end_N_comp_G` is not stated; `ProverFirstPaid` is neither proved nor refuted. Status: target not yet established.

# Round 221

One new module, `lean/refine/AspisRR221Domain.lean`. No earlier file is edited, no earlier premise or theorem is changed. `origin/future-version` was merged before compiling.

## Where the round stopped

Item 1 delivered. Item 2 (the forged transcript's row frames as `ChainAt` chains; the classification of honest-origin first reads) not started: it needs the structural theorem about the verifier rows' reads named in round 220, which no earlier file contains. Item 3 not started. No counterexample was found or sought.

## Theorems (`AspisRR221Domain.lean`, namespace `AspisRR.Round221`)

* `domain_agree`: two states whose leading 27 bytes are the domain prefix agree on the first 27 coordinates.
* `domain_card_of`, `domain_card`: at most `256^5` states are `DomainState`.
* `domain_density`: for every address and table, the mean over a fresh uniform state of `indicator (DomainState f)` is at most `1 / 256^27`.
* `dpa_mem`: `DomainPrefixAnswer log` iff some entry of the log has a `DomainState` answer.
* `dpa_hits`: for a log consistent with one function `H`, a domain answer in the log gives `hitsBad DomBad emptyTable log` (some FIRST read has a domain answer).
* `domain_first_read_mass`: for a program with first-read budget `Q` (`firstReads emptyTable (eval H p).1 <= Q` for every `H`), `lazyMean p emptyTable (indicator (hitsBad DomBad emptyTable v.1)) <= Q / 256^27`. Proof: `FS.lemmaA` with `epsilon = 1/256^27`.
* `domainPrefixAnswer_mass`: the same program and budget, `lazyMean p emptyTable (indicator ((exists H, forall q in v.1, q.2 = H q.1) and DomainPrefixAnswer v.1)) <= Q / 256^27`.

Mass term to be added to the charging table once: `Q / 256^27 = Q * 2^-216`, with `Q` the first-read budget of the run (the existing budget; cache hits are not charged, so the answer count is the first-read count). In units of 2^-100 this is `Q * 2^-116`: negligible at `Q` up to about 2^40 (below 2^-75 of a unit).

What this establishes: a model-level mass bound on lazy-oracle logs. The event is about answers only; the statement restricts nothing the adversary submits or queries. The consistency conjunct is the property of every oracle log; consumers (`chain_binding_cross`, `frame_binding`) already carry it as `forall q in v.1, q.2 = H q.1`. What it does not establish: anything about forged frames, the honest prover, `ProverFirstPaid`, the real program, or any bit figure.

## Sizes (units of 2^-100)

No restated theorem exists. Round 220's conditional figures are unchanged, with the new term below added: `n = 1, Q_H = 0`: 0.150 to 0.1507 conditional on `ProverFirstPaid`, proved bound 0.314 (`RR_end_N_comp_F`); `n = 1000, Q_H = 0`: 0.150 to 0.1507 conditional, proved about 163.8; `n = 1000, Q_H = 2^40`: about 3.11 * 10^10 either way. These are not theorems of this round.

## Hypotheses

`domain_first_read_mass`, `domainPrefixAnswer_mass`: the first-read budget `Q`. No other premise.

## Receipts

`RR-LEAN-ROUND221-RECEIPTS.json`; search path `RR-LEAN-ROUND221-LEAN-PATH.txt`. Cited attempt `rr-r221-Domain-a11`: exit 0, swap 0, cgroup MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0, peak RSS about 4.5 GiB, under 2 seconds. `#print axioms` of every new theorem: `[propext, Classical.choice, Quot.sound]` or a subset. No raised heartbeat, recursion or memory limit; one declaration (`domain_card`) has `set_option linter.constructorNameAsVariable false`, because the linter, not elaboration or the kernel, exceeded the default recursion depth on the concrete state type. Development attempts not cited: `Domain-a1` to `a10` (ambiguous `Byte`, missing decidability instance, unification of a `Finset.filter` term against the concrete state type exceeding recursion depth, restructured through the abstract `card_le_of_injOn` and `domain_card_of`). Reused: every import. The module was not emitted; nothing imports it.

## Obligation list after round 221

1. to 8. as after round 186.
9. as after round 220.
10. as after round 186.
11. as after round 196.
12. as after round 189.
13. as after round 220, except: the mass bound of `DomainPrefixAnswer` is CLOSED (`domainPrefixAnswer_mass`, term `Q / 256^27`). Open: `ProverFirstPaid` for the real prover outside `Coll` and `DomainPrefixAnswer`; the forged row frames as `ChainAt` chains (structural theorem about the verifier rows' reads); the classification of honest-origin first reads; the restated FreshKS bound.
14. as after round 191.
15. as after round 196.
