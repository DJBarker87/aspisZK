# Doubled domain with 24 and 25 queries

The strongest measured candidate under the current interpolation rule is 25 queries with the optimized eight-limb Horner probe. Its peak leaves 11,972 CU. It cannot accommodate the tested extra hash. These experiments measure isolated arithmetic and syscall costs using the same fixture semantics as [the 26-query study](README.md).

|Queries|Wire bytes|Query term in bits|Baseline peak|Fast8 peak|Fast8 strict passes|Extra hash peak|Fast8 with extra hash peak|
|---:|---:|---:|---:|---:|---:|---:|---:|
|[24](results24.csv)|61,959|126.69158|1,278,533|1,365,493|8/8|1,467,743|1,554,703|
|[25](results25.csv)|63,975|131.97170|1,301,068|1,388,028|8/8|1,498,336|1,585,296|
|[26](results.csv)|65,991|137.25192|1,324,446|1,411,406|6/8|1,528,076|unmeasured|

All new baseline cases passed. Both new extra hash variants failed all strict cases. Above-limit peaks came from a separate 2M diagnostic run. The 26-query study combined the standard WideExact kernel with the extra hash, so its combined figure is omitted here. The 25-query fast8 peak fell 23,378 CU compared with 26. The 24-query case frees another 22,535 CU.

## Numerical screen

For a single fixed set of at most 13,516 positions out of 524,288, the without-replacement query term is C(13516,q)/C(524288,q). The 25-query value is 0.063738 times 2^-128. The [40-row model](../../proofs/foundations/core/AspisNumeric.lean) includes two copies of the query cap in verifierCharge40_closed, one via the current capMax identity. If that structure survives, those copies together use 12.75% of a 2^-128 budget. The identity must be rederived when row caps change. A separate adversary term scales with Q. No per-attempt calculation here bounds a campaign.

Even with other rows improved, the existing 2^-126 extractor abort allowance alone exceeds 2^-128 at Q=0. An allowance is an upper bound, not a measured failure rate. The semantic rows, residual and final challenges, collision terms, bank and scan allowances, list bounds, and verifier read counts all need fresh analysis. The old 33-row uniform multiplier is not the 40-row accounting rule.

[screen.py](screen.py) also checks integer interpolation counts for higher multiplicities. It prints multiplicity, queries, both thresholds, both list caps, bad support, bits, and one and two copies relative to 2^-128. At 24 queries multiplicity five gives 128.73249 bits, but two copies exceed the budget. Multiplicity six gives 129.26139 bits, consuming 83.43% for two copies and raising the list caps from 143/141 to 276/270. The check only counts monomials and constraints. It supplies no enlarged-domain extraction or factor-budget theorem. Prefer 25 for the next proof experiment.

## Execution

Use separate scratch copies following [the build notes](README.md), including the external staged harness and its release cache. Run bash compare.sh 24 and bash compare.sh 25 in their respective copies. Each build used its own 6 GiB high, 8 GiB maximum, zero-swap scope. The 25-query compact split is 12 + 13 with slots 184/184/162 and 198/198/174. The merged verifier uses 357/357/309 nodes. The 24-query compact split is 12 + 12 with merged slots 344/344/298. The proof lengths passed the generated compile-time assertions.

The two base/fast8/hash runs took 107.05 and 107.53 seconds respectively, with peak process RSS 537,272 and 538,388 KiB and zero swaps. The fast_hash variant ran separately against cached proofs in 5.17 seconds for each count. Each sBPF build retained the 34 existing frame diagnostics. Both native fee withdrawals rejected fixture seed 1 before submission and used seed 2. The legacy guards cover the first 22 positions. No wider sampler, privacy proof, or authenticated wider digest was implemented.

Run python3 results.py . 25 base fast8 hash fast_hash in the 25-query scratch copy and substitute 24 for the other. The 64 cases were checked for identical proof hashes within each fixture and query count, strict results, diagnostic agreement where available, and unchanged replay state on success. No frozen release change or Lean replay.

See [wider parent measurements and extractor retry calculations](TREE-COST.md) for the follow-up.

Target not yet established.
