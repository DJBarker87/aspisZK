# Lean sources, manifests and axiom checks

This directory holds the Lean 4 module manifests, headline declaration tables, compilation receipts and `#print axioms` check scripts for Aspis.

In the 1 January 2027 release replay at source revision `1663b9bd2f84ee8b6103b521e5aed6b14026e2c0`, all 3,277 dependency-closure modules and 5 standalone `#print axioms` check modules (3,282 compilations in total) compiled from empty object directories with exit status 0 and 0 swaps in 22,300.05 summed module-seconds at 7,188,800 KiB (6.86 GiB) peak single-module RSS ([Checking Aspis](../../../REVIEWERS.md#replaying-the-lean-proofs)). That closure extends the baseline modules with the 16 [`solmath-fields`](https://crates.io/crates/solmath-fields) 0.1.0 crate, pool Poseidon2 equivalence and `AS2L` deposit-limits frame modules plus the ported verifier, pool and completeness modules. Across all 283 checked declarations, `#print axioms` reports the exact 86-name baseline (3 standard Lean axioms and 83 equation-free Aeneas externals) with zero extra axioms and zero differences on shared declarations.

Within this directory, [HEADLINES.tsv](HEADLINES.tsv), [SELECTION-RELEASE.tsv](SELECTION-RELEASE.tsv) and [SELECTION-V2.tsv](SELECTION-V2.tsv) catalogue the base Lean declarations and dependency order alongside [runs-release1.tsv](../release1/results-main/runs-release1.tsv). The 30 December 2026 baseline replay manifest, headline list, receipts and drivers remain alongside them in [the December 2026 module selection](SELECTION-PIN9.tsv), [the December 2026 headline list](HEADLINES-PIN9.tsv), [the December 2026 run receipts](runs-pin9.tsv), [the December 2026 axiom table](axioms-pin9.tsv), [the December 2026 summary](SUMMARY-pin9.txt), [the replay driver](replay_pin9.py) and [the receipt collector](collect_pin9.py) ([REPLAY9.md](../REPLAY9.md)).

From the repository root, run the two repository manifest and theorem-link checkers:

```sh
python3 -B proofs/v2/replay/build_manifest.py --check
python3 -B proofs/v2/replay/check_main.py
```

The first command verifies the committed repository module digests and headline declaration map. The second command cross-checks every `.lean` line-range link across the root [README.md](../../../README.md), [Checking Aspis](../../../REVIEWERS.md), [TRUST.md](../../../TRUST.md) and [docs/COVERAGE.md](../../../docs/COVERAGE.md) against the recorded `#print axioms` tables to confirm that every linked declaration stays within the 86-name baseline.
