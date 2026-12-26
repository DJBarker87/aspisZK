# Aspis V2 on main

The candidate combines the [four V2-PIN-6 programs](pin18/pin18-elf.tsv) with [client R13](WALLET13.md). The browser and command-line wallets default to an expiry window of 900 slots. When several notes are needed, the wallet requests approval for a series of payments. Each payment has its own proof and fee, and the program verifies the proof and settles the payment in one transaction after staging.

## Source and layout

I applied the [two overlays](relocate/overlays.tsv) in order during [relocation](RELOCATE.md). The [source manifest](relocate/main-files.sha256) covers 794 files. Of the [419 translation inputs](relocate/closure-sources-main.sha256), four README files and one comment in a test differ from the development layout. The four rebuilt ELF files match the program pin, and all twelve [raw Lean files](pin18/pin18-raw-lean.sha256) match the pinned translations.

| Input | Git object |
| --- | --- |
| Parent on main | `62af32d6be564fd9799d6a03e4af473e1268a895` |
| Development revision | `a4bc4e101ee38bacf28d98daaff42f6966d6b215` |
| Replay revision on BUILD_HOST | `62bef030ef76362b6fbf9770c6532b15abf2b2ca` |
| Replay input tree | `07044d70c8e401ef43e3eeaf4aa786ed051089e1` |

The development directory contained 6,152 files totalling 148,306,316 bytes. After moving four crates and removing [92 entries](relocate/proofs-pruned.txt), the replay input under `proofs/v2` contained 5,974 files totalling 145,197,193 bytes. The [V1 removal list](relocate/v1-removed.txt) and the [list of replaced documents](relocate/docs-removed.txt) record the changes from main. The link at `docs/v2-128` preserves the paths in the existing receipts.

I compared a fresh relocation with the recorded Git tree. Only the root README and RELOCATE.md differed among 6,870 files. After the comparison I updated the documentation, excluded the separate goals assessment and the V1 RPC reconstruction archive, removed contact addresses and local paths from metadata and records, and added the selections, audits and receipts below. The Rust implementation and the Lean sources compiled in the replay are unchanged.

## Lean replay

On BUILD_HOST, `bash proofs/v2/release1/replay.sh` ran from a clean checkout with an empty work directory. Lean 4.36.0-rc2 compiled up to three modules concurrently, each with one worker. The replay read the precompiled BCHLink, Aeneas and Mathlib dependencies. All [ten steps](release1/results-main/steps.tsv) exited 0. The [2,788 compilation receipts](release1/results-main/runs-release1.tsv) include the source digest, exit status, elapsed time, peak resident memory and swaps for each module. The peak below is the largest process RSS.

| Target | Exit | Wall time (s) | Peak RSS (KiB) | Swaps |
| --- | ---: | ---: | ---: | ---: |
| Full replay | 0 | 7,547 | 7,232,892 | 0 |
| [Base audit](release1/AuditBase.lean) | 0 | 1.99 | 4,764,364 | 0 |
| [Arithmetic audit](release1/AuditArith.lean) | 0 | 2.02 | 4,980,080 | 0 |
| [Joint audit](release1/AuditJoint.lean) | 0 | 2.20 | 5,501,916 | 0 |

The replay reproduced every axiom set in the [49 reference rows](auditfix/axioms-pin6.tsv). Across the 181 distinct declarations in the four replay audits, the union of the names printed by `#print axioms` equals the [same 86 names](release1/results-main/axioms-union.tsv). The [39 declarations cited in the public documents](release1/results-main/headlines.tsv) also have that union. I checked these declarations separately against the replay objects because the base and joint packages resolve the note modules differently and the arithmetic and wallet proofs define overlapping names.

The [manifest checks](replay/README.md) compare the cited declarations with the sources and the replay receipts. To repeat the three focused audits after a replay, retain the [replay environment](../../REVIEWERS.md#replaying-the-lean-proofs) and run `bash proofs/v2/release1/check_headlines.sh`. The [trust assumptions](../../TRUST.md) and [open obligations](../../docs/COVERAGE.md#what-remains) apply to the composed results.

## SHA-256 digests

| Record | SHA-256 |
| --- | --- |
| Rust-side manifest | `af53a9949f3e1bacb6ff886095cab9410e3a89010390a9653e7e0a66ec8b3a87` |
| Translation input manifest | `9e883d25098ed49f110f2231f5590cbe6aff6abc25d7391fe7c5981c7558de3c` |
| Compilation receipts | `21135b3742fb7f18718cf221eb001cd8f9c789ea66a45aa9a9d8d13bba259adb` |
| Axiom union | `2fa23b5b2da329f4daad3b3e966a76a48d625a05214bef7a54c5b195f6fcd919` |
| Focused audits | `a7a5425f5eaa6c85185ab59c6e6224d1d3b0b04190d8cea1e1e5f02ba63b25df` |
