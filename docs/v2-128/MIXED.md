# Smaller signed proofs and V1 proof reuse

## 25 queries on 524,288 positions

The smaller layout reduces the proof by 20,992 bytes (19.91%) at a cost of 9,668 CU on the peak fixture. This keeps the same query screen and uses 32-byte digests. It retains the eight-limb Horner cost probe with four-limb fixture values and the 22-position privacy guards. See [the earlier limitations](OCT.md). No 128-bit security conclusion follows.

|Tree fanout from leaves to root|Proof bytes|Peak terminal CU|Signed cases|Test cap|
|---|---:|---:|---:|---:|
|Six levels of 8, then 2|105,415|1,288,544|8/8|1,299,999|
|Two levels of 4, then five of 8|96,423|1,294,885|8/8|1,400,000|
|Five levels of 4, then three of 8, initial kernel|84,423|1,306,576|8/8|1,400,000|
|Same smaller tree, optimized|84,423|1,298,212|8/8|1,299,999|

The authentication slots dominate proof length. For a tree of effective index depth d, with q distinct leaves, each occupied parent of fanout a contributes a−1 to the sibling count before subtracting q−1 overall. After consuming h index bits, at most min(q,2^max(0,d−h)) parents are occupied. Over the tested schedules the capacity is monotone up to q=25, so folded duplicates also fit. Applying this to depths 19, 19 and 17 yields 589, 589 and 484 slots. The fixed part is 31,239 bytes. The total is 31,239 + 32 × 1,662 = 84,423.

The verifier specializes each four-way single-child placement and checks adjacent canonical ranges together. Since floor(i/4) preserves order, a sorted permutation of the first two trees also sorts the folded positions. Keep the low-byte opening index and replace only the key's position. Ties may appear in a different order within a folded group. Equal folded indices still require identical leaf hashes. No sibling, opening or digest comparison is omitted. The verifier's final sumcheck already reconstructs its missing linear coefficient from the running claim. These savings come from the tree schedule and sorting, with no additional sumcheck compression assumed.

The result leaves only 1,788 CU below 1.3 million on these cases. Proof uploads are excluded. A wider hash, genuine semantic challenge widening and a larger fixture study remain necessary. Changing the tree grammar requires new authentication and transcript arguments even at fixed query count.

## What can carry over from V1

The reusable parts are at different levels. Unchanged Pool and wallet operations can retain local proofs if the translated code and types still match. The conservation argument, campaign bookkeeping and abstract probability lemmas can be reused with new concrete inputs. The payment relation, program boundaries and retry observations must be checked whenever a digest, field or encoding changes.

The new tree changes the host commitment, packed format, authenticated opening reconstruction, challenge derivation and collision accounting. New parameter instances are needed for query sampling, list recovery, both folds, the decoder bank and cost bounds. The existing guard and privacy certificate only treats 22 positions. Recompute the concrete rank and hiding arguments, then prove the adaptive transcript and retry joins. Widening Poseidon2 or changing the semantic field would expand the work to the statement, witness, trace, and their source refinements.

The [import scan](dependencies.txt) uses the 9,881 modules in SELECTION-RELEASE-20261208.tsv. It checks every source blob against its listed SHA-256 at the pinned commit, then scans the first 64 KiB for conventional import lines. It covers ten selected starting modules for prover, verifier, and fixed numerical and extraction proofs. There are 54 other direct importers. The combined transitive review set contains 8,274 modules including the ten starting modules. The preliminary 8,268 count used tip paths with 13 files missing and is superseded. This measures dependency exposure only. An unchanged client can import a changed module, and an independent file can embed obsolete V1 constants. The newer end-to-end branch work is outside that historical manifest. Neither a percentage of proofs to rewrite nor a labor estimate can be derived from these counts.

Prioritize stable model interfaces. Keep the wallet, payment relation, Pool state machine and public inputs fixed where security permits. Factor the query count, tree schedule and field bounds out of the abstract lemmas. Rebuild the V2 source correspondence, supply the new concrete instances and audit the composed claims before reusing any release conclusion.

## Reproduction

Use python3 generate.py 25 NEW_DIRECTORY mixed to emit the optimized source overlay. All twelve generated files matched [the measured Rust source hashes](mix84.sha256). In a disposable build layout as in OCT.md, use a clean sem.clean from the original semantic module, the unsigned.orig harness from native.py and retry.py and a private simulator signer directory. Run bash mix.sh 2233333 and bash mix.sh 22222333 in separate scratch copies. For the latter, copy crates/aspis-r1-cost-probe/src/one_tx.rs to mixed.orig, then run parent4.sh, finalscan.sh and shared_sort.sh with bash. Export QUERIES=25 and run LOW_CAP=1 bash signed.sh followed by bash low.sh. Reuse the same fixtures within each layout. All runs used isolated Linux scopes with 6 GiB high, 8 GiB maximum and no swap. The first host compile required an explicit depth index conversion. The two completed layout runs took 53.57 and 53.59 seconds. The final low-cap signed build and run took 10.00 seconds, peak process RSS 332,468 KiB, zero swaps. The 34 existing sBPF frame diagnostics persisted. No Lean release replay ran.

[96 KB receipts](mix96.csv) and [84 KB receipts](mix84.csv) record the proof and ELF hashes and per-transaction CU. All these rows used signature verification. Only the low rows used the sub-1.3M cap. The same eight proof hashes passed unchanged through every 84 KB optimization, including replay state checks.

Target not yet established.
