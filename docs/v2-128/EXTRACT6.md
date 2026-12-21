# Extracting two PIN-5 payments from oracle queries

I recorded the prover's hash calls for the linked transfer and withdrawal. In Lean I recovered both spend witnesses from ordered subsets of those calls, using the metered D1 reader with a specified scan order. For the original batch reader on the complete recordings I proved a conditional result. I checked the conditions separately in Rust. A formal derivation of those conditions from the archived bytes remains open.

## The recordings

I used the deterministic [PIN-5 chain harness](pin5/v2_pin5_chain_fixtures.rs) and a [host overlay](extract6/capture.py) that records the generic hash callback on one thread. I recorded each call from the start of proof generation to its return, including salt derivation, tree construction, transcript calls and repeated calls during opening. Each record contains the input length as a little-endian 32-bit integer, the concatenated input and the 32-byte answer. The resulting proofs agree byte for byte with steps two and three of the [linked chain](b3replay/chain-fixtures). These fixtures contain synthetic private data.

I measured the following costs in signed LiteSVM runs. For each payment I verified the proof and settled through the pool in one transaction after staging. Both runs passed 672 of 672 mutation checks. Replaying each payment left the state unchanged. I made no changes to either on-chain program.

| Payment | Hash calls | Recorded bytes | Packed bytes | Verification and settlement CU |
|---|---:|---:|---:|---:|
| [Transfer](extract6/transfer.roq) | 18,937,114 | 3,289,815,025 | 10,191,759 | 1,252,748 |
| [Withdrawal](extract6/withdrawal.roq) | 18,937,114 | 3,289,815,025 | 10,191,759 | 1,264,808 |

For each of the three complete tree runs I stored 256 initial salt and leaf pairs and the root. I kept every intervening and trailing record verbatim. To [expand a run](extract6/codec.rs) I interpolate from the recorded evaluations, regenerate the salted leaves in callback order and recompute every internal hash. For the folded tree the first 64 leaves already contain 256 evaluations. I checked both expanded streams against the originals with `cmp`. The [SHA-256 manifest](extract6/logs.tsv) covers the streams, archives and payment proofs. The [replay record](extract6/replay.log) includes all six roots.

## What I proved in Lean

In [the payment theorem](extract6/Chain.lean) (`payments`) I separate acceptance on the existing 2,517-entry exchange from extraction on the prover log. For each offer the reader uses 190 transcript calls and 524 calls from each tree. The latter comprise 256 salted leaves, 255 parents and 13 further ancestors. The list contains 1,762 distinct calls in reverse chronological order, as required by the model. I recover the transcript through the forward index and descend 21 levels through the digest index, respecting the cutoff at root absorption. The first digest equals the 32 bytes at offset 16 in the accepted proof.

For each of the first 256 fibres I check the tags, lengths and every field word before using the certificate. I proved the [strict bounds](extract6/Bounds.lean) for 128 words in each first leaf and 40 in each helper and folded leaf. I also proved rejection of an alternative root and of an out-of-range word by the corresponding checks. These are checks on the extraction certificate. I use the model's recorded oracle answers in Lean and recompute SHA-256 externally.

I specified a complete scan beginning with fibres 0 through 255. All 256 passed the two fold tests. The [solver argument](extract6/Solve.lean) uses uniqueness of interpolation at distinct nodes to prove nonsingularity. I checked 108 right hand sides of 256 equations against the earlier fixture's row values. These values serve as a proposed answer for the equality check. The reader takes only the oracle log, public offer and scan, and I proved that its elimination and unpermutation return that answer. Applying the B3 row decoder gives the original witnesses with input values 1,000 and 363, changes 363 and 76, and fees 37 each.

The [fixed batch result](extract6/Chain.lean) (`onBatch`) identifies the output of `Pin3.runBatch` with the empty-capture branch `⟨z, []⟩` and recovers the same spend. The pinned scan uses `Finset.univ.toList`, which gives no specified enumeration order. I proved [independence of the order](extract6/AnyScan.lean) under two conditions.

1. Transcript replay and the bytes reached on the first 256 fibres agree with the short list. The [extension argument](extract6/Extension.lean) allows offsets and unvisited leaves to differ.
2. On every successful fibre the 108 base channels agree with a single coefficient table. Every complete scan then has at least 256 successes, and every selection of 256 distinct successes gives the same solution.

I checked the first condition by [scanning every record](extract6/audit.rs) for each selected key and digest, checking first appearances, order and all 169 repeats. I also checked canonical words in all 6,307,584 leaf occurrences per payment. For the second condition I [inverted the equations](extract6/coherence.rs) on all 8,192 aligned blocks of 256 first-tree leaves. Within each payment the resulting tables were identical. I checked that no earlier indexed digest displaced any of the 2,097,152 leaves or 2,097,151 parents. This evidence is external to Lean. In particular I have not derived either premise for the complete binary streams inside Lean.

For a log of length q and j offers I proved the same operation bound for every scan, 5,912q + 99,014,419,355j. This gives 210,970,637,323 model operations for a complete recording and one offer. The bound concerns off-chain extraction.

## Campaign scope

I replaced the common-trace premise with a [per-view theorem](extract6/Views.lean). Each used view retains its own trace, disclosures and submitted offers. On every ready tape with that observation, accepted fresh offers use the batch result from that tape's query log. For a repeated public request the selector uses the corresponding wallet rows. I proved that the ledger entries come from the selected rows and carry the validated public payment. The arbitrary default for the total ledger function is unused on ready, accepted slots. The [joint theorem](extract6/Joint.lean) retains the one-sided routing comparison and its additive gap.

In the [example](extract6/Gap.lean) the account is uniform on all ten limbs. Two tapes can produce distinct observed traces. Both submissions and the solver log are fixed independently of the account, so the two candidate openings are constant. Projection onto six limbs preserves uniformity by surjectivity of the linear map. Thus the probability of matching either candidate is at most 2/p⁶, where p = 2³¹ − 1. I proved a routing comparison with this gap, strictly below one, for a two-spend route and a budget of 2⁶⁰. The ideal reader makes no guesses. This example establishes the comparison alone. It does not establish that the simulated dialogues have the required law or that every recovery tape is ready.

Target not yet established. More than 128 bits of classical security without grinding within 1,300,000 CU requires the full-log derivation above, a routing comparison and replay premises for adaptive submissions, the eight metered reductions including writes and public serialisation, and the remaining [security and refinement obligations](REFEREE-EXTRACT5.md#4-remaining-obligations). These include the SHA-256 birthday term, the Poseidon2 assumptions, bounded history, asset separation and the link from the pinned translations to the deployed-program semantics.

## Reproduction and trust

I used branch `v2-128-extract6`, Lean sources at `58c18729798` and replay scripts at `c11d6180c08`. The [PIN-5 gate](pin_check5.sh) passed 38 of 38 checks. I used the [pinned translations](pin5/pin5-lean.sha256) and verifier and pool ELFs from [V2-PIN-5](V2-PIN-5.md). I retained the historical adversarial probe at its original revision. Its assertion about the removed private replay function applies only to the earlier interface.

Run the gate from the repository root before preparing a fresh workspace. From `docs/v2-128` use Python 3.11 or later for the source checks and the temporary chronological lists.

```sh
python3 -B extract6/mirror.py --check
python3 -B extract6/generate.py --check --export extract6
```

On BUILD_HOST use a fresh copy of the PIN-5 native harness on base `43efee80665356da7e07ca4cbb9617f7f1f01cbc`, with the pinned programs in `elf`, the copied release cache in `target` and the sources and temporary lists in `extract6`. For a new recording set `SIM_SIGNER` to a retained simulation signer and run `bash extract6/run.sh`. For archive verification run `bash extract6/replay.sh` in a fresh workspace with the release dependencies. If `captured` is present, the script also compares both recordings byte for byte. The [runtime measurements](extract6/runtime.tsv) include the optimised Rust checks.

For Lean 4.36.0-rc2 use a fresh object directory in a Lake workspace. Put the matching PIN-5 dependencies on `LEAN_PATH` read-only, including the PIN-5 D1 reader, the prior chain, the B3 witness and the joint model. Check each [target](extract6/lean.tsv) individually in table order with `bash extract6/one.sh MODULE`. The compatibility modules have separate output so they cannot hide cached sibling modules. Each scope used 6 GiB for MemoryHigh, 8 GiB for MemoryMax and zero MemorySwapMax.

I measured 339.57 seconds summed over 18 successful single-file checks, with peak RSS 5,648,424 KiB and zero swaps. In development I stopped a transfer check after 393.70 seconds and replaced repeated table construction with materialised arrays. For the interpolation proofs I isolated the symbolic matrix before rewriting rows to avoid reduction of the full geometry. The [axiom results](extract6/axioms.tsv) cover 42 declarations. Of these, 33 use at most propositional extensionality, classical choice and quotient soundness. Nine also depend on one or both fixture-specific `native_decide` axioms. Those checks trust Lean's compiler and evaluator.
