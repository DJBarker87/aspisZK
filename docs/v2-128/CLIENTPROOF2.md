# The payment trace and the wallet driver

I proved the client’s note and salt calculations, the computation of the full membership path and the preservation of canonical field values by each of the nine trace writers. For the wallet driver I gave the reservation callback a stateful interpretation and proved a conditional comparison with the staged prover. I used the [client translation](V2-PIN-5R5.md) and the [PIN-5](V2-PIN-5.md) verifier, prover and pool.

## Notes and membership paths

I compared the [client permutation](clientproof2/ClientPermutation.lean) with the translated pool permutation. For an input of one to 24 canonical words, I proved the [sponge calculation](clientproof2/Sponge.lean) with the domain in lane 14, the input length in lane 15 and up to 14 words absorbed per permutation. For the note commitment the input is the ten owner words, ten salt words, value and asset identifier. The nullifier input consists of the key and salt.

For [both D1 salts](clientproof2/Calculations.lean) I started with the same nullifier state. For change I added 0x41530007 to lane zero, and for the recipient I added 0x41530008 to that lane of the original state. In each case I proved equality with the ten words obtained after one more permutation, in lane order 10 through 13 followed by 0 through 5. I also proved the owner calculation and the [choice of output lane](clientproof2/PreparedPath.lean) from the first nullifier word.

For each pair I used the two commitments and the [explicit occupancy bit](clientproof2/ClientLeaves.lean). At each of the [20 levels within a lane](clientproof2/Climb.lean) I took the sibling by toggling the low index bit, used the pinned empty digest for a missing sibling and shifted the index right by one. I proved this recurrence for every lane length from zero to 2²⁰ and proved that the resulting root is independent of the requested index. The recurrence uses the pinned table of empty digests.

I proved the [global root](clientproof2/UpperRoots.lean) and the [three upper siblings](clientproof2/UpperPath.lean) from the same eight lane roots. Given a leaf at the supplied indices and the size limit on each lane, I derived the [result of preparation](clientproof2/PreparedPath.lean) from the translated helper. Agreement on the checkpoint root and sequence gives the exact witness and live snapshot. Either mismatch gives an error. The caller supplies the slot selection and note opening.

## Trace calculations

I used one [invariant](clientproof2/ClientMatrix.lean) for the 24 state columns and three auxiliary columns. Each column has length 1,024 and each of the 27,648 entries is strictly below 2³¹ − 1. I proved initialisation and the effect of a single indexed write on the column lists. I then proved successful execution and preservation of the invariant for each writer under its input conditions, by induction over loops.

| Translated operation | Conditions and result |
|---|---|
| [Permutation](clientproof2/WriteBlock.lean) | At any of the 57 block positions, with canonical state and rate, I obtained the permuted state after absorption, including the writes of the intermediate rows and auxiliary values. |
| [Sponge state and digest](clientproof2/WriteSponge.lean) | With room for the required blocks, a canonical domain and one to 24 canonical words, I obtained the same state and digest as in the standalone calculation. |
| [Node and pair leaf](clientproof2/WriteHash.lean) | For canonical children and an available block I obtained the node digest or the pair digest for either occupancy bit. |
| [Path](clientproof2/WritePath.lean) | For level ℓ below 24 the base row is 913 + 4ℓ. I checked the direction word and ten lanes of the current, left and right digests for canonical inputs. |
| [Values](clientproof2/WriteValues.lean) | For three canonical values with the second at most the first, I checked the writes of the values, their partial difference and the 30-bit loops. |
| [Occupancy](clientproof2/ClientMatrix.lean) and [sentinels](clientproof2/WriteSentinel.lean) | I checked rows 1,017 and 1,019. For a canonical sentinel input I proved the square-and-multiply calculation for exponent 2³¹ − 3, including input zero. |

Canonicality permits exact recovery of the unsigned words from the field elements. Validity also requires equations between entries. In particular a canonical entry can still differ from the word required by a copy constraint.

## Durable reservations and callbacks

I used one [durable storage contract](clientproof2/Durable.lean) for successful operations under exclusive access. An append commits one record atomically and durably, and reopening returns exactly the committed records in order. I assume this behaviour for the browser storage backend and the CLI file. The [browser implementation](../../v2-browser-wallet/web/nonce.js#L72) uses OPFS. An IndexedDB implementation would have the same obligation. The [CLI](../../v2-browser-wallet/src/bin/wallet_v2.rs#L196) checks the eight-byte header and record alignment, appends under the store lock and synchronises the file. Physical persistence and crash behaviour are runtime assumptions.

I interpreted [the installed callback](../../crates/aspis-r1-cost-probe/src/f5w24_prover.rs#L2864) with the digest and current file as explicit state. Starting from an empty history, each fresh digest and seed adds one record. Repetition returns the entropy error with the file unchanged. For the browser I accounted for the 80-byte record and its 72-byte checksum input. For the CLI I proved the corresponding result after projecting each record to the first 64 bytes, without a checksum call. The browser result covers every finite retry sequence in the clean history model. Legacy keys, storage errors and recovery reads require separate treatment.

I [parameterised the translated attempt](clientproof2/ClientDriver.lean) at the reservation, invocation and session calls and proved equality on substituting the original functions. I retained the [entropy, packing, installation and release contracts](CLIENTPROOF.md#runtime-contracts). Under the [publication contract](clientproof2/Invocation.lean) a successful callback returns the completed buffer for the supplied phase, job and salt. I proved that refusal precedes proving and that acceptance gives the [scheduled session result](clientproof2/Callbacks.lean) when the required jobs are ready.

## Workers and composition

I used a [shared hash](clientproof2/SharedClient.lean) for the two translated hashing interfaces. For the [inactive folded range](clientproof2/Folded.lean) starting at subtree 2,048 or later I proved that a successful call returns identical output on any other scratch space with the same subtree buffer length. This covers 96 of the 128 folded tickets. For the other 32 folded tickets and the 128 first and 64 second commitment tickets I require preservation of the successful ticket output on replacing the scratch state left by the prefix with the worker’s assigned scratch state.

With that condition, a shared table of length 1,024 and successful whole jobs, I proved the [ticket offsets and byte equality](clientproof2/ClientDispatch.lean) for every permitted completion order. Each stage returns 262,144 bytes. By following each reached continuation I proved [agreement with the full-range client session](clientproof2/Sessions.lean), including early exits from the translated session operations.

In the [COUPLING15 specialisation](clientproof2/ClientBound15.lean) I used the actual decoded trace, the browser log and the [interpreted driver](clientproof2/ClientExecution.lean). The store operation consumes the reservation once. The attempt continuation receives its successful reply. Under the stated hypotheses I obtained the original comparison with upper bound \(620901/10^{45}+2^{-211}+\mathrm{discrepancy}\).

## Outstanding work

Target not yet established. The objective remains more than 128 bits of classical security without grinding, with verification and settlement including pool operations in one transaction within 1,300,000 CU after staging. I changed no on-chain code and made no new CU measurement.

For both payment variants I still need to derive builder success, agreement of the public bytes with the request and the writer preconditions throughout construction and late append. I need to prove the final trace satisfies all lane and copy equations. For the workers I need successful execution on the actual packed jobs, independence of the active tickets from prior scratch contents and agreement of the full-range client session with the pinned sequential seeded attempt. I also need to connect the callback contracts to the executing wallet. The [remaining COUPLING15 obligations](COUPLING15.md#outstanding-work) include bounding the discrepancy, accounting for shared reads and justifying the concrete hash and compiled execution.

## Where this comes from

I used branch `v2-128-clientproof2` at `d2a4139d19a`. The PIN-5 and PIN-5R5 checks passed. The translation hashes begin with `323ccaad` for the verifier, `6dd16b61` for the prover, `5b6689ea` for the pool and `dd53cea7` for the client. I used fresh object directories and imported the checked dependencies read-only. I stopped exploratory checks when local module names collided with imported modules, renamed them and added a preflight check. I kept the same resource limits.

I measured 179.99 seconds of summed wall time across [61 focused targets](clientproof2/runs.tsv), with peak reported process RSS of 5,094,844 KiB and zero reported swaps. All recorded targets exited zero. Of [150 axiom reports](clientproof2/axioms.tsv), 124 use at most propositional extensionality, classical choice and quotient soundness. The other 26 also reference external declarations, including library operations, bit reversal, hashing and callback types. The composed comparison references 79 external declarations. I found no `sorryAx`.

Run [check.sh](clientproof2/check.sh) with Bash from an empty directory on BUILD_HOST. With `--check` I regenerated the sources and checked the target hashes. For compilation set `COUPLING15` to the matching balanced and joint build directory and use `MAIN`, `PIN5_BASE`, `LEAN_BIN_DIR`, `BCHLINK_LIB` and `AENEAS_LEAN` as in the [earlier replay](coupling15/check.sh). Each target runs sequentially with a 6 GiB high threshold, an 8 GiB maximum and swap disabled. From the repository root I ran `node docs/v2-128/clientproof/store.mjs`. The in-memory browser test passed 257 fresh reservations, 257 immediate duplicate refusals, 257 reopened duplicate refusals and 81 intent recovery cases.
