# Translating the folded payment client

I translated 22 complete candidate functions and isolated the Rust calculations in the other four entries missing from the [coupling inventory](coupling14/inventory.tsv). All 26 have definitions in the Lean namespace `AspisV2Client`. The candidate starts from the [folded wallet](V2-PIN-5R4-FOLD.md) and retains the explicit second-slot occupancy bit and the two D1 output salts. I applied the [Python overlay](xclient/overlay.py) to a separate source tree. The release client, verifier and pool are unchanged.

## Which Rust code enters Lean

A translated function has a Lean body for the complete candidate operation. For an isolated function I moved the calculation between calls to external code into a typed Rust helper and called the helper from the candidate wallet. The [declaration index](xclient/functions.tsv) gives the exact names and lines in [Funs.lean](xclient/raw/AspisV2Client/Funs.lean). Source lines below refer to the folded Rust before the overlay.

| Function in `crates/aspis-statement/src/pool_v1/f5w24_trace.rs` | Line | Status | Calculation |
|---|---:|---|---|
| `write_permutation_24` | 65 | Translated | Absorption, permutation rows and partial rounds |
| `write_sponge_state_24` | 102 | Translated | Domain, length and successive blocks |
| `write_sponge_24` | 128 | Translated | Ten digest words |
| `write_sentinels_24` | 156 | Translated | Two words and their inverses, reached only by a separate extraction entry |
| `write_node_24` | 163 | Translated | Internal node compression |
| `write_pair_leaf_24` | 178 | Translated | Occupancy in word 22 and the leaf domain in word 23 |
| `write_path_aux_24` | 203 | Translated | Direction, current node and ordered children |
| `write_value_aux_24` | 220 | Translated | Amount bits and partial difference |
| `write_input_occupancy_24` | 255 | Translated | Occupancy and selected slot |
| `build_common_24` | 273 | Translated | Input commitment, membership, super-root and nullifier |
| `build_late_append_24` | 342 | Translated | Snapshot checks, append and root comparison |
| `build_transfer_trace_24` | 378 | Translated | Transfer checks, both output commitments and afterstate |
| `build_withdrawal_trace_24` | 442 | Translated | Withdrawal checks, change commitment and afterstate |

The wallet still parses each event immediately before replaying it. The [pure functions](xclient/wallet.rs) receive bytes, decoded events or typed account data. In particular, the replay function processes a single event, so a malformed earlier event can stop the wallet before the next decode. In the anchor search I retained the order of lanes and leaves and the preference for the first slot. I also retained the comparison with the second commitment even when the second slot is vacant. The trace builder rejects selection of a vacant slot.

| Function in `v2-browser-wallet/src/local_payment_v2.rs` | Line | Status | Calculation in Lean |
|---|---:|---|---|
| `dg24` | 119 | Isolated | Canonical decoding of the 40 bytes after hex conversion |
| `forest24` | 215 | Isolated | Deposit index, salt and commitment, spend leaf, output lane check and append for each decoded event |
| `prepare_24` | 370 | Isolated | Owner comparison, commitment search, nullifier and lane, live root and count, checkpoint root and sequence, paths, input witness, snapshot, D1 salt derivation, conservation and calls to both trace builders |

The typed boundary excludes JSON and hex conversion, instruction and account decoding, the event loop, deployment and address checks, RPC order and responses, error formatting, opening construction, comparisons with the supplied salts, fee and destination parsing, destination checks, encryption, delivery digest, public struct assembly, the R4 canonical wrappers, request encoding, carrier checks and bump hints. These operations remain in the wallet source. The [earlier wallet extraction](WRAP.md) records the borrow problem in event iteration and the unsupported generic associated type in the request hash. I did not infer the validity of any decoded input from the helper signatures.

| Function in `crates/aspis-r1-cost-probe/src/f5w24_prover.rs` | Line | Status | Calculation in Lean |
|---|---:|---|---|
| `c1_subtrees_range_24` | 2223 | Translated | Block interval, decoding and first commitment roots |
| `c2_subtrees_range_24` | 2265 | Translated | Block interval, decoding and second commitment roots |
| `folded_subtrees_range_24` | 2307 | Translated | Subtree interval, active and inactive folded leaves and roots |
| `ProverSessionC1::start_attempt` | 2419 | Translated | Attempt material, noise, padding and packed first job |
| `ProverSessionC1::finish_c1` | 2520 | Translated | First tree, transcript and copy helpers |
| `ProverSessionC2::finish_c2` | 2605 | Translated | Second tree, sumcheck, outside points and first fold |
| `ProverSessionFolded::finish_folded` | 2715 | Translated | Final fold, rank checks, openings, authentication paths and proof bytes |
| `wallet_driver::prove_f5w24_attempt` | 2835 | Translated | Reservation result, serial branch and three ordered callback invocations with session transitions |
| `wallet_driver::prove_f5w24_with_master_seed` | 2856 | Translated | Variant check, shared points, retry derivation, rejection and stopping |
| `prove_f5w24_with_nonce_store` | 2886 | Isolated | Entropy request, error mapping, callback packing through a trait and entry into the driver |

The original wallet stores a boxed mutable closure and an optional function pointer in thread-local storage. Aeneas rejected dynamic trait objects, the locally quantified lifetimes of the thread-local constructor and the borrow in the destructor. I kept the native implementations and exposed the callback objects as two external types. The public wrapper passes both arguments to a generic helper. After a successful entropy read the helper calls `Pack.pack`, whose concrete implementation boxes the closure. The driver computes the statement digest, installs the request, runs the retry loop and releases the guard.

| Operation | Status | Reason |
|---|---|---|
| Construction of `Pending` and implementation of `Pack` | Outside | Higher-ranked function pointer and boxed closure |
| `install`, `reserve_seed`, `release`, `clear` | Outside | Thread-local state, dynamic reservation callback and destructor |
| `invoke` | Outside | Indirect call to the worker coordinator |
| Browser worker dispatch, scheduling, shared memory and storage | Outside | JavaScript, I/O and concurrent execution |

The [eight external types and 49 external operations](xclient/boundaries.txt) include the pinned host hash functions, entropy, volatile stores and library operations. In Lean the reservation call returns a result for a seed. The signature contains no mutable journal or history of earlier attempts. Proving that the client reserves every seed at most once still requires a stateful specification and a connection to the actual store. The order of the three callback calls also leaves open whether the coordinator returns the concatenated roots in the correct order.

## Candidate client pin

I pinned the [four modified files and both workspace manifests](xclient/candidate.sha256) separately from the folded release. In the permutation I expanded the six additions in each column because Aeneas rejected the inner loop over the borrowed state. In the trace I expanded fixed array initialisers and indexed the three amounts directly. The integer shift in the deposit position check now has the unsigned count type of the Lean operation.

The packed coefficient decoders previously advanced one mutable cursor through nested array closures. Lean rejected the extra return components for the captured cursor. I replaced the closures with loops in the same outer group, channel and coefficient order, advancing by 16 bytes per vector. For the folded commitment I moved the nested copy loop into a helper borrowing only the channels and destination buffer. Each inner iteration writes 16, 16 and 8 bytes into the same 40-byte interval. I also replaced the iterator over complete roots by indexed 32-byte copies after the length check.

Aeneas rejected an early return in the loop over transcript rows 5 to 15. I retained the first error, broke out of the loop and returned the error before computing the mask sum. I used explicit matches on the three tree allocations because Lean rejected the generated `Option.ok_or` calls. Each missing tree returns `Error::Allocation`.

### Measurements

For the [native transfer](xclient/parity.sh) I compared the pinned folded test CLI with the [candidate worker calculation](xclient/parity.rs). The candidate processes each range in two consecutive pieces with the cut at the integer quotient of its length by three. The [driver test](pin8/test_driver.rs) also compares the proof, ranks and attempt number with the serial prover and checks reservation counts on rejection, transcript error and duplicate reservation. The [fixture](pin9/fixture.rs) supplies a fixed master seed, spends 1,000, transfers 600 and returns 363 in change after a fee of 37. Both proofs passed native verification and [matched byte for byte](xclient/parity.tsv). All 17 release wallet unit tests passed.

| Measured quantity | Result |
|---|---|
| Proof length | 65,372 bytes |
| Proof SHA-256 | `0c0b9676ab236f2edcd99fdcc7efc0fd14c749f0998973d7aa8f8aae926275d1` |
| Charon declarations | 1,166, with `has_errors=false` |
| Normalised LLBC SHA-256 | `9e6da398ac6527a4d38298ce079c4f385f7ed9c9b8d949f2a4194dc42813d4ca` |
| Client `Funs.lean` SHA-256 | `dd53cea737fcbf5d69d37506cb7166d2fb2ab2134fe8bfe9b5cf02dce7a83d6c` |

For a separate [withdrawal comparison](xclient/witness.rs) I supplied the wallet with eight in-memory lane accounts and a checkpoint after a deposit of 1,000 into lane 3. I withdrew 250 and returned 750 in change. The [two builds](xclient/witness.sh) gave [identical records](xclient/witness.sha256) of the 27,648 trace cells, transition, leaves after replaying the deposit and withdrawal, and error on repeating the deposit. Each build rejected a wrong checkpoint sequence, a change value of 749 and an incorrect owner. Encryption draws fresh randomness, so I excluded the envelope and delivery digest from this comparison. I did not test browser scheduling or WebAssembly in these runs.

### Lean checks

Both strict runs produced byte-identical [Lean files](xclient/raw.sha256) and the same [normalised LLBC hash](xclient/inventory.log). I compiled the generated types and functions unchanged. I put the two external templates in the client namespace before compilation. The [joint import](xclient/Joint.lean) resolves the four entries in one Lean environment with the [original modules](xclient/imports.sha256) read only. The client and prover have distinct Lean types for statements and traces. A joint import alone gives no conversion or refinement between the two.

I checked 43 [symbolic unfolding equations](xclient/smoke.py), covering the 26 missing entries and 17 helpers. Each equation expands the actual function on symbolic arguments. I also proved six branch properties. Each of the three range functions returns a semantic error and the original scratch space when the lower endpoint exceeds the upper endpoint. The append function rejects unequal sequence and index without changing the trace. Given a reservation error, the wallet attempt returns the same error. Given a successful reservation with no worker callback, the attempt equals the serial call on the same inputs.

Of the 49 [axiom reports](xclient/axioms.tsv), 28 list only standard Lean axioms and 21 also list external declarations from the templates. The reports include constants in the function definitions even when the branch under consideration returns before the external call.

Target not yet established. More than 128 bits of classical security without grinding requires a proof relating these client operations to the model, including input validation, fresh entropy, reservation and retry histories, the worker results and adaptive observations. The campaign and binding bounds and correspondence with compiled execution remain open. I made no new CU measurement. Verification and settlement must fit in one transaction within 1,300,000 CU after staging.

## Reproduction

I started from the folded source at `1f526f6c917`, with the V2 reconstruction base `43efee80665356da7e07ca4cbb9617f7f1f01cbc`. The first strict run used the overlay at `7c52699e4c4`. I exported a fresh tree at `494779e9bae` for the second run. I used the [PIN-5 versions](pin5/versions.txt), [binary hashes](extract/tools.sha256) and [prover recipe](pin5/emit_v2_pin5.sh) with the [client entries](xclient/roots.sh) and the folded workspace lockfile. Both runs passed the original LLBC bytes to Aeneas. For comparison I replaced only the LLBC filename and source root as in the PIN-5 recipe. The strict Aeneas runs took 455.88 and 432.31 seconds. The largest peak RSS was 4,290,540 KiB and all 21 recorded commands exited successfully with zero swaps. The [timings](xclient/runs.tsv) give wall seconds, peak process RSS in KiB and swaps per command.

From a clean checkout, set `BUILD_USER`, `BUILD_HOST` and an unused remote directory `EXPORT`. The [export script](xclient/checkout.sh) runs both pin checks before archiving the tracked workspace inputs.

```sh
set -eo pipefail
bash docs/v2-128/xclient/checkout.sh |
  ssh "$BUILD_USER@$BUILD_HOST" "mkdir '$EXPORT' && tar -xf - -C '$EXPORT'"
```

On BUILD_HOST set `ASPIS_TOOLS_BIN`, `AENEAS_LEAN` and `LEAN_BIN_DIR` to the pinned binaries, Aeneas Lean backend and Lean 4.36.0-rc2 bin directory. Export `PIN5_BASE` for the port5b verifier and prover, `MAIN` for the joint pool workspace and `BCHLINK_LIB` for the matching dependencies. Set `BENCH_CLI` to the folded test CLI from [the artefact list](pin10/artifacts.tsv). Run in an unused directory outside the export with private Cargo caches. Each script applies the memory limits to its own commands.

```sh
client="$EXPORT/docs/v2-128/xclient"
bash "$client/emit.sh" "$EXPORT" emission target
bash "$client/compile.sh" emission compiled
bash "$client/parity.sh" "$EXPORT" parity native
bash "$client/witness.sh" "$EXPORT" differential native
```

To compile the [recorded output](xclient/raw.sha256) directly, use `bash "$client/compile.sh" "$client" compiled` with a fresh output directory. The smoke and joint import receipts cover the additional reservation checks at `80da82fde4e`. The [compiled source hashes](xclient/compiled.sha256) include the two namespaced templates and the generated smoke file.
