# From the payment client to the seeded prover

I proved that the client and prover encode every public statement identically, and that the translated workers return the same bytes when a successful range is split and the second call receives the first call’s scratch space. I also proved the [reservation equation](coupling15/Client15.lean) for a model of the successful browser append. The translated Rust callback lacks an argument for the file state, so the reservation result requires a separate account of the browser operations.

## Statements and trace columns

I converted the two payment variants, snapshot, afterstate and trace in [both directions](clientproof/Bridge.lean). Lean verified both round trips and [equality of the encoder results](clientproof/Encoding.lean), including errors. The translations represent a field word by the same unsigned 32-bit integer. The conversion therefore preserves every word, including any word outside the field. In [the builder equivalence](clientproof/Link.lean) I instantiated the calls and decoder of `Client15.build` and proved an equivalence with equations on the original client columns and bytes.

For any valid model trace, I [proved](clientproof/Rows.lean) that the cell condition is equivalent to equality of 27 lists of unsigned integers with the least nonnegative field representatives in physical row order. Reducing a noncanonical integer to the expected residue would fail that comparison. Given the builder condition, the inverse row permutation recovers the model witness and the cleaned witness satisfies the payment relation.

For [every 40-byte input](clientproof/Digest.lean), I proved that the client decodes ten little-endian words if each word is below 2³¹ − 1, and returns an error otherwise. I also proved equality with the pool decoder. For [decoded spend events](clientproof/Forest.lean), the destination lane is the low three bits of the first nullifier word. Given canonical digests, the correct lane and room for the append, a transfer appends both commitments with occupancy 1. A withdrawal appends the change commitment with occupancy 0 and a zero second digest. The deposit result assumes the position check, salt and commitment calculations, and a canonical commitment.

I proved that the [input search](clientproof/Search.lean) visits lanes and leaves in increasing order and prefers the first slot on equality. The search compares the second digest even for a vacant slot. Validity of the selected slot therefore needs the later occupancy check. I proved the owner and live root and count comparisons given the key derivation and root calculation. Given the eight lane root calculations, global root, leaf and sibling computations, I [proved](clientproof/Prepare.lean) rejection on either checkpoint mismatch and the exact input witness and snapshot on agreement. The caller supplies the payment fields separately.

I proved [initialisation of all 27 columns](clientproof/Cells.lean) with 1,024 zeros, the two updates at row 1,017 and equality of the translated column readers. I also proved [ordinary integer conservation](clientproof/Builder.lean) for the wallet comparison. On either successful builder return I recovered the supplied payment, live snapshot, output lane and checkpoint sequence and the exact trace and afterstate returned by the late append.

## Range boundaries and callback order

For any ordered endpoints a ≤ m ≤ b, I started with a successful translated call on `[a,b)`. I [split the actual loops](clientproof/loops.py) at m by induction over the iterator, then [removed the existing output prefix](clientproof/Output.lean) from the second calculation. In [all three entry points](clientproof/Ranges.lean), the call on `[a,m)` returns an intermediate scratch state. Starting `[m,b)` with that state and an empty output vector yields the original final scratch state. Concatenating the two outputs gives the original vector, including when either interval is empty.

For a scratch table of length 1,024, I proved the following [byte counts](clientproof/Length.lean). For the first two phases, each block contains four roots of 32 bytes each.

| Phase | Units | Bytes per unit | Units per ticket | Bytes per ticket | Tickets |
|---|---:|---:|---:|---:|---:|
| First commitment | 2,048 | 128 | 16 | 2,048 | 128 |
| Second commitment | 2,048 | 128 | 32 | 4,096 | 64 |
| Folded commitment | 8,192 | 32 | 64 | 2,048 | 128 |

I instantiated [the ticket equation](clientproof/Tickets.lean) for each successful full range. The argument encoder selects the scratch state after the preceding prefix. Every complete order of ticket writes reconstructs the same 262,144 bytes. I proved that converting this buffer back to a slice recovers the exact argument of the next translated function.

In [the coordinator](clientproof/Coordinator.lean) I converted all eleven error variants and preserved proof bytes and ranks. Given selection of the worker callback, matching job bytes and salts at the reached submissions, and delivery of the full range outputs, I proved agreement with the worker session for every plan. The cases cover errors at start, after the first or second submission, and either return from the final stage. The session requires full range jobs as parameters, including placeholders for unreached phases.

## Reservation state

The [translated nonce helper](clientproof/Nonce.lean) maps a failed entropy request to the entropy error. A successful fill and callback pack enter the driver with the supplied master seed. Given successful encoding, hashing, installation and release, the callback wrapper returns the seeded driver result. In the [external declarations](xclient/raw/AspisV2Client/FunsExternal_Template.lean), `reserve_seed` receives only the seed. For any argument conversion independent of the disk, I [proved impossibility](clientproof/Ledger.lean) of the reservation equation. From an empty file a key must succeed. From the resulting file the same key must fail. A pure function on the same argument and a fixed decoder give equal results in both cases.

For the [browser operation](../../v2-browser-wallet/web/nonce.js#L72) I modelled two 32-byte comparisons, a record number equal to the byte length divided by 80, and an eight-byte checksum of the first 72 bytes. I proved the file length, record contents and uniqueness invariant, the reservation equation and equality with the recorded retry execution for every finite step sequence. The invariant starts with an empty file and excludes legacy keys. The ledger relation in [COUPLING14](coupling14/Reserve14.lean) then applies to the same key history. The proof concerns natural-number offsets. At most eight appends in each of 2²⁰ slots require at most 671,088,640 bytes.

In [an in-memory test](clientproof/store.mjs) I ran the browser function with synthetic inputs and Node’s SHA-256 implementation. I compared the checksum inputs, writes, flush order and resulting bytes on 257 fresh reservations and observed 257 immediate and 257 reopened duplicate refusals. With a complete pending record I tested all 81 possible lengths of the final log record. Reopening restored the expected two records in all cases. Browser storage persistence remains a runtime assumption.

## Runtime contracts

Each contract concerns an operation outside the translated calculations. The equations on the translated arithmetic remain proof obligations.

| Name | Required behaviour |
|---|---|
| Decode | JSON, hex, instruction and account decoding preserve the bytes, reject malformed values and restrict lane identifiers to 0 through 7 before indexing. |
| RPC | The wallet authenticates deployment and account addresses and supplies the ordered events, checkpoint and live account for the requested histories. Replay stops at the first error. |
| Request | The caller supplies the checked openings, amounts, fee, destinations, salts, envelope digest, account bindings and request bytes of the same payment. The canonical wrappers reject invalid inputs. |
| Entropy | Each successful fill supplies 32 fresh uniform bytes independent of past draws and oracle replies. An error cannot authorise an attempt. |
| Pack | Boxing preserves the reservation closure and optional sweep function. |
| Install | A coordinator binds the hash of the encoded statement to the callbacks exclusively. A nested installation fails. |
| Reserve | Each reached attempt submits the installed digest and the actual seed once before proving. Refusal stops the attempt. Acceptance selects the installed sweep or serial branch. |
| Dispatch | The scheduler assigns each required ticket, preserves phase, job and salt, and gives each active worker exclusive scratch space. |
| Delivery | The coordinator receives complete ticket bytes at their assigned offsets before advancing. A failed callback propagates its error. |
| Release | The coordinator clears the installed request on return and during unwinding. |
| JS key | The bridge preserves both 32-byte components. Set membership equals membership among the scanned records, including any separately admitted legacy keys. |
| Checksum | The browser hashes exactly the 72-byte payload with the shared hash and copies its first eight bytes. Reopening and recovery reads enter the oracle history separately. |
| Storage | Exclusive access serialises reservations. Exact writes and ordered flushes persist the intent and log before success. Recovery resolves pending data before the next reservation or refuses access. |
| Observation | The surrounding client exposes the agreed proof, attempt index or error. Further observations, including timing or storage faults, require a corresponding experiment. |

## Remaining proofs

Target not yet established. The objective remains more than 128 bits of classical security without grinding, with verification and pool settlement in one transaction within 1,300,000 CU after staging. I changed no on-chain code and made no new CU measurement.

For the builder I still need to prove successful execution on every canonical payment, the commitment and path calculations, both D1 salt calculations, agreement of the supplied fields with the model request, and equality and validity of all 27,648 final trace cells. For parallel execution I still need totality on the actual packed jobs, independence from prior scratch contents for independently scheduled workers, and equality of sequential buffers and session results with the pinned prover attempt on the same seed and oracle. For storage I still need a stateful correspondence between the external callback, JavaScript and durable file operations. The [remaining campaign obligations](COUPLING15.md#outstanding-work) include bounding arithmetic and byte disagreement, accounting for shared reads and connecting the concrete hash and compiled execution to the model. Events below 2⁻¹²⁸ remain in the failure event.

## Reproduction and evidence

I ran the PIN-5 and folded client gates on the starting branch. All six [candidate hashes](xclient/candidate.sha256) match the R5 source commit `62cafb5f3aa`. The client translation starts with `dd53cea7`, the prover with `6dd16b61`, the verifier with `323ccaad` and the pool with `5b6689ea`. I used fresh object directories for the client and proofs and imported the matching PIN-5 and COUPLING15 dependencies read-only.

The [26 recorded targets](clientproof/runs.tsv) exited zero with zero swaps in 102.83 seconds of summed wall time. Peak reported process RSS was 4,774,064 KiB. I stopped an exploratory builder check and replaced repeated tactic search with explicit case analysis. The final builder check took 2.20 seconds. In the [joint axiom audit](clientproof/axioms.tsv), 45 of 84 public theorems depend only on propositional extensionality, classical choice and quotient soundness. The other 39 also reference external declarations, including option operations, host hashing, bit reversal, standard library functions and callbacks. No report includes `sorryAx`.

On BUILD_HOST, run [check.sh](clientproof/check.sh) with Bash from an empty directory. The option `--check` regenerates the loop and audit sources and verifies every target hash. For compilation set `COUPLING15` to the directory containing the matching [balanced and joint builds](coupling15/check.sh), with `MAIN`, `PIN5_BASE`, `LEAN_BIN_DIR`, `AENEAS_LEAN` and `BCHLINK_LIB` as in that build. Each compilation runs under the 6 GiB high and 8 GiB maximum limits with swap disabled. From the repository root run `node docs/v2-128/clientproof/store.mjs` for the storage test.
