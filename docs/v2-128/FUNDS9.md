# Pool funds on V2-PIN-5

**Target not yet established.** We seek more than 128 bits of classical security without grinding and at most 1,300,000 CU for verification and settlement, including Pool operations, in one transaction after proof staging. We measured 1,264,808 CU for one signed withdrawal. We proved conditional statements about the translated programs. We still need runtime and compiled-code correspondence, extraction for the authenticated statement, a history of issued notes at each checkpoint, quantitative bounds for the witnessed hash assumptions and a combined security calculation for the shared oracles. The maximum CU for all valid transactions remains open.

## Results proved in Lean

We used [V2-PIN-5](V2-PIN-5.md) on base Rust revision `43efee80665356da7e07ca4cbb9617f7f1f01cbc`. We checked the Pool and verifier translations together. We did not import the prover. In [prepare.py](funds9/prepare.py) we selected the earlier call inversions, SDK definitions, write lemmas and verifier adapter from source, including [PrepVault](funds5p/PrepVault.lean). We compiled them against the current functions. The SHA-256 digests of the two `Funs.lean` files were

| Translation | SHA-256 |
|---|---|
| Pool | `5b6689ead0d7c3e70e4094a5fadca643a78f9921d0e019051d190fc678056d08` |
| Verifier | `323ccaadd349a76a41761117a8c6caf779d2ea331595fe5d1160915d8f02828d` |

In [Sequence.lean](funds9/Sequence.lean) we proved `V2.Funds9.funds_pin5` by induction on a finite history for one Pool program and one vault. The balance is the number of lamports for a native vault. For a legacy SPL vault we read bytes 64 through 71 as an unsigned little-endian integer in a 165-byte account. The function returns zero at other lengths. We use base units throughout.

* The final balance plus the sum of withdrawals and fees equals the initial balance plus initialisation funding and deposits. Initialisation funding is the observed increase during creation. The equation concerns the vault. In particular, a general SPL recipient credit and the solvency of a particular mint require further runtime facts.
* No pair consisting of the master key and the canonical 40-byte nullifier occurs twice in the list of successful spends. For each such pair the derived marker was unoccupied initially and occupied at the end. We also proved persistence for every initially occupied marker. Occupancy means Pool ownership, length 48 and at least one nonzero byte. Determinism of the address for a fixed pair suffices.
* For every spend we proved `Accepted` as defined in [Effects.lean](funds9/Effects.lean). In `payout_requires_proof` we deduced that a strict net decrease implies the existence of a positive, authorised spend. The per-spend result also covers histories in which deposits exceed withdrawals.

We began [processAt_sound](funds9/Processor.lean) with success of the translated `processor.process_instruction`. We inverted dispatch and each successful handler. For AS2I we recovered the decoded configuration, vault index, master encoding and eight genesis lane images in [Genesis.lean](funds9/Genesis.lean). For AS2D we recovered the adjusted transfer and page plan. For AS2C we recovered the lane read, checkpoint encoding and increment of the master sequence. For ASQ2 we used successful marker preparation to exclude prior occupation and the final marker write to establish occupation. We used the size and destination of each write to prove persistence through the intervening operations.

For ASQ2 the Pool slices the request from the instruction before the four hints. Under the dispatch premise below, we traced the same bytes through the verifier entry point and adapter. We recovered the profile, release and Pool checks, master and registry authentication, checkpoint check, statement construction and successful `verify_unobserved_with_slices`. Its arguments include the 316 payment bytes starting at offset 113, the live tree, the candidate state and the proof from the staged buffer. We recovered the return vector, the Pool check against the decoded request, master and lane, and settlement with the two plans from that request. This is acceptance at the translated call boundary. Inferring a valid private witness requires a separate soundness argument.

## Premises for physical custody and authorisation

An **adopted** row is a runtime contract taken as given. A **scope** condition specifies which histories we quantify over. An **open link** requires a proof about the actual execution, even when a row used in that link has been adopted. The generated `Links.lean` in [prepare.py](funds9/prepare.py) specifies the intermediate states and the exact call equations. The links apply when those equations hold. We derived the equations for the successful handlers from dispatch.

| Premise | Classification and meaning | V1 adoption name and date |
|---|---|---|
| `History`, `processAt` | **Scope.** Fix the Pool and system IDs, vault address and asset kind, and interpretations of account cells. Compose successful AS2I, AS2D, AS2C and ASQ2 roots in state order. Include fee preprocessing and failed transaction rollback without a spend event. Arbitrary interleaved programs, unrelated vaults, donations and other tags are outside this history. | — (structural chain model) |
| `AccountsMatchState24` | **Open link.** At entry, each indexed account has the owner, lamports and bytes recorded at its key in physical state. | — |
| `AdoptedV1SdkRows24` | **Adopted.** The system ID is correct and distinct from the Pool (`systemId`, `hPoolNeSys`). Key equality agrees with equality in Lean. Keys and 32-byte encodings round trip in both directions. Successful borrowing, dereferencing and length reads agree with the data cell. Lamport and empty-data reads agree with their cells. Cloning preserves an account. See [RuntimeRows24](funds2/RuntimeRows24.lean). | `systemId` (4 / 10 / 12 Nov 2026 class-level delegation, `origin/main:docs/end-to-end/SOUND-LEDGER.md:2706,2855`) and `hPoolNeSys` (structural deployment identity); `poolPubkeyEq`, `PoolBorrowCarried`, `poolAccountInfoClone` (4 / 10 / 12 Nov 2026 class-level delegations, no separate per-text owner-decision record, `SOUND-LEDGER.md:2706,2855`; `AUDIT-FINAL-2.md:246`); `poolPubkeyBytes` (`bytesRow` totality, 19 Nov 2026 per-text, `SOUND-LEDGER.md:2706,2855`); `PoolLamportsCarried` (`hLamportsCarried`, 9 Dec 2026 per-text, `SOUND-LEDGER.md:2706,2855`); `E2EAdopted20261213.DataIsEmptyLink` (13 Dec 2026, `SOUND-LEDGER.md:53,200`) |
| `PreprocessFeePayerOwnerRow24`, `FailedTransactionRollbackRow24` | **Adopted.** Owners and bytes stay fixed. Only system-owned accounts can change their lamports. **Scope.** At each such boundary a tracked native vault is outside system ownership. | `PreprocessFeePayerOwnerRow` (ledger discrepancy: 13 Dec 2026 at `SOUND-LEDGER.md:34,206,782` versus 14 Dec 2026 at `SOUND-LEDGER.md:2711,2858` and `AUDIT-FINAL-2.md:250`); `FailedTransactionRow43` (18 Nov 2026 per-text, `SOUND-LEDGER.md:2710,2857`; `AUDIT-FINAL-2.md:249`) |
| `AtomPoolOwnerWriteRow24` | **Adopted.** During the indicated external steps, Pool-owned accounts keep their owners and bytes and cannot lose lamports. **Open link.** The indicated states must delimit those steps. The row permits external credits. | `AtomPoolOwnerWrite` (8 Dec 2026 per-text, `SOUND-LEDGER.md:2710,2857`; `AUDIT-FINAL-2.md:249`) |
| `WriteAccountDataEffect24`, `WriteRootPageEffectLink24` | **Adopted write semantics, open occurrence links.** Each in-bounds range receives the specified bytes with the same owner and lamports. Other accounts stay fixed. Use the selected page and either one prefix write or both append writes in order. The vault must differ from each written account. | `poolWriteData`, `poolFrame12` (4 / 10 / 12 Nov 2026 class-level delegations, no separate per-text owner-decision record, `SOUND-LEDGER.md:2706,2855`; `AUDIT-FINAL-2.md:246`) |
| `initLink` | **Open link.** Account creation leaves a nonnegative increase recorded as funding. The master and eight lanes receive the images derived from AS2I in nine successive writes. | — |
| `checkpointLink` | **Open link.** Preparation leaves the vault unchanged. The selected checkpoint and master receive the actual 200-byte and 384-byte encodings in order. | — |
| `depositLink`, `DepositLink`, `DepositWritesAt` | **Open links.** Identify the adjusted plan's vault, asset kind and starting balance with the tracked entry. Match its vault key and writable instruction metadata to native slice index 1 or SPL slice index 3. Locate the post-CPI state before the 928-byte lane and selected page writes. The two external intervals preserve Pool-owned bytes. | — |
| `UnsignedCopyTwoCallReadbackProposed24` | **Adopted for AS2D only.** At the exact unsigned deposit call with distinct keys and a writable account and meta, the second returned copy is the immediate post-call account at index 1 for native or 2 for SPL. The historical name remains. We used the guard and clone lemmas and derived the credit from the checked addition and settlement checks in [Custody.lean](funds9/Custody.lean). | Owner adoption on 21 Dec 2026 (`REFEREE-FUNDS7.md`) |
| `terminalLink`, `TerminalWritesAt` | **Open links.** Identify the event with the decoded request, master, encoded nullifier, return bytes and plans. Preparation preserves the vault. Withdrawal precedes fee payment. The selected lane, page and marker writes follow. Immediately before the marker write its owner is the Pool and its length is 48. | — |
| `Leg` with no payment or native payment | **Open occurrence link.** An absent leg has identical endpoints. A native leg uses the tracked source, planned destination and amount in a successful transfer. **Adopted** `TransferLamportsEffect24` requires distinct keys, adequate funds, exact debit and credit and preservation of other accounts, owners and data. | `transferLamportsPoolFnV2` (4 / 10 / 12 Nov 2026 class-level delegation, no separate per-text owner-decision record, `SOUND-LEDGER.md:2706,2855`; `AUDIT-FINAL-2.md:246`) |
| `Leg` with SPL payment | **Open link.** For each leg supply its settlement slice, successful checked plan constructor and settlement call, identify source index 1 with this vault and match the plan's starting value to this leg's starting state. The fee starts at the intermediate balance. `SignedReadback` identifies the first copy at index 0 of the signed two-copy CPI with the post-call vault. In `FUNDS9` this wrapper omits explicit `SliceDistinctKeys24`, `InstructionAccountWritable24` and `ai.executable = false` guards (added in [FUNDS10.md](FUNDS10.md)). We derived the debit from the parsed copy and checked plan. | `SPL-R1` `SignedCopyTwoCpiReadbackRow32` (20 Dec 2026, `origin/main:docs/end-to-end/SOUND-LEDGER.md:3292`) |
| `DispatchLink` and `Forwarded` | **Open runtime link.** A successful verifier CPI dispatches to the pinned verifier entry point on the identical admitted ASQ2 bytes with the required length and prefix. Match the proof, master, checkpoint, lane, two registry accounts and verifier check account by key, owner and data cell as read-only nonsigners. The vector set by the verifier must equal the Pool return slice. Correct program loading, cross-crate SDK interpretation and physical return-data correspondence remain external. | — |
| Translation and library externals | **Trusted interface.** We use the emitted definitions and joint external types, including opaque account operations, sysvars, SHA-256, memory and library functions. [axioms.txt](funds9/axioms.txt) enumerates every dependency per inspected declaration. Program-to-ELF correspondence and consistency of these interpretations remain open. | — |

## Note accounting under Option B3

In [Occupancy.lean](funds9/Occupancy.lean) we proved `deposit_pair` from successful translated deposit loading. We recovered the salt, note commitment, compression of the triple `(commitment, zero, false)`, append and next root and sequence. The last argument records second-slot occupancy. We impose no `NoEmptyCommitment` condition.

For `selected_created` and `note_conservation` we use the following additional premises. None enters the physical balance equation.

| Premise | Classification and meaning |
|---|---|
| `PairLeafCR seen` | **Cryptographic assumption.** Among pairs in the supplied list with a note opening for at least one child, two successful compressions to the same digest have identical first child, second child and occupancy bit. |
| `PairLeafZeroPreimage seen` | **Cryptographic assumption.** No such witnessed triple in the list compresses to the empty leaf digest. The restriction concerns the compressed pair. A child commitment may equal zero. |
| `Opening`, `Extraction.input`, `history` | **Open extraction and authentication.** For each accepted query identify an input digest and a witnessed pair in the list with the selected child equal to that digest. Supply its successful compression and a note opening. Selection of the second child requires occupancy. Its leaf digest must be zero or come from a witnessed listed pair whose first and any occupied second commitment belong to the issued list. |
| `value`, `serial`, `binding` | **Open binding.** Assign a single base-unit value and a single master and nullifier pair to each input digest. The pair for every consumed input must equal the logged identifier. |
| `change`, `split` | **Open value relation.** For each query the input value equals both payments plus the total value of new private outputs, including transferred value. |
| `issued` | **Open issuance relation.** The total value in the issued list plus initialisation funding equals all incoming amounts plus all new private outputs. This requires complete accounting for the chosen interval. |

We excluded the empty leaf by the zero-preimage assumption and identified the triple by collision resistance. We then used the occupancy bit to establish membership of the selected input. By marker uniqueness and binding, the consumed digests are distinct. We proved that their multiset plus a remaining multiset equals the issued multiset. The final vault balance equals the initial balance plus initialisation funding plus the value of that remainder. This aggregate statement uses a single issued list. Proving that each input already existed at its anchor requires an ordered authenticated history. We have no quantitative estimate for the two hash assumptions here.

## Signed withdrawal measured in LiteSVM

We used the existing [chain harness](pin5/v2_pin5_chain_fixtures.rs) with signature checks enabled and a [host overlay](funds9/witness.py) to record accounts, instruction bytes and verifier calls. The Pool and verifier ELF digests matched [pin5-elf.tsv](pin5/pin5-elf.tsv), respectively `48502802` and `72256713` in abbreviated form. We changed no on-chain path. We ran neither a deployment nor a network transaction.

The Pool began without seeded Pool state. After AS2I, a deposit of 1,000 units and seven one-unit deposits, we made checkpoint 0. A transfer created 600 and 363 units and paid a fee of 37. We made checkpoint 1 and spent the second output of that transfer in the withdrawal. We then made checkpoint 2. We checked the three distinct roots using the live lanes.

| Transaction | Measured CU |
|---|---:|
| AS2I | 105,587 |
| AS2D for 1,000 units | 750,856 |
| AS2C at sequences 0, 1 and 2 | 270,008 / 267,024 / 265,552 |
| ASQ2 transfer | 1,252,748 |
| ASQ2 withdrawal | 1,264,808 |

The witness interval is the withdrawal transaction alone. It includes **one verifier invocation and one successful return**, followed by settlement in that transaction. There are two ASQ2 calls in the longer setup and withdrawal history. A query here means one invocation of the verifier, independently of the number of proof openings. The signed limit was 1,299,999 CU. The withdrawal used 35,192 CU less than the project ceiling.

| Six-decimal SPL account | Before, base units | After, base units | Change |
|---|---:|---:|---:|
| Vault | 970,000 | 683,000 | −287,000 |
| Recipient | 23,000 | 273,000 | +250,000 |
| Fee recipient | 54,000 | 91,000 | +37,000 |

We checked `363 = 250 + 37 + 76` in payment units. The 433-byte instruction contained a 429-byte request and four hints. The return contained 888 bytes. The staged account contained the 848-byte candidate state followed by the 65,372-byte proof and remained unchanged. The SHA-256 digests were `4b199183886e1bba35300c31e4ef6f70f7d47c566780dc44c167004b6da787af` for the instruction and `ae8c6915a176868e987d367896b2c9b6be63c7d7881f67198fb8e7470cb9705f` for the proof. [withdrawal.json](funds9/withdrawal.json) includes the public byte samples, account hashes, CU and call counts.

We addressed both contradictions in [the earlier payout example](REFEREE-FUNDS8.md). With nullifier limb zero equal to 2,109,873,211 we used lane 3 throughout. The root page was 5,184 bytes before and after the withdrawal. Its filled count advanced from two to three and the lane index from one to two. We checked the marker bytes, root slot and checkpoint anchor. Signed replay of each spend failed with an instruction error and left its eight protected accounts unchanged. Separately, the native verifier rejected 672 of 672 mutations for each proof. These were host tests. We did not run a native SOL withdrawal in LiteSVM.

In [Withdrawal.lean](funds9/Withdrawal.lean) we proved the translated lane calculation, root page size, request offsets, bindings and observed deltas. In [Projection.lean](funds9/Projection.lean) we checked the payment and account keys. Under the adopted key round trips alone, `observed_query` constructs a singleton query log with those keys, request, return, serial and both payments. In `observed_call` we proved that a successful `processAt` between the two recorded vault images, under the SDK rows, has exactly one accepted query and a total debit of 287,000. The images alone do not determine every query field.

**Limit of the witness.** We observed actual acceptance in LiteSVM. We have not constructed a Lean inhabitant of the entire `processAt` relation for these bytes. That would require interpreting the opaque SDK calls, providing their intermediate states and proving correspondence with the measured execution. The projected log is inhabited independently of any assumption of successful dispatch. We did not evaluate the STARK in the Lean kernel.

## Reproduction and audit

We ran `bash docs/v2-128/pin_check5.sh .` before starting. All 38 checks passed. The focused Lean sources are at `edbbc32d391931dcd06869f74d33dcdefe55e130`. We recorded 30 successful single-file checks, 182.52 seconds of summed wall time, a maximum RSS of 4,336,700 KiB for `AspisV2.Funs` and zero swaps. In [runs.tsv](funds9/runs.tsv) we give the exact module, exit code, wall time, peak RSS, swaps, staged source hash, audit count and revision. We collected 70 `#print axioms` results with no `sorryAx` or compiler trust shortcut. The sample lane, page size, request fields, payment keys and deltas use only `propext`, `Classical.choice` and `Quot.sound`. The handler results also depend on the external declarations listed in the audit.

Use an isolated directory on BUILD_HOST with Lean 4.36.0-rc2 on PATH. Set `V` to the absolute location of `docs/v2-128`, `AENEAS_LEAN` to the cached Lean backend, and `POOL_RAW` and `VERIFIER_RAW` to the PIN-5 raw emission directories containing each crate's four files. Export these variables. Use fresh local module outputs. The preparation script checks all eight raw hashes and combines the external types. The check script uses one thread and a separate systemd scope for each file, with 6 GiB high, 8 GiB maximum and no swap.

```sh
mkdir -p src
printf '%s\n' 'name = "funds9"' > lakefile.toml
python3 -B "$V/funds9/prepare.py" "$POOL_RAW" "$VERIFIER_RAW"
bash "$V/funds9/check.sh" $(python3 "$V/funds9/evidence.py" --order)
python3 "$V/funds9/evidence.py" edbbc32d391931dcd06869f74d33dcdefe55e130
```

For the signed run use a private copy of the prepared PIN-5 host test tree named `harness`. Export `CARGO_TARGET_DIR` for its private cached target, `SIM_SIGNER` for a retained simulator signer and `ELF` for the two pinned programs and `spl_noop.so`. Use absolute locations. Run `bash "$V/funds9/signed.sh"` in the isolated directory. The script collects the commands used for the release build, the signed run and the [receipt checks](funds9/receipt.py). It compares the observations excluding variable timing and memory figures.

The host test tree has different hashes from the unified emission tree for `f5w24_terminal.rs`, `f5w24_format.rs` and `f5w24_rank.rs`. We recorded [the host hashes](funds9/harness.sha256) separately. We found a cached trace builder with the old zero-change restriction, forced recompilation of the corrected PIN-5 trace source and obtained identical fixture files. The measured change was 76 units. The capped Rust 1.94.1 release build with three jobs took 41.21 seconds and peaked at 562,672 KiB. Proof generation and the signed chain took 13.08 seconds and peaked at 70,776 KiB. Both exited zero with zero swaps. The host executable had SHA-256 `5eae75e9373021e2aae1c59ab9306f877df715389150edc26dee4e2c8a1788d3`.
