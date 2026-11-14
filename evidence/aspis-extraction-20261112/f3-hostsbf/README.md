# Lane F3: the host build and the Solana build of the verifier, every digest compared by value

Status: target not yet established. This is a tool record of a measurement. Nothing in it is proved. Equal digests on
66 inputs are a test on those 66 inputs, not a statement about all inputs.

Commit under test: `aspis-next` 0e08c52c3cae9d36492460f6e6586d86fab358dd (host tree `W/src-nx7`, archive sha256
9effe4ee9c00f202a118a05e96474d276863b3fca6c0e557e25295d00a1538c0, equal to the local `git archive` of the commit;
files sha256 a21a1d50bf5adcba9b1132b995b4c134c05cab89512169b3a8584e2baa02ef49). `W` =
`~/project-offloads/future-version-20261111` on the build host. Nothing was written to `aspis-next`.

## What was asked

ASPIS-PIN-RULES section 3: "every Merkle parent digest and transcript digest is compared between the host build and
the Solana build", and "every site where the Solana build compiles different Aspis code from the translated host
build is a runtime-boundary call, the allocator, the entry point, or test code". Gate (vii) checks the second by
source. This lane tests both by value: the verifier program compiled for Solana (SBF, run in LiteSVM under the Pool)
and the same crate compiled natively at the deployed features run on the same inputs, and every digest is compared
in count, order and bytes, up to and including the decision.

## 1. Where the digests are computed (head, deployed features)

Verifier program (`programs/r1-cost-probe`, features `aspis`; path `process_r1_cost_probe_instruction` ->
`r1_pool_adapter::process` -> `stage2` -> `stage2_owned` (one-tx) -> `one_tx::verify_unobserved`):

- One digest backend. `SolanaDigest` (`programs/r1-cost-probe/src/lib.rs`, lines 9 to 31) is the only `Digest32`
  the program instantiates. `digest` calls the SDK's `hashv`; `digest_into` calls the `sol_sha256` syscall on Solana
  and `hashv` on the host. This is the one target-dependent Aspis site on the verification path (gate (vii) lists
  `digest_into` and the Pool's `runtime_stack_height_v1`). Every digest below goes through this backend.
- Semantic transcript: `crates/aspis-r1-cost-probe/src/r1_wire.rs` `SemanticTranscript::new` (start frame, line 314)
  and its rows (lines 335 to 337: absorb, block, next state), entered from `r1_semantic.rs` line 106.
- Opening transcript: `transcript.rs` `Transcript::new`, `absorb`, `block` (block and next state). It starts in
  `verifier.rs` `Prepared::new` (line 90) and continues without a new start in `one_tx.rs` `final_sumcheck_checks`
  (`Transcript::resume`, rows 33 to 39).
- Merkle leaves: `candidate.rs` `batch_leaf` -> `aspis-core` `state_only_private_merkle::private_leaf_hash_with_digest`
  (parts `[0x10, tree tag]`, value, salt).
- Merkle parents: `one_tx.rs` `merged_merkle` / `merged_tree` -> `multiproof.rs` `verify_counting_merged` ->
  `merged_level` (`digest_into`, parts `[0x12]`, left, right), three trees. `verify_hooked` runs this last.
- No other hashing call on this path. The `HashFn` uses in `aspis-core` (v6 and v7 modules) are reached only through
  `LegacyHashFn`, which the program does not instantiate. The `hashv` calls at `lib.rs` lines 96 and 169 are in the
  two-transaction branch, which is not compiled with `pool-adapter`. PDA derivation (`create_program_address`) is the
  SDK's.

Pool (`programs/aspis-pool`, deployed features `r1-split-checkpoint,pair-forest-source-invariant-audit,
pair-forest-source-result-invariant-audit`). The settlement handler `process_pair_forest_terminal_with_host_v1`
computes no Merkle or tree digest. It writes the afterstate the verifier returns: `next_lane_image_box_v1` encodes
through `encode_lane_from_authenticated_result_v1`, which checks the frontier against the empty roots and omits the
Poseidon reconstruction. The Pool's Poseidon2 tree code runs only on deposit (`prepare_deposit_append_v1` ->
`append_one_with_empty_roots`, and `pool_v1_note_commitment`) and on the forest checkpoint
(`pool_v1_pair_forest_global_root_v1`). The Poseidon calls in `aspis-statement` `pair_forest_terminal.rs` from line 640
are in a `#[cfg(not(target_os = "solana"))]` module. The SHA-256 helper `solana_sha256` (`processor.rs` line 112) is
used only behind `pair-afterstate-evidence`, which the deployed build does not enable. The `sha256` helpers in
`verifier_dispatch.rs`, `pair_forest_dispatch.rs` and `pair_processor.rs` are in `#[cfg(test)]` modules.

### What observation already existed

None of it emits a digest.

- `trace` (aspis-r1-cost-probe, `trace.rs`): a `std` thread-local of `(tag, index, 32-byte WideExact)` records. Tags 0
  to 17 are field values: samples, query values, folds, weights, relation sums. It is host only, and the program does
  not enable it. Since 0e08c52c3ca it is its own feature.
- `phase-observer` / `cu-profiling` / `detail-phases` (programs/r1-cost-probe/Cargo.toml): phase markers. With
  `cu-profiling` the program logs `r1:<phase>` and the compute units, and it enters `one_tx::verify` (the observed
  entry) instead of `verify_unobserved`, so it is not the deployed path. `detail-phases` adds finer markers and the
  tag-12 relation probe.
- The round gate's observed mutant build (`mutant-build-observed` in `host/fv_round_checks.sh`): `one_tx_mutants`
  built natively with `aspis-r1-cost-probe/aspis aspis-r1-cost-probe/phase-observer`. It calls the library function
  `one_tx::verify` on each mutant and counts observer marks. It has no SBF run and records no digest.

## 2. The measurement build

`host/f3-instrument.patch` is the instrument, as a diff against 0e08c52c3ca. Its sha256 is
8c267e919a91b9e628dfb663e1e711dc082b768e68e5206d35af6bd6b6458fe4.

- `programs/r1-cost-probe/Cargo.toml`: a new feature `f3-digest-log = []`, off unless named, and the example
  `f3_host` with `required-features = ["aspis", "f3-digest-log"]`.
- `programs/r1-cost-probe/src/lib.rs`: four existing lines get a `#[cfg(feature = "f3-digest-log")]` statement
  appended on the same line, so the line count and every existing line's text up to the append are unchanged:
  - `digest` returns through `f3::logged`;
  - `digest_into` calls `f3::log` after either branch;
  - the entry calls `f3::enter` first;
  - the entry returns through `f3::exit`.
  With the feature off, the token stream is the frozen one. The module `f3` is appended at the end of the file. It
  writes with `sol_log_data` and allocates nothing on the heap, apart from `get_return_data` in `exit`:
  - `F3I`: program id, instruction data, the clock the program will read, account count;
  - `F3A`: per account: index, key, owner, lamports, rent epoch, the signer/writable/executable flags, data length,
    and the SHA-256 of the data;
  - `F3D`: per digest: the 32-byte output and the input's shape (part count; per part its length and first two
    bytes);
  - `F3X`: the result code and the return data.
- `programs/r1-cost-probe/examples/f3_host.rs`, the host runner. The program crate is compiled for the host at
  features `aspis,f3-digest-log`, release profile, overflow checks off (asserted at run time), and the same deployment
  ids. The runner installs SDK syscall stubs:
  - `sol_log_data` prints the runtime's `Program data:` format;
  - the clock returns the clock the SBF program read;
  - return data is stored and read back as the runtime does (empty reads as none).
  It then calls `process_r1_cost_probe_instruction` on each run's inputs. `msg!` prints directly on the host
  (solana-msg 2.2.1).
- `tools/r1-cost-probe/src/bin/f3_sbf.rs`, the SBF harness. It is built in the tree's own tools crate (LiteSVM 0.16.0,
  agave 4.2.1, `--locked`). It follows `one_tx_replay` for every recorded payment: recorded pre-state, devnet rent,
  signature verification off, and the recorded proof re-packed into the one-transaction format.
  - The Pool is the head Pool ELF 6302e355… (`W/out/PL-nx7`). The verifier runs at its devnet address `BLgzrkDi…`.
  - Each input runs twice: the instrumented ELF, with the limit raised to 40,000,000 and no log truncation; and the
    deployed-configuration ELF, at the real 1,400,000 limit.
  - From the verifier's own `F3I`/`F3A` records, it writes the host runner's inputs. Each account's data comes from
    the accounts installed before the transaction, checked against the recorded SHA-256 and length. All seven
    accounts the Pool passes were unchanged at the CPI in every run.
- `host/f3_compare.py`, the comparison. Per run, the verifier's `Program log:` and `Program data:` lines of the SBF run
  must equal the host runner's lines one for one. The result code must agree with the host runner's own status and
  with the SBF end line. The instrumented and deployed ELFs must make the same decision. Digest records are classified
  by input shape: Merkle parent `[1, 32, 32]` with tag 0x12; Merkle leaf, first part of two bytes; transcript,
  everything else.
- `host/f3_select_mutants.py`: a seeded sample from the round gate's corpus `W/rounds/nx6/mutants-deployed.txt`
  (sha256 4431edc4…, the deployed-settings output of `one_tx_mutants`). Seed 20261114. Six mutants per operation and
  per rejection class (Parse, Semantic, Query, Relation, Merkle) gives 60 rejected mutants. The harness applies each
  mutant with the code of `one_tx_mutants`, and checks its packed proofs against the corpus header (transfer
  0988b062…, withdrawal ed670629…).

### The deployed configuration is untouched

The deployed configuration was built from the patched tree (features `aspis`, the recipe of `W/fv_frz_build.sh`:
cargo-build-sbf 3.1.13, `-j 4`, `--locked`, offline, ids `37hdATMk…` / `9pWwAcBg…` as the round gate's `nx7-meas`).
It gives **33d66a28424051e56a2d33dadc5f29c717abbc5ff81e6023ada1987dd9d628ea**, the head ELF, from all three patched
trees: attempts F3-sbfdep-1 (src-f3), F3-sbfdep-2 (src-f3b) and step `sbf-dep-build` of F3-all-4 (src-f3c, the final
tree).

The instrumented build (features `aspis,f3-digest-log`) gives
a022099c1d42f13a6f2b3fcbdb56475b716b05b19c364a007bc206fe9d3f03d3 from all three trees (960,776 bytes). The 34 SBF
stack-offset messages of the instrumented build are identical in function and offset to the deployed build's
(compared for -1 and -4). The Pool was not instrumented, so it was not rebuilt; the runs use its head ELF
6302e3550929733736a07d035084438eb5dbf3397d856bb3a20613a938f7a83a.

The three patch versions (v1 30195d62…, v2 43e87c87…, final 8c267e91…) have identical hunks for `Cargo.toml` and
`lib.rs`. They differ only in the example runner and the harness, which are not part of the program build. See
"Attempts".

## 3 and 4. Runs and results (F3-all-4, `run4/`)

There were 66 runs, 33 per recorded payment (transfer, withdrawal):

- the accepted settlement;
- `changed-certificate`, one changed certificate byte, as in `one_tx_replay`;
- `pinned-format`, the recorded two-transaction buffer;
- 30 rejected mutants.

| | result |
|---|---|
| runs compared, host against SBF | 66 of 66, **all equal** (`run4/report.json`, status EQUAL, no difference) |
| records compared | 20,570 |
| digests compared | 19,914: 12,344 Merkle parents, 924 Merkle leaves, 6,646 transcript |
| transfer, accepted | 1,072 digests (870 parents, 66 leaves, 136 transcript), result 0, the same return data (the 792-byte `ASR8` result) |
| withdrawal, accepted | 1,060 digests (858 parents, 66 leaves, 136 transcript), result 0, the same return data (the 792-byte `ASR8` result) |
| changed certificate (both) | 136 transcript digests, then `r1:error:Relation`, code 12884901888 (InvalidInstructionData) |
| pinned-format buffer (both) | no digest; InvalidAccountData (17179869184) from the adapter's length check, no error text |
| 60 mutants | equal up to and including the rejection. Records per run: 10 (no digest) to 1,082. 12 per class. Every error text equals the corpus verdict of the library-level run (60 of 60) |
| instrumented ELF against deployed ELF | the same transaction error, verifier end line and verifier log lines in 66 of 66 |
| deployed ELF, accepted, transaction compute | 1,232,910 (transfer), 1,240,964 (withdrawal). These equal the round gate's nx6 replay (`one_tx_transaction_cu`, same verifier and Pool ELFs) |

Every Merkle parent digest and every transcript digest computed in these 66 runs is byte-equal between the Solana
build and the host build. They come in the same order, with the same decision and the same rejection point. That
includes all 19,914 digests through `digest_into` / `digest`, the target-dependent backend. **No difference was found,
so there is no major finding to report.**

`run4/runs.tsv` has one line per run. `run4/digests-accept-and-negatives.tsv` has every digest, in order, of the two
accepted runs and the two changed-certificate runs, for the Lean fidelity lanes to compare against. The full SBF logs
(`runs.json`, 4.7 MB), the host inputs (`inputs.txt`, 8.1 MB) and the host output stay on the host under
`W/f3/runs/4`, with their sha256 in `run4/outputs.sha256`. The input hashes are in `run4/inputs.sha256`.

## The comparison fires on a planted violation

`host/f3-plant.patch` adds one host-only statement to `multiproof.rs` `merged_level`:
`#[cfg(all(f3_plant, not(target_os = "solana")))] { nxt[w][0] ^= 1; }`. It flips one byte of every paired Merkle
parent in the host build only, which is a target-dependent change in Aspis Merkle code. The tree is src-f3cplant,
built with `RUSTFLAGS=--cfg f3_plant` (F3-hostplant-4, binary 731f3615…). It ran on the same inputs, and
`f3_compare.py` reported DIFFERENT with exit 1 (`run4/report-plant.json`).

The difference shows in exactly the 19 runs that compute Merkle parents: the 2 accepted runs, the 12 Merkle-rejected
mutants, and 5 Parse-rejected mutants whose rejection comes from the padding check in the Merkle phase. The first
difference is at record 431 (transfer) or 373 (withdrawal), the first parent digest computed from a flipped child. The
47 runs that reject before any parent is computed stay equal, as they should, because the plant changes nothing they
compute.

The unplanted build passes on the same inputs (above). The comparison script was also run locally on a synthetic pair
of record lists, and it reports the first differing record.

## What this does not show

- It is a test on 66 inputs: 2 recorded payments, their 2 negatives each, and 60 seeded mutants. It says nothing
  about other inputs.
- "Host build" here is a native rustc 1.94.1 build of the head at the deployed features and `cfg` (not
  `target_os = "solana"`). Charon reads the MIR of the same source and `cfg` with its own pinned toolchain; the Lean
  emission is compared by lanes F1 and F2, not here.
- The emission's deployment ids are `4hxEyoU8…` and `9pWwAcBg…` (fv_emit_cfg_verifier.json). These builds use
  `37hdATMk…` and `9pWwAcBg…`, the ids of the recorded payments and of ELF 33d66a28. Only the pool-id constant
  differs.
- The host inputs come from the SBF run:
  - the program id, the instruction data and the clock come from the verifier's `F3I` record;
  - the account fields come from its `F3A` records;
  - the account data comes from the installed pre-state, checked by hash.
  The equality of the `F3I` and `F3A` records therefore checks this transport. It is not an independent input.
- Field values that are not digests (fold values, weights, sums) are not compared here.
- The instrumented runs use a raised compute limit. The instrumented accepted transfer consumes 1,836,529 units,
  above 1,400,000, because each record costs compute. The deployed-ELF runs at the real limit decide the same.

## Not done

- The Pool is not instrumented. Its settlement path computes no Merkle or tree digest, by source (section 1). Its
  Poseidon2 tree hashing runs on deposit and on the forest checkpoint, which these payment runs do not include. A
  value comparison there would need instrumentation in `aspis-statement` (which has no SDK dependency) and a host run of
  the Pool processor with its token and system CPIs emulated by syscall stubs. The recorded PIN2 run has `deposit-0`,
  `deposit-1` and `forest-checkpoint` transactions, but whether they replay under the head Pool was not tried.
- The brief says to rerun the final check on Stream C's head emission when it exists. That does not apply here,
  because F3 reads no emission.
- Nothing was committed to `aspis-next`. The patched trees and targets are under `W/f3` only.

## Attempts

| attempt | what | result |
|---|---|---|
| F3-tree-1 | src-f3 = src-nx7 + v1 patch | exit 0 |
| F3-sbfdep-1, F3-sbfins-1 | SBF builds from src-f3 | exit 0; 33d66a28…, a022099c… |
| F3-host-1 | host build from src-f3 | stopped while waiting for a slot. The v1 example had a compile error (comparing `Result<u8, Box<dyn Any>>` with `==`), found by reading, and the harness had a borrow pattern changed for safety. Fixed in v2. |
| F3-tree-2, F3-sbfdep-2, F3-sbfins-2 | src-f3b, v2 patch | exit 0; the same two ELF hashes |
| F3-host-2 | host build from src-f3b | stopped while waiting for a slot. The remaining steps were moved into one slot job, because the three slots were contended. |
| F3-all-3 | v2: host build, harness build, then runs | exit 1. The harness called `LiteSVM::get_feature_set`, which LiteSVM 0.16.0 gates behind its `internal-test` feature. Fixed in v3 with `LiteSVM::mainnet_feature_set()`, the set `LiteSVM::new()` uses (as `fused_probe.rs` does). |
| F3-all-4 | src-f3c (v3, final): both SBF builds, host build, harness build, planted host build, sample, SBF runs, host runs, comparison, planted comparison | exit 0, status PASSED |

Receipts (`receipts.txt`; each in `W/receipts/<attempt>/`): every scope ran with MemoryHigh 6 GiB, MemoryMax 8 GiB,
swap max 0, and no memory event. F3-all-4: wall 15:05.51, peak RSS 650,276 kB, cgroup memory.peak 3,077,410,816 B
including page cache. Per step (`run4/steps.txt`):

- sbf-dep-build 145 s;
- sbf-ins-build 146 s;
- host-build 121 s;
- tools-build 358 s;
- plant-build 128 s;
- SBF runs 4 s (132 LiteSVM transactions);
- host runs under 1 s.

The build records (commands, exact environments, source hashes, ELF and binary hashes) are in
`builds/build-records.txt`. Final tree src-f3c: files sha256 f3ba7fbe…40a71, plant tree 8d73bbdf…2d9282. Binaries:

- f3_sbf 098d1331…;
- f3_host 44853604… (the same from src-f3b and src-f3c);
- planted f3_host 731f3615….

## Files

- `host/`: every host script of this lane, and the three patch versions plus the plant patch.
  - `f3_tree.sh` makes the trees; `f3_build_sbf.sh`, `f3_build_host.sh` and `f3_build_tools.sh` are the builds.
  - `f3_all.sh` and `f3_launch_all.sh` are the final single-slot job.
  - `f3_chain1.sh`, `f3_chain1b.sh`, `f3_chain2.sh` and the `-v1`/`-v3` copies are earlier drivers, kept for the
    record.
- `run4/`:
  - `steps.txt`, `sample.tsv`;
  - `report.json`, `report-plant.json`;
  - `runs.tsv`, `digests-accept-and-negatives.tsv`;
  - `inputs.sha256`, `outputs.sha256`.
- `builds/build-records.txt`, `receipts.txt`.
