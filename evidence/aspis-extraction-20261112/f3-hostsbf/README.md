# Lane F3: the host build and the Solana build, every digest compared by value (verifier and Pool)

Status: target not yet established. This is a tool record of a measurement. Nothing in it is proved. Equal digests on
66 verifier inputs and 12 Pool inputs are a test on those inputs, not a statement about all inputs.

Contents:
- Sections 1 to 4: the verifier (`run4/`).
- Section 5: the Pool's Poseidon2 tree hashing, a follow-up asked by the lead (`run6/`).
- "Deployment ids": the program ids the emission and the measurement builds embed.
- Finding outside fidelity: a deposit into a lane that already holds leaves does not fit the 1,400,000 compute limit
  (section 5, "Compute").
- Section 6: where that compute goes, compression by compression, and a scratch prototype that removes only a
  repeated check (`dep7/`). Measurement only, not a patch to land.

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
`verifier_dispatch.rs`, `pair_forest_dispatch.rs` and `pair_processor.rs` are in `#[cfg(test)]` modules. Section 5
checks the settlement claim by value: the instrumented Pool records no Poseidon2 call on the two settlements.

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

The verifier runs of `run4/` used patch v3: `host/f3-instrument-v3.patch`, a diff against 0e08c52c3ca, sha256
8c267e919a91b9e628dfb663e1e711dc082b768e68e5206d35af6bd6b6458fe4. The final patch is `host/f3-instrument.patch`
(v5, cef2b4f446fe53093052346992f7c2a7f46751dc3c840320bf446aa0778bf58a). It adds the Pool instrument of section 5. Its
hunks for the verifier's files (`programs/r1-cost-probe/Cargo.toml`, `src/lib.rs`, `examples/f3_host.rs`,
`tools/.../f3_sbf.rs`) are identical to v3's.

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

## 5. The Pool: Poseidon2 tree hashing, host build against Solana build (F3-pool-6, `run6/`)

### Instrument (patch v5, in addition to the verifier's)

- `crates/aspis-statement`: a feature `f3-tree-log = []`, off unless named. `src/poseidon2.rs` gets same-line
  appends only (line count unchanged) in five functions:
  - `permute`, `permute_optimized_untraced` and `permute_optimized_with_trace` record every Poseidon2 permutation,
    its 16-limb input and output (`F3P`, kind 0, 1, 2);
  - `merkle_node_compress_v3` records left, right and parent (`F3N`);
  - `hash_fields` records the domain, the input length, the first 64 input limbs and the output (`F3S`). This covers
    the note commitments.

  The module `f3_tree`, appended at the end of `src/lib.rs`, hands each record to a Rust-ABI symbol
  `aspis_f3_tree_log`, because the crate has no SDK dependency. Adding one would change Cargo.lock.
- `programs/aspis-pool`: a feature `f3-tree-log = ["aspis-statement/f3-tree-log"]`. The module `f3_pool`, appended
  at the end of `src/lib.rs`, defines that symbol (`sol_log_data`). It also defines `enter`, which records the
  program id, the instruction data, the clock, the rent and each account (`F3I`, `F3A`), and `exit`, which records
  the result and the return data (`F3X`). In `processor.rs`, `process_instruction` calls `enter` on its signature line
  and returns through `exit` on its tail line, so the line count is unchanged. Its early returns before the dispatch
  are not recorded.
- `programs/aspis-pool/examples/f3_pool_host.rs`, the host runner. The Pool crate is built for the host at the
  deployed features plus `f3-tree-log`, release, overflow checks off. The runner:
  - lays the inputs out exactly as the runtime serializes them and reads them with the SDK's `deserialize`, so
    account resizing works as on Solana;
  - calls `processor::process_instruction`;
  - prints every account's lamports, owner, data length and data SHA-256 after the run.
- **Host emulation of cross-program calls**, minimal and exact. `sol_invoke_signed` is emulated for three
  instructions and refuses any other call (`F3HOST cpi-refused`, error `Custom(0xF30E00)`):
  - System CreateAccount: both accounts must sign, directly or, for the new account, through the caller's seeds
    (checked with `create_program_address`). The new account must hold no lamports and no data and be system-owned,
    and the funder must hold enough. The emulation moves the lamports, sets the data length (zeroed) with
    `AccountInfo::resize` and sets the owner with `assign`.
  - Token TransferChecked: the authority must sign and own the source. The source, mint and destination must agree on
    the mint, the decimals must match the mint (byte 44), both token accounts must be initialized, and the source must
    hold enough. The emulation moves the amount (bytes 64 to 72).
  - Token InitializeAccount3: the account must be 165 zero bytes and the mint initialized. The emulation writes the
    mint, the owner and state Initialized (byte 108); every other byte stays zero (amount 0, no delegate, not native,
    no close authority).

  Each emulated call is printed with its program, data and accounts. The comparison requires this list to equal the
  SBF run's inner instructions (program, data, accounts, in order). It also requires the accounts after the run to be
  equal, so any divergence of the emulation from the real System and Token programs shows.
- `tools/r1-cost-probe/src/bin/f3_pool_sbf.rs`, the SBF harness, and `host/f3_pool_compare.py`, the comparison.

### The deployed configuration is untouched

From the final tree src-f3e (src-nx7 + v5, files sha256 a2b05f35…e999cc), attempt F3-pool-6 built:
- **Pool, deployed features: 6302e3550929733736a07d035084438eb5dbf3397d856bb3a20613a938f7a83a**, the head Pool;
- verifier, deployed features (`aspis-statement` changed, so it was rebuilt too): 33d66a28…628ea, the head ELF;
- instrumented verifier: a022099c…f03d3, unchanged;
- instrumented Pool: 19f5104a6df8e961379c64028b6688aed7d43d8acda9d00d11ec0e2605af34d8.

The Pool's 28 SBF stack-offset messages are identical in the deployed and instrumented builds
(`run6/pool-dep-build.stack.txt`). The superseded attempt F3-pool-5 (tree src-f3d, patch v4) gave the same four ELF
hashes.

### Inputs, and the ids each run carries

| runs | ids | source |
|---|---|---|
| `aspis:pool-initialize`, `aspis:deposit-0`, `aspis:deposit-1`, `aspis:forest-checkpoint` | Aspis devnet run of 12 November: Pool 4hxEyoU8…, verifier 8EEVxFAX…, registry 9pWwAcBg…, upload 9DYn3ykk… | the recorded pre-states, instructions and slots of `evidence/aspis-freeze-20261112/devnet/receipts/ASPIS_spend/<step>-recording.json` (future-version, last changed in 0bc75915fae; sha256 in `run6/inputs.sha256`) |
| `aspis:deposit-0:constructed-N3`, `-N254`, `-N255`, `-N3:page-root-changed` | the same | built by script from `aspis:deposit-0`; see below |
| `pin2:pool-initialize`, `pin2:deposit-0`, `pin2:deposit-1`, `pin2:forest-checkpoint` | PIN2 run of 11 November: Pool 37hdATMk…, verifier BLgzrkDi…, registry 9pWwAcBg…, upload 9DYn3ykk… | `W/devnet/PIN2_TRANSACTIONS.json` (c510767e…); they replay under the head Pool |
| `pin2:transfer-settlement-one-tx`, `pin2:withdrawal-settlement-one-tx` | the same, with verifier ELF 33d66a28 at BLgzrkDi… | the recorded settlements re-packed into the one-transaction format as `one_tx_replay` does; SBF only, no host run (see below) |

Each Pool ELF runs at the recorded Pool address. Rent is devnet rent, and signature verification is off.

Constructed deposits. The recorded set includes a forest checkpoint, but both recorded deposits go into an empty lane
(N = 0, a single carry pattern). Four deposits were therefore built from `aspis:deposit-0`, using the same request,
commitment and lane 2:
- the lane holds N = 3, 254 or 255 deterministic canonical leaves, with root and frontier computed natively by the
  statement crate's `append_one_with_empty_roots`;
- history page 0 holds the N + 1 roots (`initialize_root_history_page_bytes_v1`);
- the account list is the one the Pool requires for the page mode: same page (N = 3, 254) is the eight accounts
  without payer and System program; rollover (N = 255) is eleven accounts, with page 0 read-only and the fresh page 1
  at index 3;
- the negative is N = 3 with one bit of the current root changed in page 0.

### Results

| | result |
|---|---|
| runs compared, host against SBF | **12 of 12 equal** (`run6/report.json`, status EQUAL): every record in order, every cross-program call, the result, and every account after the run |
| records compared | 1,347: 606 Poseidon2 permutations, 582 Merkle-node compressions, 8 sponges (note commitments), plus input, account and result records |
| recorded deposits (4) | 44 permutations, 41 node compressions, 1 sponge each; calls: System CreateAccount (page 0) and Token TransferChecked |
| recorded forest checkpoints (2) | 47 permutations, 47 node compressions; call: System CreateAccount (checkpoint account) |
| recorded pool-initialize (2) | no Poseidon2 call; 11 calls (10 System CreateAccount, 1 Token InitializeAccount3), all emulated equal, account states equal |
| constructed deposits N = 3, 254, 255 | 84 permutations, 81 node compressions, 1 sponge; accepted at the raised limit; account states equal |
| constructed negative | the same 84, 81 and 1, then rejected with Custom 0x41532003 on both builds |
| settlements (2) | SBF only: the instrumented Pool records no permutation, compression or sponge, only `F3I`, `F3A` and `F3X`. This confirms by value that the settlement computes no tree digest |
| instrumented against deployed Pool ELF, both at the raised limit | the same decision, calls and account states in 14 of 14 |
| frozen Pool ELF 0553a8bd (the devnet program 4hxEyoU8) at the raised limit | decides as the head Pool in 14 of 14 |

Every Poseidon2 permutation, node compression and sponge the Pool computes in these runs is byte-equal between the
Solana build and the host build. So is every account the Pool writes. **No difference was found.** One check of the
replay: the frozen ELF's genesis deposit `aspis:deposit-0` costs 1,067,535 compute units in LiteSVM, against
1,067,235 recorded on devnet. The 300-unit difference is the replay's two compute-budget instructions.

### Compute (a finding outside fidelity)

At the real 1,400,000 limit, every constructed deposit fails with ProgramFailedToComplete ("exceeded CUs meter"). This
holds for the head Pool and the frozen devnet Pool alike. At the raised limit they need:

| deposit | head Pool 6302e355 | frozen Pool 0553a8bd |
|---|---|---|
| genesis, N = 0 (recorded, `aspis:deposit-0`) | 930,696 | 1,067,535 |
| N = 3, same page | 1,742,242 | 2,003,720 |
| N = 254, same page | 1,751,707 | 2,013,261 |
| N = 255, rollover | 1,759,126 | 2,020,775 |

The records show where the cost goes. At genesis there are 41 node compressions: the leaf, then 20 to the new root
(append), then 20 to the same root again (the next lane image's encoder). At N = 3 there are 81: 20 ending at the
lane's current root before the leaf, the leaf, 20 more ending at the current root, then 20 and 20 ending at the new
root. So a deposit into a lane that already holds leaves recomputes the current root twice and the new root twice.
With the deployed features (`pair-forest-deposit-invariant-audit` is not among them), such a deposit does not fit the
1,400,000 limit. Only the first deposit into each of the eight lanes fits.

The recorded devnet runs never deposited into a non-empty lane. This is measured in LiteSVM on constructed states. It
is not a fidelity difference, and changing it needs a source or feature change, so it is reported and not acted on
here.

### The comparison fires on a planted violation

`host/f3-pool-plant.patch` adds one host-only statement after the permutation in `merkle_node_compress_v3`:
`#[cfg(all(f3_plant, not(target_os = "solana")))] { state[0] = state[0].add(M31(1)); }`. The tree is src-f3eplant,
built with `RUSTFLAGS=--cfg f3_plant` (F3-phostplant-6, binary 2c4db0c9…). On the same inputs, `f3_pool_compare.py`
reports DIFFERENT with exit 1 (`run6/report-plant.json`), in exactly the 10 runs that compute node compressions:
every deposit and both forest checkpoints. The first difference is the first `F3N` record, at record 16 (recorded
deposits), 14 (forest checkpoints and same-page constructed deposits) or 17 (rollover). The two pool-initialize runs,
which compute no Poseidon2, stay equal.

`run6/runs.tsv` has one line per run.

## 6. The deposit's node compressions: accounting, duplicates, and a scratch prototype (`dep7/`)

This is analysis and a scratch prototype only. Nothing here is committed to `aspis-next`. Lane R2F is rewriting the
same deposit handler, so the prototype is a measurement, not a patch.

### Method

Every compression was observed, not inferred.
- **Call chains.** A trace runner (`f3_pool_trace`, in `host/f3-analysis.patch`) is the Pool host runner plus one
  addition: inside the record sink, for every node compression (`F3N`) and sponge (`F3S`), it captures the backtrace
  (`std::backtrace::Backtrace::force_capture`). It keeps the frames of the Aspis crates and prints them with
  file:line. It is built with line tables (`CARGO_PROFILE_RELEASE_DEBUG=limited`), so inlined frames are named.
- **Inputs.** The runner ran on the inputs the head's instrumented Solana build saw (`run d7/sbf-base`).
- **Accounting.** `host/f3_pool_account.py` lists every compression with its chain and its inputs. It marks every
  compression whose `(left, right)` equals an earlier one in the same instruction.
- **Trees.**
  - Head: cfcb11d3f2a, tree `src-hd0`, archive e37a04a5…, made like `fv_frz_tree.sh`. Its Pool, statement and core
    production code equals 0e08c52c3ca's; the later commits only append test modules.
  - Frozen: 3d700effcab, `W/src-frz-a`, archive 1f0d78fb…, rechecked. The frozen instrument is
    `host/frozen-instrument.patch`, with the same records and same-line hooks.
  - The deployed configuration rebuilt from each instrumented tree equals the real ELF: head Pool 6302e355…,
    frozen Pool 0553a8bd…. File:line below are those of cfcb11d3f2a and 3d700effcab.

### Accounting at the head (cfcb11d3f2a)

One deposit of the recorded request into lane 2 holding N leaves, with c = the number of trailing one bits of N (the
carry length): c = 1, 2, 0, 8 for N = 1, 3, 254, 255.

Common call path: `process_instruction` (processor.rs:646) -> `dispatch_pool_instruction_v1` (697) ->
`process_pair_forest_deposit_with_runtime_v1` (pair_forest.rs:1141) -> `load_deposit_inputs_v1`. Every compression
ends in `pool_v1_tree_parent` (format.rs:242) -> `merkle_node_compress_v3`.

| group | order | count (N >= 1) | count (N = 0) | chain below `load_deposit_inputs_v1` | value computed | consumed by | same inputs as an earlier compression |
|---|---|---|---|---|---|---|---|
| A | 1 to 20 | 20 | 0 | (pair_forest.rs:1216) `decode_deposit_lane_box_v1` (1103) -> `decode_lane_account` (554) -> `decode_pool_v1_pair_forest_lane_state_v1` (pair_forest_accounts.rs:368) -> `IncrementalMerkleTreeV1::decode_with_empty_roots` (incremental_merkle.rs:520) -> `ValidatedIncrementalMerkleTreeV1::decode` (223) -> `from_parts` (212) -> `validate_with_empty_roots` (368) -> `reconstruct_nonfull_root` (407) -> `reconstruct_nonfull_root_from_level` | the lane's current root, recomputed from the stored frontier and leaf count | **CHECK**: equals the stored root (`RootMismatch`, mapped to `InvalidAccountType`); the consistency check of program-owned state | none (first instance) |
| L | 21 | 1 | 1 | (1221) `PoolV1PairLeafWitnessV1::leaf_digest` (pair_tree_profile.rs:173) | the pair leaf: the note commitment (sponge `F3S`, `pool_v1_note_commitment`, 18 input limbs) and the empty second slot | the append (C) | none |
| B | 22 to 41 | 20 | 0 | (1223) `prepare_deposit_append_v1` (pair_forest.rs:1066) -> `IncrementalMerkleTreeV1::append_one_with_empty_roots` (incremental_merkle.rs:442) -> `ValidatedIncrementalMerkleTreeV1::from_parts` (212) -> `validate_with_empty_roots` (368) -> reconstruction | the same current root, from the same frontier | **CHECK**: the same comparison as A, on the same values (`RootMismatch`, mapped to `StateHistoryMismatch`) | **all 20** repeat A's |
| C1 | 42 onward | c | 0 | `prepare_deposit_append_v1` (1066) -> `append_one_with_empty_roots` (449) -> `ValidatedIncrementalMerkleTreeV1::append_one` (246) -> `append_one_core_v1` (152, the carry loop) | the carry parents `(frontier[l], carry)` | WRITTEN: frontier slot c, and the new root through C2 | none |
| C2 | next | 20 - c | 20 | ... `append_one_core_v1` (166) -> `reconstruct_nonfull_root_from_level` from level c | the new root | WRITTEN: lane image (root), history page (root at sequence N + 1), receipt | none |
| D | 62 to 81 | 20 | 20 | (1078) `encode_pool_v1_pair_forest_lane_state_v1` (pair_forest_accounts.rs:321) -> `IncrementalMerkleTreeV1::encode_with_empty_roots` (incremental_merkle.rs:493) -> `validate_with_empty_roots` (368) -> reconstruction | the new root again, from the new frontier. Below level c the inputs are `(empty[l], empty[l])`; from level c up they are C2's inputs | **CHECK**: equals the root C2 computed (`RootMismatch`, mapped to `StateHistoryMismatch`); a comparison between two copies | **20 - c** repeat C2's; the c below are not repeats |

Totals:
- N >= 1: 81 compressions. 39, 38, 40 and 32 of them repeat an earlier one for N = 1, 3, 254 and 255 (20 in B, plus
  20 - c in D).
- N = 0 (the recorded deposits): 41. Groups A and B compute nothing there, because `validate_with_empty_roots` takes
  its sequence-zero branch (root == empty[20], no hashing). D's 20 all repeat C2's.

The order measured is the table's: A, L, B, C1, C2, D. Per-compression rows with full chains and inputs are in
`dep7/hd-nodes.tsv.xz`; the groups are in `dep7/hd-summary.json`.

### What is removable

The criteria are the soundness lead's: keep exactly one instance of a consistency check of program-owned state;
removing a recomputation that has no comparison between the copies is fine; removing a comparison is the owner's
decision.

- **B is removable.** It is the second instance of check A: the same function on the same decoded values
  (`decode_with_empty_roots` validates the tree before the Pool returns it), compared with the same stored root.
  Nothing has to be passed on. The append needs only the leaf count and the frontier, which A validated, and the
  `lane` value is not changed between A and B. The statement crate already has the type for this
  (`ValidatedIncrementalMerkleTreeV1`: "validate one raw tree exactly once ... then seal"; its `append_one`:
  "Append to an already-validated source without reconstructing its root"). The Pool's lane struct carries the plain
  tree, so `append_one_with_empty_roots` rebuilds and re-validates the capability. Removing B keeps A, the one
  instance, and leaves every other check and its order as it was.
- **D is not a pure duplicate.** Its 20 - c repeated compressions feed a comparison between two copies: the
  reconstruction against the root C2 just computed. Its c lower compressions hash the empty-root table, so the
  comparison also checks that the table's entry at level c equals the hash chain of the entries below it. Removing D
  drops that comparison. That is the owner's decision; it is measured below as P2, for information.
- **A stays.** It is the only comparison of the stored root with the stored frontier. The persisted-lane argument in
  the September record (below) is what would justify dropping it, and that too is the owner's decision.
- L, C1 and C2 are unique.

### At the frozen commit 3d700effcab, and how the duplication came about

The frozen Pool performs the same groups with the same counts and the same repeats: 41 at N = 0, 81 at N >= 1, with
39, 38, 40 and 32 repeats (`dep7/fz-summary.json`, `fz-nodes.tsv.xz`). The chains differ only where the rewrite
rounds split functions:
- A: `process_pair_forest_deposit_with_runtime_v1` (pair_forest.rs:1018) -> `decode_deposit_lane_box_v1` (970) ->
  `decode_lane_account` (525) -> ... -> `validate_with_empty_roots` (incremental_merkle.rs:337);
- B: `prepare_deposit_append_v1` (933) -> `append_one_with_empty_roots` (411) -> `from_parts` (152);
- C: the carry and reconstruction are inside `ValidatedIncrementalMerkleTreeV1::append_one` (190, 209);
- D: `prepare_deposit_append_v1` (945) -> `encode_with_empty_roots` (462).

So the duplication predates the rounds.

The records show it is an integration accident in the generic deposit path, found in September and fixed then only
behind a feature that the R1/Aspis build does not select:
- `docs/research/v7-pair-forest-deposit-invariant-cu-audit-20260901.md` (branch research), under "Why the second
  deposit hit 1.4M CU", lists the same repeated validations. At index 1 the generic path "consumed the entire
  1,399,850 CU available to the Pool program before reaching the Token CPI".
- It introduced `pair-forest-deposit-invariant-audit`. That feature replaces A (by a persisted-lane induction with a
  Lean theorem), skips B and replaces D by the encoder without reconstruction.
  `v7-deposit-invariant-promotion-20260902.md` put it into the default-off V7 one-transaction candidate aggregate.
- The R1/Aspis Pool build list `r1-split-checkpoint,pair-forest-source-invariant-audit,
  pair-forest-source-result-invariant-audit` first appears in commit 8089cab8f09 (17 October). It takes the
  terminal-path invariant features and not the deposit one. I found no record that decides to leave the deposit
  feature out. The Pool library audit of 10 November (`evidence/pc-pool-library1-20261110/PCM_SPEC_DIFFS.md`) notes
  "The deployed feature set does NOT select pair-forest-deposit-invariant-audit" without drawing the compute
  consequence.
- The source's own design (the sealed `ValidatedIncrementalMerkleTreeV1`, and the comment in `validate_with_empty_roots`
  that recomputing the twenty parents "is prohibitively expensive in the Pool's preparation instruction") is to
  validate once. The generic deposit path validates the stored tree twice and the new tree twice.

The feature's effect, measured. The trace runner built with the feature gives **21 compressions for every deposit**
(L, and 20 in `append_pair_leaf_from_program_invariant_v1`) at the head and at the frozen commit (`dep7/hdinv-*`,
`fzinv-*`). Compute is in the table below. It removes A as well, which is the owner's decision.

### Prototype (scratch, `W/f3/src-p1`, `src-p2`; `host/proto-p1.patch`, `host/proto-p2.patch`)

- **P1 (duplicate removal only).**
  - A new statement method `IncrementalMerkleTreeV1::append_one_after_validated_decode_with_empty_roots` calls
    `append_one_core_v1` directly, the body `ValidatedIncrementalMerkleTreeV1::append_one` runs.
  - `prepare_deposit_append_v1` calls it in place of `append_one_with_empty_roots`.
  - Removed: group B. Kept: A, and every other check in its place and order. The errors are unchanged: B could only
    fail where A had already failed, with the same values.
- **P2 (information, drops a comparison).** P1, plus the successor encoded with
  `encode_lane_from_authenticated_result_v1`, the encoder the deployed settlement path already uses. It keeps the
  field, capacity, inactive-frontier and genesis checks, and drops D and its comparison.

Compressions per deposit (instrumented builds; P1 a658d0e2…, P2 617a7a81…):

| | lane at 0 leaves | lane at N >= 1 |
|---|---|---|
| head | 41 | 81 |
| P1 | 41 | 61 |
| P2 | 21 | 41 |
| feature | 21 | 21 |

Compute per deposit, at the raised limit. Constructed lanes; "over" means failure at the real 1,400,000 limit
(`dep7/variant-*.tsv`):

| lane holds | head 6302e355 | **P1** b0e9fd04 | P2 ea509988 | head + feature 5df4bfd1 | frozen 0553a8bd | frozen + feature 871e80ce |
|---|---|---|---|---|---|---|
| 0 (recorded deposit-0) | 930,696 | 929,548 | 521,922 | 521,945 | 1,067,535 | 595,984 |
| 1 | 1,742,239 over | **1,333,659** | 926,022 | 518,547 | 2,003,710 over | 592,422 |
| 3 | 1,742,242 over | **1,333,667** | 926,074 | 518,571 | 2,003,720 over | 592,448 |
| 254 | 1,751,707 over | **1,343,372** | 935,791 | 528,372 | 2,013,261 over | 602,245 |
| 255 (rollover) | 1,759,126 over | **1,350,811** | 943,249 | 535,807 | 2,020,775 over | 609,828 |

### Evidence that the prototype changes nothing but compute

Every comparison is head Pool 6302e355 against the variant, all at the same raised limit, with the decision
(transaction error, Pool end line, cross-program calls) and every account's lamports, owner, data length and data
SHA-256 after each step.

1. **The independent runs** (`dep7/variant-p1.tsv` and the others): Aspis and PIN2 pool-initialize, the recorded
   deposits (lanes at 0), constructed deposits into lanes holding 1, 3, 254 and 255 leaves, the negative (changed
   page root: the same error `Custom(0x41532003)` on every ELF), both forest checkpoints, and both PIN2 settlements.
   That is 15 of 15 identical for P1, P2, the head with the feature, the frozen Pool and the frozen Pool with the
   feature. P1's settlement compute is identical to the head's (1,232,910 and 1,240,964).
2. **The sequence the soundness lead asked for** (`f3_pool_seq`, `dep7/seq2-steps.tsv`). One state per ELF goes
   through 258 steps: the Aspis pool-initialize, then 256 real deposits of the recorded request into lane 2 (holding
   0, 1, 2, ..., 255 leaves before each, with the genesis, same-page and rollover account lists), then the forest
   checkpoint. The 19 accounts the sequence touches are compared after every step. Results:
   - **all 258 steps byte-identical** for P1, P2, feature, frozen and frozen + feature;
   - the head fails the real limit on 255 of the 256 deposits; P1 on none.
   - Sequence compute at the raised limit:
     - P1 maximum 1,350,920 (into 255); same page 1,333,573 to 1,343,452;
     - head maximum 1,759,212;
     - P2 maximum 943,303;
     - feature maximum 535,884.
   - The depositor's token amount was raised from its recorded 2,000 to 256,000 in the pre-state given to every ELF.
3. **Then settlements on lanes holding those counts.** The round gate's `one_tx_worst` (fixture proofs, the head
   verifier 33d66a28) ran a withdrawal at 0, a transfer at 1, a withdrawal at 3, a transfer at 254 and a withdrawal at
   255 (rollover), with the Pool replaced by each variant. `post_state_sha256` and the decision are identical for
   head, P1 and P2 on all five. P1's compute is identical too (1,244,513 / 1,228,379 / 1,240,688 / 1,240,355 /
   1,248,754); P2's is +18 (`dep7/seq-worst-summary2.json`, `worst-*.json`).

### Result

**Removing only the repeated check (B) brings every deposit under 1,400,000.** The worst measured is the rollover at
255 leaves: 1,350,811 to 1,350,920, about 49,000 units of headroom. Same-page deposits are 1,333,573 to 1,343,452.
No check is removed or reordered, and the post-state is byte-identical to the unmodified Pool over all the runs
above.

No gap remains. If more headroom is wanted, these would provide it, and both are the owner's decision:
- dropping D's comparison between copies (P2): about 407,000 units more;
- adopting the persisted-lane invariant for A (the existing feature): deposits at about 520,000 to 536,000.

That the headroom is about 49,000 units at the rollover is a measurement on LiteSVM with these states. Deposit
compute grows slightly with N (1,333,659 at 1 to 1,343,372 at 254, same page), and the rollover adds the page
creation.

## Deployment ids: the emission against the measurement builds

The verifier embeds two program ids at compile time: `ASPIS_R1_POOL_PROGRAM_ID` and `ASPIS_R1_REGISTRY_PROGRAM_ID`.
They are read with `option_env!` into `AUDIT_POOL_PROGRAM` and `AUDIT_REGISTRY_PROGRAM` (`r1_pool_adapter.rs` lines 81
and 85).

| | Pool program id | registry program id |
|---|---|---|
| Charon emission (fv_emit_cfg_verifier.json, X7 runs) | 4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1, the Pool of the Aspis devnet run of 12 November | 9pWwAcBg… |
| head ELF 33d66a28, and every verifier build of this lane | 37hdATMkskKX1hiCWhz4nnzkD7GauYwX8EQwcpUDb3Zt, the Pool of the PIN2 run, whose payments the round gate and this lane replay | 9pWwAcBg… |

So the emission and the measurement ELFs differ in one 32-byte constant. It is used before any digest.
`validate_asq8` (`r1_pool_adapter_owned.rs` line 411) rejects a request whose `pool_program` is not this constant
with InvalidInstructionData. The request's id then serves as the owner of the master, checkpoint and lane accounts and
as the base of their PDA checks. The digests do not depend on the id. Their inputs are the statement (master,
checkpoint and lane account keys, deployment domain, payment fields) and the proof, and the Pool program id is in
neither.

What this means for comparing these digests with the Lean lanes:

- Run directly, the emitted definitions (4hxEyoU8) reject every input of this lane (requests naming 37hdATMk) in
  `validate_asq8`, before the first digest. That rejection is the expected behaviour of that constant, not a
  fidelity failure.
- To compare digest for digest with `run4/digests-accept-and-negatives.tsv` and `run4/report.json`, a Lean lane
  can do one of two things:
  - evaluate the emitted verification below the id check (`one_tx::verify_unobserved` on the same statement and
    the same packed proof), which takes no program id;
  - or use an emission made with the measurement ids.
- Alternatively, the Aspis run's own settlements (requests naming 4hxEyoU8, proofs already in the one-transaction
  format) can be replayed here with a head verifier built with the emission's ids. That would give F3 digest
  sequences under the emission's constant. This lane has not done it.

## What this does not show

- It is a test on 66 inputs: 2 recorded payments, their 2 negatives each, and 60 seeded mutants. It says nothing
  about other inputs.
- "Host build" here is a native rustc 1.94.1 build of the head at the deployed features and `cfg` (not
  `target_os = "solana"`). Charon reads the MIR of the same source and `cfg` with its own pinned toolchain; the Lean
  emission is compared by lanes F1 and F2, not here.
- The verifier builds use the measurement ids, not the emission's. See the section above.
- The host inputs come from the SBF run:
  - the program id, the instruction data and the clock come from the verifier's `F3I` record;
  - the account fields come from its `F3A` records;
  - the account data comes from the installed pre-state, checked by hash.
  The equality of the `F3I` and `F3A` records therefore checks this transport. It is not an independent input.
- Field values that are not digests (fold values, weights, sums) are not compared here.
- The instrumented runs use a raised compute limit. The instrumented accepted transfer consumes 1,836,529 units,
  above 1,400,000, because each record costs compute. The deployed-ELF runs at the real limit decide the same.
- Pool: 12 host-compared inputs, 8 recorded and 4 constructed. The host side emulates exactly three cross-program
  calls (section 5), checked against the SBF run's calls and account states. The host inputs travel as in the
  verifier part (`F3I`, `F3A`, account data checked by hash), with the rent added. The two settlements are SBF only.
  They show that the settlement calls no Poseidon2, but they are not a host comparison. The forest checkpoints are
  the recorded ones (two lanes holding one deposit each); no checkpoint was constructed.

## Not done

- The Pool's settlements were not run on the host. That would need the verifier's cross-program call emulated on
  the host, and the settlement has no Poseidon2 to compare.
- The deposit compute (section 5, "Compute") is analysed in section 6. P1 there is a scratch measurement. Nothing is
  proposed for `aspis-next`; lane R2F is rewriting the same handler.
- Section 6 measured the feature `pair-forest-deposit-invariant-audit`, but it was not reviewed as a change: it
  removes the one stored-state check, A, which is the owner's decision.
- The two repeated compressions of the forest checkpoint were not analysed. Of its 47, 40 are the decode validations
  of the two non-empty lanes and 7 are the global root; 2 of those 7 repeat identical inputs (empty-lane pairs).
- The Aspis run's own settlements were not replayed with a head verifier built with the emission's ids ("Deployment
  ids").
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
| F3-all-4 | src-f3c (v3, final for the verifier): both SBF builds, host build, harness build, planted host build, sample, SBF runs, host runs, comparison, planted comparison | exit 0, status PASSED |
| F3-pool-5 | Pool, tree src-f3d (v4): verifier and Pool SBF builds (33d66a28, a022099c, 6302e355, 19f5104a), Pool host runner, Pool harness, planted host runner, runs | status FAILED, superseded. Host against SBF was equal in all 12 runs and the plant was caught. The constructed deposits used deposit-0's ten-account list, which the Pool rejects for the same-page mode (InvalidArgument; it wants eight accounts) and, with page 0 writable, for rollover (InvalidAccountData). The deployed ELF ran out of compute at 1,400,000 on all four, so instrumented and deployed decisions differed. Fixed in v5: the page-mode account lists, plus runs of the deployed and frozen ELFs at both limits. |
| F3-pool-6 | Pool, tree src-f3e (v5, final): the same steps | exit 0, status PASSED; wall 22:28.28, peak RSS 650,040 kB, cgroup memory.peak 2,843,537,408 B, no memory event |
| F3-d7-trees | section 6 trees from src-hd0 (cfcb11d3f2a) and src-frz-a (3d700effcab) | exit 0 |
| F3-d7-a | nine SBF Pool builds. Expected hashes: head 6302e355, head instrumented 19f5104a, frozen 0553a8bd. Also: head + feature 5df4bfd1, P1 b0e9fd04 and a658d0e2 (instrumented), P2 ea509988 and 617a7a81, frozen + feature 871e80ce | exit 0; wall 26:35.58, peak RSS 645,712 kB |
| F3-d7-b | four trace runners (head, head + feature, frozen, frozen + feature) and the harness binaries | exit 0; 8:08.19 |
| F3-d7-c | SBF runs, traces, accounting, variant tables, sequence, worst-case settlements | exit 0; 4:38.81. Its sequence run (`seq.json`) is superseded: the harness raised the token amount of account index 6 (the vault) instead of index 4 (the depositor), so every ELF stopped equally at the third deposit with InsufficientDepositFunds. The states were still identical across ELFs at every step. |
| F3-d7-d | the sequence harness fixed (`host/f3-analysis-fix1.patch`, tree src-hd2), the sequence rerun, summaries | exit 0; 3:21.78 |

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
`builds/build-records.txt` (verifier) and `builds/build-records-pool.txt` (F3-pool-6). Pool binaries: f3_pool_sbf
e879825c…, f3_pool_host fdb6a7a8…, planted f3_pool_host 2c4db0c9…. Final tree src-f3c: files sha256 f3ba7fbe…40a71, plant tree 8d73bbdf…2d9282. Binaries:

- f3_sbf 098d1331…;
- f3_host 44853604… (the same from src-f3b and src-f3c);
- planted f3_host 731f3615….

## Files

- `host/`: every host script of this lane, the five patch versions (`f3-instrument-v1` to `-v4`, and
  `f3-instrument.patch` = v5) and the two plant patches.
  - `f3_tree.sh` and `f3_tree2.sh` make the trees.
  - The builds are `f3_build_sbf.sh`, `f3_build_host.sh`, `f3_build_tools.sh`, `f3_build_pool_sbf.sh`,
    `f3_build_pool_host.sh` and `f3_build_tools2.sh`.
  - `f3_all.sh` / `f3_launch_all.sh` (verifier) and `f3_pool_all.sh` / `f3_launch_pool.sh` (Pool) are the final
    single-slot jobs. `f3_compare.py` and `f3_pool_compare.py` are the comparisons.
  - `f3_chain1.sh`, `f3_chain1b.sh`, `f3_chain2.sh` and the `-v1`/`-v3`/`-v5` copies are earlier drivers, kept for
    the record.
- `run4/`:
  - `steps.txt`, `sample.tsv`;
  - `report.json`, `report-plant.json`;
  - `runs.tsv`, `digests-accept-and-negatives.tsv`;
  - `inputs.sha256`, `outputs.sha256`.
- `run6/` (Pool):
  - `steps.txt`;
  - `report.json`, `report-plant.json`;
  - `runs.tsv`;
  - `inputs.sha256`, `outputs.sha256`;
  - `pool-dep-build.stack.txt`.

  The full SBF logs and host outputs stay under `W/f3/runs/6`.
- `dep7/` (section 6):
  - `steps-a.txt` to `steps-d.txt`;
  - the accounting: `{hd,fz,hdinv,fzinv}-summary.json` and `-nodes.tsv.xz`;
  - `variant-{p1,p2,inv,fzinv,frozen}.tsv`;
  - `seq2-steps.tsv`, `seq-worst-summary2.json`, `worst-{hd,p1,p2}.json`;
  - `inputs.sha256`, `outputs.sha256`.

  The full sequence states (`seq2.json`, 5.6 MB) and the trace outputs stay under `W/f3/runs/d7`. Section 6 patches
  in `host/`: `f3-analysis.patch`, `f3-analysis-fix1.patch`, `proto-p1.patch`, `proto-p2.patch`,
  `frozen-instrument.patch`. Section 6 scripts: `f3_tree_commit.sh`, `f3_patch_tree.sh`, `f3_build_pool_trace.sh`,
  `f3_build_tools3.sh`, `f3_dep_trees.sh`, `f3_dep_{a,b,c,d}.sh`, `f3_launch_dep.sh`, `f3_launch_dep_d.sh`,
  `f3_pool_account.py`, `f3_pool_variant.py`, `f3_seq_worst_summary.py`.
- `builds/build-records.txt`, `builds/build-records-pool.txt`, `builds/build-records-dep7.txt`, `receipts.txt`.

## Host housekeeping (lead's instruction, 14 and 15 November)

The build targets under `W/f3/target` were deleted, along with the superseded trees src-f3, src-f3plant, src-f3b,
src-f3bplant, src-f3d and src-f3dplant. Kept:
- src-f3c and src-f3cplant, to reproduce the verifier runs;
- src-f3e and src-f3eplant, to reproduce the Pool runs;
- `W/f3/out` (ELFs and binaries, 44 MB) and `W/f3/runs` (21 MB).

`W/f3` now holds about 1.1 GB.

After section 6, the targets were deleted again, along with src-hd0 and src-hd (src-hd2 holds the same files plus the
harness fix). Kept: src-hd2, src-p1, src-p2 and src-fz, to reproduce section 6. `W/f3` is now about 2.2 GB. Lane F3
ran no command on processes it did not start. The two `kill` commands of 14 November stopped the lane's own queued
chain scripts, identified by their command lines before the kill.


## F3F final-source rerun (15 November 2026)

Status: target not yet established. Nothing proved. The final-source measurement at
`d634ff96a62d499a5d9553e1fef4983efbc4b9ef` is in [final/README.md](final/README.md).
It reruns the 66 verifier inputs and 12 Pool inputs, plus seven accepted settlements from each of
R2I and R2I-B: all 80 verifier runs (34,904 digests) and all 12 Pool host comparisons are equal in
count, order, bytes and decision. Both comparison plants fire first in every suite. All three
uninstrumented reference ELF hashes reproduce. The two reached target-dependent sites remain
`SolanaDigest::digest_into` and Pool `runtime_stack_height_v1`; the reviewed rounds add none.
The earlier sections remain the record of the earlier source and measurements.
