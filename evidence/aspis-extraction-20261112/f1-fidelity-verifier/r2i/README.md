# F1R: round 2i verifier fidelity rerun (session zk-73)

Status: target not yet established

This is a finite test/tool record, not a proof. Test realisations of external functions are executable
observations, not discharged contracts. The raw emitted Types/Funs were copied without edits.
The branch is `aspis/f1-r2i-20261115`; the source under test is
`f75314f33946a170d44430cc4575102a6a034b53`. Nothing here changes Aspis source or a lead branch.

## Inputs and execution

`W=~/project-offloads/future-version-20261111` on `dombarker@100.108.41.90`.
All lane-created host files are under `W/f1/r2i`, except the slot tool's receipts under `W/receipts/F1R-*`.
Every build, test and comparison used `fv_slot.sh`: compile cap 8 GiB, Rust/link cap 4 GiB, runs/scans cap
2 GiB, zero swap. At cleanup, the footprint was 1509236 KiB before target reclamation and 417932 KiB
after; executables remain in `W/f1/r2i/native` and `build/f1run`. Only the three own completed compiler
target directories were deleted. Each long job was started with nohup in its own SSH call; one waiter
polled every 60 seconds.
`W/x3` library objects and `W/f1/objlib` were read by reference; the link script refuses a missing cached library
object rather than compiling into that cache. No Mac Lean job ran.

Before use, the two raw files and both supplied ELFs were hashed and matched the supplied values:

| Input | SHA-256 |
|---|---|
| `W/r2i/x7/runs/f75314f3394/verifier/aeneas/raw/AspisX1/Funs.lean` | `45677b729c66f9a593eae09031dc886765ac55fd2528fd17efce2f1c2cd98bce` |
| same directory, `Types.lean` | `83070ddae5aa244752ff2f7a6ef7f63d4d06980fd42a981bd5cf6b7c958edd40` |
| `W/r2i/out/deploy-7f9d3f9205b/artifacts/aspis_r1_cost_probe_program.so` | `691f463a62fec366f12a9e1af37e48823c14c6260fb5cedae5dcac3da1caa47f` |
| `W/r2i/out/meas-7f9d3f9205b/artifacts/aspis_r1_cost_probe_program.so` | `79cf2a10ee17440c901408e6c3807e7f69f71d3bc22a4c45201389faf1e035db` |

The fresh archive is `git archive f75314f3394 crates programs tools Cargo.toml Cargo.lock`, SHA-256
`b449a9830cea9fd566c823d399b554ede8806e29cd70e71ccd61bbb6f66b394f` (Mac and host agree).
It is retained as `W/f1/r2i/source.tar`; extracted separately to `tree` and `tree-trace`.
The auxiliary `audit`, `xtask` and `docs` directories were copied from `W/r2i/src-f75314f3394`, as required by
the workspace manifest. Each tree has its own target directory. The host harness uses Rust 1.94.1,
release, `--features aspis`, overflow checks off, offline/locked, the emission's devnet Pool and registry IDs.
Program fixtures are the predecessor's nine devnet calls; the 326 verify fixtures are the predecessor's PIN2
statements at `one_tx::verify_unobserved`, not program entry. No fixtures were regenerated or substituted.

## External signatures and every realisation change

`F1R-signature-2`: 45 rows to 45 (38 functions, seven types). All 44 shared template signatures match.
The SDK `solana_program.program.set_return_data` disappears; `set_return_data_v1` appears with exactly the
same `Slice Std.U8 → Result Unit` signature. Its row changes from SDK runtime to Aspis runtime wrapper,
source `programs/r1-cost-probe/src/lib.rs:293`, without a caller listed in the inventory.

[The full inventory diff](results/signature/externals.diff) records every column difference, including
eight shared rows whose source/caller line metadata moves, with no signature change:

| Shared row | Metadata movement in `r1_pool_adapter.rs` |
|---|---|
| `Slice.Insts.CoreCmpPartialEqArray.ne` | emit_result caller 1001 → 1002 |
| `core.option.OptionShared0T.copied` | process caller 1060 → 1085 |
| `core.slice.Slice.first` | process caller 1060 → 1085; validate_asq8 caller unchanged |
| `core.str.converts.from_utf8` | close_checkpoint caller 1039 → 1063 |
| `AccountInfo.try_lamports` | close_checkpoint callers 1044/1049 → 1068/1073 |
| `Pubkey.create_with_seed` | close_checkpoint caller 1042 → 1066 |
| `r1_pool_adapter.write_lamports` | item source 1102 → 1147 |
| `r1_pool_adapter.write_zero_data` | item source 1093 → 1138 |

Exactly one function realisation is replaced: the old SDK name/attribute/source comment becomes
`AspisX1.set_return_data_v1`; its body is the same `F1.recordReturn (F1.bytesOfSlice s)` through `F1/Env`.
No other function realisation, type realisation, or Env implementation changes.
`F1.Main` adds a direct-adapter `link` mode; `F1.SelfTest` adds four boundary inputs.
The Rust harness records every set's full bytes, and self-tests a verbatim copy of the private Rust item
(item SHA-256 `d0cb6d8b3d4cb97c0f54f64cb802692dd88192ea9fbc224685a2ecebd113a744`).
The copy, not an exported new Aspis API, is the self-test target; the program runs execute the actual entry.

The boundary test covers 0, 1, 792 and 1024 bytes, with bytes `i mod 256`, comparing emitted recording,
copied Rust item recording and independent expected bytes. All four agree. The complete self-test has
3299 identical lines, including the original 3295; the crafted scan test has 47 identical lines.
Changed-output and dropped-call plants are rejected before the real checks.

## Program-level comparison and set sequences

`F1R-program-1`, `F1R-svmrun-1`, `F1R-program-check-1`: nine of nine agree between emitted entry,
source-pinned host Rust and devnet-IDs ELF on result, program logs and final return bytes; both closes have
zero checkpoint data, zero checkpoint lamports and base balance 300317160. The Lean write events preserve
zero-data checkpoint, lamports checkpoint, lamports base in that order. Host Rust and ELF close comparisons
observe final state, not a separate instruction-level write trace. The recorded devnet outcomes also agree.

The ELF observer is a private copy of `solana-syscalls` 4.2.1 with one `eprintln!` immediately before the
existing `transaction_context.set_return_data(program_id, return_data)?`. It records the actual bytes of
each ELF syscall. No ELF bytes or program logic were changed. Its private tools manifest/lock select that
copy; [the exact observer diff](results/runtime-observer.diff) and dependency hashes are retained.
`F1R-svmcontrol-1` reruns the same ELF with the predecessor's unmodified-runtime LiteSVM executable:
all nine JSON objects agree in every field, including CU, logs, final data and account states.

All set sequences agree byte for byte between emitted entry, host Rust and ELF:

| Cases | round 2h sequence | round 2i sequence |
|---|---|---|
| two accepted settlements | `[empty, encoded792]` | `[encoded792]` |
| four cert/node errors and the redirect error | `[empty]` | `[]` |
| two closes | `[]` | `[]` |

There is no other disagreement in the requested program observables. Final successful bytes equal round 2h's.
For the five errors, raw host/Lean final state changes from set-empty to never-set; both are represented as
no final return bytes in the ELF transaction metadata and prior devnet comparison. This distinction is
retained in the sequence table and raw observations, rather than asserted to be identical as an Option store.
Logs here are program log messages; runtime consumed-CU lines are not program logs.

Before the real program/link comparisons, changed recorded bytes, a dropped boundary-call event,
Some→None, None→Some(empty), and a changed link byte are all reported. Six inherited plants also report
changed results, missing/changed logs, changed return bytes, swapped close writes and a wrong base balance.
These are observation/comparator plants, not separately compiled mutant emissions.

## Direct adapter-to-ELF link (separate comparison)

This calls the emitted `r1_pool_adapter.process` itself, printing its returned value; it does not reconstruct
the payload from the entry's recorded external effects. Both payloads are compared as bytes, not only hashes.
An `Err` returns no Option value; the table says so and compares its absence of output with the ELF's no-set.
It does not rename errors to `Ok(None)`.

| Case | Actual adapter result | ELF final output | Equality |
|---|---|---|---|
| transfer-settle | `Ok(Some(792 bytes))` | same 792 bytes | equal |
| withdrawal-settle | `Ok(Some(792 bytes))` | same 792 bytes | equal |
| transfer-cert-settle | `Err(InvalidInstructionData)`, no payload | None, no set | equal absence |
| transfer-node-settle | `Err(InvalidInstructionData)`, no payload | None, no set | equal absence |
| withdrawal-cert-settle | `Err(InvalidInstructionData)`, no payload | None, no set | equal absence |
| withdrawal-node-settle | `Err(InvalidInstructionData)`, no payload | None, no set | equal absence |
| withdrawal-redirect-both-settle | `Err(InvalidInstructionData)`, no payload | None, no set | equal absence |
| transfer-close | `Ok(None)` | None, no set | equal |
| withdrawal-close | `Ok(None)` | None, no set | equal |

Accepted payload SHA-256: transfer `dd9d79e9b0cf49b756e2ce2e3327f39d09bf77f948224c451421f825cd9a6dfc`;
withdrawal `4c0d2fe50195bfc02c7eb072d7f5d306fab78e7881436687d14beb6169912c64`.
[Machine link table](results/program/link.tsv), [full sequences and adapter results](results/program/observations.json).

## Verify level

`F1R-verify-1`, `F1R-verify-check-3`: 326/326 emitted Lean verdicts equal source-pinned host Rust and the
unchanged corpus reference: Ok 56; Parse, Merkle, Query, Relation and Semantic 54 each. Every expected case
is present exactly once. The 326 input fixture hashes and all verdicts equal round 2h. No Transcript,
Checkpoint or Allocation case occurs in this corpus. Changed Lean/Rust verdict plants report first.

All 326 host Rust ordered digest lists are byte-identical to round 2h; the changed-output-byte plant reports
first. [Per-file digest counts/hashes](results/verify/rust-digest-compare.tsv) retain these comparisons.
This is additional to the 14 emitted-Lean lists below, not 326 emitted-Lean digest traces.

There is one auxiliary recording difference: the raw scan-classification TSV changes row ordering in two
filename groups (`transfer-bit-77/7747`, `transfer-swap32-84/840/843/844`). The raw-byte comparison in
`F1R-verify-check-2` remains a failed diagnostic, as does `diff` in `F1R-scan-diff-1`; it is not counted as a
pass. [The exact raw diff](results/verify/scan-table-raw.diff) is retained. A separate comparison in
`F1R-verify-check-3` checks identical headers, 326 unique rows, identical fixture keys and every per-fixture
field, and first rejects a changed value. All rows agree by fixture: 235 reach the scan, 91 do not; all 235
select the same next state. No digest-list order or step value is normalised. The historical cause of the
filename ordering difference was not independently pinned.

## Intermediate values

`F1R-intermediate-1`, `F1R-tracebuild-1`, `F1R-intermediate-check-1`: the same 14 verify-level inputs as
round 2h. Every ordered digest call list agrees byte for byte with source-pinned host Rust and the round 2h
Lean run; both accepted proofs still make 1072/1060 calls respectively. Every step trace agrees byte for
byte with Rust and round 2h. [Per-file counts and SHA-256](results/intermediate/files.tsv) retain all 28
comparisons. Trace coverage is the predecessor's parser, canonical scan, prepared record and challenges,
query geometry, folds, relation rounds, final sumcheck intermediates, merged roots/trees and final verdict;
this is not separate instrumentation of every arithmetic helper.

The final intermediate comparator (`F1R-intermediate-check-1`) runs its own changed-digest and changed-step
plants before its 14-by-14 comparisons with Rust and round 2h. The dedicated `cmp` plants
(`F1R-s3plants-1`) were queued and admitted after the inherited S3 script had already reached its raw `cmp`
loop. That early loop is not credited as plants-first evidence. After the dedicated plants reported exit 1
on both changed bytes, `F1R-cmp14-1` repeated the full raw `cmp` comparisons: all 14 digest lists and all
14 traces equal Rust and round 2h, exit 0. No Lean computation was repeated. This scheduling deviation and
its correction are retained in the receipt chronology. `F1R-scanplants-1` challenges the inherited scan
classifier with a changed next-call state and changed advance output before S2's classification. The
crafted 47-case Lean/Rust scan comparison also has a changed-output plant.

## Test-only changes, resource record and limits

Test code changes beyond the one realisation replacement: direct adapter driver mode; four boundary
self-test inputs; full host return sequence recording; exact three-line Rust function-text copy for its
self-test (without the cfg/inline attributes); a recording line in a private Solana runtime copy; a private
tools dependency patch/lock; a cfg(test) trace module appended atomically to a separate source tree.
The source entry, adapter and verifier code used by the host harness remain the archived source.

Nonzero diagnostic attempts are retained: `F1R-signature-1` (exit 1) included the next declaration's
`rust_fun` attribute in a parsed signature; the corrected parser strips attributes without changing type
text. `F1R-svmbuild-1` (exit 127) lacked cargo in PATH and never compiled; `F1R-svmbuild-2` supplies PATH.
`F1R-verify-check-1` (exit 1) used the wrong sample-manifest path, corrected to
`W/f1/fixtures/mut/mutant-sample.tsv`; no fixture or expected verdict changed. Its SHA-256
`7f200d21142124c26afeab6a5dc6c6f7447ae41ce79015b8f43deee83e7136b9` matches the committed predecessor sample. `F1R-verify-check-2` and
`F1R-scan-diff-1` exit 1 on the auxiliary raw TSV ordering difference above, which is retained rather than
called a pass. The separate keyed comparison is additional evidence; byte comparisons of digest lists and
step values remain unchanged. None of these diagnostics required a realisation change.
The inherited Rust-build wrapper used plain `cp` for the second example-file replacement, after the first
build had exited; its exact used version is in `history/f1_rust_build.used.sh`. The retained current wrapper
uses temporary-file/rename. All subsequent script/source replacements used a new file and rename.

[Host attempts](results/host-attempts.tsv) give exact argv, exit, wall, RSS, cgroup peak and cap, with full
receipts under `results/receipts/`. [All file hashes](results/files.sha256) cover scripts, package sources,
raw emission, binaries, fixtures/run outputs and the raw digest logs left on the host. The archive file
manifest is `results/archive-files.sha256`. `results/built-pkg` and `results/built-rust` hold the actual
built test sources. Full raw digest lists stay under `W/f1/r2i/runs`; their hashes and the per-case comparisons
are in this record. Filtered program stderr in this record omits digest lines only; full originals are hashed.

Not done: proof work, extraction/translation rerun, SBF rebuild, deployment, live devnet transaction,
Pool/prover fidelity run, mutants through ELF/program entry, instruction-level Rust/ELF close-write-order
tracing, arbitrary-input equivalence, boundary/allocator/aliasing contract discharge, official trust-map
update, or lead-branch merge. The measurement ELF was hashed, not executed. SBF source/artifact provenance relies on the supplied
round 2i build record; it was not independently rebuilt here. Account aliasing and allocator
failure remain the predecessor realisation limitations; host over-limit return-data behaviour is not an
SBF abort model. The direct adapter test covers these nine cases, not every Option-returning branch.
No wallet key was generated, destroyed or cleaned up, and no refund was attempted.

Status: target not yet established

Replay inputs started as copies of the predecessor package/harness/helpers. `bin/f1_r2i_boundary.py` is a
one-time transformation of the predecessor Rust harness; `rust/f1_host.rs` now contains its built result.
Uninvoked initial helper copies are retained under `history/uninvoked-bin`; they were not used as replay
commands. Exact invoked commands and caps are in `results/host-attempts.tsv`. Lead review/merge and the
retained effect/aliasing/allocator contracts remain outside this finite test handoff.

Status: target not yet established

The whole-record `git diff --check` reports trailing whitespace in verbatim unified-diff context and TSV/log
empty fields (including the empty return-data self-test event). Those artifacts are preserved rather than
trimmed. The source/document-only whitespace check passes. Status: target not yet established.
