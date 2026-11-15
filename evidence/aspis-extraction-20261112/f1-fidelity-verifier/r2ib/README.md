# F1B: fixed-array verifier fidelity follow-up (zk-73)

Status: target not yet established

This is a finite tool record, not a proof. Source under test:
`d634ff96a62d499a5d9553e1fef4983efbc4b9ef`; evidence branch
`aspis/f1-r2ib-20261115`. The source, emission and shipping ELFs are supplied by
[R2I-B](../../r2i-returndata/b/README.md), record commit `4921ca7584b`.
The predecessor is [F1R round 2i](../r2i/README.md), source `f75314f33946a170d44430cc4575102a6a034b53`.

## Declaration identity and carried evidence

`F1B-identity-1` independently compares all 1,630 Funs declarations, stripping
comments/attributes and collapsing whitespace. Exactly five differ (signature
and body together):

- `process_r1_cost_probe_instruction`
- `r1_pool_adapter.emit_result`
- `r1_pool_adapter.owned.stage2`
- `r1_pool_adapter.owned.stage2_owned`
- `r1_pool_adapter.process`

The other 1,625 compare identical. Types and both external templates are
byte-identical. [Full raw Funs diff](results/identity/funs.diff),
[input file hashes](results/identity/input-hashes.txt), and
[changed declaration list](results/identity/changed-declarations.txt) are retained.
Funs hashes: round 2i `45677b729c66f9a593eae09031dc886765ac55fd2528fd17efce2f1c2cd98bce`,
R2I-B `7f1be3f7d253e6aadbc02e4716d33259daa288e91bab61327dff507911f662b3`.
Types: `83070ddae5aa244752ff2f7a6ef7f63d4d06980fd42a981bd5cf6b7c958edd40`.

The [reference graph](results/identity/graph.json) follows every full emitted
Funs declaration-name reference in declaration signatures and bodies, including
constants and instance values, so it conservatively includes more than direct
function calls. It terminates at translator-library and external boundaries.
The verify roots are `one_tx.verify_unobserved` and
`SolanaDigest.Insts.Aspis_coreDigestDigest32`. Intermediate roots are every
emitted declaration referenced by the unchanged `F1/Trace.lean`, plus that digest
instance; [the root list](results/identity/intermediate-roots.txt) is retained.
This is a syntactic dependency check, not a Lean dependency theorem.

Both [verify](results/identity/verify-reached.txt) and
[intermediate](results/identity/intermediate-reached.txt) closures contain the
same 954 Funs declarations. The sorted UTF-8 names, each followed by LF, hash to
`d1189378bf05e52c2db6b6c4ca8f28df115ca01c04f3c8ccf312a0edf5b8e043`.
Their intersection with the changed list is empty; every reached declaration
compares identical. A planted reached-body change rejects carryover before the
real check; an inserted reference exercises the name scanner.

Accordingly the predecessor's **326 verify inputs and 14 digest/step inputs
carry over and were not rerun**. This carries the predecessor's finite results
and coverage limits, not an all-input equivalence claim. The 326 verdicts are
56 Ok and 54 each Parse/Merkle/Query/Relation/Semantic. The 14-input results
include ordered digest lists and step traces, not instrumentation of every
arithmetic helper.

## External signatures and test code

The 45-row inventory (38 functions, seven types) and its complete `externals.tsv`
are byte-identical to round 2i. All 45 template signatures compare identical,
including `set_return_data_v1 : Slice Std.U8 → Result Unit`. A U8-to-U64
signature plant rejects before the real comparison.
[The signatures](results/identity/signatures.json) are retained. No realisation,
Env, fixture, or Rust harness body changed.

[Test-code diff](results/test-code.diff): the direct adapter printer changes
`bytesOfList v.val` to `bytesOfArray v`, because the returned carrier now is
`Option (Array Std.U8 792#usize)`. The raw Types/Funs copied into the build are
not edited; the compile helper hashes them before and after compilation.
The full package compiles to native C with Lean 4.36.0-rc2 against the pinned
X3 translator library; no Mac Lean compile ran. Library objects are reused by
reference from `W/f1/objlib`, with missing objects refused rather than built
into that cache. The unchanged selftest/scan suites were not rerun.

## Program and adapter runs

`F1B-program-1` executes the same nine recorded-devnet fixtures through the
emitted entry and the source-pinned host Rust entry, then executes the emitted
`r1_pool_adapter.process` directly on each input. `F1B-svm-1` executes the same
nine inputs through the supplied deployable verifier ELF in LiteSVM.
`F1B-program-check-1` passes all nine cases on result, program logs, final
return bytes and close account state, also against the original devnet record.
Runtime consumed-CU lines are excluded from program log comparison.

The ELF observer is the unchanged predecessor executable at
`W/f1/r2i/native/f1_svm`, SHA-256
`1720250a73d6b41adcfe2e1c7eb5c342d35f91a8b347671eabb0ae7e872dc900`.
It uses the predecessor's private solana-syscalls 4.2.1 copy, which adds one
byte-recording `eprintln!` immediately before the existing set-return operation;
[observer diff](results/runtime-observer.diff). No new observer/runtime build or
unmodified-runtime control run was made. The predecessor's control run remains
historical evidence on its own ELF; it is not a fresh control on this ELF.

[Machine link table](results/program/link.tsv) and
[complete sequences and adapter results](results/program/observations.json):

| Cases | Entry / direct adapter | Lean / Rust / ELF set sequence |
|---|---|---|
| transfer-settle, withdrawal-settle | Ok / Ok(Some 792-byte array) | one identical 792-byte payload |
| transfer-cert-settle, withdrawal-cert-settle | InvalidInstructionData, Relation log / same error | [] |
| transfer-node-settle, withdrawal-node-settle | InvalidInstructionData, Merkle log / same error | [] |
| withdrawal-redirect-both-settle | InvalidInstructionData, Semantic log / same error | [] |
| transfer-close, withdrawal-close | Ok / Ok(None) | [] |

Each accepted adapter payload equals the ELF's final return data **byte for
byte**, not merely by hash. Transfer SHA-256
`dd9d79e9b0cf49b756e2ce2e3327f39d09bf77f948224c451421f825cd9a6dfc`;
withdrawal `4c0d2fe50195bfc02c7eb072d7f5d306fab78e7881436687d14beb6169912c64`.
Errors are errors with no payload; they are not relabelled Ok(None). All final
return bytes and set sequences also equal round 2i on these inputs. The two
closes have zeroed checkpoint data, zero checkpoint lamports, base balance
300317160; the Lean events are zero-data checkpoint, lamports checkpoint,
lamports base, in that order. Rust and ELF observe final close state, not a
separate instruction-level write trace.

Before real comparisons, the same sequence/link predicates reject flipped
payload bytes, a dropped `set_return_data_v1` observation, Some-to-None,
None-to-Some(empty), and a flipped direct-link byte. Six inherited program
plants also report changed result, missing/changed logs, changed return byte,
swapped close-write order and wrong base balance. These are mutations of
observations passed to the comparators, not compiled mutant emissions/ELFs.
The helper now replaces plant files by temporary-file/rename.
[Plants and real output](results/receipts/F1B-program-check-1/stdout.log),
[inherited plant diagnostics](results/program/prior-plants.txt), and
[raw runs and timing](results/runs/) are retained.

## Inputs, resource record and limits

Host `dombarker@100.108.41.90`, `W=~/project-offloads/future-version-20261111`.
All lane-created files are under `W/f1/r2ib`, apart from slot receipts in
`W/receipts/F1B-*`. Predecessor directories and supplied source/emission/ELFs
are read only. Every host preparation/check/run/build uses the slot wrapper:
8 GiB for the Lean package compile, 4 GiB for Rust/link, 2 GiB for runs and
checks; zero swap. Long jobs use nohup in separate SSH calls, with one SSH
poll at intervals of at least 60 seconds. There is no process manipulation
outside processes started by this lane.

The host Rust harness is built from a private copy of
`W/r2ib/src-d634ff96a62`, Rust 1.94.1, release, offline/locked,
`--features aspis`, overflow checks off, emission/deployment IDs:
Pool `4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1`, registry
`9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q`.
`F1B-sourcecheck-2` compares 481 `.rs`, `.toml`, `.lock` files under
`crates`, `programs`, plus root Cargo.toml/Cargo.lock, against the exact local
Git objects at the source commit. The added harness example is outside the
expected tracked-file list. All match; a changed-source-hash
plant rejects first. [Expected manifest](results/compiled-source-files.sha256):
`3775eaa9a96a47c882f3834e7ef9fe1834d4a840b3846c9dece5b745b03d1483`.
This is not a whole-repository source archive check. `F1B-sourcecheck-1`
(exit 1) attempted a broader list and stopped on the missing auxiliary
`audit/r0-primitive-probe/Cargo.lock`; its original script and manifest are
retained in `history`. No compiler input was changed to obtain the pass.

ELF executed: **deployable**, supplied at
`W/r2ib/out/deployable-d634ff96a62/artifacts/aspis_r1_cost_probe_program.so`,
SHA-256 `ef97ff9e3cd5ec96f515a9c4ab7507d0868af4f6c620b44ee68dc8772a7b9cd9`.
The supplied Pool ELF was hashed only:
`ef97f4f224d8ab2c654f94b4e5718e5ab01fc6f5a8109e345809c63af72d6a3e`.
The measurement verifier was not used.

[All 12 host attempts](results/host-attempts.tsv) include exact commands,
exit, wall, peak RSS, swaps, cgroup peak and cap; full receipts are in
[results/receipts](results/receipts/). Every final job exits 0; only the retained
auxiliary sourcecheck-1 diagnostic exits 1. No swap or OOM event is recorded.
The Lean package compile is 3:29.17 at 3443112 KiB peak RSS; linking 1:07.05
at 1083968 KiB; Rust 1:56.11 at 555948 KiB; the nine entry plus nine adapter
runs 13:27.39 at 86676 KiB. All per-process recorded runtime exits are 0.
[Input hashes](results/inputs.sha256), [actual host file hashes](results/host-files.sha256),
[compile module results](results/compile.tsv) and source lists are retained.
The collector's own completed receipt was copied after it exited and added to
the local attempt table; no host computation was rerun for that bookkeeping.
The [local audit](results/local-audit.txt) first rejects a changed file hash,
then matches 161 transported script/package/harness/run files against host
hashes, checks all 12 receipts and 36 successful runtime timing records, and
checks the reached-list hashes. Its script is `bin/audit_record.py` (Mac only).
Host footprint before target cleanup was 594544 KiB, after 271964 KiB (before
copying the small evidence collection). Only the lane's completed
`target-host` was removed, after preserving `native/f1_host`; build/f1run is
retained. The footprint stayed below 6 GB.

Not done: proof work, new extraction, SBF rebuild, deployment, live transaction,
new fixtures, 326/14 reruns, Pool/prover fidelity, mutant corpus through ELF,
all-input equivalence, instruction-level Rust/ELF close-write-order tracing,
heap measurement, external/allocator/aliasing contract discharge, official
trust-map update or lead merge. Shipping-artifact provenance relies on the
supplied R2I-B record, without an independent SBF rebuild. The predecessor's
allocator-failure, shared-account aliasing and over-limit runtime modelling
limits remain. No wallet key was created, copied into evidence, destroyed or
cleaned up; no refund was attempted.

Status: target not yet established
