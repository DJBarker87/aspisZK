# F2R: round 2i Pool fidelity replay

Status: target not yet established

Session zk-73. This is a tool/test record, not a proof. Branch
`aspis/f2-r2i-20261115`; source `f75314f33946a170d44430cc4575102a6a034b53`.
Host outputs are confined to `W/f2/r2i`, with `W` as in the parent record.
All recorded comparisons concern concrete inputs and the test realisations.

## Inputs

The supplied SHA-256 pins were checked before use:

| Input | SHA-256 |
|---|---|
| Emitted Pool Funs.lean | af38ecb89e35009ed2d72dae89ecabb7a24b768128e571fb6b45a6bee78e2e13 |
| Emitted Pool Types.lean | dee7b939cd6ed0ec5afca935596b143f04f25db75cc5cbed78796c34aef68d35 |
| Pool ELF | ef97f4f224d8ab2c654f94b4e5718e5ab01fc6f5a8109e345809c63af72d6a3e |
| Measurement verifier | 79cf2a10ee17440c901408e6c3807e7f69f71d3bc22a4c45201389faf1e035db |
| Deployable verifier (identity only) | 691f463a62fec366f12a9e1af37e48823c14c6260fb5cedae5dcac3da1caa47f |
| Recorded devnet verifier | 6f53dc5a923ad2beecc9ee11f59ce2f1c16ac388a82a5cfcd7855f31994d5890 |
| Fresh source archive | b449a9830cea9fd566c823d399b554ede8806e29cd70e71ccd61bbb6f66b394f |
| Fresh tree file manifest (1,879 files) | c7eed95eb5a9551851905db7f7fc4a3f833963a5ee4c063c2308f75a88e00513 |

The source tree was made with `bin/f2_tree.sh` from a git archive of that exact
commit, as the predecessor's tree recipe does. The raw emitted Types and Funs
are compiled as byte copies; the compile script checks their hashes. Lean
4.36.0-rc2 and the predecessor's Aeneas closure objects are reused by reference.
Each Rust source tree has its own target directory.

## External signatures and package changes

`signature-diff.txt`: head80 has 74 rows and this emission has 74. Exactly two
name-set changes: remove `solana_program.program.get_return_data`; add
`account_write.invoke_for_return_data_v1`, with the emitted signature. All 73
retained signatures match. `set_return_data`, `invoke`, and `invoke_signed`
remain. `sigcheck.txt`: all 74 package signatures match (66 identical, the
same eight `Type _` to `Type` spellings as head80). Both checks have plants.

`pkg/` derives from the predecessor's `fix43/pkg/`; changes are limited to:

1. `AspisX2/FunsExternal.lean`: remove the old constant get; add the combined
   boundary and its effectful implementation. Clear the threaded return-data
   state, execute `F2X.cpiRun` with the same privilege checks and callee
   execution as invoke, propagate representable ProgramError values unchanged,
   then read the return-data state (empty means None). Runtime aborts remain
   recorded by cpiRun as before. A name-to-ProgramError conversion supports
   the fixture's textual errors; unsupported runtime errors retain the abort
   and fail the executable computation.
2. `F2/Runtime.lean`: the verifier oracle's successful callee branch sets the
   state to the fixture's `(program, bytes)` at the point the verifier call
   executes. No oracle set leaves the state unchanged. A failed verifier call
   returns its error; no oracle bytes are installed on that path.
3. `F2Main.lean`: the unit driver calls the new boundary and prints its actual
   optional value or ProgramError; unit state starts with stale `deadbeef`
   bytes. The normal Pool driver is unchanged.

`TypesExternal.lean`, `F2/Base.lean`, and all other external realisations are
unchanged. No emitted definition is edited. Logical bodies of the effectful
realisations remain `fail .undef` with executable `implemented_by` functions;
these runs do not discharge contracts or logical hypotheses.

## Runtime oracle and scope

Each settlement fixture has at most one selected-verifier call. The replay
extracts that call's result and last return-data log from the very same
LiteSVM transaction; no new return bytes are invented for the ordinary runs.
The emitted verifier is not executed in this harness. The callee oracle is
installed only within `F2.runCpi` after runtime checks succeed and the fixture
says the verifier succeeded. The boundary reads only the state after that
call. There is no separate get external or run-wide constant get.

The old boundary units use LiteSVM callee execution as their reference.
The five new form-6 units are self-tests with expected values, not separate
ELF unit comparisons. They start with stale `deadbeef` and cover a fresh set,
no set, empty set, Custom(4242), and InvalidInstructionData. They inspect the
actual returned optional bytes or ProgramError, including errors independently
of the driver's recorded runtime abort.

## Misbehaving verifiers

`standin/` is a standalone test-only SBF crate. It ignores its instruction and
accounts and uses a compile-time table: no set; 791 bytes; 793 bytes; 792 bytes
of 0xff; a recorded valid 792-byte result with byte 8 (master identifier)
flipped; or Custom(4242). Its good table is the publicly recorded transfer's
verifier return bytes from the head80 LiteSVM fixture. These programs replace
the verifier ELF at each fixture's selected verifier id. All other input
accounts and the Pool ELF remain the fixture's inputs.

The preliminary mismatch variant flipped byte 100 in the nullifier; the final
variant flips byte 8 in the master identifier. A first decoder diagnostic
incorrectly expected the byte-100 variant to fail decode; that assertion
failed (F2R-decode-run-1, exit 101). The corrected diagnostic shows both
variants decode successfully. Both produce the same Pool error as a malformed
encoding because this configuration maps statement-binding failures and
decode failures to InvalidVerifierReturnData. The preliminary outputs are
retained but excluded from the final count. The final case uses byte 8 so its
planted flip restores the recorded valid response and challenges the
comparison with acceptance versus rejection. No Pool source or realisation
change resulted from this diagnostic correction.

A direct stand-in cannot set another program id: the runtime's return-data
syscall stamps the executing program's id and takes only the data bytes.
A nested callee can leave another id in the return-data buffer in general.
These Pool verifier CPI fixtures forward seven state accounts and no other
executable helper. We did not construct a nested-helper ELF scenario; we do
not claim arbitrary on-chain wrong-origin responses are impossible. The
wrong-origin case is explicitly emitted-only, with a synthetic oracle id,
and is excluded from the ELF comparison count. It exercises
InvalidVerifierReturnProgram; it is not evidence of on-chain reachability.

## Limits retained

The verifier's computation is an oracle, not tested by emitted Pool execution.
Token multisig, delegates, native token accounts, failed borrows, other stack
heights, and the predecessor's ungenerated paths remain outside this record.
No rejection after the former write point was newly obtained. Finite replay
agreement does not establish all-input equivalence, contracts, or a proof.
No deployment, network transaction, refund, key cleanup, proof work, official
trust-map change, or merge into a lead branch was performed. SBF tooling
created test keypair files; they are retained on the host with owner-only
permissions, and are excluded from this public-input evidence collection.

The full `externals.tsv` row comparison is retained in
`external-row-diff.tsv`, including all metadata changes. Besides the removed
and added rows, caller metadata changes for ten retained rows:
`Vec.into_boxed_slice`, AccountInfo clone, AccountMeta new_readonly, invoke,
set_return_data, Pubkey equality, Pubkey to_bytes, and the bpf_loader,
bpf_loader_upgradeable and loader_v4 ids. These are caller/source-location
metadata changes, not signature changes. Old and new tables and templates
are retained under `head80-interfaces/` and `interfaces/`.

The sequence JSON retains its predecessor's stale "raised compute limit"
label. Version 2's conditional raised-budget path was not selected: all 258
specs have null `compute_budget_limit`, the replay uses LiteSVM's default
budget and requests 1,400,000 CU per transaction, and every sequence step
reports fitting that limit. The label is not used as evidence of the budget.

## Results

All 327 head80-set comparisons agree on result, every account's post-state
(lamports, owner, executable flag and complete data), final return data and
Pool cross-program calls in order. No unplanted comparison difference was
found. S2 includes the entire 258-step sequence at the real limit; the
sequence has zero failures and replay compute at most 1,351,161 CU.

| Set | Compared | Identical |
|---|---:|---:|
| Original CPI boundary units | 12 | 12 |
| S1 recorded initialize | 1 | 1 |
| S2 other fixtures | 314 | 314 |
| Of S2: real-limit deposit sequence | 258 | 258 |
| Adverse stand-in fixtures | 12 | 12 |
| New form-6 self-tests (expected values, no ELF unit comparator) | 5 | 5 |

Step 4 (transfer and withdrawal give the same listed outcome; every ELF
comparison also includes account post-state, final return data and ordered
Pool calls):

| Verifier behaviour | Pool outcome | ELF/emission comparisons |
|---|---|---:|
| No set | MissingVerifierReturnData, 0x4153202f | 2/2 identical |
| 791 bytes | InvalidVerifierReturnData, 0x4153202d | 2/2 identical |
| 793 bytes | InvalidVerifierReturnData, 0x4153202d | 2/2 identical |
| 792 bytes, fails decode | InvalidVerifierReturnData, 0x4153202d | 2/2 identical |
| 792 bytes, decodes but mismatches statement | InvalidVerifierReturnData, 0x4153202d | 2/2 identical |
| Error | Custom(4242), unchanged | 2/2 identical |
| Another return program id | InvalidVerifierReturnProgram, 0x4153202c | 1 emitted-only synthetic control; no ELF comparison |

Plants precede the positive runs of their respective sets. All six fire:
flip an oracle byte, execute an independently compiled realisation that
returns the stale pre-call value, and swap the oracle error, each on one
ordinary settlement and one final adverse settlement. The full-set byte
plant flips byte 0; the adverse byte plant flips byte 8, restoring the valid
recorded response against the stand-in's mismatching response. `results/plants/`
retains every planted input, emitted output and comparison report. The stale
package is generated by `bin/plant_build.sh`; its compile/link receipts and
normal package inputs are retained. No plant is part of a positive count.

Worst-case transaction compute, measured from the actual replay outputs with
measurement verifier 79cf2a10 (fixture measurements, not a cost proof):

| Scenario | Marker absent | One lamport | Full rent |
|---|---:|---:|---:|
| Withdrawal at genesis (0 leaves) | 1,244,493 | 1,248,580 | 1,246,964 |
| Withdrawal at rollover (255 leaves) | 1,259,936 | **1,264,023** | 1,262,407 |
| Transfer at rollover (255 leaves) | 1,239,806 | 1,243,893 | 1,242,277 |

## Host attempts

All builds, tests, links and executions use fv_slot. Caps: Lean 8 GiB,
Rust/SBF/link 4 GiB, executions and evidence collection 2 GiB. No OOM event
or swap was recorded. The final output footprint at collection was
1,948,444,106 bytes, before the small evidence copies. Caches and all possible
key files are retained; no cleanup was attempted. Scope time below excludes
slot/admission waiting; exact scope timing and limits are in receipts.

Every command is retained in `results/receipts/<attempt>/argv.txt`; exits,
wall time, peak RSS, cgroup peak/events, swaps and limits are alongside it.
The first stand-in attempt failed before compilation because Cargo was not
on PATH; the second built successfully. The third builds the final table.
The first decode diagnostic failed its incorrect expectation about the
preliminary byte-100 payload; the corrected diagnostic passed. These are
harness/setup findings, not Pool/emission disagreements.

| Attempt | Exit | Wall | Peak RSS (KiB) |
|---|---:|---|---:|
| F2R-adversarial-generate-1 | 0 | 0:00.20 | 20672 |
| F2R-adversarial-generate-2 | 0 | 0:00.23 | 20604 |
| F2R-adversarial-run-1 | 0 | 0:36.44 | 93508 |
| F2R-collect-1 | 0 | 0:00.69 | 19544 |
| F2R-compile-1 | 0 | 0:33.43 | 2732088 |
| F2R-decode-build-1 | 0 | 0:00.81 | 125272 |
| F2R-decode-build-2 | 0 | 0:00.46 | 124896 |
| F2R-decode-run-1 | 101 | 0:00.00 | 1936 |
| F2R-decode-run-2 | 0 | 0:00.00 | 1936 |
| F2R-driver-1 | 0 | 0:01.46 | 2731440 |
| F2R-generate-1 | 0 | 0:25.07 | 284620 |
| F2R-link-1 | 0 | 0:18.52 | 1151800 |
| F2R-origin-synthetic-1 | 0 | 0:02.92 | 92956 |
| F2R-plants-adversarial-1 | 0 | 0:10.69 | 93344 |
| F2R-plants-full-1 | 0 | 0:08.36 | 93076 |
| F2R-return-units-1 | 0 | 0:00.42 | 72512 |
| F2R-s1-1 | 0 | 0:00.72 | 81156 |
| F2R-s2-1 | 0 | 4:18.25 | 108892 |
| F2R-stale-compile-1 | 0 | 0:30.26 | 2732288 |
| F2R-stale-link-1 | 0 | 0:26.12 | 1155064 |
| F2R-standin-1 | 1 | 0:00.01 | 35728 |
| F2R-standin-2 | 0 | 0:29.67 | 428344 |
| F2R-standin-3 | 0 | 0:03.31 | 159184 |
| F2R-tools-1 | 0 | 0:55.57 | 564820 |
| F2R-units-1 | 0 | 0:03.08 | 83480 |

## Evidence preservation

`package-changes.diff` lists every package edit against head80's unchanged
fix43 package. The copied artifacts and final package bytes match their
recorded hashes. Raw templates, externals tables and driver output retain
empty columns, empty return-data fields and trailing blank lines verbatim;
`git diff --check` consequently reports whitespace in those raw records.
They were not reformatted. The selected fixture/Lean outputs and all
comparison lines are committed; all 315 full fixtures and their outcomes
remain on the host and are identified by `results/full/gen-outputs.sha256`.
