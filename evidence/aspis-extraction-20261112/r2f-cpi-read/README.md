# Lane R2F: round 2f, reads after a cross-program call (Pool), and the widened read-after-write gate

Status: target not yet established. This is a tool record. Nothing in it is a proof; a passing gate or test is a
check of the property it names on the inputs it ran, and a translated function is not a verified function.

Superseded (15 November). Stream C's review of 17ac974ab2e found two outcome changes (R1: an oversized verifier
registry slot aborts on the heap where the frozen program returns the registry error; R2: a data-carrying payer with
a prefunded marker or checkpoint aborts where the frozen program accepts). 17ac974ab2e does not go to aspis-next. The
fix and its record are in `fix/README.md` (final commit `43f80fd9d67`, same branch). This file stays as the record
of 17ac974ab2e; its form V (reads moved before the first call) is not used by the fix.

Source branch `aspis/r2f-cpi-read-20261114`, one commit `17ac974ab2e1f382079a0f9e8d11938ff876a5e3` on top of
`aspis-next` `cfcb11d3f2a` (the brief named a2e8a2a9e20; the lead moved the base to cfcb11d3f2a, which touches two
Cargo manifests only, so that the round gate builds `one_tx_worst` with its `trace` feature). Record branch
`aspis/r2f-record-20261114` (from `future-version`). Host directory `W/r2f` (`W` = `~/project-offloads/future-version-20261111`);
every host job ran in one `fv_slot.sh` scope (MemoryHigh 6G, MemoryMax 8G, no swap), attempt names `R2F-*` and, for the
driver's own scopes, `X7-r2f-17ac974ab2e-*`.

## Summary

- Gate (viii') (read after call: X2d's check with every cross-program call and CPI read boundary as a write and every
  account field read as a read, cross-checked by type against the LLBC) fires on all eight of F2's sites on the current
  emission, and on further ones F2's run did not list: the round 2d range checks' `data_len` after calls, the
  settlement's whole verifier dispatch after the marker's creation, and in initialize the lanes', payer's and System
  program's reads after earlier creations. On the verifier program it finds no cross-program call item (mechanically:
  externals, LLBC declarations and calls, Lean declarations) and passes with field reads counted.
- Round 2f, commit 17ac974ab2e on aspis-next cfcb11d3f2a: three CPI read boundaries (form C) in `account_write.rs`,
  reached through the runtime trait; every check unchanged in meaning, order and error, now on values (one check body
  for a created and an existing account); every other read after a call moved before the handler's first call (form V,
  see section 2b: the lead should confirm this reading of the brief). No account write, its order, an output, a
  format or a constant changed.
- Evidence of no behaviour change on the inputs run: 13 new differential and write-stage tests (frozen bodies of
  3d700effcab), 101 Pool tests pass; X2c's recorder: 1,083 handler calls byte-identical to the frozen tree; LiteSVM: 24
  initialize, deposit and checkpoint cases byte-identical between the frozen (and the head) Pool ELF and the round's;
  the round gate PASSED (replays, the redirect step, mutants, worst cases with identical post-states).
- The round's emission: Charon and Aeneas exit 0, zero native errors, and every gate passes, including (viii'), Y3's
  write-order sequence gate, Y1's gate (ix) with `--llbc`, the extended grammar gate (form C with 17 planted
  violations rejected) and the new call-route gate (iv-c). The verifier's emission is byte-identical to the head's.
- Compute within the limits: heaviest case 1,264,849 (+1,108, +0.088% of the head); initialize +4.87% (closest to the
  5% limit), deposit +0.05%, checkpoint +0.04%. Pool ELF 355,784 bytes (+10.8%).

## 1. Gate (viii'): read after call

`host/fv_emit_read_after_call.py` imports X2d's `fv_emit_read_after_write.py` unchanged and widens it in two ways:

- every cross-program call external (`solana_program.program.invoke`, `invoke_signed`) and every CPI read boundary is a
  write event, as the account write boundary is; a boundary is atomic (its body, if it had one, is not entered);
- every read of an account field is a read event: the read externals (`try_borrow_data`, `data_len`,
  `data_is_empty`, `lamports`, `try_lamports`) and every field projection `v.owner`, `v.is_signer`, `v.is_writable`,
  `v.executable`, `v.lamports`, `v.data` (also through tuple components, `v.1.owner`) on a local `v`. The key is not
  counted (no call can change it); `rent_epoch` is never read.

The verdict is X2d's (branch- and call-following, to a fixed point over all definitions, a `loop` statement applied
twice), not account-sensitive: any read after the first write or call of a handler, outside a boundary, fails. Every
flagged event is listed, not only the first per definition.

The text scan does not carry types, so `host/fv_emit_account_fields_llbc.py` checks it against the LLBC, where every
field projection names the type of its place: for every Aspis LLBC function that projects a field of
`solana_account_info::AccountInfo` (resolved through Charon's hash-consed type table), the field names must all be
seen by the text scan in the emitted block of the same source file and first line; it also lists every structure of
`Types.lean` with a field of one of the six names (the scan counts those projections on any type, which can only add
reads). The round's own value structures avoid the six names (`account_owner`, `copied_data`, ...).

Teeth (`results/step1/`, `planted/fv_emit_rac_planted/`, Aeneas-shaped Lean, not compiled):

| Planted root | (viii') | (viii') without field reads | X2d's check unchanged (calls not writes) |
|---|---|---|---|
| C1 call, then `ai.owner` | FAIL | pass | pass |
| C2 signed call, then `data_len` of another account | FAIL | FAIL | pass |
| C3 call on one branch, `try_borrow_data` after the join | FAIL | FAIL | pass |
| C4 call, then a call of a definition reading `is_signer` | FAIL | pass | pass |
| C5 CPI read boundary, then `lamports` | FAIL | FAIL | pass |
| C6 the call inside a runtime instance method (trait parameter), then `ai.executable` | FAIL | pass | pass |
| C7 write boundary, then `ai.is_writable` | FAIL | pass | pass |
| C8 call, then `p.1.owner` | FAIL | pass | pass |
| C9 loop body that reads, then calls | FAIL | FAIL | pass |
| N4 reads first, then the call, then values only | pass | | |
| N5 boundary, then the boundary's values and a key | pass | | |
| N6 call on one branch, read on the other | pass | | |

The field cross-check fires on a planted copy of the Pool's `Funs.lean` in which the field reads of
`processor.account_state_v1` are rewritten out of the scan's form (1 MISS, exit 1; run inside the driver, section 5).

### 1a. On the current emission (before the round)

Input: the Pool and verifier emission of 0e08c52c3ca (Stream C, `W/sc-x7gates/x7/runs/0e08c52c3ca`), whose raw
`Funs.lean` is byte-identical to X7's 4dceeaab48e (`W/x7/runs/4dceeaab48e`): Pool `Funs.lean`
6504610852b86a06f549ac542fd65b438109a1a65294f1220d6faef14e332bd7, LLBC e9cfa558...; verifier `Funs.lean`
9d3a2bea0ada1bcfe8ba5ed71c436f5b898f4a4202b528b47af3b9e3361e6a22 (`results/step1/inputs.sha256`). Output
`results/step1/viii-c-pool-0e08c52c3ca.txt`: every root FAILS. F2's eight sites, all reported:

| F2 site (Funs.lean line) | Reported as |
|---|---|
| initialize, `processor.require_initialized_empty_vault` (27867) | `processor.initialize_vault_account line 27867: require_initialized_empty_vault (may read) after a possible write` |
| initialize, `pair_forest.create_initialize_lane_if_needed_v1` (27979) | `create_initialize_accounts_v1 line 27979` and the seven further lanes (27985 ... 28021; again 28051 ... 28087 in the duplicated tail) |
| initialize, `pair_forest.require_initialize_accounts_zeroed_v1` (in 28496) | `process_pair_forest_initialize_with_runtime_v1 line 28502` |
| checkpoint, `pair_forest.require_program_owned_zeroed` (28725) | `process_pair_forest_checkpoint_with_runtime_v1 line 28725` |
| deposit, `pair_forest.require_program_owned_zeroed` (18038) | `prepare_deposit_writable_page_v1 line 18038` (genesis) and 18119 (rollover) |
| deposit, `vault.validate_exact_deposit_delta_v1` (19295) | `settle_deposit_transfer_v1 line 19295` |
| settlement, `nullifier.recheck_pair_forest_nullifier_marker_v1` (26108) | `create_pair_forest_nullifier_marker_if_needed_v1 line 26108`, and `lamports` at 26127 |
| settlement, `vault.validate_exact_withdrawal_delta_v1` (25622) | `settle_terminal_withdrawal_v1 line 25622` |

Further sites that F2's run did not list (its script printed one witness per definition and saw no field reads):

- the round 2d range checks, as Stream C's review predicted: initialize `write_initialize_accounts_v1` (28508; the nine
  `data_len`), checkpoint `data_len` at 28732 and 28734, deposit `write_deposit_accounts_v1` (20297), settlement
  `write_terminal_accounts_v1` (27119);
- the settlement's whole verifier dispatch after the marker's creation: `verify_terminal_v1` (27104) reads the owners
  and flags of eight accounts and the registry's and entry's data;
- in initialize, the payer and System program re-check of every creation after the first (inside each
  `create_or_allocate_pda`), besides the lane's own fresh-account check.

Verifier program (`results/step1/viii-c-verifier-0e08c52c3ca.txt`, `cpi-items-verifier-0e08c52c3ca.txt`): no
cross-program call. Mechanically: its external template holds 41 declarations besides the two write boundaries, none a
call (listed in the file); `host/fv_emit_no_cpi.py` finds no LLBC declaration whose path names `invoke*`,
`sol_invoke_signed_*` or `*cpi*`, no call of one, no Lean declaration named `invoke*` (expected none: pass); (viii')
counts 0 occurrences of the two call externals and passes for the entry and `close_checkpoint`, with field reads
counted. The field cross-check passes on both programs (Pool 25 functions, verifier 0 misses).

## 2. Round 2f

### 2a. The CPI read boundaries

`programs/aspis-pool/src/account_write.rs`, beside `write_account_data_v1` (whose lines 18-26 and text are unchanged;
its doc comment now states that the range precondition is checked by every caller since round 2d, the lead's item 2):

```rust
pub(crate) struct AccountCopyV1 { pub(crate) copied_owner: Pubkey, pub(crate) copied_lamports: u64, pub(crate) copied_data: alloc::vec::Vec<u8> }
fn invoke_copy_v1(instruction, account_infos, index) -> Result<AccountCopyV1, ProgramError>                    // lines 51-70
fn invoke_copy_two_v1(instruction, account_infos, first, second) -> Result<(AccountCopyV1, AccountCopyV1), _> // lines 72-103
fn invoke_signed_copy_two_v1(instruction, account_infos, signer_seeds, first, second) -> ... same              // lines 105-137
```

Each body: one `program::invoke` (or `invoke_signed`) with its parameters, the call's error returned unchanged; then
one shared data borrow per copied element of the same `account_infos`; then the owner, lamports and data of those
elements, copied by value. No check, branch, arithmetic or loop. They are opaque by name in the emission (the config's
`opaque` list), reached only through three new methods of the runtime trait `PoolCpiRuntimeV1`, whose production
instance `SolanaPoolCpiRuntimeV1` delegates to them (`#[inline(always)]`); test runtimes implement the methods as their
own call followed by the same copies (macro `test_cpi_copy_methods!`, test code). Exact texts by hash: section 4.

Contract proposed for the row (to the owner with the classification): if the call fails, its error, nothing copied;
otherwise each copy is the owner, lamports and complete data, as the runtime holds them after the call, of the account
whose key is `account_infos[index].key`. A failed borrow is the borrow error. Note for the row's wording: in the
emission the `AccountInfo` values passed in can themselves be clones made after an earlier call (gate (viii') lists them
as information, e.g. the `InitializeAccount3` infos built after the vault's creation); the contract must name the
account by key and the runtime's state, not the values passed.

### 2b. Where each read after a call went

Two forms, both computing the frozen checks in the frozen order with the frozen errors:

- B, boundary: the read is of an account passed to the call just made; the last call of each branch is a CPI read
  boundary and the check runs on the copy it returns (owner, lamports, data).
- V, value read before the handler's first call: the read is of a field the runtime never changes (key, is_signer,
  is_writable, executable) or of an account that no earlier call can change (not passed to it, or passed read-only and
  not owned by the callee); the value is read before the first call and passed down. The same check body takes the
  value in both cases (created account: copy; existing account: direct read).

| Handler | Former read after a call | Form | Notes |
|---|---|---|---|
| initialize | `require_initialized_empty_vault` (vault owner, data) after `InitializeAccount3` | B (`invoke_copy_v1`, index 0) | key and flags from V |
| initialize | lane k's precheck in `create_or_allocate_pda` (owner, data emptiness, lamports) after master / earlier lanes | V | lane k is passed to no earlier call |
| initialize | payer re-check in every `create_or_allocate_pda` after an earlier creation | B for the payer's owner (each creation copies payer and account); V for its flags | system program: V (passed read-only, executable) |
| initialize | `require_initialize_accounts_zeroed_v1` (master, lanes) | B (created) / V (existing) | zero test computed from the copy or from the data read before the first call |
| initialize | `initialize_writes_fit_v1` data lengths (round 2d) | B / V | lengths from the same values |
| checkpoint | `require_program_owned_zeroed(checkpoint)` | B (`invoke_signed_copy_two_v1`, 0 payer, 1 checkpoint) | existing checkpoint: read directly, no call precedes |
| checkpoint | `checkpoint.data_len()`, `master.data_len()` (round 2d) | B / V | master not passed to the creation |
| deposit | `require_program_owned_zeroed(page)` (genesis, rollover) | B | existing page: read directly in its branch |
| deposit | `validate_exact_deposit_delta_v1` (source, vault data) after the token transfer | B (`invoke_copy_two_v1`, 0 source, 2 vault) | keys read from the accounts (a call cannot change a key) |
| deposit | `lane_account.data_len()`, `page.data_len()` (round 2d) | V / B | lane passed to neither call |
| settlement | `recheck_pair_forest_nullifier_marker_v1` + `rent.is_exempt(marker.lamports())` | B (`invoke_signed_copy_two_v1`, 0 payer, 1 marker) | existing marker: read directly, no call precedes |
| settlement | the whole verifier dispatch (owners and flags of master, checkpoint, lane, registry, entry, verifier program, proof, verifier checkpoint; registry and entry data) after the marker creation | V | none is passed writable to the marker creation; master passed read-only as the signing base |
| settlement | `validate_exact_withdrawal_delta_v1` (vault, destination data) after the token transfer | B (`invoke_signed_copy_two_v1`, 0 vault, 2 destination) | |
| settlement | lane, page, marker data lengths (round 2d) | V / V / B | page passed to no call; lane passed read-only to the verifier call |

Payer and System program in initialize: the payer's owner after each creation is the one that creation's boundary
returns (every create boundary copies the payer and the created account, `0` and `1` of `[payer, account, system]`),
threaded through the eight lanes and the vault; its flags are read once before the first call. The System program
account is passed read-only and is executable; its key, owner and flags are read once.

The form V reads rest on two runtime facts, stated here so that the proof can carry them: after a cross-program call
the runtime updates, in the caller's account infos, only the lamports, owner and data (with its length) of accounts
passed to the call; and a callee cannot change an account that the instruction passes read-only or that it does not
own. No V read relies on what a callee does with an account it is passed writable. The one place where a callee is
passed an account writable and the account is read afterwards (the payer in initialize) uses B.

Not reachable differences, all of the same class: a value that the frozen code read after a check is now read before
it, in the same function or before the handler's first call (a `try_borrow_data`, `lamports()`, `data_len()` or
`data_is_empty()`). These differ from the frozen code only when a borrow of that account is outstanding: then the
frozen code could return an earlier error first, or (for `lamports()`/`data_len()`) the new code panics where the
frozen code returned an error, and the reverse. No borrow is outstanding at any of these points: the Pool's only
mutable borrow is inside the write boundary, released before it returns; the SDK's `invoke` borrows the instruction's
accounts and releases them before returning; `require_unique_accounts` rejects duplicate accounts in every handler
before the first read. Panics on indices moved earlier (the verifier accounts of the settlement) need an account list
shorter than the exact count the layout requires first.

### 2c. Value structures and check bodies

- `processor::AccountStateV1 {account_key, account_owner, account_is_signer, account_is_writable, account_executable}`
  (`account_state_v1`, no borrow), `FreshAccountValuesV1 {fresh_owner, fresh_lamports, fresh_data_is_empty}` (what the
  creation's fresh-account check reads), `state_after_copy_v1` (a state with the owner of a copy).
- One check body per check, taking values; the former `AccountInfo` function is a wrapper that reads the values and
  calls it: `require_payer_and_system_program_values`, `require_program_account_values` (history),
  `require_program_owned_zeroed_values` (on `ZeroedValuesV1 {lamports, data length, zero test}`, computed from a copy
  or from data read directly), `require_initialized_empty_vault_values`, `classify_nullifier_marker_values_v1` and
  `recheck_pair_forest_nullifier_marker_values_v1`, `authenticate_verifier_selection_values_v1` / `_v2` (registry),
  `require_verifier_program_values`, `proof_transport_verifier_values`, `plan_pair_forest_terminal_dispatch_values_v1`,
  `invoke_pair_forest_terminal_values_v1` (dispatch). `validate_exact_deposit_delta_v1` and
  `validate_exact_withdrawal_delta_v1` take the two accounts' data.
- `pair_forest_dispatch::TerminalDispatchViewsV1` and `read_terminal_dispatch_views_v1`: the settlement's dispatch
  values; an element a slice may lack is read by `account_state_or_absent_v1` / `account_data_or_empty_v1` (the form
  of `account_key_or_zero`: a conditional borrow of an account in the reader itself was rejected by Aeneas, "Nested
  borrows are not supported yet", dev run R2F-emitdev-1).
- Initialize: `InitializeViewsV1` (read before the first call, boxed), `InitializeCreatedV1` (the creation values).
- Settlement: `TerminalViewsV1` (dispatch values and the three data lengths), `terminal_page_index_v1` (the index
  `terminal_page_write_v1` returns for the same page mode).
- `pair_processor.rs` (legacy path, not reached at the deployed features, still compiled): its withdrawal uses
  `invoke_signed_copy_two_v1` so that it compiles against the new delta check.

Production lines (to the first `#[cfg(test)]`): account_write 26 to 137, processor 191 to 161 (the trait and new
functions moved below the first test module), pair_forest 3,362 to 3,708, pair_forest_dispatch 536 to 76 (idem),
registry 473 to 521, history 457 to 466, vault 777 to 764, nullifier 72 to 72. Line counts and name lengths were not
kept (the brief's preference; the Pool ELF changes either way).

## 3. Tests

### 3a. Differential tests beside the rewritten functions (frozen bodies of 3d700effcab under `cfg(test)`)

Each module keeps the frozen body verbatim (renamed `frozen_*`, calling the other frozen bodies) and compares it with
the round's function on constructed inputs that reach every rejection; where a call is made, both run with the same
test runtime (`processor::x2f_test_support::MockCpi`: applies the System `CreateAccount`, `Transfer`, `Allocate`,
`Assign` and the three `*WithSeed` instructions and the Token `InitializeAccount3` to the `AccountInfo` values it is
given, records every call, and fails a chosen call). Compared: the result, the calls (program, metas, infos, data,
signed or not, in order) and the key, owner, lamports, data and flags of every account afterwards; where the round's
function returns copies, they are compared with the accounts' post-call state.

| Test | Inputs |
|---|---|
| `processor::x2f_cpi_read_differential::create_or_allocate_pda_with_rent_agrees_with_the_frozen_body` | 400 account sets (every payer, System program and account check's rejection; lamports 0, below, at and above rent; payer short of funds) x 3 sizes x 4 call-failure points: 4,800 runs |
| `...::create_or_allocate_with_seed_with_rent_agrees_with_the_frozen_body` | the same 4,800 with a signing base |
| `...::require_payer_and_system_program_agrees_with_the_frozen_body` | 2,000 |
| `...::require_initialized_empty_vault_agrees_with_the_frozen_body` | 600 vaults (key, owner, flags, each token field, truncation, random byte) |
| `...::initialize_vault_account_agrees_with_the_frozen_body` | 400 x 2 preparations x 5 call-failure points: 4,000 runs (the Rent sysvar stubbed as the existing pair-forest test does) |
| `nullifier::x2f_marker_classification_differential::classification_and_recheck_agree_with_the_frozen_body` | 3,000 markers (zeroed, valid, mutated, short, long, System-owned, foreign, each flag); the plan's wrapper and the re-check on a copy |
| `history::x2f_program_account_differential::require_program_account_agrees_with_the_frozen_body` | all 32 owner/flag/writable combinations |
| `vault::x2f_delta_differential::{deposit,withdrawal}_delta_agrees_with_the_frozen_body` | 2,000 each (amounts, mint, authority, state, length, keys changed, duplicated, missing, extra account) |
| `registry::tests::x2f_authentication_agrees_with_the_frozen_bodies` | registry v1 and v2 (immutable deployment) x 1,500 (count 0 to 3, owners, flags, keys, data bytes, truncation, policy, selection, slot); the wrapper and the values path |
| `pair_forest_dispatch::tests::x2f_dispatch_plan_and_call_agree_with_the_frozen_bodies` | 4,000 (each of the eight accounts' owner, flags, key, registry and entry bytes, request fields, missing checkpoint or registry, slot, loader); the plan from the values and through the wrapper, and the verifier call (result and the instruction passed) |

The frozen plan copy calls the crate's current `authenticate_verifier_selection_v1`, which the registry test compares
with its own frozen body; the frozen delta copies call the current `exact_five_*_accounts`, whose frozen loop forms
rounds 2b and 2c compared.

### 3b. Write stages: the round 2d errors and an outstanding borrow (the lead's item 3)

`pair_forest::x2f_write_stage_errors` (the stages take the data lengths as values now, so they are called directly):

- deposit, each page mode (fresh genesis, same page, fresh rollover): exact lengths write both accounts; the lane one
  byte short returns `InvalidAccountType`; the page shorter than its bytes returns `InvalidFreshAccount` (fresh) or
  `InvalidAccountType` (same page); in both cases no account changes. A shared or a mutable borrow of the lane or the
  page held during the stage returns `AccountBorrowFailed` (no panic); with the page held the lane's write has been
  made (the instruction fails and the runtime discards it), with the lane held nothing is written.
- settlement, each page mode (genesis, same page, rollover): the lane short returns `InvalidAccountType`, the page short
  `InvalidAccountType` (genesis, same page) or `InvalidFreshAccount` (rollover), the marker short
  `InvalidNullifierMarkerAccount`, nothing written; a shared or mutable borrow of the lane, the page or the marker returns
  `AccountBorrowFailed` with exactly the writes before it made (0, 1, 2).
- initialize: X2d's test (each of the nine accounts one byte short returns `InvalidFreshAccount` before any write),
  with one line changed: the stage takes the nine lengths, read from the accounts as the stage itself did before.
- checkpoint: its two range checks are in the handler, on lengths that the zeroed check (checkpoint, on the creation's
  copy or the account) and the planner's master decoder require exactly just before, with no call between that can
  resize either account. No input reaches them, with the real runtime or with a test runtime (whose calls are given
  only the payer, the checkpoint and the System program); not tested.

Round 2d's `data_len()` at the write stages panicked on an outstanding mutable borrow where the frozen code returned
`AccountBorrowFailed`; round 2f returns the error again (Stream C's review, item 5, difference D2).

### 3c. Handler states against the frozen tree (X2c's recorder)

X2c's recorder (already in `pair_forest::tests` at the base; it records, for every handler call of those tests, the
result and every account's key, owner, lamports and complete data before and after) run on the committed tree, one
process per test, against X2c's dumps of the frozen tree (`W/x2c/dump-frz-c5`, read only), with X2c's comparison
script unchanged: `R2F-dump-2` (`host/r2f_state_dump.sh`, exit 0, 1:47.96, 560,460 kB), 12 tests, 1,083 handler calls
(22 accepted, 1,061 rejected), every record byte-identical, exit codes identical (`results/recorder/`). The one rejected
call with a changed account is the frozen one: the marker created by a System call before the verifier rejects. These
tests use the test runtimes, whose calls now go through the copy methods (section 2a) for the boundary calls.

### 3d. LiteSVM: frozen Pool ELF against the round's Pool ELF

`host/r2f_litesvm.sh` with F2's replay tool (`W/f2/bin/f2_pool_replay`, read only, LiteSVM 0.16.0) and the specs of
`host/r2f_fixtures.py` (F2's generator unchanged, plus 12 constructed cases). For every case the outcome file of each
ELF (result, return data, every account's key, lamports, owner and complete data after the instruction, the Pool's
calls, the runtime log) must be byte-identical apart from the first line and the runtime's `consumed N of M compute
units` log lines. 24 cases: F2's 12 (recorded Aspis and PIN2 initialize, two deposits each, checkpoint each; the
precreated, short-data and two short-account initialize variants) and the lane's 12: initialize with the master
prefunded below rent (transfer, allocate, assign), lane 2 prefunded with its rent (allocate, assign), master and lanes
4 to 7 precreated, lane 5 precreated but not rent-exempt (rejected at the zeroed check after the creations), the payer
short of funds (a creation call fails), the vault Token-owned but uninitialized; deposit 0 with the genesis page
prefunded, precreated, precreated and not rent-exempt; the checkpoint prefunded, precreated, precreated and not
rent-exempt.

| Run | ELFs | Result |
|---|---|---|
| `R2F-litesvm-1` (exit 0, 0:00.96, 41,420 kB) | frozen 0553a8bd... against round 827e5020... | 24 of 24 identical |
| `R2F-litesvm-head-1` (exit 0, 0:00.91, 41,588 kB) | head 6302e355... against round 827e5020... | 24 of 24 identical |

Tables: `results/litesvm/*/compare.tsv`; outcome files by hash: `outcomes.sha256` (on the host under
`W/r2f/litesvm-1`, `W/r2f/litesvm-head-1`). Not covered here: settlements (the replay of a settlement needs the
verifier program and the upload accounts; the round gate's `one_tx_replay` and `one_tx_redirect` cover the recorded
ones, section 5).

### 3e. All Pool tests

`R2F-test-8` on the dev tree (same sources as the commit): 101 passed, 0 failed (88 before the round, 13 new). The round
gate runs the Pool crate's tests on the committed tree again (section 5).

## 4. Boundary grammar (form C) and the call route

`host/fv_emit_boundary_check.py` keeps X7's file (X2c's forms D, Z, L imported unchanged; form H unchanged) and adds
form C, with its own parser on X2c's tokenizer (every string and char literal rejected), in two modes: `--cpi NAME,...`
(the named functions) and `--module FILE` (every item of a boundary module must be a `use` item, `extern crate alloc;`,
the `AccountCopyV1` struct exactly, or a function of form D, Z, L or C). The grammar, token for token, is in the
script's docstring: one `program::invoke(INSTR, INFOS)` or `program::invoke_signed(INSTR, INFOS, SEEDS)` (the seeds
parameter present exactly for the signed call) with its error returned unchanged, one `try_borrow_data` per index
parameter on `INFOS[I]` in parameter order, then `AccountCopyV1 { copied_owner: *INFOS[I].owner, copied_lamports:
INFOS[I].lamports(), copied_data: D.to_vec() }` for each, nothing else.

Planted cases (`planted/fv_emit_negatives_c/`), each must fail, the two positives must pass: a check inside the boundary
(`c-neg-check`), two calls (`c-neg-two-calls`), a read of an account not passed to the call (`c-neg-other-account`: a
second `AccountInfo` parameter; `c-neg-other-slice`: a second slice), arithmetic (`c-neg-arith` on the lamports,
`c-neg-index-arith` on the index), a read of a field other than owner, lamports or data (`c-neg-field-key`,
`c-neg-field-signer`, `c-neg-extra-read` of `is_writable`), a branch on data, a loop, the call error mapped to another
error, another callee (`invoke_unchecked`), a mutable borrow, crossed copies (the data of one element in the other's
copy), a struct with an extra field, and a module with an extra function. All 17 fail, both positives pass; form C text
fails X2c's D/Z/L checker and form H. `host/fv_emit_gate_grammar.sh` (gate (vi), lane version) runs these after X7's
D/Z/L and H cases, checks `account_write.rs` with `--module`, and hashes the exact text of every boundary function,
the three CPI read boundaries and the struct included:

| Function (programs/aspis-pool/src/account_write.rs) | Lines | sha256 of its lines |
|---|---|---|
| `write_account_data_v1` | 18-26 (9) | 3afee3b10729f5ec74ef3a280f3715e96f24a4758eba4d0d25e8ef2624a134e2 (unchanged text) |
| `AccountCopyV1` | 44-49 (6) | c4289ac489ae0deeda8a9be2d7c8ca892cfa0ec5877030a7d0a660dff6f4872a |
| `invoke_copy_v1` | 51-70 (20) | 9cb305e45ee97f49d41ad5cb43fbadad3f708041a162196465e2785162efb506 |
| `invoke_copy_two_v1` | 72-103 (32) | 94a9b2136bfde69ea6e99c5792b070d9cb55e31f4c651019740226bd1f9adc6c |
| `invoke_signed_copy_two_v1` | 105-137 (33) | 9ca21123ea71569c1b039472f6011a0d8e6a36b3e02d0cb3a7389c2ff3adf42c |

The call route, gate (iv-c), `host/fv_emit_gate_cpiroute.py` (the counterpart of gate (iv) for calls): every
`program::invoke*` source site in the Pool's Aspis crates, cfg-aware at the deployed features on both targets, must lie
in a CPI read boundary or in a plain runtime method named by the config (`SolanaPoolCpiRuntimeV1::invoke`,
`::invoke_signed`, `SolanaPairForestVerifierRuntimeV1::invoke`; the instance's three boundary methods), or be compiled
out, or lie in no LLBC function with a body (not reached from the root: the legacy `pair_dispatch.rs` and
`verifier_dispatch.rs` runtimes); every LLBC caller of the SDK calls and of the boundaries must be such a method; the
two sides' sets of SDK-call methods must agree. It fires on a planted `program::invoke` in `settle_deposit_transfer_v1`
(source side) and, with `invoke_signed` removed from the config's methods, on both sides. With gate (viii') (no read
after a plain call), this is the "only route to post-call reads" check: the SDK calls are made only by the one-line
runtime methods and the boundaries, and nothing reads an account after a plain call.

## 5. Host runs on the committed tree

Tree `W/r2f/src-17ac974ab2e`, made with `git archive 17ac974ab2e crates programs tools Cargo.toml Cargo.lock | ssh ... bash
W/fv_frz_tree.sh r2f/src-17ac974ab2e 17ac974ab2e1f382079a0f9e8d11938ff876a5e3`: archive sha256
ff52ed72b1abf419525b3060c280fdd5a407e13f65b1ec0e9cdc24d403275588, files sha256
bbfc87317a3e9ab1eb52636bf54d8f7bb1cdd70729eb2bf0f55af47857e55d0b, 1,874 files. Chains `host/r2f_chain_a.sh` (builds,
LiteSVM, round gate) and `host/r2f_chain_b.sh` (driver).

### 5a. Builds

`R2F-builds-1` (exit 0, 5:42.20, 647,764 kB): `host/r2f_frz_build.sh` and `host/r2f_pool_build.sh`, copies of
`W/fv_frz_build.sh` and `W/fv_pool_build.sh` with only the output and cargo target directories moved under `W/r2f`
(diff in the scripts' second line). Verifier with features `aspis` and the measurement ids of `W/nx8-chain.sh` (Pool
37hdATMk..., registry 9pWwAcBg...): 33d66a28424051e56a2d33dadc5f29c717abbc5ff81e6023ada1987dd9d628ea, identical to the
head's measurement ELF (the round changes no verifier byte). Pool, deployed feature list:
827e5020c74a29f2642d3bc23aab5609ac2a5737f15357e8b6ab19cb5ccc3ed0, 355,784 bytes (head 6302e355..., 321,240; frozen
0553a8bd..., 340,320). The driver's own SBF builds give the same two hashes.

### 5b. The X7 driver (lane copy)

`W/r2f/x7/bin` is a copy of `W/x7/bin`. Changed beyond the output paths (`host/x7-lane-copy/inventory-and-diffs.txt`
lists every file as same, changed or new, with the diffs): the Pool config (the three boundaries opaque by name, keys
`cpi_read_boundaries`, `cpi_call_externals`, `cpi_runtime_methods`); the verifier config (`rac_roots`); gate (i) and
the tables accept the config's `cpi_read_boundaries` as a named class; gate (vi) as section 4; gate (viii) with (viii')
as section 1; new gate (iv-c) as section 4; the Pool's gate (v) is Y3's sequence form against the frozen reference
(the text form, outdated since round 2d, is kept in `info/` and fails there as on the head); gate (ix) is Y1's script
with `--llbc` and the boundary list `write_account_data_v1` plus the three CPI read boundaries. No gate was loosened;
the stack comparison ran after the driver against X7's frozen SBF run (`W/x7/runs/frz-3d700effcabe/sbf`, read only,
no symlink).

Run `r2f-17ac974ab2e` (outputs `W/r2f/x7/runs/r2f-17ac974ab2e`, copies in `results/driver/`):

| Scope | Exit | Wall | Peak RSS | cgroup peak | memory events |
|---|---|---|---|---|---|
| `X7-r2f-17ac974ab2e-emit` | 0 | 19:37.75 | 3,357,144 kB | 3,199,361,024 B | none |
| `X7-r2f-17ac974ab2e-sbf` | 0 | 2:42.99 | 650,536 kB | 1,226,051,584 B | none |

| | verifier program | Pool |
|---|---|---|
| Charon | exit 0, 2:09.85, LLBC f37181c7c5592974415fe7e4b0f3e0a2b7b221650cf38dd1587f902507c6d9f4, 1,316 functions | exit 0, 1:09.38, LLBC e0dea40dbb1a4a9a72f2da08edd3ad3d20e6e79cdd63ecefd688b6c56a5854fe, 1,009 functions |
| Aeneas `-abort-on-error` | exit 0, 5:01.51, 0 errors | exit 0, 4:18.29, 0 errors |
| `Funs.lean` | 9d3a2bea0ada1bcfe8ba5ed71c436f5b898f4a4202b528b47af3b9e3361e6a22 (the head's; identical to X1b run G in 1,635 declarations) | 6f33fd6f12c935a15f848fb243a9df526c7091e65418302ffd86944d7374c559 |
| `Types.lean` | 01a16c0a... (the head's) | a185b8ee77dffa224428853f7ee1c481b42254977c658987e4c7ab40ecc31e18 |
| `FunsExternal_Template.lean` | 9326c13f... (the head's) | 5cc42cf2d2f43086a27ebbd0aca8ef458cc684c0d0020bc75378fc1c816e722b |
| `TypesExternal_Template.lean` | 0319aaf1... (the head's) | cc468c968a4196ad6cb03695ca11e41ef5bdef38d3229bf83263ad2badba4e8c (the head's) |
| native compile, zero edits | 0 errors in all four modules | 0 errors in all four modules (Funs 0:38.20, 2,125,220 kB) |
| bodiless Aspis | `write_zero_data`, `write_lamports` | `write_account_data_v1`, the three CPI read boundaries, `runtime_stack_height_v1` |
| externals | as the head | the head's 69 plus `account_write.invoke_copy_v1`, `invoke_copy_two_v1`, `invoke_signed_copy_two_v1` (functions; types unchanged) |

Every gate passes (`results/driver/gates.txt`): (i), (ii) 0 FAILURE rows, (iii), (iii') 0 rows, (iv), (iv') 0 rows,
(iv-c), (v) verifier text form and Pool sequence form (c1 completing paths equal the frozen reference for every handler
and page mode, c3 161 entry paths, c4 11 writing definitions all inlined), (vi), (vii), (viii), (viii') (planted 9 of
9 and 3 of 3; both programs pass; field cross-check pass on both and fires on its plant; verifier: no call items), (ix)
both programs 0 A/B/U hits. SBF stack offsets: 62 rows, all the same as the frozen tree's (34 verifier, 28 Pool), none
in a function the LLBC reaches by name.

### 5c. The round gate

`R2F-gate-1`: `bash W/fv_round_checks.sh r2f-17ac974ab2e r2f/src-17ac974ab2e <verifier r2f-meas-1> <Pool r2f-pool-1>`
(the lead's script, unchanged; it writes `W/rounds/r2f-17ac974ab2e` and its cargo targets under `W/target`), exit 0,
38:06.12, peak RSS 1,607,784 kB, cgroup peak 4,145,901,568 B, no memory events. `status: PASSED`
(`results/roundgate/steps.txt`):

- verifier crate (prover, aspis) 69 passed; core 287 passed, 2 ignored; statement 295 passed; client configuration 15
  passed;
- program tests, deployed: 93 tests, the known 25 failing, no base test with a changed outcome, the two intended
  removals absent; two-transaction: 95 tests, 0 failing; 6 tests only in the round (X8's), all passing;
- Pool crate tests, deployed features: 101 passed, 0 failed (the 88 of the base and the round's 13);
- integration tests: 9 binaries ok;
- recorded payments with the deployed, the frozen and the round Pool (`one_tx_replay`; non-zero exit by design for a
  Pool that is not the recorded one): for the round Pool the one-transaction final state equals the control's, both
  prefunded-marker variants end in the control's state except the payer, the changed certificate and the pinned-format
  buffer are rejected, and the rejected runs leave the state unchanged except the payer's fee (the `summary` fields of
  `W/rounds/r2f-17ac974ab2e/replay-round-*.json`, as for the frozen Pool); the gate's `one_tx_redirect` step exits 0
  for all three Pools;
- mutants: the observed run byte-identical to the frozen gate's (156,706 lines), the deployed run's verdicts identical,
  no non-zero mark;
- worst-case runs (seven specs, four variants each): every post-state hash of the round Pool equals the head's
  (`results/roundgate/worst-case-round-vs-head.tsv`), the proof hashes equal the frozen gate's (`frz/c1/cmb3.json`), and
  each run one unit below its limit fails with nothing changed but the fee.

### 5d. Compute

Limits (PIN-RULES section 4): 1% on the heaviest case (frozen 1,262,410; head 1,263,741), 5% on a rewritten function.

Settlement (the round gate's runs; the head's figures from its own gate `W/rounds/nx8`, same verifier ELF):

| Case | Head | Round 2f | Change |
|---|---|---|---|
| heaviest: withdrawal, 255 leaves, page full, marker prefunded 1 lamport | 1,263,741 | 1,264,849 | +1,108 (+0.088% of the case; +0.193% against the frozen 1,262,410) |
| withdrawal worst-case runs, every variant | | | +1,106 to +1,128 |
| transfer worst-case runs | | | +973 to +985 |
| recorded transfer, one transaction | 1,232,910 | 1,233,895 | +985 |
| recorded withdrawal, one transaction | 1,240,964 | 1,242,082 | +1,118 |
| the Pool's own part (transaction less the verifier call), 47,069 to 74,235 on the head | | | +1.49% to +2.09% |

Initialize, deposit and checkpoint (LiteSVM, F2's tool and settings, `results/litesvm/litesvm-head-1/compare.tsv`; the
round gate does not run these handlers):

| Handler (case) | Head | Round 2f | Change |
|---|---|---|---|
| initialize, recorded Aspis (creates master, 8 lanes, vault) | 97,596 | 102,351 | +4,755 (+4.87%) |
| initialize, recorded PIN2 | 105,096 | 109,851 | +4,755 (+4.52%) |
| initialize, everything precreated (no call) | 62,617 | 65,001 | +2,384 (+3.81%) |
| initialize, master prefunded 1 lamport / lane 2 prefunded with rent | 100,696 / 99,085 | 105,438 / 103,827 | +4,742 (+4.71% / +4.79%) |
| initialize, mixed (some accounts precreated) | 84,071 | 87,668 | +3,597 (+4.28%) |
| initialize errors: lane 5 below rent / payer short / vault not initialized | 93,962 / 56,628 / 13,478 | 98,542 / 58,463 / 13,530 | +4,580 (+4.87%) / +1,835 (+3.24%) / +52 |
| deposit, recorded (genesis page created) | 930,434 / 927,429 | 930,915 / 927,910 | +481 (+0.05%) |
| deposit, page prefunded / precreated | 933,566 / 927,830 | 934,034 / 928,078 | +468 / +248 |
| checkpoint, recorded (created) | 1,003,213 | 1,003,566 | +353 (+0.04%) |
| checkpoint, prefunded / precreated | 1,006,312 / 1,000,348 | 1,006,652 / 1,000,475 | +340 / +127 |

All 24 cases are listed in `compare.tsv`; the deltas above are computed from it. No limit is exceeded. The initialize
handler is the closest: +4.872% on the recorded Aspis initialize (+6.0% against the frozen Pool's 96,548) and +4.874%
on the lane-5-below-rent error case, the largest relative change of any case run. With every account precreated (no
call) the increase is +2,384, the cost of reading the values before the first call; the rest comes with the creations
(boundary copies and threaded values). An earlier dev build of the round measured +5.04% (102,511); the committed
form reads the existing accounts' zero test and data length instead of copying their data, and inlines the runtime
instance's boundary methods (`R2F-pooldev-3`, ELF 827e5020, the same as the commit's build). Initialize runs once per
pool; it is not a payment path.

## 6. For lane F2

The round's emission: `W/r2f/x7/runs/r2f-17ac974ab2e/pool/aeneas/raw/AspisX2` (raw, unedited; hashes in section 5),
LLBC `W/r2f/x7/runs/r2f-17ac974ab2e/pool/charon/out.llbc`, native objects `.../pool/native`. Its external template has
three new axioms that F2's package must realise: `account_write.invoke_copy_v1`, `invoke_copy_two_v1`,
`invoke_signed_copy_two_v1` (signatures in `FunsExternal_Template.lean`; the call as F2's `invoke`, then the copies of
the post-call state of the account with the given element's key). The production runtime instance calls them from
`processor.SolanaPoolCpiRuntimeV1.Insts...invoke_copy_v1` etc. F2's fixtures and the round's LiteSVM specs
(`host/r2f_fixtures.py`, section 3) can be reused.

## 7. Not done, open, and for the lead

- Classification of the CPI read boundaries (the fourth form of PIN-RULES section 5) and their trust rows go to the
  owner; no row was added to any trust map. Gate (ix)'s rule C/D row check against the Pool's trust map was not run
  as part of this round: the three new externals have no row yet and would be listed.
- The second form (V, values read before the first call) is this lane's reading of the brief's "values read directly
  in translated code, which is not stale". Literally, the sites it covers are of the stop condition's kind (not "one
  call followed by copies of accounts passed to that call"): the lane reads in initialize after the master's creation
  (F2's second row), the settlement's verifier dispatch after the marker's creation, and the round 2d data lengths. No
  check, error, position or write changed for them; the lead should confirm the reading or say otherwise.
- The Pool ELF grows from 321,240 bytes (head) to 355,784 (+34,544, +10.8%; frozen 340,320): more program-account rent
  and upload at the next deployment.
- F2's fidelity rerun on this emission is F2's; the three new externals need realisations in its package (section 6).
- The client (prover) emission was not touched: the Pool's code is not in its scope.
- No devnet run.

Target not yet established.
