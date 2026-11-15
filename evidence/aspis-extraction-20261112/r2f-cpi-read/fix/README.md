# Lane R2F, fix of round 2f: reads after a cross-program call stay where the frozen code has them unless the call refreshed them

Status: target not yet established. This is a tool record. Nothing in it is a proof; a passing gate or test is a
check of the property it names on the inputs it ran, and a translated function is not a verified function.

Source branch `aspis/r2f-cpi-read-20261114`: round 2f `17ac974ab2e` (kept, superseded), then the fix `093bd37aef4` and
three commits that change only the emission's shape, `304f292cb4d`, `fda1d4e36a8` and `43f80fd9d67`, on `aspis-next`
`cfcb11d3f2a`. The commit this record is about is **43f80fd9d674de13ff952d2b94e1be9dc2096c40**. aspis-next is not
moved. Host directory `W/r2f` (`W` = `~/project-offloads/future-version-20261111`); every host job ran in one
`fv_slot.sh` scope without swap: MemoryMax 8G (MemoryHigh 6G) up to chain E (304f292cb4d), and in chains F
(fda1d4e36a8) and G (43f80fd9d67) under the lead's lowered caps, `FV_CAP_G` 4 for builds and tests, 6 for the round
gate and the X7 emission, 2 for the LiteSVM and sequence runs (each receipt's `limits.txt`; section 9). The record of
17ac974ab2e (`../README.md`) stands as a record of that commit; its design is replaced here (section 1).

## Summary

- Design (the lead's direction after Stream C's review of 17ac974ab2e): a read after a cross-program call stays
  where the frozen code has it unless a call before it can have refreshed it (RuntimeCpi clause: (i) the account is
  not passed, (ii) it is passed read-only, (iii) the field is key, is_signer, is_writable or executable). The owner,
  lamports or data of an account that a call passed writable come from that call's CPI read boundary (form C). No read
  is moved before a call, no payer data is copied, no data is copied before the check that guards it.
- Five boundaries (section 3): the three of 17ac974ab2e, `invoke_signed_copy_v1` (checkpoint, page and marker
  creations) and `invoke_signed_copy_owner_and_account_v1` (initialize: the payer's owner alone and the created
  account). Externals: the head's 69 and these five.
- Stream C's R1 and R2 are gone: on LiteSVM the six oversized or foreign registry slots return the frozen registry
  errors and the three data-carrying payers are accepted, as on the frozen Pool; 17ac974ab2e aborts in all nine. All
  47 LiteSVM cases are identical to the frozen Pool's (section 8); the 258-step sequence (256 deposits into one lane)
  equals the frozen Pool's at every step.
- The final emission passes every driver gate (section 9a), including the three F3 found failing on 093bd37aef4:
  (v) in its sequence form (the inline branches moved into stage helpers, 304f292cb4d to 43f80fd9d67), (vi) with
  the owner element in the grammar, and (viii') account-sensitive: 190 reads after a call, each with its reason
  printed, none without one; it fires on the head at all eight of F2's sites and on the planted P1 and P2 only.
- Round gate PASSED (section 9b); heaviest case 1,264,000 (+259 on the head, +0.020%; +0.126% against the frozen
  1,262,410); the Pool's own part +0.19% to +0.47%. Initialize +2,314 (+2.37%), deposits +137 to +243.
- Heap (section 7): largest high-water mark initialize's, 23,983 of 32,768 bytes; settlements below the frozen
  Pool's. The deployed ELF is unchanged by the default-off measurement feature (blank-line build identical). No new
  SBF stack-frame warning.
- Error order per handler (section 5): unchanged; every check is the frozen check at the frozen position, on the
  account or on the copy the last call returned.
- Not done (section 11): trust rows and the classification of the boundaries (the owner's); other lanes need the
  lane's gate scripts to pass (vi) and (viii').

## 1. Stream C's findings on 17ac974ab2e and the fix

Stream C's review of 17ac974ab2e (`../../sc-r2freview-20261115/REVIEW.md`) found two outcome changes:

- R1 (reject to reject, error value). `read_terminal_dispatch_views_v1` copied the full data of both verifier-registry
  slots (`try_borrow_data`, `to_vec`) before the marker creation and before any owner or key check of those accounts.
  The slots are the caller's at that point and the Pool's heap is the entrypoint's 32 KiB bump allocator, which never
  frees: an oversized account there aborts on allocation, where the frozen program returns the registry error.
- R2 (accept to reject). The creation boundaries of the marker and of the checkpoint copied the payer's full data and
  discarded it: a System-owned signer payer holding more data than the free heap, with the marker or checkpoint
  prefunded, is accepted by the frozen program and aborted by 17ac974ab2e.

Both come from the design of 17ac974ab2e: every read after a call either came from a boundary copy or was moved before
the handler's first call. The fix (the lead's direction) leaves a read after a call where the frozen code has it when
the call cannot have changed it, and takes from a boundary copy only what a call refreshed:

- The runtime fact (the soundness lead's RuntimeCpi clause): when a cross-program call returns, the runtime writes the
  lamports, owner, data length and data of every account that the call's instruction passes writable and that is not
  executable back into the caller's account memory, and changes nothing else. A read after the call therefore equals
  the runtime's value when, for every call before it: (i) the account is not passed to the call; (ii) it is passed
  read-only (or is executable); or (iii) the field is key, is_signer, is_writable or executable.
- A read of the owner, lamports or data of an account that an earlier call passed writable comes from that call's CPI
  read boundary (form C); every other read is a direct read at its frozen position. No read is moved before a call
  (the gate below finds no moved read in the fix).
- The boundaries copy only what the caller reads afterwards: no payer data is ever copied, no data is copied before
  the check that guards its account, and the vault creation in initialize copies nothing.
- The settlement's verifier dispatch, the registry and the history readers are the head's again (their reads after
  the marker creation are of accounts the creation does not pass writable: reasons (i) and (ii)).

Production changes against the head (`git diff cfcb11d3f2a 43f80fd9d67 -- programs/aspis-pool`, tests included: 8
files, 3,325 insertions, 258 deletions; registry.rs, pair_forest_dispatch.rs unchanged):

| File | Change |
|---|---|
| account_write.rs | five CPI read boundaries (form C): `invoke_copy_v1`, `invoke_copy_two_v1`, `invoke_signed_copy_two_v1` (text unchanged from 17ac974ab2e), `invoke_signed_copy_v1` (one account), `invoke_signed_copy_owner_and_account_v1` (the owner of one element only, and one full copy); the comment at 30-33 corrected (no live borrow at any call site at the deployed features; `pair_processor`, compiled but reached only with the undeployed `pair-afterstate-evidence` feature, holds three data borrows across its call) |
| processor.rs | the runtime trait's five copy methods and their delegation; `require_payer_owner_and_system_program_v1` (the frozen payer check with the payer's owner as a value); the creation split into `fresh_account_creation_amounts_v1` (checks and amounts before the first call, frozen order and errors) and four call sequences that differ only in their last call: `create_or_allocate_pda_v1` (no copy; the vault), `create_or_allocate_pda_copy_v1` (the created account; checkpoint, deposit pages), `create_or_allocate_pda_copy_owner_and_account_v1` (the payer's owner and the created account; master and lanes in initialize, where the next creation re-checks the payer), `create_or_allocate_with_seed_copy_with_rent_v1` (the marker); `require_initialized_empty_vault_copy_v1` after `InitializeAccount3`; the marker re-check on the creation's copy when created; the heap measurement feature (section 7) |
| pair_forest.rs | initialize: the payer's owner threaded from creation to creation, the created accounts' copies returned (`InitializeCreatedV1`), the zeroed checks and the 2d lengths on a copy (created) or on the account (existing); checkpoint: `checkpoint_zeroed_data_len_v1`, `write_checkpoint_accounts_v1` (the handler's tail as a stage helper); deposit: the page's copy and length when created, the transfer's copies; settlement: the marker's length when created, the withdrawal's copies; `account_data_len_v1` (lengths for the 2d range checks through `try_borrow_data`: the frozen writes' borrow error instead of a panic on an outstanding mutable borrow, which no deployed handler holds); `created_or_account_data_len_v1` |
| nullifier.rs, history.rs, vault.rs | `recheck_pair_forest_nullifier_marker_copy_v1`; `require_program_account_owner_v1`; the two delta checks on the copies' data (as 17ac974ab2e) |
| pair_processor.rs | the legacy withdrawal's call through `invoke_signed_copy_two_v1` (compiles against the delta check; as 17ac974ab2e) |
| Cargo.toml | features `custom-heap`, `pool-heap-measure-audit` (default off) |

304f292cb4d, fda1d4e36a8 and 43f80fd9d67 change only the emission shape of 093bd37aef4. Aeneas emits the code after an
inline branch once per arm, and gate (v)'s read-before-write check (text order) then sees a length read after a write
of another arm. 093bd37aef4's driver run (`W/r2f/x7/runs/r2f-093bd37aef4/gates/v-writeorder-seq-pool.txt`) and lane
F3's run of round 2g on it (568e34ed9c3, `W/f3/r2g/x7/runs/r2g-568e34ed9c3-c2`) flagged the checkpoint handler and
`write_deposit_accounts_v1`. 304f292cb4d turned the branches on "created or existing" into stage helpers returning a
value (`checkpoint_zeroed_data_len_v1`, `write_checkpoint_accounts_v1`, `created_or_account_data_len_v1`); its driver
run (chain E) still flagged `write_deposit_accounts_v1`, whose match on the page mode stayed inline. fda1d4e36a8 moves
that match into `deposit_page_write_v1` (the page bytes and the error for a page that does not fit). Its driver run
(chain F, `W/r2f/x7/runs/r2f-fda1d4e36a8`) cleared gate (v)'s read-before-write part, but the sequence form (part (c))
then paired every page mode with every page-write variant: the engine resolves a helper's result only when the result
reaches a write's account or range, and the page account still came from a parameter. 43f80fd9d67 gives
`deposit_page_write_v1` the form of `terminal_page_write_v1`, which already passed for the settlement: it takes the
writable page index and returns it unchanged with the bytes and the error, and the write stage takes the page account
from that value (indexed after the helper instead of before; the helper reads no account and cannot fail, the index is
2 or 3 with the account count already checked). Values, reads, checks, order and errors are those of 093bd37aef4.

## 2. Every read after a call: the head and the fix

Gate (viii') account-sensitive (section 4) lists every read of an account field after a cross-program call, with
its reasons, for the head's emission (X7 `4dceeaab48e`, the head's sources) and for the fix's
(`results/driver/viii-r-pool.json`). `host/r2f_sites_table.py` joins the two by handler, account, field and reading
function (`results/driver/sites.tsv`, one row per key; it exits non-zero if the fix has a read without a reason or if
a stale head read has no boundary copy of that field in the fix). On the final emission: the head has 193 such
rows, 66 of them stale on some path (71 reads without a reason, F2's eight sites among them); the fix has 185 rows,
none stale, and every stale head row has a boundary copy of that field in that handler (the script's last line).

Where the head's reads were stale, the fix takes the value from a boundary's copy (call sites in section 3):

| Handler | The head's stale reads (no reason on some path) | Fix |
|---|---|---|
| initialize | the payer's owner in the payer re-check after an earlier creation; the vault's owner and data after InitializeAccount3; the owner, lamports and data of the master and the lanes in the zeroed checks after their creation, and their data for the write lengths | the payer's owner from the owner element of `invoke_signed_copy_owner_and_account_v1`; the vault from `invoke_copy_v1`; a created master or lane from the account element of `invoke_signed_copy_owner_and_account_v1` |
| checkpoint | the checkpoint's owner, lamports and data (zeroed check, write length) after its creation | `invoke_signed_copy_v1` |
| deposit | a created page's owner, lamports and data (zeroed check, write length); the source's and vault's token data in the delta check after the transfer | `invoke_signed_copy_v1`; `invoke_copy_two_v1` |
| settlement | the marker's owner, data and lamports (re-check after creation, write length); the vault's and destination's token data in the withdrawal delta | `invoke_signed_copy_v1`; `invoke_signed_copy_two_v1` |

The same function can still read the same field directly on other paths: the zeroed check of a master, lane, page or
checkpoint that already existed (no call has passed it), the lengths of a lane or a same-page page (passed to no
call). Those reads are in the fix's rows with reason (i). The fix has 190 reads after a call, each with a reason:
(i) not passed 92; (ii) passed read-only 2 (in the settlement: the master's owner in the verifier dispatch plan, after
the marker creation that passes the master read-only as its base; the lane's data length for the write stage, after
the verifier call that passes the lane read-only); (iii) a key or flag 96. By handler: initialize 109, checkpoint 3,
deposit 7, settlement 71. No value is read before a call and used after it.

## 3. The boundaries and their call sites (for the trust rows)

Every call site of the five boundaries in the four handlers, with the accounts the call's instruction passes and the
accounts whose copies the boundary returns, as gate (viii') account-sensitive lists them on the final emission
(`results/driver/viii-r-pool.txt`, "cross-program call sites"; roles from the handlers' account layouts). Indices are
positions in the handler's account list; where a handler has two layouts both are given (deposit: genesis page or
rollover; settlement: without or with a fresh next page). A copy holds the account's owner, lamports and complete data
after the call; "owner of" is the owner field alone.

| Handler | Call site (function) | Boundary | Instruction | Accounts passed (w writable, r read-only) | Copies returned |
|---|---|---|---|---|---|
| initialize | processor.rs:754 (`create_or_allocate_pda_copy_owner_and_account_v1`) | `invoke_signed_copy_owner_and_account_v1` | System create_account (account without lamports) | payer [12] w; the master [0] or lane [1..8] being created w | owner of the payer [12]; the created account |
| initialize | processor.rs:780 (same function) | `invoke_signed_copy_owner_and_account_v1` | System assign, signed (prefunded account: after the transfer and the allocate) | the account being created w | owner of the payer [12]; the created account |
| initialize | processor.rs:1015 (`initialize_vault_account`) | `invoke_copy_v1` | SPL Token InitializeAccount3 | vault [10] w, mint [9] r | vault [10] |
| checkpoint | processor.rs:689 (`create_or_allocate_pda_copy_v1`) | `invoke_signed_copy_v1` | System create_account | payer [10] w, checkpoint [9] w | checkpoint [9] |
| checkpoint | processor.rs:714 (same function) | `invoke_signed_copy_v1` | System assign, signed (prefunded) | checkpoint [9] w | checkpoint [9] |
| deposit | processor.rs:689 (`create_or_allocate_pda_copy_v1`) | `invoke_signed_copy_v1` | System create_account | genesis: page [2] w, payer [8] w; rollover: next page [3] w, payer [9] w | the page being created |
| deposit | processor.rs:714 (same function) | `invoke_signed_copy_v1` | System assign, signed (prefunded) | the page being created w | that page |
| deposit | pair_forest.rs:1299 (`settle_deposit_transfer_v1`) | `invoke_copy_two_v1` | SPL Token TransferChecked | genesis or same page: mint [3] r, source [4] w, authority [5] r, vault [6] w; rollover: [4] r, [5] w, [6] r, [7] w | source and vault ([4, 6] or [5, 7]) |
| settlement | processor.rs:826 (`create_or_allocate_with_seed_copy_with_rent_v1`) | `invoke_signed_copy_v1` | System create_account_with_seed | base, the master [0] r; marker [4] w and payer [5] w, or (fresh next page) marker [5] w and payer [6] w | the marker |
| settlement | processor.rs:859 (same function) | `invoke_signed_copy_v1` | System assign_with_seed, signed (prefunded marker) | the master [0] r, the marker w | the marker |
| settlement, withdrawal | pair_forest.rs:2704 (`settle_terminal_withdrawal_v1`) | `invoke_signed_copy_two_v1` | SPL Token TransferChecked, signed | mint [11] r, vault [12] w, destination [13] w, vault authority [14] r; or each one later | vault and destination ([12, 13] or [13, 14]) |

Every boundary is form C (gate (vi): one `invoke` or `invoke_signed`, then by-value copies, no check, branch,
arithmetic or loop; the owner element reads the owner field of one element and copies one other).

No other call returns account state. The other calls are plain `invoke`/`invoke_signed`: the vault's creation in
initialize (create_account, or transfer, allocate and assign; after it the vault's owner, lamports and data are read
only from the InitializeAccount3 boundary's copy, its flags directly, reason (iii)), the transfer and allocate before
the assign in every prefunded creation, and the settlement's verifier call (`pair_forest_dispatch.rs`, every account
passed read-only).

## 4. Gate (viii') account-sensitive: reads after a call and moved reads, with reasons

The driver's gate (viii') is now `fv_emit_rac_reasons.py` (`host/fv_emit_rac_reasons.py`; called from the lane's
`fv_emit_gate_raw.sh`, `host/x7-lane-copy/`), run on the emission's LLBC from the four Pool handlers. It is a
path-sensitive abstract interpretation of the LLBC: it follows account identities (which entry of the handler's
account list each `AccountInfo` value is), keys, integers, enums, references and heap cells through calls, branches
and loops; at every cross-program call it takes the instruction's account metas (System instructions' metas parsed
from the pinned SDK source, `solana-system-interface-1.0.0/src/instruction.rs`; the Pool's own `Instruction` values
built field by field) and records which accounts are passed writable or read-only. Then:

- every read of an account field after a call must have a reason under the RuntimeCpi clause for every call before
  it: (i) the account is not passed, (ii) it is passed read-only, (iii) the field is key, is_signer, is_writable or
  executable. A read with no reason is a fidelity defect: the gate prints it as `FAIL` and fails;
- every value read from an account before a call and used after it (a moved read; a use is an operand of a
  comparison or arithmetic, a branch condition, an assertion, an argument of a comparing, converting or checked
  arithmetic library function, or an argument of a cross-program call or boundary; values carry their read's label
  through copies, aggregates and returns) must have the same reasons for the calls between its read and its use,
  otherwise `FAIL`;
- an account or account list it cannot resolve is reported as an analysis note and counted against the read;
- the copies a CPI read boundary returns are values, not reads; the gate lists every boundary call and the accounts
  each copies (section 3).

Every read and every moved read is printed with its handler, account, field, site, reasons (with the number of paths
on which each holds) and the calls before it, each marked not passed, passed read-only or passed writable.

The step runs three analyses (`results/driver/viii-raw-both.txt`; inputs hashed in `viii-r-inputs.sha256`), the
teeth first:

- the head's Pool emission (X7 `4dceeaab48e`, read only) must FAIL, with a row at each of F2's eight stale sites
  (checked by handler and reading function): FAIL, 213 reads after a call, 71 without a reason; all eight sites
  reported (vault check after InitializeAccount3 2 rows, the payer re-check 1, the initialize zeroed checks 27, the
  checkpoint's 3, the page's 6, the deposit delta 4, the marker re-check 10, the withdrawal delta 4)
  (`results/driver/teeth/viii-r-head.txt`);
- a planted copy of the fix (`host/r2f_rac_plant.py`: P1, the deposit page's lamports read before the page's
  creation and compared after it; P2, the checkpoint's lamports read directly after its creation), emitted to LLBC by
  `R2F-43f80fd9d67-racplant-1`, must FAIL at P1 and P2 and nowhere else: FAIL, P1 two rows (two uses of the
  planted value), P2 one row, no other row (`teeth/viii-r-plant.txt`). The first version of this check required
  exactly two rows and so failed on chain F's correct output; corrected before chain G (`host/x7-lane-copy/`);
- the fix (`results/driver/viii-r-pool.txt`, `.json`): **pass**, 190 reads after a call, 0 moved reads, 0 without a
  reason, no analysis note.

On the final run the driver's gates file (`results/driver/gates.txt`) reads: (i), (ii), (iii), (iii'), (iv), (iv'),
(iv-c), (v) both forms, (vi), (vii), (viii), (viii') account-sensitive with reasons, and (ix) for both programs:
pass.

The old account-insensitive text scan (X2d's check with every call counted as a write of every account) still runs
and prints its list as information: since the fix leaves non-stale reads where the frozen code has them, it lists
them all, which is what lane F3's driver run on round 2g reported as 85 read-after-call sites.

## 5. Error order, per handler

The fix changes the order of nothing: every read is at its frozen position, or replaced, at that position, by the
same field of the copy that the last call before it returned. Each check is the frozen check with those values. What
establishes this, per handler (the evidence is in sections 6, 8 and 9):

- Shared by the four handlers: the creation, payer and vault functions are compared with their frozen bodies
  (3d700effcab, verbatim) on the test runtime, with panics as outcomes: result, the calls (program, account metas,
  infos, data, signed or not, in order) and every account afterwards are equal on every input (section 6). The
  CPI's own errors keep their place: each creation makes the frozen calls in the frozen order with the same
  instructions; a boundary returns its call's error unchanged before it copies anything (form C, gate (vi)); the
  copy's own data borrow right after the call cannot fail (no borrow of an account is live at any call site at the
  deployed features, Stream C's borrow review), so the boundary adds no error point. A frozen check that borrowed the
  data after its owner and flag checks now finds the data in the copy: the only reordered step is a borrow that cannot
  fail.
- Initialize: the head's creation stage, zeroed checks and write lengths against the fix's, on the test runtime that
  refreshes only writable non-executable passed accounts, 1,500 cases (every account created, prefunded, precreated,
  malformed or rejected; the vault created or existing; the payer short of funds or holding data; a call failing at
  any point): outcome, calls and every account equal; LiteSVM (frozen against fix, outcome files byte-identical,
  error codes included) on the recorded initialize and every constructed initialize case; X2c's recorder.
- Checkpoint: the zeroed check on a copy against the frozen check on the account (every byte position of a page,
  lengths, funding, owner, flags); the write stage's two 2d errors asserted exactly, both orders, and the borrowed
  accounts; LiteSVM on the recorded checkpoint, the checkpoint after 256 deposits, prefunded, precreated, precreated
  below rent, and R2's prefunded checkpoint with a data-carrying payer; X2c's recorder.
- Deposit: the page's zeroed check on its copy (as above); the deposit delta against its frozen body, the frozen
  `exact_five_accounts` copied too; the write stage's 2d errors and borrowed accounts; LiteSVM on the recorded
  genesis and second deposits, a same-page deposit and the rollover deposit of F2's sequence, a prefunded and a
  precreated page, the empty-source rejection and R2's prefunded page with a data-carrying payer; X2c's recorder.
- Settlement: the marker re-check on its copy against the frozen classification; the withdrawal delta against its
  frozen body (frozen `exact_five_withdrawal_accounts` copied); the write stage's 2d errors and borrowed accounts; the
  verifier dispatch is the head's code at the head's position (no change); LiteSVM on the recorded transfer and
  withdrawal (accepted, with the verifier) and their recorded rejections, and on R1's six oversized or foreign
  registry slots (the frozen registry error expected) and R2's prefunded marker with a data-carrying payer; the round
  gate's replays, redirect step, mutants and worst-case runs.

## 6. Tests

`R2F-fix-test-6` (FV_CAP_G=4, exit 0, 0:35.87, 396,728 kB; the Pool's sources in `W/r2f/dev`, byte-identical to
43f80fd9d67's `programs/aspis-pool` (checked with `diff -r` against `W/r2f/src-43f80fd9d67`), deployed features,
release): 102 passed, 0 failed (88 before round 2f, 14 of this fix), the same compiler warnings as before;
`R2F-fix-test-4` and `R2F-fix-test-5` gave the same on 304f292cb4d and fda1d4e36a8; the round gate's Pool tests
(section 9) ran them again on the final tree. The 2f tests of 17ac974ab2e were rewritten for the fix; Stream C's
items (`REVIEW.md`, `tests.md`):

| Stream C item | Covered by |
|---|---|
| 1. MockCpi refreshes every passed account | `processor::x2f_test_support::MockCpi` now applies the runtime's rule: after a call only an account the instruction passes writable and that is not executable may have changed; any other change is undone and the call fails. All differentials and the stage differential run on it. LiteSVM is the authority (section 8). |
| 2. LiteSVM: accepted settlements, rollover deposit, R1 and R2 | section 8: recorded transfer and withdrawal (verifier in LiteSVM), F2's rollover and same-page deposits, R1's six cases, R2's three cases |
| 3. catch_unwind in the differentials | every differential compares `outcome(..)` (a panic is an outcome) |
| 4. real account sizes, spread assertions | sizes 0, 165, 192, 208, 384, 768, 8,256 (`REAL_SIZES`; the stage tests check the constants: lane 768, page 8,256, marker 208, checkpoint 192, master 384); each differential asserts that every expected outcome was reached (each error variant by value, the test runtime's call failure and funds error, acceptance) |
| 5. frozen `exact_five_*` | copied verbatim into `vault::x2f_delta_differential`; the frozen delta bodies call them |
| 6a. checkpoint 2d errors | `write_checkpoint_accounts_v1` (the handler's tail as a stage helper): `InvalidFreshAccount` (checkpoint short, also with the master short), `InvalidAccountType` (master short), exact |
| 6b. `verifier_selection_from_entry` v1/v2 Paused, Inactive, Retired | not applicable to the fix: registry.rs is the head's again (unchanged by this round) |
| 6c. a non-zero fresh page on the copy path | `page_zero_check_tests` now checks `require_program_owned_zeroed_copy_v1` against the frozen oracle at every byte position of an 8,256-byte page and of the master, lane and checkpoint sizes, lengths +-1, funding, owner, writable, executable |
| 6d. borrowed accounts in checkpoint and initialize | `x2f_write_stage_errors::{checkpoint,initialize}_write_stage_errors_and_borrowed_accounts` (and deposit, settlement): a shared borrow fails at the account's write with the earlier writes made; a mutable borrow of an account whose length is read from it fails where the length is read, before any write (the frozen writes' `AccountBorrowFailed`, no panic) |

The 14 tests: `processor::x2f_cpi_read_differential` (the three PDA creation variants against
`frozen_create_or_allocate_pda`, 220 cases x 7 sizes x 4 call-failure points x 3 variants; the seed creation, 300 x 7
x 4; the payer check with the owner as a value, 3,000; the vault check on a copy, 1,600; `initialize_vault_account`,
400 x 2 x 5), `nullifier::x2f_marker_classification_differential` (4,200 markers; the plan, the re-check, and the
re-check on a copy), `vault::x2f_delta_differential` (deposit, withdrawal; 2,000 each),
`pair_forest::x2f_write_stage_errors` (sizes, deposit, settlement, checkpoint, initialize),
`pair_forest::x2f_initialize_stage_differential` (1,500). The base test
`page_zero_check_tests::require_program_owned_zeroed_agrees_with_the_old_body` gained the copy path; X2d's initialize
write test passes the new `InitializeCreatedV1` (no account created) and is otherwise unchanged. Not added (Stream C:
for its test lane): the withdrawal plan helpers and the 2d write-stage old bodies.

## 7. Heap

The Pool runs on the entrypoint's bump allocator: 32,768 bytes, never freed. The measurement build (feature
`pool-heap-measure-audit`, off in every release build) installs the same allocator (the SDK's `BumpAllocator` on the
same region, as `entrypoint!` does) and logs, after `process_instruction` returns, the bytes it has handed out: for a
bump allocator that is the instruction's high-water mark, the entrypoint's account deserialization included. The
same patch (`host/r2f_heap_patch.py add`, the exact text of the fix's processor.rs, which is the same file in
093bd37aef4 and every later commit) was applied to the frozen tree and to 17ac974ab2e. Builds
(`R2F-fix-heapbuilds-1`, `R2F-43f80fd9d67-builds-1`, deployed feature list plus the feature): frozen
0f22760712d6..., 17ac974ab2e ba8c511246a9..., fix 92fa3df84b5993c816fadc70f8400afa32a957400b6853275836016a33bb2deb.

The deployed ELF does not depend on the measurement code: the fix's tree with that code replaced by as many blank
lines (`r2f_heap_patch.py blank`; line numbers are compiled into the ELF's panic locations) builds to the deployed
ELF byte for byte (`R2F-43f80fd9d67-builds-1`: both 5527d9504aac3b415131f1a326067f148a9af357a11054baa58e8d939b7c8c9d,
IDENTICAL; the same held for 304f292cb4d and fda1d4e36a8). (Removing the lines instead changes only
those locations: `R2F-fix-builds-1` on 093bd37aef4, differing bytes from offset 336,193 on.)

High-water mark in bytes (LiteSVM, the same specs as section 8, `results/litesvm/heap-43f80fd9d67.tsv`, identical to
`heap-304f292cb4d.tsv` and to fda1d4e36a8's; `abort` = the program failed before returning, `ProgramFailedToComplete`):

| Handler, path | Frozen | 17ac974ab2e | Fix |
|---|---|---|---|
| initialize, recorded (master, 8 lanes and the vault created) | 17,272 | 26,008 | 23,831 |
| initialize, master prefunded / lane 2 prefunded / mixed | 17,424 / 17,264 / 16,072 | 26,160 / 26,000 / 21,352 | 23,983 / 23,823 / 19,175 |
| initialize, everything precreated (no call) | 14,664 | 16,544 | 14,536 |
| deposit, genesis page created (recorded deposit-0, deposit-1) | 4,316 | 12,902 | 12,902 |
| deposit, page prefunded / precreated | 4,468 / 4,076 | 13,054 / 4,406 | 13,054 / 4,406 |
| deposit, same page (254 deposits of the sequence, each) | 3,836 | 4,166 | 4,166 |
| deposit, rollover (fresh page 1 created, at 255 leaves) | 4,436 | 13,022 | 13,022 |
| checkpoint, created (recorded) / after 256 deposits | 7,744 / 7,744 | 7,936 / 7,936 | 7,936 / 7,936 |
| checkpoint, prefunded / precreated | 7,896 / 7,504 | 8,088 / 7,504 | 8,088 / 7,504 |
| settlement, recorded transfer | 13,160 | 13,160 | 11,984 |
| settlement, recorded withdrawal | 14,058 | 14,388 | 13,212 |
| R2: transfer, payer with 40,000 bytes, marker prefunded | 13,464 | abort | 12,288 |
| R2: checkpoint / deposit, payer with 40,000 bytes, account prefunded | 7,736 / 4,308 | abort / abort | 7,928 / 12,894 |
| R1: registry or entry slot with 100,000 bytes (transfer / withdrawal) | 3,756 / 4,502 | abort / abort | 3,964 / 4,710 |

The fix's largest high-water mark is initialize's, 23,983 bytes (73% of the region). Its copies are those of the
master, the eight lanes and the vault (384 + 8 x 768 + 165 = 6,693 bytes and their vectors); the recorded initialize
uses 6,559 bytes more than the frozen Pool (the frozen code's other allocations differ from the head's, which was not
measured), 2,177 fewer than 17ac974ab2e. A created page costs a deposit its 8,256-byte copy (12,902 against 4,316).
The settlements stay below the frozen Pool's figure (the fix adds the marker's copy, 208 bytes, and the two
token-account copies, 2 x 165; the remaining difference is between the frozen code and the head's).

## 8. LiteSVM

`R2F-43f80fd9d67-litesvm-1` (`host/r2f_litesvm_fix.sh`, FV_CAP_G=2, exit 0, 0:06.83, 41,632 kB; the same runs on
304f292cb4d and fda1d4e36a8 gave a byte-identical `compare.tsv`, compute included): F2's replay tool
(`W/f2/bin/f2_pool_replay`, read only; LiteSVM 0.16.0; settlements run the frozen devnet verifier build
`W/out/frz-a-dev/artifacts/aspis_r1_cost_probe_program.so` and the recorded upload accounts) on 47 specs: F2's current
generator `f2_fixtures_r2f.py` (34: the recorded Aspis and PIN2 initialize, deposits and checkpoints, the recorded
transfer and withdrawal settlements and their recorded rejections, lane R2F's twelve constructed cases of 17ac974ab2e
and F2's two), lane R2F's nine counterexample cases (`host/r2f_fixtures_fix.py`), and four steps of F2's sequence
specs (the genesis deposit, a same-page deposit at 254 leaves, the rollover deposit at 255 leaves, the checkpoint after
256 deposits). Every outcome file (result, return data, every account's key, lamports, owner and complete data
afterwards, the Pool's calls, the runtime log) is compared with the frozen Pool's, apart from the first line and the
runtime's `consumed` lines (`results/litesvm/compare-43f80fd9d67.tsv`):

| ELF | identical to the frozen Pool |
|---|---|
| head 6302e355 | 47 of 47 |
| 17ac974ab2e 827e5020 | 38 of 47: the nine R1 and R2 cases differ (the program aborts, `ProgramFailedToComplete`, where the frozen Pool returns the registry error or accepts) |
| fix 43f80fd9d67 5527d950 | 47 of 47 |

The counterexamples (frozen and fix results; 17ac974ab2e aborts in all nine):

| Case | Change to the recorded transaction | Frozen and fix |
|---|---|---|
| r2f-fix-transfer-registry-oversized | registry slot 0 (account 7) holds 100,000 bytes | `Custom(1095966732)` (InvalidVerifierRegistry) |
| r2f-fix-transfer-registry-foreign | slot 0 owned by the upgradeable loader, 100,000 bytes | `Custom(1095966732)` |
| r2f-fix-transfer-entry-oversized | slot 1 (account 8) holds 100,000 bytes | `Custom(1095966733)` (InvalidVerifierEntry) |
| r2f-fix-transfer-entry-foreign | slot 1 owned by the upgradeable loader | `Custom(1095966733)` |
| r2f-fix-withdrawal-registry-oversized | withdrawal, slot 0 | `Custom(1095966732)` |
| r2f-fix-withdrawal-entry-oversized | withdrawal, slot 1 | `Custom(1095966733)` |
| r2f-fix-transfer-payer-data-marker-prefunded | the Pool's payer a separate System-owned signer with 40,000 bytes of data; the marker prefunded with its full rent | accepted |
| r2f-fix-checkpoint-payer-data-prefunded | as above, the checkpoint prefunded | accepted |
| r2f-fix-deposit0-payer-data-page-prefunded | as above, page 0 prefunded | accepted |

The same-page and rollover deposits of F2's sequence specs stop at 1,400,000 compute units on every ELF, the frozen
one included (lane F3's finding: a deposit into a lane that holds leaves costs more than 1,400,000 at the frozen and
head code; F2's replay tool caps the transaction at 1,400,000). The sequence tool runs them with LiteSVM's limit
raised: `R2F-304f292cb4d-seq-1` (F2's copy of F3's sequence tool, `W/f2/bin/f2_pool_seq_specs.r2f`, read only; it
printed its comparison, then exited 1 because the environment variable `ASPIS_SOURCE_REVISION` it writes into its JSON
was not set; the heap run below sets it):
initialize, 256 deposits into one lane (genesis page, 254 same-page deposits, the rollover at 255 leaves) and the
checkpoint, on the frozen, head, 17ac974ab2e and fix ELFs: 258 steps each, 0 failures; every step's touched
accounts (lamports, owner, data length, data hash) equal to the frozen Pool's for all three (`all_steps_equal`
true). The heap variant of the tool (`host/r2f_pool_seq_heap.rs`: one field per step, the heap line; built by
`host/r2f_tool_build.sh` in a copy of the fix's tree, `R2F-tool-build-1`) ran the same sequence on the same four ELFs
and the three heap builds: `R2F-43f80fd9d67-seqheap-1` (FV_CAP_G=2, exit 0, 0:07.16, 38,920 kB; source revision
43f80fd9d67 in its JSON) and, before it, the same on 304f292cb4d and fda1d4e36a8: every ELF 258 steps, 0 failures,
every step's touched accounts equal to the frozen Pool's (`results/sequence/seqheap-steps-43f80fd9d67.tsv`,
`...-304f292cb4d.tsv`; fda1d4e36a8's rows are identical to 43f80fd9d67's, and both differ from 304f292cb4d's only in
the fix's compute, +1 or +2 on the 255 deposits after the first).
Compute on that sequence: 255 of the 256 deposits exceed 1,400,000 on every ELF (frozen up to 2,020,865, head
1,759,212, 17ac974ab2e 1,759,695, fix 1,759,453, the rollover the most expensive). The fix against the head: initialize
+2,314, the genesis deposit +238, the 254 same-page deposits +137 each, the rollover +241, the checkpoint +135.

Compute (LiteSVM, the 47 specs, against the head's ELF; the frozen ELF is a different build of different code and is
listed in `compare-43f80fd9d67.tsv`): initialize +2,314 (+2.37%, the largest relative change of any case; 17ac974ab2e
+4,755), precreated initialize +624, deposits +238 to +243 (+0.026%), checkpoint +135, recorded transfer +133
(+0.011%), recorded withdrawal +270 (+0.022%). The round gate's worst cases are in section 9.

## 9. Host runs on 43f80fd9d67

Chain G (`host/r2f_chain_f.sh 43f80fd9d67 <commit>`, log `W/r2f/chain-g.log`) on the trees `W/r2f/src-43f80fd9d67`
(archive sha256 5a8ee558e47f..., files sha256 a93414a029d7..., 1,874 files), `-blank` (the measurement code replaced
by blank lines) and `-racplant` (P1 and P2, section 4), each made by `fv_frz_tree.sh` from `git archive` of the
commit. The same chain ran on fda1d4e36a8 (chain F, `W/r2f/chain-f.log`; its ELFs differ from the final ones): every
outcome and compute figure equal to the final commit's, and every driver gate the same, except gate (v)'s sequence
form (section 1) and the teeth check of gate (viii'), whose condition was corrected after that run (section 4).

Chain E (304f292cb4d, `W/r2f/chain-e.log`): its gate (viii') verdict is void. The lane replaced `fv_emit_gate_raw.sh`
on the host in place while that step was running, and bash read the rest of the running script from the changed file
(`viii-r-plant.txt` holds a shell error). The Pool and head analyses had started before and completed; the Pool's
(pass, 190 reads) is the same as the final run's. Since then the lane's scripts are replaced by rename, never in
place, so a running job keeps the file it started with. Chain E's other results (builds, LiteSVM, sequence,
recorder, round gate PASSED) are in `results/` under 304f292cb4d's name.

Every job's receipt is in `results/receipts.tsv` (cap, exit, wall, peak RSS, cgroup peak, swap, OOM events); none
was memory-killed and none used swap (MemorySwapMax 0). Non-zero exits there: the X7 emission jobs of chains E and F
(their gates failed, as above) and `R2F-304f292cb4d-seq-1` (section 8).

### 9a. X7 driver

`fv_emit_candidate.sh r2f/src-43f80fd9d67 r2f-43f80fd9d67` with the lane's scripts (`W/r2f/x7/bin`; copies and
diffs against the 17ac974ab2e snapshot in `host/x7-lane-copy/`), run directory `W/r2f/x7/runs/r2f-43f80fd9d67`:
emission `X7-r2f-43f80fd9d67-emit` (FV_CAP_G=6, exit 0, 40:09, cgroup peak 3,072,524,288 bytes), SBF build for the
stack comparison `X7-r2f-43f80fd9d67-sbf` (exit 0, 5:05); driver exit 0. Charon and Aeneas as pinned (tool hashes
checked, `results/driver/tools.tsv`); Pool LLBC f62345c2da76..., raw Lean `Funs.lean` af5a4a8635e1..., `Types.lean`
7c5dfb009565... (all in `results/driver/MANIFEST.json`); the four Lean files of each program compile natively with 0
errors; the verifier's emitted Lean is byte-identical to the head's (X7 `4dceeaab48e`).

| Gate | Result |
|---|---|
| (i) bodiless declarations, (ii) completeness | pass, both programs |
| (iii), (iii') reversed mutable iterators | pass |
| (iv), (iv') account write route and mutation calls; (iv-c) cross-program call route | pass |
| (v) read before write and write order, sequence form against the frozen reference (Pool) | **pass**: part (b) has only the two examined flags of the head (X2c's host instance, the exclusive dispatch); part (c) every handler's completing and error paths equal the frozen reference or a prefix of it (`results/driver/v-writeorder-seq-pool.txt`) |
| (vi) boundary grammar, form C with the owner element | **pass** (`vi-grammar-both.txt`; the planted negatives of the owner element rejected first) |
| (vii) target_os sites | pass |
| (viii) read after write; (viii') account-sensitive read after call with reasons | pass; **pass** (section 4) |
| (ix) dropped give-back (Y1, `--llbc`) | pass, both programs |

The old text form of gate (v) (reference outdated since round 2d) and the account-insensitive text scan of (viii')
still run and are written to `info/` and the gate log as information. Stack frames (`results/driver/stack-compare.tsv`,
the candidate's SBF build against the frozen build): Pool 28 of 28 functions with a frame warning the same, verifier
34 of 34 the same; no new function.

### 9b. Round gate

`R2F-43f80fd9d67-gate-1` (`fv_round_checks.sh r2f-43f80fd9d67`, FV_CAP_G=6: MemoryMax 6 GiB, MemoryHigh 4.5 GiB;
exit 0, 29:11, peak RSS 1,611,308 kB, cgroup peak 3,931,238,400 bytes): **status PASSED**
(`results/roundgate/steps.txt`, receipt in `results/roundgate/receipt-R2F-43f80fd9d67-gate-1/`). Round Pool ELF
5527d9504aac..., round verifier ELF 33d66a284240... (the measurement verifier the head's round used). The same gate on
fda1d4e36a8 (`R2F-fda1d4e36a8-gate-1`) and on 304f292cb4d (`R2F-304f292cb4d-gate-1`) also PASSED; fda1d4e36a8's
compute is identical to the final commit's in every case.

- unit 69, core 287 (2 ignored), statement 295, client-config 15, Pool 102 tests passed; integration 9 binaries ok;
- program tests: deployed 93 (25 failing, the same outcomes as the head's round `W/rounds/nx8`, file-identical
  `program-tests-deployed.outcomes`; 2 base tests absent, both on the intended-removals list), two-transaction 95, 0
  failing;
- recorded payments (`one_tx_replay`; non-zero exit by design for a Pool that is not the recorded one) and the
  `one_tx_redirect` step (exit 0 for the deployed, frozen and round Pools), as in the head's round;
- mutants: the observed run byte-identical to the frozen gate's (156,706 lines), the deployed run's verdicts
  identical, no non-zero mark;
- worst-case runs (seven specs, four variants each, `results/roundgate/worst-case-round-vs-head.tsv`): every
  post-state hash equal to the head's round, the proof hashes equal to the frozen gate's (`frz/c1/cmb3.json`), each run
  one unit below its limit fails (`ProgramFailedToComplete`) with nothing changed but the fee.

Compute (PIN-RULES section 4: 1% on the heaviest case, frozen 1,262,410, head 1,263,741; 5% on a rewritten function):

| Case | Head (`W/rounds/nx8`) | Fix | Change |
|---|---|---|---|
| heaviest: withdrawal, 255 leaves, page full, marker prefunded 1 lamport | 1,263,741 | 1,264,000 | +259 (+0.020% of the case; +0.126% against the frozen 1,262,410) |
| withdrawal worst-case runs, every variant | | | +255 to +271 |
| transfer worst-case runs | | | +120 to +134 |
| recorded transfer, one transaction | 1,232,910 | 1,233,043 | +133 |
| recorded withdrawal, one transaction | 1,240,964 | 1,241,234 | +270 |
| the Pool's own part (transaction less the verifier call), 47,069 to 74,235 on the head | | | +0.19% to +0.47% |

17ac974ab2e's round added +1,108 on the heaviest case and +1.49% to +2.09% on the Pool's own part; the fix reads less
and copies less.

### 9c. Builds, LiteSVM, sequence, recorder

- `R2F-43f80fd9d67-builds-1` (FV_CAP_G=4, exit 0, 5:30): the deployed Pool ELF 5527d9504aac...; the blank-line variant
  IDENTICAL; the heap build 92fa3df84b59.... SBF stack warnings: the build log names 28 functions, none of the Pool
  (`aspis_core` and two `core`/`alloc` generics); every one also appears in the head's build log
  (`W/receipts/NX8-builds`); the 304f292cb4d and fda1d4e36a8 builds name the same 28. The driver's per-function stack
  comparison against the frozen build is in 9a.
- LiteSVM and the sequence: section 8.
- X2c's recorder (`R2F-43f80fd9d67-dump-1`, the native tests on the final tree with the recording write
  boundary, against the frozen dump `W/x2c/dump-frz-c5`): 1,083 recorded calls in 12 tests (22 ok, 1,061 errors),
  every call identical (`results/recorder/compare-43f80fd9d67.txt`; the same as 304f292cb4d's and
  fda1d4e36a8's).

## 10. For the soundness lead and lane F2

- The emission of 43f80fd9d67: `W/r2f/x7/runs/r2f-43f80fd9d67/pool/aeneas/raw/AspisX2` (raw, unedited; hashes in
  `results/driver/MANIFEST.json`), LLBC `W/r2f/x7/runs/r2f-43f80fd9d67/pool/charon/out.llbc`, native objects
  `.../pool/native`; the verifier program's emission in `.../verifier` (its Lean byte-identical to the head's).
- The Pool's externals: `W/r2f/x7/runs/r2f-43f80fd9d67/pool/externals.tsv` (copy in `results/driver/`; for the
  soundness lead's Pool map). Against the head's 69: the five CPI read boundaries `account_write.invoke_copy_v1`,
  `invoke_copy_two_v1`, `invoke_signed_copy_v1`, `invoke_signed_copy_owner_and_account_v1`,
  `invoke_signed_copy_two_v1` (functions; one new type, `AccountCopyV1`, is translated, not external).
- Their contract, for the trust rows (proposed; the owner classifies): if the call fails, its error, nothing copied;
  otherwise each copy holds, of the account whose key is `account_infos[i].key`, the owner, lamports and complete data
  as the runtime holds them after the call (for the owner element, the owner alone). The call sites and the accounts
  each copies are in section 3.
- F2's fixtures and lane R2F's LiteSVM specs (`host/r2f_fixtures_fix.py`, section 8) can be reused; the R1 and R2
  cases are new. The test runtime of the native tests is no longer a model of the refresh rule's absence: it applies
  the rule, but LiteSVM remains the authority.

## 11. Not done, open

- The CPI read boundaries' classification (the fourth form of PIN-RULES section 5) and their trust rows are the
  owner's; no row was added to any trust map. Gate (ix)'s row check against the Pool's trust map was not run.
- The RuntimeCpi clause's (ii) also exempts an executable account passed writable; the gate does not use that
  exemption (a writable meta always counts as refreshed), so it is stricter than the clause there.
- Gate (viii') account-sensitive is a path-sensitive abstract interpretation with a bound (`--keep 64` distinct states
  per call history before states are joined); it reports any account or account list it cannot resolve as a note and
  counts it against the read (on the head and on the fix there is no such note; on 17ac974ab2e's settlement there is,
  `results/gate-local/NOTE.md`). Its result is a check of the emitted LLBC on the paths it explores, not a proof.
- Deposits into a lane that holds leaves cost more than 1,400,000 compute units at the frozen, head and fix code (lane
  F3's finding; round 2g addresses it); this fix does not change that (+137 on a same-page deposit, +241 at the
  rollover).
- The withdrawal plan helpers and the 2d write-stage old bodies (Stream C's open test items) are for Stream C's test
  lane.
- Other lanes' drivers pass gates (vi) and (viii') on this commit only with the lane's gate scripts
  (`W/r2f/x7/bin`, copies and diffs in `host/x7-lane-copy/`): the grammar's owner element, the two new boundaries in
  the Pool configuration, and the account-sensitive step. Lane F3's run of round 2g on 093bd37aef4 used scripts
  without them, hence its (vi) and (viii') failures.
- F2's fidelity rerun, F3's rebase of round 2g, Stream C's re-review and Y1's C2 rerun start from 43f80fd9d67 and the
  emission above. aspis-next is not moved by this lane. It moved (the lead, 15 November) from cfcb11d3f2a to
  2fb55442b62, Stream C's verifier differential tests: none of the 16 files it changes is one of the fix's 8
  (`git diff --name-only`), and `git merge-tree --write-tree 2fb55442b62 43f80fd9d67` merges without conflict (tree
  9b16039a4456...). The fix stays on cfcb11d3f2a; the lead merges it.
- No devnet run.

Target not yet established.
