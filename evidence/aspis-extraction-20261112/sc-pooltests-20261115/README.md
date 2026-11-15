# Pool differential tests against the frozen Pool (Stream C, 2026-11-15)

Tests on listed inputs. Nothing here is a proof of equivalence.

Code: branch `streamc/pooltests-20261115` (not merged), commits f10197c5c6b, 1e6acfe7a76, af4773c0b61 on base
43f80fd9d67 (round 2f, final). One new file `programs/aspis-pool/src/differential_pool_tests.rs` and one line at the end
of `lib.rs` (`#[cfg(test)] mod differential_pool_tests;`). Frozen reference: 3d700effcab. Round 2g rebase: see the
section appended after it.

## Method, and why whole handlers

The brief asked for kept frozen copies of helper functions. The head helpers (`withdrawal_vault_authority_v1`,
`write_deposit_accounts_v1`, `write_root_page_v1`, `write_terminal_accounts_v1`, the checkpoint tail and so on) are private
to `vault.rs` / `pair_forest.rs`. A test module declared at the crate root cannot call them, and the brief ruled out
making anything `pub` or touching other files. So each test calls the handler (or the `pub(crate)` planner) that composes
the helpers and compares it with the WHOLE frozen function, as the brief says for functions the head split.

The frozen side is `mod frozen` inside the test file: the text of `processor.rs`, `vault.rs`, `history.rs`,
`nullifier.rs`, `deposit_transport.rs`, `pair_forest_dispatch.rs` and `pair_forest.rs` at 3d700effcab, each cut at its first
top-level `#[cfg(test)]` (with the doc comments directly above it), with `crate::<mirrored module>` paths rewritten to
`super::<module>` (`use crate::{..}` groups split in two), and the `entrypoint!` line of `processor.rs` removed (a second
program entrypoint would clash). No other frozen line is edited. `gen.py` regenerates this section from the commit;
`gen-check-output.txt` is the output of its `--check` at the branch head. `tests_body.rs` is its input.

Inside the mirror the following are the HEAD's, not frozen: `error` (PoolV1ProgramError; the frozen change is a refactor
of `From` only), `registry` (`stored_bump_address_matches` is unchanged; the frozen registry authentication differs from
the head's by structural rewrites and is NOT under test), the unchanged modules (`deposit`, `empty_roots`, `instruction`,
`pair_dispatch`, `pair_state`, `state`, `verifier_dispatch`) and the statement and core crates (both sides run against the
same `aspis-statement`, which changed between the commits; its own differential tests are X8's). The verifier dispatch is
not under test: settlement uses a closure verifier returning a constructed, consistent result (frozen
`pair_forest_dispatch` is mirrored only so the frozen handler compiles).

Compared per run: returned value or error code; a panic (compared by label only); key, owner, lamports, complete data and
the three flags of every account afterwards; every CPI made (program, metas, infos, data, signed or not, in order); for
settlement also the return data set. The CPI runtime is a model of the System and SPL Token instructions the Pool sends
(the existing `MockCpi` plus TransferChecked), with a failing call injectable. Panics are caught with a hook that is
quiet only on the running thread; tests are serialised by a static Mutex (poisoning ignored) because the Rent sysvar stub
is process-wide. Cases are built lazily, one at a time.

## Frozen lines (3d700effcab) and head lines (43f80fd9d67)

| test | head (`programs/aspis-pool/src`) | frozen, whole function |
|---|---|---|
| withdrawal | vault.rs:437 `plan_legacy_withdrawal_transfer_from_identity_v1`, helpers `withdrawal_vault_authority_v1` 550, `withdrawal_vault_address_ok_v1` 598, `withdrawal_plan_from_checked_values_v1` 620 | vault.rs:387-533 |
| initialize | pair_forest.rs:2901 (`write_initialize_accounts_v1` 3335, `initialize_writes_fit_v1` 3434) | pair_forest.rs:1994-2124 |
| deposit | pair_forest.rs:1159 (`write_deposit_accounts_v1` 1321, `deposit_page_write_v1` 1364, `write_root_page_v1` 1461) | pair_forest.rs:988-1196 |
| checkpoint | pair_forest.rs:3510 (`write_checkpoint_accounts_v1` 3609) | pair_forest.rs:2130-2188 |
| settlement | pair_forest.rs:2165 adapter over `..._with_host_v1` 2284 (`write_terminal_accounts_v1` 2545, `terminal_page_write_v1` 2612, `plan_terminal_withdrawal_v1` 2649) | pair_forest.rs:1615-1821 |

The write stages and `plan_terminal_withdrawal_v1` have no frozen function of their own; their frozen counterparts are the
handler tails (deposit 1165-1195, settlement 1780-1820, checkpoint 2183-2187, initialize 2112-2123: mutable borrows first,
then the copies). They are tested only through the handlers.

## Case counts (asserted in the code)

| test | cases | accepted runs |
|---|---|---|
| withdrawal | 17,880 (13,680 single-mutation sweep, 4,000 random compositions, 200 unmutated) | 4,937 |
| initialize | 13,200 (6,000 random, 4,200 held-borrow sweep, 3,000 CPI-failure sweep) | 1,019 |
| deposit | 12,200 (7,000 random, 2,320 held-borrow, 1,080 CPI-failure, 1,800 page length/content) | genesis 986, same page 1,827, rollover 1,003 |
| checkpoint | 8,720 (6,000 random, 1,920 held-borrow, 400 CPI-failure, 400 length) | 2,550 |
| settlement | 15,120 (8,000 random, 2,080 held-borrow, 1,800 CPI-failure, 3,240 page/marker length and content) | transfer genesis 516 / same 1,535 / rollover 565; withdrawal genesis 485 / same 940 / rollover 407 |

Edge lengths 0, 1, exact-1, exact, exact+1; page lengths 8,255 / 8,256 / 8,257 on the fresh page, the current page on
rollover and the same page; non-zero fresh pages; wrong owners; replayed (occupied) marker; each test asserts that named
rejection codes were exercised. Fixed seeds, so reruns repeat.

## Results (host, release, deployed features r1-split-checkpoint, pair-forest-source-invariant-audit, pair-forest-source-result-invariant-audit; rustc 1.94.1; source head af4773c0b61)

Run `SC-PT-tests-1` through `fv_slot.sh` (cap 8 GiB, MemoryHigh 6 GiB, swap 0), exit 0, wall 5:56, cgroup peak
1,452,544,000 bytes, maximum RSS 643,300 kB. Steps (`runs/SC-PT-tests-1/steps.txt` on the host):

| overflow checks | build | 5 new tests, one thread | whole aspis-pool lib suite, default parallelism |
|---|---|---|---|
| OFF (release default) | exit 0, 122 s | 5 passed, 20 s | 107 passed, 0 failed, 27 s |
| ON (`-C overflow-checks=on`) | exit 0, 144 s | 5 passed, 22 s | 107 passed, 0 failed, 20 s |

Existing tests: 102 before, 107 with the five new ones, all passing at default parallelism, so no interference seen.

ELF: run `SC-PT-elf-1` (cargo-build-sbf 3.1.13, the deployed recipe, `-j 4`, `--locked`, offline), exit 0, wall 1:45,
cgroup peak 1,154,146,304 bytes, maximum RSS 567,352 kB. `aspis_pool.so` sha256
`5527d9504aac3b415131f1a326067f148a9af357a11054baa58e8d939b7c8c9d`, byte-identical to the 43f80fd9d67 Pool ELF
(`r2f/out/r2f-43f80fd9d67-pool-1`). Target dirs deleted after use.

## Findings (head differs from frozen on listed inputs)

### Classification

All five are non-equivalences in a state the deployed program cannot reach, the same class as round 2b's heap-exhaustion
error code. Reasons:

- each differing input needs a data borrow held on an account across the handler call (the test holds one with
  `try_borrow_data` / `try_borrow_mut_data` on the fixture before the call);
- the entrypoint gives each handler freshly deserialized accounts with no outstanding borrow, and the Pool holds no borrow
  across a call (every borrow is taken and dropped inside one expression or one write);
- duplicate accounts, the only way two `AccountInfo` values could share one borrow, are rejected before any write stage
  (table below: the rejection precedes the first mutable borrow in every handler, in both texts);
- a failed instruction's writes are discarded by the runtime, so in S1, D1, C1 and I1 only the error code (and the
  CPI/write work done before it) differs, never a committed state.

No differing input was found without a held borrow.

### W1 (separate: panic versus InvalidVaultAuthority; from the 2c move of `data_is_empty()`)

Withdrawal plan, 21 cases of 17,880. With a mutable data borrow held on the vault authority, the head panics where the
frozen function returns InvalidVaultAuthority. The head reads `data_is_empty()` before the helper's checks (its comment
says the read cannot fail); the frozen `||` chain read it last, after an earlier disjunct had already failed.
Reproducer: valid withdrawal fixture, authority key changed (or any earlier authority check failing), mutable borrow held
on account 3 (`withdrawal` test, `borrow_mut == Some(3)`; first case: `hints = Some(254, 253)`, `amount = 380276`). With all
checks passing both sides panic alike.

### S1, D1, C1, I1: borrow ordering (only the error code and work-before-error differ)

Frozen takes all mutable data borrows before its token CPI and first write, so a held borrow gives AccountBorrowFailed with
no side effect. The head takes each borrow inside the write boundary, so before the failing borrow it may have made the
token CPI (deposit, withdrawal settlement) or written earlier accounts (initialize, checkpoint, settlement), and may
return a later error (for example an injected CPI failure) instead of AccountBorrowFailed. The frozen calls are a prefix
of the head's and only data bytes differ.

| finding | handler | cases differing | deterministic reproducer (unmutated base, one shared borrow held) |
|---|---|---|---|
| S1 | settlement | 99 of 15,120 | transfer, same page, borrow on account 3 |
| D1 | deposit | 167 of 12,200 | genesis, k = 0, borrow on account 1 (lane) |
| C1 | checkpoint | 71 of 8,720 | borrow on account 0 (master) |
| I1 | initialize | 36 of 13,200 | borrow on account 6 (vault slot; lane accounts also differ) |

### Duplicate-account rejection precedes the first mutable borrow (head 43f80fd9d67 and frozen 3d700effcab)

| handler | head: duplicate rejection | head: first mutable borrow | frozen: duplicate rejection | frozen: first mutable borrow |
|---|---|---|---|---|
| initialize | pair_forest.rs:2909 `require_unique_accounts` | 3346 `write_account_data_v1` (borrow at account_write.rs:21) | pair_forest.rs:2002 | 2114 `master.try_borrow_mut_data()` |
| deposit | 1268 (`plan_deposit_transfer_v1`) | 1346 (borrow at account_write.rs:21) | 1081 | 1168 `lane_account.try_borrow_mut_data()` |
| checkpoint | 3519 (and `require_alias_free` 906 in the planner) | 3628 (borrow at account_write.rs:21) | 2139 (`require_alias_free` 757) | 2183 `master.try_borrow_mut_data()` |
| settlement | 1791 (`plan_pair_forest_spend_layout_v1` 1692, before the marker CPI and the write stage) | 2585 (borrow at account_write.rs:21) | 1307 (`plan_pair_forest_spend_layout_v1` 1218, called at 1673) | 1780 `lane_account.try_borrow_mut_data()` |

Every handler passes: the rejection comes first in both texts, so with a duplicate account the frozen up-front borrows and
the head's short-lived borrows are never reached (both return InvalidArgument at the rejection). The withdrawal plan takes
no mutable borrow in either text (`vault.rs` head and frozen: shared `try_borrow_data` only; the one `try_borrow_mut_data`
in head `vault.rs:770` is the `cfg(test)` helper `write_token_amount_for_test`). Differential evidence: the tests
include duplicated accounts (the mutation that appends a copy of an account, and swaps), all agreeing.

### gen.py check

`gen-check-output.txt`: `gen.py <repo> programs/aspis-pool/src/differential_pool_tests.rs --check` at the branch head
af4773c0b610dff257fc1e760a48507442b2eb97 prints `ok: regenerated file identical`.

No differing input was found for: rejection paths (every one named was exercised and agreed), edge lengths, page lengths
8,255 and 8,256, non-zero fresh pages, wrong owners, rollover, replayed markers, CPI failure at any call, or the random
mutations, with overflow checks on and off.

## Limits

Native tests with a CPI model: heap and stack behaviour on SBF, the real CPI account refresh, and LiteSVM are not covered.
Registry authentication and verifier dispatch are not compared. Both sides use the head's statement crate.

## Round 2g re-run (rebased onto aspis-next 80a44547ef4)

Branch `streamc/pooltests-20261115` rebased (no conflict) onto 80a44547ef4: head 5833e9fb228 (three rebased commits plus one).
The only change to the test file is a new deposit pass (5): because round 2g's deposit skips the second stored-root
validation, every byte of the lane image is flipped with two bit patterns, and the lane's stored root is replaced by another
canonical digest, with and without the page's retained root changed to match, in genesis, same-page (k = 1, 50, 254) and
rollover shapes: 5 x (768 x 2 + 2) = 7,690 cases. The deposit test now has 19,890 cases. **No deposit case differs from
frozen** beyond the D1 held-borrow class: no frozen/head disagreement on a lane whose stored root disagrees with its
frontier. `tests_body.rs`, `gen.py` and `gen-check-output.txt` in this directory are refreshed to 5833e9fb228
(`--check`: ok, regenerated file identical; the frozen mirror is unchanged, it comes from 3d700effcab).

Run `SC-PT-tests-2` (same recipe, `fv_slot.sh`, cap 8 GiB, swap 0), exit 0, wall 7:56, cgroup peak 1,441,280,000 bytes,
maximum RSS 577,428 kB:

| overflow checks | build | 5 new tests, one thread | whole aspis-pool lib suite, default parallelism |
|---|---|---|---|
| OFF | exit 0, 115 s | 5 passed, 21 s | 110 passed, 0 failed, 32 s |
| ON | exit 0, 179 s | 5 passed, 76 s | 110 passed, 0 failed, 52 s |

Finding case counts unchanged: W1 21, S1 99, D1 167, C1 71, I1 36; classification and the duplicate-rejection table above
apply to the 2g head as the findings are unchanged (the 2g head line numbers in the table were not re-derived).

ELF: run `SC-PT-elf-2`, exit 0, wall 2:02, cgroup peak 1,040,367,616 bytes, maximum RSS 642,764 kB. `aspis_pool.so`
sha256 `3c530d3445d779392b0871acbe47c4f0bb86cd7d44172122f29971ea4e2b28b0`, byte-identical to lane F3's build of
80a44547ef4's Pool (`f3/r2g/x7c/runs/r2g-80a44547ef4/sbf/pool`, same hash in `f3/out/R2G-f2-pool`).
