# Round 2f fix, scope "tests": processor.rs split, the fix's tests, Cargo.toml

HEAD READ: 43f80fd9d674de13ff952d2b94e1be9dc2096c40 (origin/aspis/r2f-cpi-read-20261114; PROVISIONAL, one more commit may follow).
Compared against FROZEN 3d700effcab, PRE-ROUND cfcb11d3f2a, REJECTED 17ac974ab2e. Baseline: scratchpad/r2f/tests.md.
Wording: "a reading", "tests on listed inputs". Nothing here is a proof. I edited nothing in the repo and did not run the
tests; "102 passed" below is the commit message's claim, not my run.

Note on "+1,461": `git diff --stat cfcb11d3f2a 43f80fd9d67` gives processor.rs +1,461 (851 -> 2,214 lines). Against FROZEN
it is 683 -> 2,214 (+1,709 per the stat, which also contains earlier-round changes).
Working files (stripped copies, diffs): scratchpad/r2ffix/proc_head.rs, proc_pre.rs, proc_frozen.rs, head_onchain.rs,
pre_onchain.rs, strip.py, hunks.txt, tests_*.txt.

## (A) Findings, ranked

Ranking rule: first anything that can change an on-chain outcome at the deployed features. In this scope there is none:
the on-chain hunks of processor.rs are listed in B1 and are the handler lane's to read; Cargo.toml adds two default-off
features and changes nothing deployed (B3). What follows are test findings (what the tests cannot see).

T1 (high; F1 and F2 have no regression test that can fail the way they failed). The native tests run on the host
allocator. F1 and F2 were heap exhaustion on the 32 KiB bump heap, which cannot occur on the host. A host run of
17ac974ab2e's payer-data copy would have returned the same values as frozen. So no native test distinguishes the fix
from the rejected design on F1 or F2, whatever inputs it uses. The only artefact that could is the default-off feature
`pool-heap-measure-audit` (processor.rs:61-101, Cargo.toml +7), a measurement build; I found no test, driver case or
LiteSVM spec in the fix commits that feeds an oversized account through it. Later evidence on future-version (r2g-deposit
README, "Heap high-water mark") measures only recorded and constructed account lists and says in terms: "I did not run
deposits with oversized or extra accounts".

T2 (F1 has no test at any level). F1 is a large-data account in a registry slot. grep of every test region at head for
registry/entry accounts with data of 5+ digit length finds none. The 17ac974ab2e `x2f_authentication_*` and
`x2f_dispatch_plan_and_call_*` differentials were deleted by the fix (registry.rs, pair_forest_dispatch.rs, history.rs
are the pre-round files again: `git diff cfcb11d3f2a 43f80fd9d67 -- registry.rs pair_forest_dispatch.rs` is empty, history.rs
only adds `require_program_account_owner_v1`). What remains are the pre-round base tests: small accounts only, no frozen copy.
By code, F1 is closed only by the revert, not by a test.

T3 (F2 combination is not in the function-level differentials). `system_fixtures` (processor.rs:1862-1900) picks one
change per case (`case % 22`). Case 19 is a payer with 1..40,000 data bytes and the target at 0 lamports (CreateAccount
branch). Prefunded targets are cases 12-15 and 18, all with an empty-data payer. So a large-data System-owned payer with a
prefunded target never occurs in `create_or_allocate_pda_variants_agree_with_the_frozen_body` (processor.rs:1919) or
`create_or_allocate_with_seed_copy_agrees_with_the_frozen_body` (processor.rs:2002). The combination does occur at random in
`pair_forest::x2f_initialize_stage_differential::initialize_stages_agree_with_the_head` (pair_forest.rs:8585-8590: payer data
1..40,000 with probability 1/7 when not forced; master/lane prefunded in choices 2 and 3), which covers initialize's
creations, not the checkpoint, page or marker creations that F2 named. And per T1 it cannot abort on the host.

T4 (the "kept frozen" comparators are partial; no handler-level differential). Kept frozen/pre bodies exist for: the
payer check, PDA creation, with-seed creation, vault check, `initialize_vault_account` (processor.rs, all against FROZEN
3d700effcab, verbatim by my token reading), the two delta validators with frozen `exact_five_*` (vault.rs:789-879, now a
real frozen copy; see B2), and the initialize creation/zeroed/range stages against the PRE-ROUND text (a copy of cfcb11d3f2a
kept in the test, built on the frozen create/vault functions). There is no kept frozen or pre-round copy of the checkpoint
handler, the deposit write stage, the settlement write stage or the marker re-check path. Those are tested by asserting
hand-written expected values (B2 rows 1, 2, 5, 6).

T5 (one stage test asserts an error for an input where frozen would panic). `checkpoint_write_stage_errors_and_borrowed_accounts`
(pair_forest.rs:8189) expects `InvalidAccountType` for a master shorter than its image. Frozen's checkpoint tail
(pair_forest.rs 3d700effcab ~2176-2181) does `copy_from_slice` into both borrows, which panics on a length mismatch; the
planner's master decoder rejects the short master before that point, so the stage input is unreachable through the handler
(the README and the doc comment at pair_forest.rs:3590-3600 say so). The test is therefore not a comparison with frozen on that input.

T6 (production CPI read boundaries have no native test). `account_write::invoke_copy_v1`, `invoke_copy_two_v1`,
`invoke_signed_copy_v1`, `invoke_signed_copy_owner_and_account_v1`, `invoke_signed_copy_two_v1` (account_write.rs, 191 lines,
no test module) call `program::invoke*`, which the host cannot run. The test runtimes implement the same trait methods with
`test_cpi_copy_methods!` (processor.rs:248-323): call, then `account_copy_v1` of `account_infos[index]`. So the native tests
check the callers' index and check logic against a model of the boundary, not the boundary. The only SBF evidence is
LiteSVM. The fix commits (093bd37aef4..43f80fd9d67) touch only programs/aspis-pool: no LiteSVM, recorder or gate artefact
rides on them, and 43f80fd9d67's message says only "Native tests 102 passed (R2F-fix-test-6)". The 24-case LiteSVM sets I found
(r2f-cpi-read on 17ac974ab2e; r2g-deposit's final-cmp on base 093bd37aef4) have no settlement, no rollover deposit, no
oversized account, no data-carrying payer.

T7 (test runtime models writable-only refresh by refusing, not by staleness). `MockCpi::enforce_write_back`
(processor.rs:1505-1525) fails any call that changes a non-writable or executable passed account (Custom(0xfa12)) and
restores it. It never leaves a read-only account stale, and `find` rejects unpassed accounts. A moved-earlier read of a
read-only passed account would be caught only if the System/Token model changed it, which it does not. The frozen and new
code run on the same mock, so a defect that depends on the real runtime's non-refresh cannot show. The handler tests in
pair_forest.rs (`NoCpi`, `MarkerSystemCpi`, `WithdrawalCpi`, `DepositCpi`) predate the fix, apply their effects to every
passed account, and were changed only by adding `test_cpi_copy_methods!()` (4 insertions, diff vs cfcb11d3f2a).

T8 (count). 107 `#[test]` functions in aspis-pool at head (83 frozen, 93 pre-round, +14 new; none removed vs pre-round).
The commit says 102 pass at the deployed feature set. I could not decide where the 5 differences are (feature-gated tests
such as the `pair-forest-source-invariant-audit` ones, probably); I did not run them.

T9 (low). Panics are compared as the bare label "panic" (`outcome`, processor.rs:1376), not the message or location, and a
panic on both sides passes. Heap OOM and stack overflow are not panics on the host.

## (B) Tables

### B1. processor.rs: on-chain hunks (head line numbers; diff vs PRE-ROUND cfcb11d3f2a)

Test code in processor.rs at head: lines 248-323 (`test_cpi_copy_methods!` macro) + 324-336 (`pub(crate) use`, `account_copy_v1`),
430-495 (`x2b_unique_accounts_differential`, pre-round), 1267-1313 (`mod tests`, pre-round), 1320-1606 (`x2f_test_support`),
1607-2214 (`x2f_cpi_read_differential`). Everything else is on-chain code (1,127 lines at head, 739 pre-round).
(A mechanical split by script, `strip.py`; the test line 248 macro begins inside what an editor would show as one block.)

| # | head lines | change | what |
|---|---|---|---|
| 1 | 34 | +1 | `use account_write::AccountCopyV1` |
| 2 | 61 | cfg | `entrypoint!(process_instruction)` now under `all(not(no-entrypoint), not(pool-heap-measure-audit))`. Default features: same macro, same function |
| 3 | 64-101 | +38 | feature-gated heap measure: second `entrypoint!`, `#[global_allocator]` (also gated on `target_os=solana`), `process_instruction_heap_measured_v1`. Absent without `pool-heap-measure-audit` |
| 4 | 116-160 | +45 | five new `PoolCpiRuntimeV1` methods: `invoke_copy_v1`, `invoke_copy_two_v1`, `invoke_signed_copy_v1`, `invoke_signed_copy_owner_and_account_v1`, `invoke_signed_copy_two_v1` |
| 5 | 182-244 | +63 | `SolanaPoolCpiRuntimeV1` delegates the five to `account_write::*` |
| 6 | 519-546 | +28 | `require_payer_owner_and_system_program_v1` |
| 7 | 576-600 | +25 | `fresh_account_creation_amounts_v1` (checks, rent minimum, lamports read once) |
| 8 | 600-663 | | `create_or_allocate_pda` -> `create_or_allocate_pda_v1` (no copy; payer_owner as value; vault creation) |
| 9 | 664-727 | | new `create_or_allocate_pda_copy_v1` (checkpoint, page; copy of account, index 1) |
| 10 | 728-797 | | new `create_or_allocate_pda_copy_owner_and_account_v1` (initialize master/lanes; payer owner index 0 + account index 1) |
| 11 | 798-867 | | `create_or_allocate_with_seed_with_rent` -> `..._copy_with_rent_v1` (marker; copy index 1) |
| 12 | 868-947 | | `require_initialized_empty_vault` params renamed `vault`->`vault_account`, `==` on derefs, explicit match on `try_borrow_data` (same checks); new `require_initialized_empty_vault_copy_v1` |
| 13 | 948-1033 | | `initialize_vault_account` takes `payer_owner`, uses `_v1` creation, `invoke_copy_v1` index 0, checks on the copy |
| 14 | 1036-1083 | | `create_pair_forest_nullifier_marker_if_needed_v1` returns `(planned, Option<usize>)`; created branch re-checks on the copy |
| 15 | 1080 | `Ok(planned)` -> `Ok((planned, None))` | |
| 16 | 1087-1313 | shift +462 only | `process_instruction` (1087), `dispatch_pool_instruction_v1` (1120), `runtime_stack_height_v1` (1248), `require_transaction_level_invocation_v1` (1260): bodies identical to pre-round; pre-round lines 625, 658, 786, 798, so every one moves by exactly +462 |

Entry dispatch: no statement of `process_instruction` or `dispatch_pool_instruction_v1` changed. What did change is the
`entrypoint!` attribute (row 2, no effect at default features) and the line numbers of everything below row 3 (+38),
row 4 (+45), row 5 (+63) and the test macro (+80 more in test lines 245-336), up to +462 by the dispatch. Line-based
artefacts (panic location strings in the ELF, line-keyed gate output) move; semantics do not by this reading. I did not
check any line-keyed consumer.

Verifier/registry/dispatch/history code outside processor.rs: registry.rs and pair_forest_dispatch.rs are byte-identical to
pre-round; history.rs adds one function; nullifier.rs adds the copy re-check; those are other lanes' scope.

### B2. zk-73's list of added tests against the earlier gaps (scratchpad/r2f/tests.md, REVIEW.md "Tests against the 2c and 2d gaps")

| # | claimed addition | exists? | where (head) | compares against | gap left |
|---|---|---|---|---|---|
| 1 | checkpoint error values | yes, at the write stage only | pair_forest.rs:8189 `checkpoint_write_stage_errors_and_borrowed_accounts` (`mod x2f_write_stage_errors`, from 7918) | hand-written expected values on the NEW `write_checkpoint_accounts_v1` / `checkpoint_zeroed_data_len_v1`; no frozen copy | master-short expectation is for an input frozen panics on (T5); not through the handler; zeroed-check error is covered by row 4 |
| 2 | paused, inactive, retired registry cases | partly, and not new | registry.rs:1049 `paused_preactivation_and_retired_entries_are_rejected` (pre-round base test): VerifierRegistryPaused, VerifierEntryNotActiveYet, VerifierEntryRetired for the v1 function | hand-written expectations, no frozen copy | `VerifierEntryInactive` (0x200F) is asserted nowhere in any test; v2 only through one-field mutations (registry.rs:613-760), not the three states; the 17ac974ab2e differentials that were to cover this were deleted; gap 2c-4 stays open |
| 3 | non-zero fresh page | yes | pair_forest.rs:7603 `require_program_owned_zeroed_agrees_with_the_old_body` (every byte of an 8,256-byte page, len +-1, funding, owner, writable, executable) with the copy form added at 7644 (`require_program_owned_zeroed_copy_v1(&info,&copy,..) == new`); also `account_is_zeroed_program_page_agrees_with_the_old_body` (7551) | the base test's oracle (frozen text; the same oracle is in the frozen tree, pf_frozen.rs:5852), and the copy form against the current check on the same account | the copy is taken from the same account, so it is not a post-CPI state; no mock-created non-zero page |
| 4 | borrow-failure cases | stage level only | pair_forest.rs:8000 deposit, 8112 settlement, 8189 checkpoint, 8261 initialize (`*_write_stage_errors_and_borrowed_accounts`): shared and mutable borrow of each written account gives exactly `AccountBorrowFailed`, with the count of writes made | hand-written expectations on the NEW stage | no handler-level test; no test holds a borrow at the moved-earlier reads (`lamports()`, `data_len()` in `fresh_account_creation_amounts_v1`, which panic rather than return an error on a held mutable borrow; unreachable at the deployed features per the README) |
| 5 | real account sizes | yes | processor.rs:1572 `REAL_SIZES = [0,165,192,208,384,768,8256]` used by all three creation differentials; pair_forest.rs:7931 `the_sizes_are_the_deployed_ones` asserts (768, 8256, 208, 192, 384); stage tests use the constants | n/a | the "at rent" lamports case is exact for one size per fixture only (computed per `exact`), fine; vault is 165 |
| 6 | frozen copies of the five-account checks | yes | vault.rs:789 `frozen_exact_five_accounts`, 810 `frozen_exact_five_withdrawal_accounts`, `frozen_validate_exact_{withdrawal,deposit}_delta_v1`; tests `deposit_delta_agrees_with_the_frozen_body` (2000 cases), `withdrawal_delta_agrees_with_the_frozen_body` | FROZEN: I diffed both `exact_five_*` copies against 3d700effcab text, identical apart from the name | the new validators call the CURRENT `exact_five_*`, which is what is compared. Case 10 swaps one random pair of keys, so most of the ten pairs are hit by chance only. The new validators get copies of the same accounts, not post-CPI data |
| 7 | initialize stage differential | yes | pair_forest.rs:8302-8685 `initialize_stages_agree_with_the_head` (1,500 cases, mock runtime) | PRE-ROUND text kept in the test, built on the frozen `create_or_allocate_pda` and `initialize_vault_account` | the zeroed check in the kept text is the CURRENT `require_program_owned_zeroed`, compared with itself; accepted runs are required to include 0 and 11 calls |
| 8 | creation functions, vault check, payer check | yes | processor.rs:1919, 2002, 2061 (`require_payer_owner_and_system_program_agrees_with_the_frozen_body`, 3,000 cases), 2126 (vault copy, 1,600), 2156 (`initialize_vault_account`, 400 x 2 x 5) | FROZEN, verbatim (frozen_ prefix) | T3, T7 |
| 9 | marker classification and re-check on the copy | yes | nullifier.rs:925 `classification_and_recheck_on_the_copy_agree_with_the_frozen_body` (4,200 cases) | FROZEN `frozen_classify_nullifier_marker_account_v1` | copy is taken from the same account state; no large-data marker besides an 8,256-byte case 11 |
| 10 | write-stage range errors, deposit and settlement | yes | pair_forest.rs:8000, 8112 | hand-written expectations on the NEW stage | as rows 1, 4 |

Earlier gaps 2c-2 (withdrawal plan helpers) and 2c-3 (`exact_five_*` compared with itself) : 2c-3 is closed by row 6 on
listed inputs; 2c-2 untouched. 2d-T4a/T4b (accepted rollover deposit and accepted settlement through a handler on SBF) are
unchanged: no LiteSVM on the fix commits (T6).

### B3. Cargo.toml (programs/aspis-pool, +7 lines vs both FROZEN and PRE-ROUND)

Added to `[features]`: `custom-heap = []` and `pool-heap-measure-audit = ["custom-heap"]`. Nothing else: no `[profile]`, no
dependency, no change to `default = []`, to `no-entrypoint`, or to the three deployed features (`r1-split-checkpoint`,
`pair-forest-source-invariant-audit`, `pair-forest-source-result-invariant-audit`). `custom-heap` matters only as a cfg name:
solana-program-entrypoint-2.3.0 `entrypoint!` expands `#[cfg(all(not(feature = "custom-heap"), target_os = "solana"))]` around
its `#[global_allocator]`; with the feature off (every deployed build) the SDK's bump allocator is installed as before.
Profile: the binary of record is built with `cargo-build-sbf --manifest-path programs/aspis-pool/Cargo.toml` (f3_build_pool_sbf.sh),
so the profile comes from the WORKSPACE root Cargo.toml (the Pool manifest has none). `git diff` of root Cargo.toml and
Cargo.lock is empty between 3d700effcab, cfcb11d3f2a, 17ac974ab2e and 43f80fd9d67. The root has only
`[profile.release.package.aspis-r1-cert-check]` and `...-cert-build` with `overflow-checks = true`; neither is the Pool, so
the Pool keeps the release default (overflow checks off), as the brief states.

## (C) F1 and F2 status in this scope

F1 (registry slots): not tested; closed by code only, if at all, by restoring registry/dispatch/history to the pre-round text.
That reading is the registry lane's, not mine. No test in this scope puts a large-data account in a registry slot (T2), and a
host test could not show the abort anyway (T1).

F2 (large-data payer, prefunded target): the creation functions no longer take a payer data copy by signature
(`AccountCopyV1` returned for the created account, and for the payer only its owner), so in the code I read there is no copy of
payer data in the checkpoint, page or marker creation. The tests run payer data up to 40,000 bytes (case 19 and initialize
random) and compare calls and final state with frozen, but (a) never combine it with a prefunded target in the function-level
tests (T3) and (b) cannot produce heap exhaustion (T1). F2 is closed in these tests only in the sense that the tests do not
contradict the code; they would not have caught the rejected design.

## (D) Could not decide

- Whether any test of the 5 aspis-pool functions between 107 `#[test]` and 102 passed is feature-gated or ignored (I did not run).
- Whether a LiteSVM or heap-measure run on 093bd37aef4..43f80fd9d67 exists outside the repo or the scratchpad; the branch
  carries none. The r2g-deposit lane ran LiteSVM and heap measurements with base 093bd37aef4 (not this head); I did not read its raw outputs.
- Whether the frozen-vs-new comparison of the vault `exact_five_*` is hit on all ten key pairs (only random single swaps).
- Whether `VerifierEntryInactive` is reachable at all through the v1 function with the test fixtures (not attempted).

## (E) Test gaps (concrete, to close)

1. A heap-bounded test: either an LiteSVM/SBF case with a >32 KiB data registry account in each registry slot, and a >32 KiB
   data System-owned payer with a prefunded marker and a prefunded checkpoint, run on the frozen ELF and the fix ELF with
   outcomes compared (accept/error code); or a counting allocator test that bounds allocation per creation to the created
   account's size. Without one of these, T1.
2. In `system_fixtures`, add combined cases (payer data > 32 KiB AND each of account lamports 1, below rent, at rent).
3. Registry: tests for `VerifierEntryInactive`, and for Paused/Inactive/Retired in the v2 path; a kept frozen copy of the
   authentication functions compared with the pre-round text, or a statement that the pre-round tests are the whole evidence.
4. A handler-level differential (accepted and rejected, both rollover and same-page deposit; accepted settlement with
   prefunded marker; checkpoint created vs precreated) against a kept frozen handler, or LiteSVM settlement and rollover cases.
5. A native test of the production boundary functions is impossible; state it as LiteSVM-only and add the SBF run to the gate.
6. A mock mode that leaves read-only passed accounts stale instead of failing the call.
7. Remove the T5 input (master short at the stage) from "compared with frozen" wording, or add a panic-compare against the frozen tail.
