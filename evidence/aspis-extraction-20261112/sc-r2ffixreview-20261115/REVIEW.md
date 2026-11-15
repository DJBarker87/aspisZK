# Stream C reading review of the round 2f fix (Pool, reads after a cross-program call)

Head read: 43f80fd9d674de13ff952d2b94e1be9dc2096c40 on origin/aspis/r2f-cpi-read-20261114. That is 093bd37aef4 (the fix) followed by
304f292cb4d, fda1d4e36a8 and 43f80fd9d67 (emission-shape helpers). The head was provisional when read. A later commit
needs a delta re-read. Compared against the frozen deployed source 3d700effcab, with cfcb11d3f2a as pre-round and
17ac974ab2e as the rejected design. Deployed Pool features: r1-split-checkpoint, pair-forest-source-invariant-audit,
pair-forest-source-result-invariant-audit, overflow checks off, default 32 KiB bump heap.

This is a reading. The readers ran no builds or tests. Test counts and heap figures are quoted from the lane records,
or from the round 2g record where named. Five readers worked independently, one per handler; their files are next to this one
(initialize.md, checkpoint.md, deposit.md, settlement.md, tests.md).

## Findings, ranked by on-chain effect

None of the five readings found an input that changes accept/reject, an error code, written bytes or lamports
moved at the deployed features. Each reader tried a differing input for every candidate and recorded the attempt.

F1 (17ac974ab2e: registry data copied before the owner and key checks) is closed. `read_terminal_dispatch_views_v1`
and its view structs no longer exist. pair_forest_dispatch.rs and registry.rs are the pre-round text, so registry and
entry data are borrowed in place, never copied, and only after the owner, flag and key checks
(registry.rs:185/194, 214/230, 304/318, 364/370). Initialize and settlement readers, independently.

F2 (payer data copied at a creation boundary) is closed in every scope. No boundary copies payer data:
- Marker creation (invoke_signed_copy_v1) copies only the marker, 208 B.
- Checkpoint creation copies only the checkpoint, 192 B.
- Deposit page creation copies only the page, 8,256 B, after the empty-data precondition.
- Initialize (invoke_signed_copy_owner_and_account_v1) copies the payer's 32-byte owner and the created account.
The payer is never read after a call.

The RuntimeCpi clause was checked for every read left at its frozen position after a call or moved before the first call:
initialize 26 rows, checkpoint 14, settlement 22, and deposit in full (its section B). Every row holds. Each read is one of:
a copy returned by the call, in the frozen order; reason (i) (registry and entry in settlement); reason (ii) (master,
read-only base signer; lane length in the verifier CPI); reason (iii) (key and flag reads); or a read before any call.
No read that a call can change is left uncopied.

Notes that cannot change an outcome at the deployed features:
- Some mutable borrows now come after the Token CPI (deposit, settlement). A difference needs an outstanding RefCell
  borrow at that point. No deployed handler holds one, and require_unique_accounts keeps the accounts distinct.
- Error returns where the frozen text would panic, before the first write. There are three in settlement, one write-stage
  case in deposit, and the checkpoint master-length case. Earlier checks fix the lane, page, marker and master lengths,
  so no accepted input reaches them.
- In deposit, exact_transfer_account_infos_v1 moved after the page creation, where it cannot fail. A new lane data_len read
  at the write stage reads an account passed to no call.
- A fresh settlement page gets only its prefix written. The all-zero check runs before the first CPI, and the page is in no
  CPI's account list. Head tests compare the written bytes with the frozen writer.
- 43f80fd9d67: deposit_page_write_v1 reads no account and cannot fail, and returns the page index unchanged in all
  three arms. The index (2 genesis or same page, 3 rollover) is used only after require_exact_account_count
  (8/10/11). The page-does-not-fit errors and their order are unchanged from 093bd37aef4.
- pair_processor.rs (10 lines) is off the deployed entry path. It is reached only under pair-afterstate-evidence, and
  at the deployed features its magics return InvalidInstructionData. The module is compiled ungated.
- Cargo.toml adds custom-heap and pool-heap-measure-audit only. Workspace root profile unchanged.
- processor.rs: 16 on-chain hunks, listed in tests.md B1. Entry dispatch statements unchanged, shifted +462 lines (ELF
  file:line bytes change; not a behaviour difference).

## Heap and stack: margin not shown at this head

New fixed-size copies, each bounded before allocation: initialize about 6.7 KiB (master, eight lanes, vault),
settlement about 538 B (marker plus two 165-byte token accounts), deposit up to 8,256 + 2 × 165 B, checkpoint 192 B.
The round 2g record (future-version r2g-deposit/README.md section 4) measured 093bd37aef4 with
pool-heap-measure-audit:
- initialize 23,831 of 32,768 (headroom 8,937, the least);
- deposit at rollover 13,022;
- checkpoint 7,936;
- settlements 11,984 and 13,212.
It also notes the fix lowered initialize by 2,177 and the settlements by 1,176 against 17ac974ab2e.

Not measured:
- the head after 304f292cb4d, fda1d4e36a8 and 43f80fd9d67;
- a one-transaction settlement with the Aspis ids (the measured settlements ran with the PIN2 ids);
- any account list an attacker can shape. Round 2g says it ran no oversized or extra accounts.
No SBF stack report exists for the head either. create_initialize_accounts_v1 now holds nine copy options and returns
them by value.

## Could not decide

- Heap high-water and stack frames at the head (above).
- Whether agave's "writable" in the CPI refresh rule is the callee meta's flag or the caller's. The settlement reader
  found no value change under either reading.
- Whether the Lean contract for the InitializeAccount3 copy states it against the pre-creation vault value (for zk-11).

## Test gaps

1. No test exercises the F1 or F2 heap abort, so none would fail the way 17ac974ab2e failed: a host test cannot
   exhaust a 32 KiB bump heap. 17ac974ab2e would have passed every native test.
2. F1 has no test at any level. The fix removed the 17ac974ab2e registry and dispatch differentials along with the code.
3. The F2 combination of a prefunded target and a data-carrying System-owned payer is missing from the function-level
   differentials. system_fixtures (processor.rs:1862) varies one thing per case. It occurs only at random in the
   initialize stage test (pair_forest.rs:8585), and not at all for checkpoint, page or marker creation.
4. The new tests are partly differential:
   - Kept frozen bodies cover the creation functions, payer and vault checks, initialize_vault_account, marker
     classification and both exact_five_* checks; the last were diffed against 3d700effcab and found identical.
   - The initialize stage compares against a cfcb11d3f2a copy.
   - The checkpoint, deposit and settlement write stages and the borrow-failure cases assert hand-written values.
   - No handler-level frozen-versus-head differential exists.
5. Registry cases: Paused, NotActiveYet and Retired are from the existing v1 base test (registry.rs:1049).
   VerifierEntryInactive is asserted nowhere. v2 gets one-field mutations only.
6. Missing LiteSVM coverage:
   - The fix commits carry no LiteSVM artefact.
   - The 24-case set has no settlement-with-rollover, oversized-account or data-carrying-payer case.
   - Rollover and same-page deposits are covered only by native MockCpi tests.
7. The native test runtime rejects writes to non-writable accounts instead of leaving them stale, so a defect that
   depends on the real runtime not refreshing an account cannot show there.
8. The commit message says 102 native tests passed. The tests reader counts 107 #[test] functions at the head and
   did not account for the 5.
9. The lane README on future-version still describes 17ac974ab2e.

Suggested cheapest closures, all on the host:
- one pool-heap-measure-audit build of the final head, run on the existing 15 scenarios plus an Aspis-id settlement;
- the same build with an oversized registry slot (wrong owner) and a prefunded creation with a payer holding more
  than 32 KiB of data. Under F1 and F2 these cases would abort; at the head they should give the frozen result.

Reading review, nothing proved.
