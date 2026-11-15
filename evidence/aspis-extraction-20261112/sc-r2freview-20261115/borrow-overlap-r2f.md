# Borrow-overlap read: AccountInfo::lamports()/data_len()/data_is_empty() under a live RefMut

Source: origin/aspis-next HEAD cfcb11d3f2a752bddd83d28fc5c0fe77f2b52d8d (fetched 2026-11-14). Read with git show/git grep, no checkout.
R2F branch aspis/r2f-cpi-read-20261114: NOT on origin (ls-remote empty, no r2f ref of any kind). Step 6 not done; rerun later.

Deployed feature sets used:
- Verifier: aspis-r1-cost-probe-program `--features aspis` (includes pool-adapter, one-tx). `#[cfg(not(feature="one-tx"))]` items are not compiled.
- Pool: freeze build (evidence/aspis-freeze-20261112/builds/out/PL-frz-a/cmd.txt): r1-split-checkpoint, pair-forest-source-invariant-audit, pair-forest-source-result-invariant-audit (-> pair-forest-account-evidence, pair-forest-verifier-lane-invariant-audit). The Pool's `default = []` would compile none of pair_forest; the deployed set is the freeze set. pair-afterstate-evidence is NOT in the deployed set.
- Linked crates (aspis-core, aspis-statement, aspis-r1-cost-probe): no AccountInfo, no RefCell-on-account code. Only unrelated unsafe (heap/wire). Their thread_local RefCells (trace, sim, op_count, prover) are host-only/test, not account borrows. aspis-pool-wallet-v1 is client-only, not linked.

## 1. Mutable borrow sites (production, non-cfg(test))

| # | file:line | function | account | RefMut scope | compiled at deployed features | write-boundary body? |
|---|---|---|---|---|---|---|
| 1 | programs/aspis-pool/src/account_write.rs:20 | write_account_data_v1 | any (arg) | `let mut data`, copy_from_slice, dropped at fn return | yes (all Pool writes) | YES (it is the boundary) |
| 2 | programs/r1-cost-probe/src/r1_pool_adapter.rs:1094 | write_zero_data | checkpoint | `let mut data`, fill(0), dropped at return | yes (close_checkpoint) | YES |
| 3 | r1_pool_adapter.rs:1103 | write_lamports (lamports RefMut) | checkpoint, base | `let mut handle`, assign, dropped at return | yes | YES |
| 4 | r1_pool_adapter.rs:357 | lifecycle_init | target | live to end of fn (no callee takes AccountInfo) | NO (cfg not one-tx) | NO, but compiled only without one-tx |
| 5 | r1_pool_adapter.rs:393 | lifecycle_write | target | live to end of fn; a shared Ref taken earlier is in an inner block and dropped | NO (cfg not one-tx) | NO |
| 6 | r1_pool_adapter.rs:420 | lifecycle_finalize | target | live to end of fn; earlier Ref in inner block | NO (cfg not one-tx) | NO |
| 7 | programs/r1-cost-probe/src/r1_pool_adapter_owned.rs:581 | stage1 (`not(one-tx)` variant) | accounts[2] | temporary, end of statement | NO (cfg not one-tx) | NO |
| 8 | programs/r1-cost-probe/src/lib.rs:87, 124 | process_r1_cost_probe_instruction (`not(pool-adapter)` variants) | accounts[2] | `let mut checkpoint`, to end of block | NO (cfg not pool-adapter; measurement entry) | NO |
| 9 | programs/aspis-pool/src/pair_processor.rs:383 | process_pair_private_transfer_with_verifier_v1 | accounts[next_index] | temporary, end of statement (the call) | compiled (mod unconditional) but reachable only under pair-afterstate-evidence: NOT deployed | NO |
| 10 | pair_processor.rs:391 | same | current history page | `let mut current_data`, to end of else block | same | NO |
| 11 | pair_processor.rs:399, 403 | same | pool, marker | temporaries, end of statement | same | NO |
| 12 | pair_processor.rs:543-548 | process_pair_withdrawal_with_verifier_v1 | history page, pool, marker | three `let mut` held to end of fn, ACROSS runtime.invoke_signed (token CPI) and validate_exact_withdrawal_delta_v1 | same | NO |

Not production (excluded): everything in pair_forest.rs at line >= 3497 (tests, incl. `.data.borrow_mut()` / try_borrow_mut_lamports mocks at 3785-3894), vault.rs:783 (after cfg(test) at 778), pair_forest_dispatch.rs:629/635 (tests), r1-cost-probe lib.rs:228, r1_pool_adapter.rs >= 1110 (test mod: 1136-1138, 1156), r1_pool_adapter_original.rs (cfg(test) module), *_tests.rs. pair_processor.rs:893 `returned.borrow_mut()` is a test Vec RefCell.

Mutable lamports borrows exist in exactly one production place: write_lamports (#3). The Pool has no mutable lamports borrow at all.

## 2. Confinement claim

At the deployed features the claim holds: the only RefMuts that exist are in #1 (Pool) and #2/#3 (verifier), all write-boundary bodies. The round-2f clause (CPI read-back bodies) cannot be checked, the branch is absent.
The claim as a statement about all compiled source is false in two places, neither deployed:
- #4-#8 verifier lifecycle/probe code (non-aspis builds). No accessor in their scopes: only slice `.len()`, `.iter()`, `copy_from_slice`; lifecycle_accounts/validate_* take plain slices.
- #9-#12 Pool pair_processor, dead unless pair-afterstate-evidence is enabled. #12 holds three RefMuts across a CPI. See findings.

## 3. Accessor calls inside borrow scopes (deployed bodies)

- write_account_data_v1: none. Body is try_borrow_mut_data, slice index, copy_from_slice. All range arguments (`data_len()` for the fit checks) are evaluated by callers BEFORE the call, in write_deposit_accounts_v1 (pair_forest.rs:1321-1328), write_terminal_accounts_v1 (2440-2442), initialize_writes_fit_v1 (3199-3207), checkpoint stage (3293-3294). Each boundary call returns (guard dropped) before the next statement.
- write_zero_data: none. write_lamports: none.
- close_checkpoint (the caller, 1040-1056) reads balances with try_lamports() (Result, no panic) before the first write; no accessor after.
- Callees of boundary bodies: none (slice ops only).

Shared-borrow variants (Err, not panic), noted separately: try_borrow_data, try_borrow_lamports, try_lamports, try_data_len, snapshot() in r1_pool_adapter_owned.rs (try_borrow_data) and the Pool's many `match account.try_borrow_data()` (registry, vault, history, nullifier, pair_forest, processor, verifier_dispatch, pair_state) are all short Ref scopes. If one were live over a boundary call on the same account, try_borrow_mut_data would return Err (propagated unchanged by the boundary), not panic. The CPI pre-check in solana invoke_signed likewise returns AccountBorrowFailed on a held conflicting guard.

Plain accessor sites in deployed Pool code (all with no RefMut outstanding, since RefMuts live only inside the boundary): pair_forest.rs 394, 421, 934, 1321-22, 1427, 2440-42, 3199-3207, 3293-94; processor.rs 303, 343, 353, 366, 409, 420, 435, 521, 612; nullifier.rs 253; vault.rs 492. None can panic from a conflicting mutable borrow at the deployed features.

## 4. Converse: boundary entered with a RefMut held by the caller

No. No caller of write_account_data_v1, write_zero_data or write_lamports holds a RefMut (no RefMut exists outside the bodies, table above). Callers do not hold a Ref across the call either in the places read (stage code decodes inside `match try_borrow_data()` blocks that end first); a held Ref would only give Err.

## 5. Alias guards

- Pool: require_unique_accounts (processor.rs:157, pairwise key compare via keys_repeat over up to 18 keys, rejects count > 18) runs in: deposit (plan_deposit_transfer_v1, pair_forest.rs:1242, before any write and before write_deposit_accounts_v1 at 1182), terminal (plan_pair_forest_spend_layout_v1, 1686, before write_terminal_accounts_v1 at 2210), initialize (2779, before 2810), checkpoint (3257, before 3306/3315). Duplicate keys share one RefCell (dup accounts deserialize as clones), so key-uniqueness suffices. All four deployed handlers run it before their boundary writes. Even without it the sequential boundary calls cannot panic: each guard is dropped before the next statement.
- Verifier: close_checkpoint has no uniqueness check, but checkpoint key == create_with_seed(base, seed, program) is enforced, which cannot equal base; and write_zero_data / write_lamports are sequential self-contained borrows. require_distinct_accounts (adapter 224) covers the verification path (read-only Refs).
- pair_processor (undeployed): no require_unique_accounts in the file; ordering of tx layout checks not traced. The withdrawal path takes try_borrow_mut_data on history/pool/marker sequentially, so an alias gives Err on the later acquisition, not a panic.

## 6. Findings

F0 (no deployed finding). At the deployed features no call of lamports(), data_len() or data_is_empty() can run while a RefMut on the same or an aliased account is live, because RefMuts are confined to account_write.rs:20, r1_pool_adapter.rs:1094 and :1103 and none of those calls an accessor.

F1 (compiled, undeployed, lead to decide). pair_processor.rs:543-548 holds three data RefMuts (history page, pool, marker) across runtime.invoke_signed and validate_exact_withdrawal_delta_v1. No lamports()/data_len()/data_is_empty() appears in pair_processor.rs production code or in validate_exact_withdrawal_delta_v1 (vault.rs 692+, try_borrow_data only), so no panic path found. The Ref-vs-RefMut interplay would yield Err. But the file is outside the "write boundary" claim; the claim is true only because pair-afterstate-evidence is off. If that feature or a similar path is ever deployed, the confinement claim needs this file moved to a boundary or an explicit exception.

F2 (documentation precision). Statement "mutable borrows are confined to the write-boundary bodies" should say "at the deployed features"; in source there are non-boundary RefMuts in lifecycle_init/write/finalize (not(one-tx)), r1_pool_adapter_owned stage1 (not(one-tx)), lib.rs probe entries (not(pool-adapter)), and pair_processor.

F3 (not a panic, for the record). The Pool's initial RefCell checks rely on try_borrow_* returning Err; solana_account_info::lamports(), data_len() (and data_is_empty()) use borrow() and are used only in plain-value code outside any guard.

R2F: not covered (branch absent). Items to check on rerun: any new RefMut in the CPI read-back bodies, whether it is created before/after invoke, and whether lamports()/data_len()/data_is_empty() or `account.data.borrow()` appear in its scope or its callees; whether Pool terminal's accessors on the read-back accounts (pair_forest.rs 394, 421) are reachable while it holds a RefMut.
Undecided: whether pair_processor is intended to be released; whether pair-afterstate-evidence is ever enabled together with the freeze set.

---

## Round 2f (17ac974ab2e)

Source: origin/aspis/r2f-cpi-read-20261114 at 17ac974ab2e (on cfcb11d3f2a), read with git show (no checkout). Pool only; the verifier is unchanged. Deployed Pool features as above. Supersedes the "R2F: not covered" paragraph of the report above. SDK read: solana-cpi 2.2.1, solana-account-info 2.3.0 (both the versions in Cargo.lock at this commit). Source-reading only: no build or test was run. Line numbers are of the 17ac974ab2e files.

### R1. Mutable borrow sites in the Pool (production, non-test)

| # | site | scope | deployed? |
|---|---|---|---|
| 1 | account_write.rs:20 `try_borrow_mut_data` in write_account_data_v1 | the function body, dropped at return; the body calls nothing | yes (write boundary, unchanged) |
| 2 | pair_processor.rs:383, 391, 399, 403 | as in the earlier report (statement or block temporaries) | no (pair-afterstate-evidence) |
| 3 | pair_processor.rs:543, 545, 547, 548 (history page, pool, marker) | to end of fn; now held across the new `invoke_signed_copy_two_v1` at 556 | no |

No new RefMut was added by round 2f. The three CPI read boundaries (account_write.rs:50, 75, 108) take only shared borrows: `try_borrow_data` (Ref) on the indexed accounts, after the call, plus plain `.lamports()` and `*owner`. There is no `try_borrow_mut_*`, `data.borrow_mut()` or lamports RefMut in any new production code. Everything else matching `borrow_mut` or `try_borrow_mut_lamports` is test code: pair_forest.rs >= 3709 (mock runtime at 4129-4230, write-stage tests 7930+), processor.rs >= 1081 (1210-1220, 1308), vault.rs >= 765 (770), pair_forest_dispatch.rs >= 799. The Pool still has no mutable lamports borrow in production.

The confinement claim therefore holds at the deployed features for the Pool: the only production RefMut is the write boundary body. As before, it is false of all compiled source because of pair_processor (#2, #3).

### R2. Accessor calls while a RefMut is alive

None. Each production accessor site is outside any RefMut scope, because the only RefMut scope (R1 #1) calls nothing. Accessor sites in deployed Pool code after round 2f (all plain-value contexts): pair_forest.rs 397, 437, 977, 1209, 1479, 1572, 1657, 2465, 2466, 3592, 3625; processor.rs 247, 265, 266, 504, 761; vault.rs 492; nullifier.rs's data_is_empty is now on a value (marker_data.is_empty(); the old accessor at 901 is in the test module). Round 2f moved the lengths and lamports before the first CPI as values (lane_data_len at 1209; views.fresh/vault_fresh at 3029-3050; page_state/payer_state etc.), which removes the earlier stale-read problem and does not add any accessor under a guard.

Inside the new boundaries, in order: (1) `program::invoke` / `invoke_signed`; (2) `try_borrow_data()` on account_infos[index] (Ref); (3) `*owner`, then `.lamports()` while that data Ref is live; (4) `data.to_vec()`. In the two-account forms both data Refs are taken first, then lamports() on each.
- `lamports()` is `**self.lamports.borrow()` and borrows the lamports RefCell, a different RefCell from the data one. The held Ref is on `data`. `lamports()` panics only if the lamports RefCell is mutably borrowed; no mutable lamports borrow exists in production Pool code, so it cannot panic. Aliased index (first == second, or two clones of one account): two shared Refs of the same RefCell coexist, no panic.
- `data_len()` and `data_is_empty()` are not called by any boundary (data length now comes from `copied_data.len()` on the copy).
- A failed `try_borrow_data` is returned as AccountBorrowFailed, unchanged, with nothing copied (contract at account_write.rs:30-33).

### R3. invoke's own borrows: are they released before invoke returns?

Yes, and they are released before the CPI starts, not merely before it returns. solana-cpi 2.2.1 `invoke_signed` (lib.rs:251-275): for each instruction account meta, it finds the first AccountInfo with that key and runs `let _ = account_info.try_borrow_mut_lamports()?; let _ = account_info.try_borrow_mut_data()?;` for writable, or the shared forms for read-only. `let _ = <rvalue>;` drops the temporary guard at the end of that statement (it is not a binding), so the guard lives for one statement. `invoke_signed_unchecked` then makes the `sol_invoke_signed_rust` syscall; it takes no RefCell borrow in the SDK, and the runtime reads and updates the caller's account memory through raw pointers, not through the RefCell flags. `program::invoke` is `invoke_signed` with empty seeds (lib.rs:137). So when the boundary's `try_borrow_data` runs, no SDK guard is outstanding. The boundary therefore never reads lamports or data, and never calls data_len(), while invoke's internal borrows are live.

The pre-check does take both lamports and data mutably for each writable account, so a Ref or RefMut held by a caller on a writable CPI account makes invoke fail (R4).

### R4. Callers holding a RefMut or Ref across a boundary call

Deployed handlers: none. All production `try_borrow_data` bindings (pair_forest.rs 402, 432, 494, 556, 593, 641, 981, 1016, 3682; processor.rs 241, 496, 710; nullifier.rs 235; registry.rs 191, 195; history.rs 407; vault.rs 279, 293, 300, 469, 503, 510; verifier_dispatch.rs 61, 188; pair_dispatch.rs 157; pair_state.rs 120; pair_forest_dispatch.rs 169) are in leaf decode/plan functions that take no runtime parameter and make no CPI call, and the guard ends at the function (or match) end. The call chains that reach a boundary (settle_deposit_transfer_v1 -> invoke_copy_two_v1; fresh_deposit_page_v1, create_initialize_lane_if_needed_v1, create_initialize_accounts_v1, initialize_vault_account, create_checkpoint_account_if_needed_v1, the marker creation at processor.rs:863 -> create_or_allocate_*; settle_terminal_withdrawal_v1 -> invoke_signed_copy_two_v1) bind no Ref/RefMut: arguments are values (account_state_v1, fresh_account_values_v1) built as temporaries. `require_initialized_empty_vault` holds a Ref while calling account_state_v1, which reads key/owner/flags fields only (no borrow), and returns before any call. The write boundary is called only after the settle/create calls have returned.

So no deployed path makes invoke fail with AccountBorrowFailed because of a caller's guard. For the record, if a held Ref did occur it would give an AccountBorrowFailed error from the invoke pre-check (writable accounts) or from the boundary's try_borrow_data (only for a RefMut), not a panic.

Undeployed exception (pair_processor.rs, pair-afterstate-evidence): process_pair_withdrawal_with_verifier_v1 still takes `history_data`, `pool_data` and `marker_data` RefMuts at 543-548 and holds them across the CPI. Round 2f changed this file only at 554-564 (the call is now `invoke_signed_copy_two_v1(.., 0, 2)` and the delta check takes the copies). New consequence: if the vault or destination key were equal to the history page, pool or marker, the invoke pre-check (writable accounts) or the boundary's try_borrow_data would return AccountBorrowFailed, an error and not a panic; lamports() has no RefMut to conflict with. No lamports()/data_len()/data_is_empty() is evaluated by this function's own code while its RefMuts are alive. Same status as finding F1 of the earlier report: outside the confinement claim, true only because the feature is off.

### R5. Alias guards before each boundary

`require_unique_accounts` (processor.rs:350, pairwise key comparison, count <= 18) still runs at the start of each deployed handler, before any CPI read boundary and before any write:
- deposit: plan_deposit_transfer_v1, pair_forest.rs:1289, before prepare_deposit_writable_page_v1 (the creation boundary) and settle_deposit_transfer_v1 (invoke_copy_two_v1 at 1320 region), then write_deposit_accounts_v1.
- terminal: plan_pair_forest_spend_layout_v1, 1779 (called at 2420), before the marker creation (2477), the verifier CPI (2517) and settle_terminal_withdrawal_v1 (2303; boundary at 2734).
- initialize: 2939, first statement after the count check, before create_initialize_accounts_v1 (3231 onward) and the vault initialization boundary (processor.rs:820).
- checkpoint: 3608, before create_checkpoint_account_if_needed_v1 (3627).
Duplicate keys would share one RefCell (clones), so key uniqueness covers aliasing. Within a boundary the same account may still be passed twice in `account_infos` (payer, account, base, system, token program are distinct by the guard), and the only effect of an alias there would be two shared Refs, which is harmless. Even with the guard absent, no boundary or caller could panic on an accessor, per R2.
pair_processor (undeployed): no require_unique_accounts in the file, unchanged from before.

### R6. Findings and status

- F0 stands for round 2f at the deployed features: no lamports(), data_len() or data_is_empty() call can run while a RefMut on the same or an aliased account is alive. The new boundaries add shared borrows only, take lamports() under a data Ref (different RefCell, no mutable lamports borrow exists), and call neither data_len() nor data_is_empty().
- invoke's pre-check guards are statement-scoped (`let _ = ..?;`), so they are released before the CPI and cannot overlap the boundary's reads.
- No deployed caller holds a Ref or RefMut across a boundary. AccountBorrowFailed-instead-of-panic cases exist only in undeployed pair_processor (F1 unchanged; its boundary now also sits under the three held RefMuts).
- Round 2f test code (write-stage tests with an outstanding borrow, pair_forest.rs 7930+, 7991-7992, 8100-8101, and the differential tests) holds guards deliberately and is not production.
- Caveat on the comment at account_write.rs:30-33 ("no borrow of an account is live in the Pool at any call site"): true for deployed handlers as read above; false for pair_processor.rs.
- Not done: no build or test run; one-by-one reading of every function in the new 3554-line diff was by call-chain and by grep of borrow/accessor sites over the production ranges (pair_forest.rs < 3709, processor.rs < 1081, nullifier.rs < 339, registry.rs < 522, history.rs < 415, vault.rs < 765, pair_forest_dispatch.rs < 799), not line by line.
