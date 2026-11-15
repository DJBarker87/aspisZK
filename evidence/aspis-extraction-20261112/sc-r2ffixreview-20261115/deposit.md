# R2F FIX re-read: DEPOSIT handler (Pool), scope "deposit"

HEAD READ: 43f80fd9d674de13ff952d2b94e1be9dc2096c40 (origin/aspis/r2f-cpi-read-20261114, PROVISIONAL; confirmed by rev-parse at read time).
Chain read: 093bd37aef4 (fix), 304f292cb4d, fda1d4e36a8, 43f80fd9d67. Reference: FROZEN 3d700effcab; earlier review baseline scratchpad/r2f/deposit.md (on 17ac974ab2e).
Method: a reading of the code at the four texts, tests read by name and body, nothing built or run (Mac only, no checkout). Deployed features: r1-split-checkpoint,
pair-forest-source-invariant-audit, pair-forest-source-result-invariant-audit; deposit-invariant-audit and history-page-invariant-audit OFF; overflow checks off.
Files: pair_forest.rs (deposit 1159-1560, write stage 1300-1450), processor.rs (create_or_allocate_pda_copy_v1, require_payer_and_system_program, plan_fresh_program_pda),
vault.rs, account_write.rs, history.rs, deposit_transport.rs.

## (A) Findings, ranked

### A1. Findings that can change an on-chain outcome (accept/reject, error code, written bytes, lamports): none found

On the paths read, a reading gives the frozen accept/reject decision, error value, written bytes and lamport movement. The four points that came closest:

1. The 43f80fd9d67 claim. Checked in full:
   - `deposit_page_write_v1(mode, writable_page_index, lane_key, inputs)` reads no account. Its inputs are the mode, a usize, `lane_account.key` (a key, never refreshed by a call) and the pre-call `inputs`. It builds
     fixed arrays through `new_root_page_prefix_two_v1` / `_one_v1` / `root_page_append_one_v1` (history.rs 345-405): `copy_from_slice` on equal-length constant ranges, `encode_digest_canonical`, no indexing by a variable, no `?`.
     It cannot return an error. The only arithmetic that varies is `64 + filled*32` and `filled + 1` (u16) in the same-page arm. `validate_lane_current_page` has already required `header.filled == slot+1`, and the same-page test
     `next_location.page == current_location.page` gives `slot+1 <= 255`, so `filled <= 255`: no wrap (overflow checks are off anyway), root_end <= 8256. No panic point.
   - It returns `writable_page_index` unchanged in all three arms. The index comes from `prepare_deposit_writable_page_v1`, which returns `FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX` (= 2) for FreshGenesis and ExistingSamePage and the literal 3 for FreshRollover.
     `mode` and the index come from the same `match mode` in the same call, so the pairing (genesis,2) (same,2) (rollover,3) cannot be broken at runtime. The write stage never receives a pair built any other way.
   - `&accounts[page_index]` in `write_deposit_accounts_v1` is reached only after `plan_deposit_transfer_v1` ran `require_exact_account_count` with 8 (same), 10 (genesis) or 11 (rollover). Index 2 or 3 is in range for all three. No panic. In prepare, rollover's own `accounts[3]` is also guarded
     (`accounts.len() <= 3` in the mode helper, before the count check, as in frozen's `accounts.get(3).ok_or(NotEnoughAccountKeys)`).
   - Order and error of the page-does-not-fit check. 093bd37aef4 / 304f292cb4d / fda1d4e36a8 / head all have: bytes decided, then lane length read (borrow), then page length read (copy or borrow), then lane fit test (InvalidAccountType), then page fit test
     (InvalidFreshAccount for genesis and rollover, InvalidAccountType for same page), then lane write, then page write. The match arms' errors are the same three values as in 093bd37aef4 (diffed by text). Unchanged, same order.
   - Frozen has no such error: `copy_from_slice` / slice indexing would panic. Unreachable at the deployed features (C3 below).
2. Token balance check after the Token CPI (vault.rs `validate_exact_deposit_delta_v1`): the data comes from `invoke_copy_two_v1(.., 0, 2)` on `[source, mint, vault, authority, token]` (exact_transfer_account_infos_v1 output = accounts[1],[0],[3],[2],[4] of `[mint, source, authority, vault, token]`),
   handed in the order (source_data, vault_data). Frozen order: key test (TokenBalanceDeltaMismatch), parse source, parse vault, mismatch test; head the same. Key comparisons in `exact_five_accounts` are written out in the same pair order as the frozen nested loop
   ((0,1),(0,2),(0,3),(0,4),(1,2),...,(3,4)), same first failing pair, same InvalidTokenAccount. Source and vault are passed writable (AccountMeta::new), so the runtime refreshes them and the copy is the post-call data.
3. Page creation / zeroed check (genesis and rollover): frozen ran `create_or_allocate_pda` (Rent::get first, then payer and System checks, account owner/data-empty check, CPIs), then `require_program_owned_zeroed(page)` reading the account. Head runs the same checks in the same order
   (`create_or_allocate_pda_copy_v1`: Rent::get, `fresh_account_creation_amounts_v1` = payer/system checks with payer.owner read from the account, then owner/data-empty; the payer is not re-read after any call), then `require_program_owned_zeroed_copy_v1` on the copy of `infos[1]` (page) taken right after the LAST call of the branch
   (create_account; or assign after transfer/allocate). Owner, lamports and data come from the copy; is_writable and executable come from the account (never refreshed). Errors: owner IncorrectProgramId, flags InvalidAccountData, length/zero/rent InvalidFreshAccount, same order. `account_lamports` was read twice in frozen with no call between; once in head.
   The precreated-page (ProgramOwnedZeroed) branch calls `require_program_owned_zeroed` directly on the account; no call precedes it. The payer/System check before the branch runs in both branches, as frozen.
4. Written bytes. Fresh page: only the 128 / 96-byte prefix is written, not the whole page. Same final page only because the page is entirely zero at that point (checked on the copy or the account) and no later call is passed it. Tests `fresh_prefix_equals_frozen_writer_on_zeroed_page` (400 listed cases) and
   `append_one_equals_frozen_writer` (every filled value 0..255) compare against `write_new_page_unchecked` / `append_roots_unchecked` on listed inputs. The frozen genesis call is `write_new_page_unchecked(page, lane_key, 0, 0, [lane.tree.root, append.root])` and the helper is `new_root_page_prefix_two_v1(lane_key, 0, 0, &lane.tree.root, &append.root)`; rollover `(next_page_number, append.root_sequence, [append.root])` against `new_root_page_prefix_one_v1(lane_key, next_page_number, append.root_sequence, &append.root)`. Arguments match by reading.
   Same-page append writes root then filled counter, as `append_roots_unchecked`.

### A2. Reorderings and deviations that cannot change an outcome at the deployed features (reading)

- B1. `exact_transfer_account_infos_v1` runs after the page creation (in `settle_deposit_transfer_v1`) instead of before the payer checks. Its only check is `exact_five_accounts` on the same 5-slice that stage 3 already passed; keys and length cannot change in a call. Cannot fail there.
- B2. Frozen took `try_borrow_mut_data` on lane and page before the Token CPI (error AccountBorrowFailed). Head takes the borrow inside `write_account_data_v1` after the balance check, and the range-check length reads use `try_borrow_data`. A difference needs a live borrow of lane or page across the handler; decoders drop theirs, keys are unique, no guard is held (reading). The error would move from before to after the Token CPI only in that case. Unreachable at the deployed features.
- B3. `account_data_len_v1(lane)` is a new read at the write stage (frozen: none). Lane is passed to no call (reason (i)).
- C3. `write_deposit_accounts_v1` returns InvalidAccountType / InvalidFreshAccount where frozen would panic, only if the lane data length != 768 or the page length is too short at the write. Lane length is pinned by `decode_pool_v1_pair_forest_lane_state_v1` before any call and the lane is passed to no call. Page length: created page = 8,256 by the System instruction; precreated page by `plan_fresh_program_pda` and `require_program_owned_zeroed`; same page by `validate_root_page_bytes`; none is passed to a later call. No accepted input reaches it (reading). Test `deposit_write_stage_errors_and_borrowed_accounts` exercises it with the page index of each mode (indices 2, 2, 3) on listed lengths.
- C4. Heap (see F1 below and D1): +8,256 bytes on created-page paths, +330 on every deposit (two 165-byte token copies).

## (B) Read-position table (every read of a field a call CAN change, plus every read moved vs frozen, in deposit scope)

Head line numbers are pair_forest.rs / processor.rs / vault.rs / account_write.rs at 43f80fd9d67 (pf = pair_forest.rs).

| handler | file:line at head | account | field | call(s) before it | reason claimed / found | verdict |
|---|---|---|---|---|---|---|
| deposit | pf 1264-1266 (`select_deposit_page_mode_v1`, 1480+) | page | owner, data_is_empty, data (zero scan) | none | no call precedes | holds (frozen position, before any call) |
| deposit | pf 1257 `plan_deposit_transfer_v1` -> vault.rs plan (252-338) | mint, source, vault | owner, executable, is_signer, is_writable, data (parse) | none | no call precedes | holds |
| deposit | pf 1263-1308 prepare, payer/system check, genesis `accounts[8..9]`, rollover `accounts[9..10]` | payer, System program | owner, is_signer, is_writable, executable, key | none (first read) | none precedes | holds |
| deposit | processor.rs 664-690 `create_or_allocate_pda_copy_v1` -> `fresh_account_creation_amounts_v1` (payer re-check, page owner/data_is_empty/lamports) | payer, page, System | owner, flags, lamports, data len | none (creation is the first call) | none precedes | holds (read once before first CPI; frozen read lamports twice, no call between) |
| deposit | processor.rs 690-720 (`account_lamports`, deficit) | page | lamports | transfer in prefunded branch (call changes page lamports) | the deficit uses the value read BEFORE the transfer, as frozen (both frozen reads precede any call) | holds |
| deposit | pf 1292-1296 `require_program_owned_zeroed_copy_v1` / pf 435-453 | page (created) | owner, lamports, data (length, zero scan) | create_account, or transfer+allocate+assign (page passed writable, non-executable) | CALL CAN CHANGE; value comes from the copy of `infos[1]` taken after the last call (`invoke_signed_copy_v1` index 1) | holds |
| deposit | same | page (created) | is_writable, executable (flags test in `require_program_account_owner_v1`, history.rs 78-94) | same | reason (iii), read from the account | holds |
| deposit | pf 1296 / 1331 (`Some(page_copy.copied_data.len())`) | page (created) | data length | same | from the copy | holds |
| deposit | pf 1311-1318 `require_program_owned_zeroed(current_page \| next_page)` (precreated) | page | owner, flags, data, lamports | none (creation call not made on this branch) | no call precedes | holds |
| deposit | pf 1304-1319 `accounts[3]`, seeds `lane_account.key` | lane, next page | key | creation | reason (iii) | holds |
| deposit | pf 1280-1284 (`exact_transfer_account_infos_v1`, moved after the creation) | mint, source, authority, vault, token | key, len of slice (clone of the AccountInfo shares the Rc) | page creation (passes payer, page, System only) | reason (i): none of the five is in the creation's list; only keys read | holds |
| deposit | pf 1284-1289 `invoke_copy_two_v1(.., 0, 2)` then `validate_exact_deposit_delta_v1` (vault.rs 733-763) source, vault | source, vault | data (amount, mint, authority) | Token TransferChecked (writable, not executable) | CALL CAN CHANGE; copy of index 0 (source) and 2 (vault) after the call, parsed in frozen order | holds |
| deposit | vault.rs 744-750 | mint, source, authority, vault, token | key | Token CPI | reason (iii); mint and authority also passed read-only: (ii) | holds |
| deposit | pf 1338-1344 `account_data_len_v1(lane_account)` | lane | data length | page creation, Token CPI | reason (i): lane is in neither call's account_infos; also decoded earlier (length pinned to 768) | holds |
| deposit | pf 1344-1346 `created_or_account_data_len_v1` | page (not created: same page, precreated, rollover precreated) | data length | Token CPI | reason (i): page is not in the Token call's list; no creation call on this branch | holds |
| deposit | same | page (created) | data length | creation | from the copy | holds |
| deposit | pf 1364-1398 `deposit_page_write_v1` args: `lane_account.key`, `inputs.lane.tree.root`, `inputs.append.root`, `header` | lane, (decoded values) | key; values decoded before the first call | creation, Token CPI | key reason (iii); decoded values are Rust values (lane, master not passed to any call: (i)); header decoded from the page before any call, the page is not passed to the Token call and was not created on the same-page branch | holds |
| deposit | pf 1347-1365 `write_account_data_v1(lane/page, ..)` | lane, page | data (write, not a read of a changeable field) | Token CPI, creation | writes go through the account's own Rc; lane/page lengths from the rows above | holds |
| deposit | account_write.rs invoke_copy_v1 / copy_two_v1 / signed_copy_v1 copy bodies | called accounts | owner, lamports, data | the call just made | these are the boundary reads themselves | holds (reads the refreshed accounts, writable ones only) |

No read in deposit scope of owner, lamports or data of a payer, System program or Token-call account remains outside a copy or a reason. The payer's owner, lamports and data are not read after any call.

## (C) F1 and F2 status in deposit scope

- F1 (copy of an account's full data before its owner/key check; large account aborts on the 32 KiB heap where frozen returns a registry error): the deposit has no registry accounts and no copy before an owner/key check on an account of unbounded size.
  Each copy's size is bounded before the allocation by a check that precedes the call:
  - page copy (8,256 bytes): taken only after a creation call. The creation precondition `data_is_empty()` (plan stage and `fresh_account_creation_amounts_v1`) and the System instruction's own space argument (`POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES`) make the post-call length exactly 8,256. It is taken before the owner check of the copy, but the size does not depend on any caller-controlled length.
  - source and vault copies (165 bytes each): `parse_legacy_token_account_v1` requires length 165 in stage 3, before any call; the Token program does not change a token account's length.
  Closed in deposit scope (reading). Heap total not measured here; see D1.
- F2 (payer's full data copied at the creation boundary; a large-data System-owned payer turns accept into abort): the deposit's creation boundary is `invoke_signed_copy_v1(.., 1)`, which copies the page only. The payer's owner, lamports and data are never copied or read after the call. Closed in deposit scope (reading). Attempt to build a differing input: a System-owned payer with 10 MiB of data, prefunded and not prefunded page, genesis and rollover. Head allocates the page copy only; the payer's data is untouched, accept stays accept. No differing outcome found.

## (D) Could not decide

- D1. Peak heap of the deposit at head. I did not build or run anything. A rough reading gives about 12 KiB for genesis/rollover with page creation (8,256 page copy + 330 token copies + boxes of master, lane, next lane image, instructions, entrypoint's account vector and Rc cells for at most 11 accounts), well under 32 KiB, and the +8,586 over frozen is added only after `require_exact_account_count` (so at most 11 accounts) and is size-independent of the instruction payload (the decoder borrows the instruction data, no copy). This is an estimate. The `pool-heap-measure-audit` feature the commit adds would give the figure, and I saw no recorded measurement for the deposit at head in the record I read (the lane README on future-version describes 17ac974ab2e, not the fix).
- D2. Stack frame of `write_deposit_accounts_v1` and `deposit_page_write_v1` on SBF (a `RootPageWriteV1` of up to about 136 bytes is returned by value in a tuple with a usize and an error). Not measured; the SBF build would warn on a frame over the limit. 43f80fd9d67 adds one usize to the tuple.
- D3. Real runtime behaviour of the length refresh in the created page copy (length changes from 0 to 8,256 inside the call). It rests on the cpi.rs:1234 trust row and on LiteSVM genesis cases recorded for 17ac974ab2e (+481 / +468 / +248 CU), not on a run at head by me. I cannot say whether those cases were re-run at head.

## (E) Test gaps

- T1. No test passes a (mode, page_index) pair that disagrees (genesis with 3, rollover with 2). The pairing is by construction (same `match mode` in prepare), so a mismatch is unreachable, but the new parameter makes it expressible. A test where `deposit_page_write_v1` is fed each mode with the index returned by `prepare_deposit_writable_page_v1` on the full handler is covered by the `vault_deposit_*` tests only for the cases they construct.
- T2. LiteSVM covers genesis only (created, prefunded, precreated); rollover creation and same page are native tests on `MockCpi`. `MockCpi` models System/Token effects under the "refresh only writable, non-executable passed" rule the fix added, not the agave code itself.
- T3. No differential test of the full deposit handler against the frozen handler body on the page-creation paths with an adversarial payer (large data, `is_signer` toggles); the payer paths are covered by `create_or_allocate_pda_with_rent` differentials (4,800 runs per the lane record for 17ac974ab2e) and by reading.
- T4. The tests named in the commit message ("native tests 102 passed", R2F-fix-test-6) were not seen by me; I read the sources only.
