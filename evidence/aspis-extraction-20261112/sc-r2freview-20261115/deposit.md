# R2F review: DEPOSIT handler (AS8D), frozen 3d700effcab vs NEW 17ac974ab2e

Status: a reading of the code, plus the tests the record lists. Nothing here is a proof. Deployed Pool features assumed:
r1-split-checkpoint, pair-forest-source-invariant-audit, pair-forest-source-result-invariant-audit (so
`pair-forest-deposit-invariant-audit` and `pair-forest-history-page-invariant-audit` are OFF in the deposit path).
Overflow checks off. Texts read: `pair_forest.rs` (process_pair_forest_deposit_with_runtime_v1 and the stage helpers),
`processor.rs` (create_or_allocate_pda*, account_state_v1, plan_fresh_program_pda), `vault.rs`, `account_write.rs`,
`history.rs` (page prefix/append builders, require_program_account_values).

## Findings, ranked by on-chain effect

### A. Findings that can change an on-chain outcome (accept/reject, error, written bytes, lamports): none found

On the inputs and paths read, every accept/reject decision, error value, written byte and lamport movement of the deposit
handler is the frozen one. The points that came closest, each closed by a reading:

1. Token-balance check (the vault/source amounts). Plan reads source/vault amounts BEFORE any call (stage 3, as frozen:
   plan precedes the page creation in both). After the Token CPI the check now runs on the copies of `transfer_infos[0]`
   (source) and `transfer_infos[2]` (vault). `exact_transfer_account_infos_v1` builds `[source, mint, vault, authority,
   token]` (vault.rs 383-388: accounts[1], [0], [3], [2], [4] of the `[mint, source, authority, vault, token]` slice), so
   indices 0 and 2 are source and vault, and they are handed to `validate_exact_deposit_delta_v1(.., source_data,
   vault_data)` in that order. Source and vault are writable in the transfer instruction (`AccountMeta::new`) and the
   plan requires them writable-token-owned, so the runtime refreshes their data in the clones passed; the copy is taken
   after the call. Parse order (source then vault), key checks and mismatch test are in the frozen order. Key reads
   (mint, source, authority, vault, token program) stay on the accounts: keys never change in a call.
2. Form V reads moved before the first call: none of them is on an account any CPI of this handler can change.
   - Handler CPIs: System create_account (or transfer, allocate, assign) with infos `[payer, page, system]`; Token
     TransferChecked with infos `[source, mint, vault, authority, token]`. `require_unique_accounts` makes all keys
     distinct, so the lane, the master, the current page (rollover), the other page are in neither list.
   - `lane_account.data_len()` (new, before the first CPI): lane is in no call's account_infos. OK.
   - payer/system/page `account_state_v1` and `fresh_account_values_v1(page)`: read immediately before the creation, which
     is the first CPI; no call precedes them. Same instant the frozen `create_or_allocate_pda_with_rent` read them.
   - Existing same page `data_len()`: read in the page stage, before the token CPI; page is not passed to it.
3. Post-create check on the page (genesis, rollover): owner, lamports, data length and zero-ness come from the copy of
   `infos[1]` (page) returned by the last call of the branch (create_account; or assign after transfer/allocate). The
   frozen code read the same four things from `AccountInfo` after the same call. Key/is_signer/is_writable/executable come
   from the pre-call state (never refreshed by a call). `deficit` and the `lamports()==0` branch use the pre-call lamports,
   as the frozen code (both of its reads were before any call).
4. Written bytes. Fresh page: only the header-and-roots prefix is written (96 / 128 bytes) where the frozen
   `write_new_page_unchecked` rewrote the whole page. Same bytes only because the page is all zero at write time: that is
   checked by `require_program_owned_zeroed*` (copy or direct) and the page is passed to no later call. Test
   `fresh_prefix_equals_frozen_writer_on_zeroed_page` (400 cases) and `append_one_equals_frozen_writer` (every filled
   value 0..255) check the builders against the frozen writers on listed inputs. Same-page append writes root then filled
   counter, as frozen.

### B. Reorderings that exist but cannot change which error is returned (reading)

| # | Move | Why no outcome change |
|---|------|-----------------------|
| B1 | `exact_transfer_account_infos_v1` (frozen: before payer checks) now runs after the page stage, inside settle | Its only check is `exact_five_accounts` on the same 5-slice that `plan_legacy_deposit_transfer_from_identity_v1` already passed (stage 3: it calls `exact_five_accounts(accounts)?` first). Length and keys cannot change in a call. Cannot fail at the new position. |
| B2 | Frozen took `lane_account.try_borrow_mut_data()` and `page.try_borrow_mut_data()` (error AccountBorrowFailed) before the token CPI; NEW takes the mutable borrow only inside `write_account_data_v1`, after the balance check | `try_borrow_mut_data` does not test is_writable. A failure needs a live borrow; none is live (decoders drop theirs; keys are unique so no Rc aliasing). Only difference: a would-be borrow error moves from before the token CPI to after it. Not reachable on chain. |
| B3 | `require_program_owned_zeroed` now reads values (borrow error, data scan) before the owner/flags test | Reading is pure; owner/flags error still comes first; borrow error needs a live borrow. |
| B4 | Seeds are computed before the `preparation == Create` test (frozen: inside it) | Pure, cannot fail. |
| B5 | 2d range checks run before the lane write (frozen: `copy_from_slice` panic/ slice-index panic after it) | See C. Unreachable at the deployed features. |

### C. Divergence only on unreachable inputs (note, not an outcome change)

- `write_deposit_accounts_v1` returns `InvalidAccountType` (lane) / `InvalidFreshAccount` or `InvalidAccountType` (page)
  where the frozen code would panic (`copy_from_slice` length mismatch, or slice index) . Reached only if lane data length
  != 768 or page length != 8,256 at the write. Lane: `decode_lane_account` -> `decode_pool_v1_pair_forest_lane_state_v1`
  rejects any other length. Page: fresh path requires `data_len == exact_bytes`; same-page path
  `validate_root_page_bytes` requires `data.len() == PAGE_BYTES`. With the audit features off (and on: their decoders also
  check length) no accepted input reaches it. If the lane image were longer than the account, frozen
  `copy_from_slice` would panic while NEW would write a prefix; length equality is what excludes this, and it is enforced by
  the decoders only.
- Heap: `account_copy`-style `to_vec` on the created page adds 8,256 bytes (plus two ~165-byte token copies and the payer
  copy) to a bump allocator that never frees (default 32 KiB heap, no custom allocator found in programs/aspis-pool).
  Fixed sizes: lane 768 + master 384 + boxes + 8,256 is well under 32 KiB by my estimate, and LiteSVM ran the deposit with
  the genesis page created, prefunded and precreated (identical outcomes, +481 / +468 / +248 CU). Same-page and rollover
  deposits were run only in native MockCpi tests, not in LiteSVM (rollover adds no allocation beyond genesis by reading).

### D. Coverage gaps worth stating
- LiteSVM covers genesis only (created / prefunded / precreated). Rollover creation and same page: native tests only
  (`vault_deposit_rollover_*`, `x2f_*` write-stage tests). The prefunded rollover branch (transfer, allocate, assign) uses
  the same helper as genesis.
- The record's frozen-body differential tests use `MockCpi`, which applies System/Token effects as modelled, not the
  agave refresh rule. Behaviour under the real runtime rests on the trust row (cpi.rs:1234) and the LiteSVM genesis cases.

## Table (a): deposit check/CPI order and errors

Legend: F = frozen, N = NEW. Row numbers are in frozen order.

| # | Step | Error | F pos | N pos |
|---|------|-------|-------|-------|
| 1 | decode deposit instruction | InvalidInstructionData | 1 | 1 |
| 2 | accounts[0] master, [1] lane, [2] current page present | NotEnoughAccountKeys | 2 | 2 (explicit length tests, same order) |
| 3 | decode master: program account (IncorrectProgramId / InvalidAccountData), signer (InvalidAccountData), borrow, decode (InvalidAccountType), address (InvalidPoolStateAddress) | as listed | 3 | 3 |
| 4 | commitment, deposit lane | NonCanonicalLeaf | 4 | 4 |
| 5 | lane in initialized mask | StateHistoryMismatch | 5 | 5 |
| 6 | decode lane (writable) | per decoder | 6 | 6 |
| 7 | tree not full | TreeFull | 7 | 7 |
| 8 | pair leaf | NonCanonicalLeaf | 8 | 8 |
| 9 | prepare append | StateHistoryMismatch | 9 | 9 |
| 10 | page mode: genesis test (account_is_zeroed_program_page borrow), plan_fresh_program_pda (InvalidFreshAccount), validate_lane_current_page (several), rollover filled check (StateHistoryMismatch), accounts[3] present (NotEnoughAccountKeys), plan_fresh next page | as listed | 10 | 10 (named helper, same order) |
| 11 | exact account count (NotEnoughAccountKeys / InvalidArgument), unique keys (InvalidArgument) | | 11 | 11 |
| 12 | token program account | InvalidTokenProgram | 12 | 12 |
| 13 | transfer plan (token program, mint, token-owned, authority, parse source, parse vault, TokenAccount mismatch, vault address, vault authority, unsupported config, InsufficientDepositFunds, ArithmeticOverflow) | as listed | 13 | 13 |
| 14 | exact_transfer_account_infos_v1 | (cannot fail after 13) | 14 | MOVED to 20 |
| 15 | N only: `lane_account.data_len()` read | none | - | 14 (new) |
| 16 | payer and System program checks | InvalidPayer / InvalidSystemProgram | 15 | 15 |
| 17 | (if System-owned) Rent::get; payer/system re-check; fresh-account test; CPI create_account, or [transfer, allocate, assign] | Rent err; InvalidPayer; InvalidSystemProgram; InvalidFreshAccount; CPI error | 16 | 16 (last call is a CPI read boundary) |
| 18 | require_program_owned_zeroed on writable page (owner IncorrectProgramId; flags InvalidAccountData; borrow; length/zero/rent InvalidFreshAccount) | as listed | 17 | 17 (on pre-call flags + copy values) |
| 19 | F only: mutable borrows lane, page | AccountBorrowFailed | 18 | removed (taken in the write) |
| 20 | N only: build token infos (see 14) | | | 18 |
| 21 | Token CPI | CPI error | 19 | 19 (CPI read boundary, copies 0 and 2) |
| 22 | validate_exact_deposit_delta_v1 (exact_five; key test TokenBalanceDeltaMismatch; parse source; parse vault; mismatch) | as listed | 20 | 20 (on copies) |
| 23 | N only: range checks (lane then page) | InvalidAccountType / InvalidFreshAccount | - | 21 (unreachable) |
| 24 | write lane image; write page (prefix or append) | borrow error | 21 | 22 |

Diff: row 14 moves (B1); row 19 removed (B2); rows 15 and 23 added (pure read; unreachable check). Nothing else reorders
any error-producing step.

## Table (b): reads moved before the first call

| Read | Account | Passed writable to an intervening CPI? | Can that CPI change it? | Verdict |
|------|---------|------|------|------|
| lane data_len | lane | no (lane in no infos) | no | safe |
| payer state, system state, page state/values (owner, lamports, data-empty, flags) | payer, system, page | read just before the creation = the first CPI | n/a (no earlier call) | safe |
| existing same-page data_len | current page | not in Token infos | no | safe |
| fresh page (ProgramOwnedZeroed) values, direct | page | no call precedes | n/a | safe |
| plan reads of source, vault, mint | token accounts | not in System infos; plan precedes both CPIs in F and N | n/a | unchanged from frozen |
| vault/source amount AFTER Token CPI | source, vault | yes, writable | yes (amounts) | taken from copies after the call, as frozen read after the call |

## Table (c): missed post-call reads
After the System creation: page owner, lamports, data (copy). Payer and system program are not read again.
After the Token CPI: source/vault data (copy); keys (immutable). Lane and page are not read; the write reads only
`lane_account.key` and writes through the boundary. No post-call read of an account field outside a copy found.

## Table (d): copy indices
| Call | account_infos | indices | meaning | matches use |
|------|---------------|---------|---------|-------------|
| create_account / assign (`invoke_signed_copy_two_v1`) | `[payer, page, system]` | 0, 1 | (payer copy, page copy) | `let (_, created)` takes the page |
| Token transfer (`invoke_copy_two_v1`) | `[source, mint, vault, authority, token]` | 0, 2 | (source, vault) | passed to `validate_exact_deposit_delta_v1(source_data, vault_data)` in that order |

## Table (e): 2d range-check lengths
| Length | Value source | Account touched by any later call? | Equals what the write sees? |
|--------|--------------|------------------------------------|-----------------------------|
| lane | `lane_account.data_len()` before first CPI | no | yes (lane passed to no call); also pinned to 768 by the decoder |
| page, created | `created_values.zeroed_data_len` = copy length after the create call | no (Token CPI excludes the page) | yes; must equal 8,256 to pass the zeroed check |
| page, precreated fresh | `page.data_len()` after the zeroed check, before Token CPI | no | yes |
| page, same page | `current_page.data_len()` in page stage | no | yes; pinned to 8,256 by `validate_root_page_bytes` |
