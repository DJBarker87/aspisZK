# Round 2f review: INITIALIZE (AS8I), frozen 3d700effcab vs new 17ac974ab2e

Status: a reading of the two texts, with tests on listed inputs taken from the commit's own record. Nothing here is a proof. I ran no code. Features: r1-split-checkpoint implies pair-forest-account-evidence (Cargo.toml), so the AS8I arm is compiled in at the deployed set. Overflow checks off: no arithmetic in the initialize path changed (the only arithmetic is `end - start` in `write_range_fits_v1`, guarded by `start <= end`; all starts are 0).

Texts read: processor.rs (`process_instruction`, `dispatch_pool_instruction_v1`, `require_payer_and_system_program(_values)`, `plan_fresh_program_pda`, `create_or_allocate_pda(_with_rent)`, `require_initialized_empty_vault(_values)`, `plan_vault_initialization`, `initialize_vault_account`, `require_unique_accounts`, state/copy helpers), pair_forest.rs (`process_pair_forest_initialize_with_runtime_v1` and every stage helper, `require_program_owned_zeroed(_values)`, `zeroed_values_of_*`, `require_forest_mint_account`, `require_exact_account_count`), history.rs (`require_program_account(_values)`, `page_bytes_are_zero`), account_write.rs (all three boundaries). The frozen tree has no account_write.rs; the frozen `write_account_data_v1` does not exist there (frozen wrote through `try_borrow_mut_data` guards inside the handler).

## 1. Findings, ranked by on-chain effect

### 1A. Findings that can change an accept/reject, error code, written bytes or lamports moved at the deployed features

None found. For every check, CPI and write of initialize, I could not construct an input on which the NEW text returns a different result from the FROZEN text, other than the borrow-outstanding class below, which I read as unreachable for the reason in 2.

### 1B. Findings that could change an on-chain outcome only if a premise outside the diff fails (check, do not treat as established)

F1. Heap headroom on the all-created path (not a logic difference; an OOM abort would be a rejection the frozen program does not produce). The Pool uses the default 32 KiB SBF bump allocator, which never frees (no `request_heap_frame` or custom allocator in programs/aspis-pool; the 256 KiB frames are in probe binaries and harness tools only). NEW adds heap allocations on the path where master, 8 lanes and vault are all created: `data.to_vec()` per boundary copy (master 384 B, lanes 8 x 768 B = 6,144 B, vault 165 B twice: after create_account and after InitializeAccount3; payer copies are 0 bytes), plus the boxed `InitializeViewsV1` and `InitializeCreatedV1` (order of 2 to 3 KiB by my count of fields; I did not compute exact sizes). That is about 9 KiB extra on top of the frozen path, which already keeps nine boxed images (about 6.5 KiB) and per-lane boxed lane states. The record reports 24 LiteSVM initialize/deposit/checkpoint cases passing, including the all-created recorded case (97,596 to 102,351 CU), so the path ran to completion in that harness. The record does not state the heap frame that harness used or a heap high-water mark. Recommended check: a high-water number for the all-created initialize at the default frame. Not a finding of a bug; an unmeasured margin.

F2. Stack frames (same class). New helpers hold nine-element arrays of `AccountStateV1` (72 B each), `FreshAccountValuesV1`, `ZeroedValuesV1`; the record boxes the two big structs, and the LiteSVM run passed. I did not compute frame sizes from the ELF. Same recommendation: confirm the SBF linker reported no stack-frame overrun warning for `create_initialize_accounts_v1`, `read_initialize_views_v1`, `plan_initialize_accounts_v1`.

### 1C. Differences with no reachable on-chain effect (listed so they are not rediscovered)

D1. Borrow timing. Frozen: `master.try_borrow_mut_data()` and all eight lane mut-borrows are taken before the first write; any borrow failure means no write. NEW: nine sequential `write_account_data_v1` calls, each borrowing and releasing. Writes happen in the same order (master, lane 0..7) with the same bytes. Differs only if a borrow of master or a lane is outstanding at that point (frozen: `AccountBorrowFailed` and zero writes; NEW: `AccountBorrowFailed` after the earlier writes, which the failed transaction discards). Same error value. Nothing in the Pool holds such a borrow (the record's argument; I found no live `Ref` at that point in the new text: `zeroed_values_of_account_v1` and `account_copy_v1` drop their `Ref`).

D2. Read moves can change error vs. panic only with an outstanding borrow. `read_initialize_views_v1` runs `try_borrow_data` plus `lamports()` on master and 8 lanes before the first CPI. Frozen read the same fields after the creations. `lamports()` panics on an outstanding mut borrow; frozen would have returned an error first on some borrows. Same unreachable class; `require_unique_accounts` runs before, so no account appears twice.

D3. NEW inserts an extra reject, `initialize_writes_fit_v1` returning `InvalidFreshAccount`, before the first write. Its inputs are data lengths that `require_program_owned_zeroed_values` already forced equal to the image sizes, so it cannot fire when the zeroed checks passed. Frozen had `copy_from_slice` (panic on mismatch), also unreachable after the zeroed check.

D4. `require_unique_accounts` now returns `InvalidArgument` when `accounts.len() > 18` (frozen returned Ok for any count if the keys were distinct). In initialize, `require_exact_account_count(14)` runs first and rejects any count other than 14, so the new 18 limit is not reachable from AS8I. Not reviewed for the other handlers (they are other reviewers' lanes); worth the other handler reviewers confirming their exact-count check precedes it.

D5. `plan_fresh_program_pda`: frozen tested `data.iter().any(|b| *b != 0)`, NEW tests `!page_bytes_are_zero(&data)`; `page_bytes_are_zero` (present in frozen history.rs) is `data.is_empty() || (data[0]==0 && data[..n-1]==data[1..])`, which is "all zero" for every length. Same decision; this change is from an earlier round, not 2f.

D6. `process_instruction` was split (`dispatch_pool_instruction_v1`, `len < 4` check instead of `get(..4).ok_or`). Reading: same error (`InvalidInstructionData`), same position (after `set_return_data(&[])` and the stack-height gate), the `Rent::get()?` early exit still skips the second `set_return_data`. Earlier-round change.

### 1D. Items the record itself flags that I confirm by reading

- The infos handed to `InitializeAccount3` are fresh clones made after the vault creation. They share the data `Rc` and the lamports `Rc` with `accounts[...]`, and the owner reference points to the same input memory, so the boundary's copy at index 0 sees what the runtime wrote. This holds for the production runtime; the contract text correctly says "by key", not "by value passed".

## 2. Frozen-vs-new check table (initialize path, in order)

C = CPI. Error is what is returned; "same" means same value in my reading. Position is the step number in the handler.

| # | Step | Frozen error | NEW | Diff |
|---|------|--------------|-----|------|
| 1 | `process_instruction`: `set_return_data(&[])` | none | same | none |
| 2 | stack-height gate (solana only) | `CpiInvocationForbidden` | same | none |
| 3 | `len < 4` | `InvalidInstructionData` | same (explicit length test) | none |
| 4 | magic == AS8I, then `Rent::get()?` | sysvar error | same | none |
| 5 | `require_exact_account_count(14)` | `NotEnoughAccountKeys` (fewer), `InvalidArgument` (more) | same | none |
| 6 | `require_unique_accounts` | `InvalidArgument` | same (count already 14 so the new `>18` branch is unreachable) | D4 |
| 7 | `decode_forest_initialization_box_v1` | decoder error | same | none |
| 8 | `require_payer_and_system_program`: payer (signer, writable, not executable, system-owned) then system program (key, owner native loader, executable, not signer, not writable) | `InvalidPayer`, then `InvalidSystemProgram` | same, via `_values` on `AccountStateV1` | none |
| 9 | `require_token_program_account` | `InvalidTokenProgram` | unchanged | none |
| 10 | `require_forest_mint_account` (key/mint, token program id, owner, flags, `data_len`, then `parse_legacy_mint_v1`) | `InvalidMint`, then parse error | same; borrow scoped in a block | none |
| 11 | plan master (`plan_fresh_program_pda`) | `InvalidFreshAccount` (key, flags; wrong owner; wrong len or non-zero) | same | D5 |
| 12 | `plan_vault_initialization` (key/flags, else owner/empty, else `require_initialized_empty_vault`) | `InvalidVaultTokenAddress`, `UnsupportedTokenConfiguration` or parse error | same | none |
| 13 | plan lane 0..7 (address `?`, then `plan_fresh_program_pda`), early exit per lane | address error, `InvalidFreshAccount` | `plan_initialize_lane_v1` in lane order, same order | none |
| 14 | master image, then lane images 0..7 | `StateHistoryMismatch` | same order | none |
| 15 | NEW ONLY: `read_initialize_views_v1` (before first C) | n/a | `AccountBorrowFailed` only on an outstanding borrow; `lamports()` panic same class | D2 |
| 16 | master creation if System-owned: payer/system check, fresh check on master, `Rent::get()?`... | `InvalidPayer`, `InvalidSystemProgram`, `InvalidFreshAccount`; or C error | same order; `Rent::get()?` is first in both | none |
| 16a | lamports == 0: `create_account` (signed C), else transfer if deficit, `allocate`, `assign` | C error | same calls, same order; last call of each branch is the boundary | none |
| 17 | lanes 0..7 creation if System-owned, same sub-steps as 16 | same | same; payer owner from previous boundary copy | none |
| 18 | `initialize_vault_account`: return if already initialized; else create (as 16), then `InitializeAccount3` C | C error | same; the C is now `invoke_copy_v1(.., 0)` | none |
| 19 | `require_initialized_empty_vault` after C: key/owner/flags, then data parse, then token fields | `InvalidVaultTokenAddress`, parse error, `UnsupportedTokenConfiguration` | same body on (state with copied owner, copied data) | none |
| 20 | `require_program_owned_zeroed`: master, then lane 0..7 (`IncorrectProgramId` on owner; `InvalidAccountData` on executable or writable flag; then len / zero / rent: `InvalidFreshAccount`) | same | same order, values from copies (created) or pre-C views (not created) | none |
| 21 | acquire master and lane mut-borrows, then write | `AccountBorrowFailed` | no pre-acquire; `initialize_writes_fit_v1` first | D1, D3 |
| 22 | write master, lane 0..7 | none | same order, same ranges `0..384`, `0..768` | none |
| 23 | on `Err`: `set_return_data(&[])` | | same | none |

## 3. Form-V table (reads moved before the first CPI)

Calls in initialize, all passing `infos`:
- creation calls: `[payer (writable), account (writable), system (read-only, executable)]` and, for the seed-less path, no base.
- `InitializeAccount3`: `[vault (writable), mint (read-only), token_program (read-only, executable)]`.

The runtime refreshes lamports, owner and data only for writable non-executable accounts passed. So a V read is safe iff the account is passed writable to no earlier call, or the field is key/flags.

| Value read in `read_initialize_views_v1` | Account | Passed writable to an intervening C? | Field changeable by that C? | Used after which C | Verdict |
|---|---|---|---|---|---|
| flags and key (`states`, `payer`, `system_program`, `vault`) | all | payer: every creation; master: its creation; lane k: its creation; vault: its creation and `InitializeAccount3` | no (key, signer, writable, executable are never refreshed) | any | safe |
| owner of payer | payer | yes, every creation | creation of a PDA does not change the payer's owner in my reading, but the field is refreshable, so the NEW code does not use the pre-C value: it threads the boundary copy (`state_after_copy_v1`) | next creation | safe (B) |
| owner of system program | system | no (read-only) | no | all | safe |
| owner, lamports, data-empty of vault (`vault_fresh`) | vault | its own creation only, which is the first C that includes it | yes, but the value is consumed by `create_or_allocate_pda` before that call | its own creation | safe: read-before-C, no C passes the vault earlier |
| `fresh[0]` master (owner, lamports, data-empty) | master | its own creation only | yes | consumed at its own creation | safe |
| `fresh[1+k]` lane k | lane k | its own creation only; no earlier C passes it | yes | consumed at its own creation | safe |
| `zeroed[0]`, `zeroed[1+k]` (lamports, data len, zero test) | master, lane k | creation only (if System-owned at plan) | yes, but see below | step 20 only if NOT created; if created the value comes from the copy | safe: `created.created[i]` is `Some` exactly when `plan.*_preparation == CreateOrAllocate`, which is the branch where the account is passed to a C. When it is `None` the account is passed to no C in initialize. |

No V read relies on what a callee does to a writable account it is passed: every account that is passed writable and read afterwards is read from a boundary copy (payer owner, created master/lane, vault).

## 4. Index table (copy indices vs `account_infos` actually passed)

| Boundary call site | Boundary fn | `account_infos` passed | Indices | Positions named | Match |
|---|---|---|---|---|---|
| master/lane/vault creation, last call of each branch (`create_or_allocate_pda_with_rent`, create_account, or assign) | `invoke_signed_copy_two_v1` | `[payer, account, system_program]` | 0, 1 | payer, account | yes |
| `InitializeAccount3` (`initialize_vault_account`) | `invoke_copy_v1` | `[vault, mint, token_program]` | 0 | vault | yes |
| (not initialize) with-seed creation | `invoke_signed_copy_two_v1` | `[payer, account, base, system_program]` | 0, 1 | payer, account | yes |

Boundary bodies (account_write.rs): each makes one `program::invoke` or `invoke_signed` with its parameters, returns the call's error unchanged, then borrows data of each indexed element, then copies owner, lamports and data. Reading of the three: `invoke_copy_two_v1` and `invoke_signed_copy_two_v1` are identical except for the call; if `first == second` both borrows are shared, so no failure. Indexing is `account_infos[index]` with no bounds check: a call site passing an index past the end panics; at the three initialize sites the arrays are fixed-length (3 and 3) with indices 0 and 1, so no panic. `invoke_copy_two_v1` is not used by initialize (deposit only).

One ordering note for the boundaries: the data borrow and `to_vec` run after the call and before any check. If a check would have returned an error that precedes a borrow error in the frozen text, the frozen text never took the borrow; same unreachable class as D2.

## 5. Missed post-call reads (c)

Every read of lamports, owner, data_len or data after a CPI in initialize:
- step 16 to 18: inside `create_or_allocate_pda_with_rent`, after the last call nothing is read; the function returns the two copies.
- step 19: vault owner and data from the `InitializeAccount3` copy.
- step 20: owner, lamports, data len, zero test from copies (created) or from pre-C views (not created, passed to no C).
- step 22: `write_account_data_v1` borrows the live data of the account (a post-call read of data and of its current length, by design); the lengths used for `initialize_writes_fit_v1` come from copies or pre-C views and equal the image length after step 20.
No read after a CPI is taken from a stale copy of an account the CPI could have changed. Keys are used after C (`payer.key`, `account.key` in the instruction builders); keys are never refreshed.

## 6. What I did not do

I did not run the differential tests or the LiteSVM cases; I rely on the record for them. I did not review MockCpi's fidelity to the runtime (whether it applies updates only to writable non-executable accounts): the tests compare NEW against the frozen body under the same mock, so a mock that updates more than the runtime would hide a difference in V reads. That is the one place a test on listed inputs does not substitute for the runtime fact above.
