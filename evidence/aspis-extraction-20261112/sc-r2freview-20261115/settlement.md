# Round 2f, SETTLEMENT handler (ASQ8): FROZEN 3d700effcab vs NEW 17ac974ab2e

Scope read: pair_forest.rs (terminal path, layout, decoders, write stage), pair_forest_dispatch.rs, processor.rs
(marker creation, dispatch entry, runtime trait), nullifier.rs, vault.rs (withdrawal plan, infos, delta), registry.rs
(authentication), history.rs (page writes), account_write.rs (new). Deployed features assumed: r1-split-checkpoint,
pair-forest-source-invariant-audit, pair-forest-source-result-invariant-audit; overflow checks off.
Wording: these are readings of the source and tests on listed inputs. Nothing here is a proof. I ran no tests.

## Findings, ranked by on-chain effect

### F1 (changes an error value, reject to reject): unvalidated registry/entry data is copied to the heap before any check
`read_terminal_dispatch_views_v1` (pair_forest_dispatch.rs, called from `prepare_terminal_marker_v1` before the marker
creation) does `accounts[i].try_borrow_data()?.to_vec()` for registry_accounts[0] and [1]. The frozen code only borrowed
the data, and only after `require_readonly_registry_*` (owner/flags) and the address check had passed
(registry.rs frozen v1 lines ~190-200; v2 decodes after the owner check). These two accounts are attacker-chosen
(account slots in the transaction); nothing before this point validates their owner or size (the layout checks only
count, uniqueness and the page/lane accounts).
Effect: with the default Solana bump allocator (32 KiB, no free; Pool uses `entrypoint!` with no custom heap) an
account in either slot whose data is larger than the free heap (roughly 20 KiB and up, up to 10 MiB for an allocated
account) aborts the program with an allocation failure. Frozen returned InvalidVerifierRegistry (owner mismatch) or
InvalidVerifierRegistryAddress / InvalidVerifierEntry... for the same input. Both reject; the error code and the
position (now before the marker CPI) differ. A well-formed registry (256 bytes) is unaffected. The README's
"not reachable differences" section lists only outstanding-borrow cases and does not mention heap.
Not covered by the listed tests: the 4,000-input dispatch differential uses constructed small data, no oversized slot.
Fix shape (for the lead): copy only after the owner/flags check, or store the data length and borrow later; or bound the
copy (registry <= 256 bytes) and treat longer data as the frozen decode error.

### F2 (heap/CU only, accept to reject in a very narrow case): payer data is copied by the marker-creation boundary and discarded
`create_or_allocate_with_seed_with_rent` (processor.rs) calls `invoke_signed_copy_two_v1(.., 0, 1)` and the caller keeps
only copy 1 (`let (_, created) = ...`). Copy 0 is the payer's owner, lamports and full data (`to_vec`). The payer check
requires owner System, signer, writable, not executable; it does not require empty data. A System-owned payer with data
(a nonce account, 80 bytes, or a keypair account made large by `allocate`) is copied. Frozen made no copy.
When it matters: only if the marker already has lamports with deficit 0 (so no Transfer CPI, which the System program
rejects for a `from` that carries data) and the payer's data exceeds the free heap. Effect is on the submitter's own
transaction only (frozen accepted, NEW aborts for out of memory). Fix shape: add a one-copy boundary for the last call
(index 1 only), as `invoke_copy_v1` already is for index 0.
The same shape applies to the initialize handler (not in this lane).

### F3 (no outcome change at the deployed set, but a reordering): the three mutable borrows now follow the Token CPI
Frozen: `try_borrow_mut_data` of lane, page, marker taken after result validation and held ACROSS the withdrawal
`invoke_signed`, then the delta check, then the writes. NEW: each borrow is taken inside `write_account_data_v1` after the
CPI and delta check. Which error is returned changes only if one of those three accounts has an outstanding borrow
(AccountBorrowFailed would now come after TokenBalanceDeltaMismatch/CPI errors instead of before them). Nothing in the
Pool holds a borrow there; the three accounts are not in the Token CPI's metas, and `require_unique_accounts` rejects
aliases. I found no reachable input. Also, three new error returns (InvalidAccountType lane, page_error,
InvalidNullifierMarkerAccount) sit between the delta check and the first write where frozen would have panicked in
`copy_from_slice` on a length mismatch. Lane length is fixed by the lane decoder, the page by
`account_is_zeroed_program_page` (exact length checked: `data_len() != PAGE_BYTES`) or `validate_root_page_bytes`
(`len != PAGE_BYTES`), the marker by classify (`len != 208`). I found no accepted input that reaches them.

### F4 (written bytes, same on the inputs I checked): a fresh page now receives only its prefix
Frozen `write_new_page_unchecked` zeroed the whole page then wrote the header and roots. NEW writes the 96/128-byte prefix
only (`new_root_page_prefix_one/two_v1`, same header bytes: byte 7 and 58..64 zero). Equal only if the page is entirely
zero at write time. Genesis and rollover pages are checked all-zero in `plan_pair_forest_spend_layout_v1`
(`account_is_zeroed_program_page`, exact length) before the first CPI, and the page is passed to no CPI (marker creation
infos [payer, marker, master, system]; verifier infos [proof, master, checkpoint, lane, registry, entry, verifier
checkpoint, verifier program], all read-only metas; Token infos [vault, mint, destination, authority, token program]).
So the zero premise holds from the layout check to the write. This depends on the page not being among those lists,
which `require_unique_accounts` enforces by key. (This change predates 2f; it is in frozen-to-NEW scope.)

### No finding: form-V reads (item b), post-call reads (item c), copy indices (item d). See sections 2 to 4.

## 1. Check order and errors (item a)

Frozen order (process_pair_forest_terminal_with_verifier_v1) and NEW (process_pair_forest_terminal_with_host_v1 and its
stages). "CPI n" marks calls. Rows where NEW differs are marked DIFF.

| # | Check / call | Error | Frozen | NEW |
|---|---|---|---|---|
| 0 | process_instruction: clear return data; stack height != 1; len < 4; magic ASQ8; Clock::get; Rent::get | CpiInvocationForbidden; InvalidInstructionData; sysvar errors (return directly, no second clear) | same | same (dispatch moved into a helper; `get_stack_height` via `runtime_stack_height_v1`, same syscall on chain; `?` errors still bypass the second clear) |
| 1 | split bump hints | InvalidInstructionData | yes | same (match instead of ok_or) |
| 2 | decode request | decode error | yes | same |
| 3 | accounts[0], [1], [2] present | NotEnoughAccountKeys | `first()/get(1)/get(2)` before decode | length checks in the same order, before decode master |
| 4 | decode master (signer, borrow, decode, bump/address) | InvalidAccountData, InvalidAccountType, ... | yes | same (borrow written as match) |
| 5 | decode checkpoint | as frozen | yes | same |
| 6 | output lane from nullifier | NonCanonicalLeaf | yes | same |
| 7 | decode lane (address, bytes, frontier) | InvalidPoolStateAddress, InvalidAccountType, StateHistoryMismatch | for-loop with `?` | while-loop with a failure flag: first failing level and its error preserved (reading) |
| 8 | validate request accounts | VerifierDispatchIdentityMismatch etc. | yes | same (shift amount u32) |
| 9 | transfer carrying custody hints | InvalidInstructionData | yes | same |
| 10 | layout: TreeFull; accounts len; page checks; unused hint; overflow; exact count; unique | TreeFull, NotEnoughAccountKeys, InvalidFreshAccount, StateHistoryMismatch, InvalidInstructionData, ArithmeticOverflow, count error, InvalidArgument | yes | same text modulo `get().ok_or()` to length checks |
| 11 | payer / System program checks | InvalidPayer, InvalidSystemProgram | on accounts | same, on values read at the same point (no call yet) |
| 12 | marker plan: address; classify (flags, owner, len, zero/decode) | InvalidNullifierMarkerAddress, InvalidNullifierMarkerAccount, NullifierAlreadyConsumed | borrow only on the program-owned branch | borrow taken first on every branch (DIFF only under an outstanding borrow) |
| 13 | withdrawal plan: exact five (len, 10 key pairs), amount, token program, mint, owners/flags, authority, destination key, vault/dest parse, vault address, mint/authority, token config, arithmetic | NotEnoughAccountKeys/InvalidArgument, InvalidTokenAccount, InvalidWithdrawalAmount, InvalidTokenProgram, InvalidMint, InvalidVaultAuthority, InvalidDestinationTokenAccount, InvalidVaultTokenAddress, UnsupportedTokenConfiguration, InsufficientVaultFunds, ArithmeticOverflow | yes | same order (authority checks moved to a helper; `data_is_empty` evaluated first, cannot fail) |
| 13a | DIFF: read dispatch views (registry/entry data copied, owners/flags of 8 accounts), lane/page data_len, marker/payer/system state | only borrow errors; see F1 for OOM | not present | NEW, before CPI 1 |
| 14 | CPI 1: marker creation (System create_account_with_seed, or Transfer + allocate_with_seed + assign_with_seed); re-check on copy; rent exempt | InvalidFreshAccount, payer errors, CPI error, InvalidNullifierMarkerAccount | re-read `marker_account` | boundary copy of last call, index 1 (marker) |
| 15 | dispatch plan: pool_program; proof transport; verifier program; checkpoint distinct; registry/entry authentication; loader owner; selection match; four-key distinct; owners of master/ckpt/lane | VerifierDispatchIdentityMismatch, NotEnoughAccountKeys, InvalidVerifierProofAccount, InvalidVerifierProgramAccount, InvalidArgument, InvalidVerifierRegistry*/Entry*, VerifierSelectionMismatch, InvalidAccountData | live reads | values from 13a; same order (read), six key compares equal the four-key loop |
| 16 | dispatch invoke re-checks (verifier program, proof transport, checkpoint distinct) | same | live reads | values |
| 17 | CPI 2: verifier, clear return data first; return data presence/program/length/decode | MissingVerifierReturnData, InvalidVerifierReturnProgram, InvalidVerifierReturnData | yes | same (metas/infos identical order: 8 infos with the verifier checkpoint second to last) |
| 18 | validate result; next lane image; result bytes | StateHistoryMismatch etc. | yes | same |
| 19 | DIFF: three mutable borrows | AccountBorrowFailed | here, held over CPI 3 | moved to each write (after 21), F3 |
| 20 | CPI 3: Token TransferChecked (invoke_signed, vault authority) | CPI error | yes | `invoke_signed_copy_two_v1(.., 0, 2)` |
| 21 | withdrawal delta: five-account check; keys; vault parse; destination parse; compare | TokenBalanceDeltaMismatch, parse errors | reads live accounts | reads the two copies; same order |
| 22 | DIFF: write range checks (lane, page, marker) | InvalidAccountType, InvalidAccountType/InvalidFreshAccount, InvalidNullifierMarkerAccount | none (would panic) | NEW, before first write (F3) |
| 23 | writes: lane, page, marker, in that order; set_return_data | | yes | same order through the write boundary |

## 2. Form-V reads moved before CPI 1 (item b)

Intervening CPIs between the read and the first use: CPI 1 (marker), CPI 2 (verifier), CPI 3 (Token, withdrawal only).

| Account read early | Used after | Writable in CPI 1 metas? | Writable in CPI 2? | Writable in CPI 3? | Reading |
|---|---|---|---|---|---|
| master (owner, flags) | dispatch plan | no: signing base, read-only meta; in infos only | no | no | unchanged by any call |
| forest checkpoint, lane (owner, flags); lane data_len | dispatch plan; range check | not passed | read-only metas | not passed | unchanged |
| registry, entry (owner, flags, data) | authentication | not passed | read-only metas (audit feature) | not passed | unchanged |
| verifier program, proof, verifier checkpoint (owner, flags) | dispatch plan and re-checks | not passed | read-only / program | not passed | unchanged |
| page (data_len) | range check | not passed | not passed | not passed | unchanged; also page bytes zero premise (F4) |
| payer (owner, flags) | none after CPI 1 (checks run before it) | WRITABLE (create or transfer) | not passed | not passed | no use after CPI 1, so nothing stale |
| System program (owner, flags, key) | none after CPI 1 | executable, in infos only | no | no | unchanged |
| marker (key, owner, flags) | re-check after CPI 1 | WRITABLE | not passed | not passed | key and flags are never refreshed; owner comes from the copy (`state_after_copy_v1`); lamports and data from the copy |
| vault, destination (plan-time `vault_before`, `destination_before`, key, flags) | delta check | not passed | not passed | WRITABLE (AccountMeta::new) | plan values are pre-CPI-1 in both frozen and NEW; post-CPI values come from the copies; the plan requires `is_writable == true` for both (`require_token_owned_account(.., true)`), so the runtime refreshes them |

Marker lamports for `is_exempt`: read from the copy after CPI 1 (creation branch, after the last call of the branch) or
read directly when no creation is needed (no call precedes). Matches frozen, which read the live account after the call.
Vault and destination: the delta check runs on the copies returned by the Token CPI, so the payout conjunct reads
post-transfer amounts, not the plan's pre-call data. The plan's `vault_after`/`destination_after` are computed pre-CPI-1,
exactly as in frozen.

## 3. Missed post-call reads (item c)

Scanned every account-field read after CPI 1 in NEW. After CPI 1: only `.key` reads (never refreshed), the views, and
the copies. Dispatch uses the views for owner/flags/data and the accounts for keys and cloning into infos. After CPI 2:
return data only. After CPI 3: the two copies. The write stage reads no stale account value except `lane.tree.*` and the
page header, which are decoded from pre-CPI data of accounts no call can change. None missed in the deployed feature set.
Outside the deployed set (not built): in the `not(r1-split-checkpoint)` branch `invoke_pair_forest_terminal_values_v1`
still reads `proof.owner`, `proof.is_writable`, `proof.is_signer` live after CPI 1, and
`derive_pair_verifier_account_claim_v1(verifier_program, proof)` reads live. The proof account is passed to no CPI before
CPI 2, so a live read is still unchanged; but that branch is outside the (viii') reading. Mention only.

## 4. Copy indices against the infos passed (item d)

| Boundary | account_infos passed | indices | consumer | Reading |
|---|---|---|---|---|
| marker creation, create branch and assign branch | [payer, marker, master (base), System program] | (0, 1) | `(_, created)` uses copy 1 = marker | correct; copy 0 (payer) is wasted (F2) |
| marker, no creation | none | direct `account_copy_v1(marker)` | recheck + is_exempt | correct |
| Token withdrawal | `exact_withdrawal_transfer_account_infos_v1(token_accounts)`: token_accounts is [mint, vault, destination, authority, token program]; infos is [vault, mint, destination, authority, token program] | (0, 2) = (vault, destination) | `validate_exact_withdrawal_delta_v1(token_accounts, plan, vault_after.copied_data, destination_after.copied_data)` | correct order (vault, destination) |
| verifier | no copy; return data only | | | |

Production trait instance `SolanaPoolCpiRuntimeV1` passes (first, second) straight through to the boundary functions.
Each boundary borrows both data guards after the call and copies owner, lamports, data; a failed borrow returns the borrow
error (none live).

## 5. What I did not do
- Did not run tests or the emission. Frozen and NEW text read by `git show`; scratch copies in this directory.
- Did not measure heap use; F1/F2 thresholds are estimates from the 32 KiB default heap and the copy sizes.
- Initialize, deposit and checkpoint handlers belong to other lanes.
