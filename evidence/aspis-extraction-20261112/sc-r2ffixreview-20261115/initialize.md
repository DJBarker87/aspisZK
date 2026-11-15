# Round 2f FIX re-read: INITIALIZE, marker creation, registry/dispatch reads, CPI boundaries (scope "initialize")

HEAD READ: 43f80fd9d674de13ff952d2b94e1be9dc2096c40 (origin/aspis/r2f-cpi-read-20261114, PROVISIONAL; commits read: 093bd37aef4, 304f292cb4d, fda1d4e36a8, 43f80fd9d67). Texts: FROZEN 3d700effcab, PRE-ROUND cfcb11d3f2a, REJECTED 17ac974ab2e, HEAD. All line numbers below are at HEAD unless marked. A reading, with tests on listed inputs taken from the commit messages; I ran no code. The commit messages report "Native tests 102 passed"; no evidence directory for the fix exists on the branch yet (no heap, SBF-stack, LiteSVM or differential record for the head), so every statement about heap and stack is a reading.

Deployed features: r1-split-checkpoint (implies pair-forest-account-evidence), pair-forest-source-invariant-audit, pair-forest-source-result-invariant-audit. Overflow checks off. Default 32 KiB bump heap.

## (A) Findings, ranked

### A1. Findings that can change an on-chain outcome at the deployed features

None found. For each of initialize, marker creation, the registry reads and the boundaries I tried to construct a differing input; the attempts are listed in A4. The only differences I could construct need an outstanding RefCell borrow at a point where the deployed handlers hold none (A3-D1), or an unmeasured heap margin (A2-H1).

### A2. Findings that depend on a premise outside the diff (check, not established)

H1. Heap margin of the all-created initialize (not a logic difference; an OOM abort is a rejection the frozen program does not produce). The head still copies data in initialize: master 384 B, eight lanes 8 x 768 B (the lane size is from my reading of the baseline, constant at pool_v1/pair_forest_accounts.rs:31), vault 165 B (after InitializeAccount3). That is about 6.7 KiB of new `to_vec` allocations the frozen path does not make (frozen kept boxed images, about 6.5 KiB, plus per-lane boxed states). The bump allocator never frees. What bounds each size: the copied account is System-owned and empty before the call (`fresh_account_creation_amounts_v1`, processor.rs:590, and `plan_vault_initialization`, 961, both before the CPI), and the CPI itself sets its length to exactly `exact_bytes` (CreateAccount, or Allocate then Assign), so each copy is at most 384, 768 or 165 B. The bound is checked before the call that produces the data, and is a constant. No payer data is copied (see A4-F2). The rejected commit had the same copies for these accounts, and its record shows the recorded all-created case (97,596 to 102,351 CU) completing in LiteSVM, but that record does not give a heap frame or a high-water mark, and the fix has no record yet. The head adds the default-off `pool-heap-measure-audit` feature to measure this and no measured number is on the branch. Needed: one high-water figure for the all-created initialize at the default frame (the measured build logs it on return).

H2. SBF stack frames (same class). `create_initialize_accounts_v1` (pair_forest.rs:3090) now holds nine `Option<AccountCopyV1>` (72 B each) and nine `Option<Pubkey>`, and returns `InitializeCreatedV1` by value (about 650 B); `create_or_allocate_pda_copy_owner_and_account_v1` returns `(Pubkey, AccountCopyV1)`. I did not compute frame sizes. The rejected record's "62 stack offsets, all the same as frozen" does not cover the head. Needed: the linker's stack-frame report for the head ELF.

### A3. Differences with no reachable on-chain effect (listed so they are not rediscovered)

D1. Borrow timing at the writes. Frozen (pair_forest.rs frozen :2160s) takes `master.try_borrow_mut_data()` and the eight lane borrows before the first write; head takes each at its own `write_account_data_v1` (account_write.rs:20), after `initialize_writes_fit_v1` (pair_forest.rs:3434). Same bytes, same order (master, lane 0..7). Differs only if a borrow of one of those nine accounts is live: frozen `AccountBorrowFailed` with no write, head `AccountBorrowFailed` after earlier writes (discarded by the failed transaction). No handler holds such a borrow at that point (all `Ref`s in the plan and zeroed stages are scoped).
D2. `write_range_fits_v1` reject (`InvalidFreshAccount`, pair_forest.rs:3335) replaces the frozen `copy_from_slice` panic; unreachable because `require_program_owned_zeroed(_copy_v1)` (410, 435) already forced each length to equal the image size.
D3. `require_unique_accounts` rejects counts above 18; initialize calls `require_exact_account_count(14)` first (2901+), so unreachable here.
D4. `plan_fresh_program_pda` uses `page_bytes_are_zero` for the frozen `iter().any(!=0)` (earlier round, same decision).
D5. Registry reads: only syntax changes versus frozen (see B-rows); the slice patterns became length checks (same errors) and `?` became `match` (same error).

### A4. Attempts to construct a differing input

- F1-shaped (large registry or entry account, owner or key wrong): head `authenticate_verifier_selection_v1` (registry.rs:161): `require_readonly_registry_account(registry)` at 185 (owner, executable, writable, signer) precedes the key check and the borrow at 194; entry: owner/flags at 214, key check, borrow at 230. v2 (283): owner/flags at 304, borrow at 318 (decoded in place, `.ok()`, as frozen), entry 364/370. `try_borrow_data` hands out a view, no `to_vec`; the decoders are the frozen ones. Identical order to frozen (diff 3d700effcab..head shows only slice-pattern-to-length-check and `?`-to-`match` edits and a tail helper `verifier_selection_from_entry_v2`). A large account with a wrong owner or flag returns the registry error before any read of its data, as frozen. No differing input.
- F2-shaped (System-owned payer holding more than 32 KiB of data, marker or master/lane prefunded to rent): head copies no payer data anywhere; the only payer read after a call is its owner (account_write.rs:149, a 32-byte value, no borrow). Marker (`invoke_signed_copy_v1`, index 1) copies the marker (208 B). No differing input.
- Payer owner threading: tried a payer whose owner changes between creations. A System CreateAccount, Transfer, Allocate or Assign with the payer as `from` cannot change the payer's owner, and the head returns the owner the call left (copy at index 0), so even a changed owner would be seen as frozen sees it live. No differing input.
- Prefunded variants (transfer, allocate, assign branch; `account_lamports != 0`): head reads `account.lamports()` once at processor.rs:593, frozen read it twice with no call between; the deficit and the branch use the same value. No differing input.
- Created account first, later creation reads it: master copy taken at master's creation; later calls (lane creations, vault creation, InitializeAccount3) pass [payer, lane k, system], [payer, vault, system], [vault, mint, token] and never the master or an earlier lane, so a copy cannot be stale. No differing input.
- Heap abort from a pre-existing oversize account: copies are only made for accounts that were System-owned and empty before the call (A2-H1), so no pre-existing oversize data is ever copied. No differing input.
- Error order in the vault check after InitializeAccount3: head takes the data borrow (copy) before the key/owner/flag checks; frozen borrowed after them. Same errors (the checks read live flags and key, the copy's owner); only an outstanding borrow could differ, which is unreachable. No differing input.

## (B) Read-position table (reads after or between calls; the rule: copy, or reason i / ii / iii)

Calls in initialize, in order: master creation (infos [payer W, master W, system RO exec]); lane 0..7 creations (same shape, lane k); vault creation (same shape); InitializeAccount3 (infos [vault W, mint RO, token program RO exec]). Calls in settlement before the marker read: none (the marker creation is the first call; verifier and withdrawal calls follow). "No call precedes" means the read is at its frozen position before any call, so it needs no reason.

| # | Handler | file:line (head) | Account | Field | Call(s) before it | Reason or what I find | Verdict |
|---|---|---|---|---|---|---|---|
| 1 | initialize | pair_forest.rs:2901 area (`require_payer_and_system_program`) | payer, system | owner, flags, key | none | no call precedes | holds |
| 2 | initialize | pair_forest.rs:3106 via processor.rs:581-594 | payer | owner (InvalidPayer check) | none (first creation) | `initialize_payer_owner_v1` (2962) reads live, no call precedes | holds |
| 3 | initialize | pair_forest.rs:3106 via processor.rs:590,593 | master | owner, data_is_empty, lamports | none | no call precedes | holds |
| 4 | initialize | pair_forest.rs:3202 / processor.rs:589 | payer | owner | master and lanes < k creations (payer passed W) | copy: owner from `invoke_signed_copy_owner_and_account_v1` index 0 (account_write.rs:133,149), threaded as `payer_owner_after_creation` | holds |
| 5 | initialize | pair_forest.rs:3202 / processor.rs:590,593 | lane k | owner, data_is_empty, lamports | master, lanes < k | reason (i): lane k is in no earlier call's infos | holds |
| 6 | initialize | processor.rs:589 | system program | key, owner, executable, signer, writable | all earlier | (ii) passed read-only and executable (never refreshed), and (iii) for key/flags | holds |
| 7 | initialize | processor.rs:589 | payer | is_signer, is_writable, executable | earlier creations | (iii) never refreshed | holds |
| 8 | initialize | pair_forest.rs:3152 / processor.rs:992 | payer | owner | master and all lanes created | copy threaded from lane 7 (`payer_owner_8`), or live if none created (no call precedes) | holds |
| 9 | initialize | processor.rs:590,593 (vault creation) | vault | owner, data_is_empty, lamports | master, lanes | (i): vault in no earlier call | holds |
| 10 | initialize | processor.rs:926-934 | vault | owner | vault creation, InitializeAccount3 | copy: `invoke_copy_v1` index 0 (processor.rs:1015) | holds |
| 11 | initialize | processor.rs:934 | vault | data | same | copy (165 B, bounded by the creation) | holds |
| 12 | initialize | processor.rs:926-930 | vault | key, executable, signer, writable | same | (iii) | holds |
| 13 | initialize | pair_forest.rs:3219 -> 435, `require_program_owned_zeroed_copy_v1` | master, lane k when created | owner, lamports, data | own creation, later creations | copy from its creation (later calls do not pass it) | holds |
| 14 | initialize | pair_forest.rs:3219 -> 410, `require_program_owned_zeroed` | master, lane k when not created | owner, data, lamports | all creations | (i): a not-created account is in no call's infos | holds |
| 15 | initialize | pair_forest.rs:435 / 410 (`require_program_account*`) | master, lanes | executable, is_writable | all | (iii) | holds |
| 16 | initialize | pair_forest.rs:3236, 3434 | master, lanes | data length | all | created: copy length; else live (i) | holds |
| 17 | initialize | pair_forest.rs:3335 | master, lanes | data (written) | all | borrow of live data at its own write; never a copy | holds |
| 18 | marker creation | processor.rs:810 (`fresh_account_creation_amounts_v1`) | payer | owner | none before the creation in the handler (`prepare_terminal_marker_v1`, pair_forest.rs:2395; verify and withdrawal follow) | no call precedes | holds |
| 19 | marker creation | processor.rs:810 | marker | owner, data_is_empty, lamports | none | no call precedes | holds |
| 20 | marker re-check, created | processor.rs:1060 -> nullifier.rs:328 | marker | owner, data, lamports | the marker's creation | copy: `invoke_signed_copy_v1` index 1 (processor.rs:826, 859) | holds |
| 21 | marker re-check | nullifier.rs:328 | marker | executable, signer, writable | creation | (iii) | holds |
| 22 | marker re-check, not created | processor.rs:1071 | marker | owner, data, lamports | none | no call precedes | holds |
| 23 | settlement write stage | pair_forest.rs:2545 | marker | data length, data | creation, verifier call, withdrawal call | created: copy length; not created: live and the marker is in neither the verifier infos nor the token infos | holds (i) |
| 24 | settlement verifier | registry.rs:194, 230, 318, 370 | registry, entry | owner, key, flags, data | marker creation (payer W, marker W, master RO base, system RO) | (i): registry and entry are in no earlier call | holds |
| 25 | settlement verifier / dispatch | pair_forest_dispatch.rs (`plan_pair_forest_terminal_dispatch_*`) | master, checkpoint, lane, proof | key, owner, flags, data | marker creation | master was passed only as the RO base (meta `new_readonly`, never refreshed), (ii); the others (i) | holds |
| 26 | settlement | pair_forest.rs:2413 | payer | read after the marker creation | creation | not read again after the marker creation (the only use of `layout.payer_index` is at 2413, before the call) | holds |

## (C) F1 and F2 status in my scope

F1 (registry copied before owner/key checks): CLOSED in my scope, by removal. The head has no `read_terminal_dispatch_views_v1` (it existed only at 17ac974ab2e, pair_forest_dispatch.rs:121). `pair_forest_dispatch.rs` and `registry.rs` at the head are the frozen logic with translator edits: slice patterns to length checks, `?` to `match`, `Option<&AccountInfo>` to a slice, a tail helper. The registry and entry data is borrowed (not copied) only after the owner/executable/writable/signer checks (registry.rs:185/194, 214/230, 304/318, 364/370), as frozen. The verifier dispatch is the frozen one again, so the settlement makes no data copy of the registry slots.

F2 (marker and checkpoint boundaries copied the payer's data): CLOSED for marker creation and for initialize. Marker creation uses `invoke_signed_copy_v1` (account_write.rs:111) with index 1 (the marker only); initialize uses `invoke_signed_copy_owner_and_account_v1` (133): payer's owner only (no borrow), plus the created master/lane. No boundary copies any payer data. (Checkpoint and deposit page: `create_or_allocate_pda_copy_v1`, processor.rs:664, same shape, created account only; they belong to other scopes but use the same boundary.)

## The three CPI boundary functions in account_write.rs, and the new ones (head, lines)

| Function | Line | Calls | Copies (owner, lamports, data unless noted) | Payer data? | Used at |
|---|---|---|---|---|---|
| invoke_copy_v1 | 57 | `invoke` | one account at `index` | no | InitializeAccount3, index 0 = vault (processor.rs:1015) |
| invoke_copy_two_v1 | 78 | `invoke` | `first` and `second` | no | deposit token transfer, indices 0 (source) and 2 (vault) (pair_forest.rs:1299) |
| invoke_signed_copy_v1 (NEW vs 17ac974) | 111 | `invoke_signed` | one account at `index` | no | checkpoint, deposit page, marker: index 1 = the created account (processor.rs:689, 714, 826, 859) |
| invoke_signed_copy_owner_and_account_v1 (NEW) | 133 | `invoke_signed` | owner only of `owner_index`; owner, lamports, data of `index` | no (owner only) | master and lane creations in initialize, owner_index 0 (payer), index 1 (processor.rs:754, 780) |
| invoke_signed_copy_two_v1 | 159 | `invoke_signed` | `first` and `second` | no | withdrawal token transfer, indices 0 (vault) and 2 (destination) (pair_forest.rs:2704); undeployed pair_processor.rs:556 same indices. No longer used for marker creation |

All five: one call, error returned unchanged before any copy, borrows taken after the call (a failed borrow returns the borrow error), indexing `account_infos[i]` unchecked (call sites pass fixed arrays with in-range constants). `to_vec` sizes: created accounts are bounded by `exact_bytes` of the creation (A2-H1); the token accounts in the transfer copies were parsed with an exact 165-byte length requirement before the call (`parse_legacy_token_account_v1`, vault.rs; the Token program does not resize), so those copies are at most 165 B. Those two (deposit/withdrawal) belong to other scopes; I list them for completeness only.

## (D) Could not decide

1. Heap high-water of the all-created initialize at the default frame (A2-H1): needs the measured build.
2. SBF stack frames of `create_initialize_accounts_v1` and `read`-free stage helpers at the head (A2-H2).
3. Whether the Aeneas boundary contract states the InitializeAccount3 copy against the vault value passed (a clone made after the creation) rather than the pre-creation value; at runtime the clones share the data and lamports `Rc` with `accounts[...]`, so the production runtime is as the contract says. A model-level point for the translation lane, not an outcome.

## (E) Test gaps

- Native tests cannot observe heap exhaustion (host `Vec` does not abort at 32 KiB). The "payer with data up to 40,000 bytes" differential (processor.rs:1894) can only show that no payer data is read; it cannot show the F1/F2 outcome class. A LiteSVM or SBF case at the default frame is the test: (a) all-created initialize with the heap-measured build, (b) a prefunded (deficit 0) master/lane/marker with a System-owned payer holding more than 32 KiB of data (accept, as frozen), (c) a registry/entry account of more than 32 KiB with a wrong owner (registry error, as frozen).
- No record exists for the head of LiteSVM initialize (24 cases at 17ac974 only), of the SBF stack-offset comparison, or of the heap measurement.
- The test runtime refreshes by instruction meta writability (processor.rs:1503-1513), which matches the runtime for the base account (RO meta) — checked.
