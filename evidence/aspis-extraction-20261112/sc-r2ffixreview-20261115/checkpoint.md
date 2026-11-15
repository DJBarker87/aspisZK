# R2F FIX re-read, scope CHECKPOINT (AS8C handler, its creation and zeroing paths, pair_processor.rs)

Head read: origin/aspis/r2f-cpi-read-20261114 = 43f80fd9d674de13ff952d2b94e1be9dc2096c40 (PROVISIONAL; delta re-read
possible). References: FROZEN 3d700effcab, REJECTED 17ac974ab2e, FIX 093bd37aef4 + 304f292cb4d + fda1d4e36a8 + 43f80fd9d67.
A reading of the sources; nothing was run. "Tests on listed inputs" means the commits' own tests, which I did not run.
Deployed features assumed: r1-split-checkpoint (-> pair-forest-verifier-lane-invariant-audit -> pair-forest-account-evidence),
pair-forest-source-invariant-audit, pair-forest-source-result-invariant-audit. Source files copied to scratchpad/r2ffix/src/.

## (A) Findings, ranked (on-chain outcome first)

No finding that changes an on-chain outcome (accept/reject, error code, written bytes, lamports) at the deployed
features, in my scope. Attempts to construct a differing input are listed per item.

### A1. Items that could change an outcome: none found
1. Payer data copy (F2). `create_or_allocate_pda_copy_v1` (processor.rs:664) ends each branch with
   `invoke_signed_copy_v1(.., index 1)` (account_write.rs, one account). It copies owner, lamports and data of
   `account_infos[1]` (the checkpoint) only. The payer is never borrowed for data and never copied. Differing-input
   attempt: prefunded checkpoint (deficit 0), System-owned signer payer with 40,000 B of data, calls allocate then
   assign. FROZEN: accept. HEAD: no allocation or borrow touches the payer, so accept. Attempt failed to differ.
2. Allocation size. The only new allocation on the handler path is `copied_data.to_vec()` of the checkpoint after a
   successful create_account / assign. Its length is `POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES` (192), the exact
   size the System call just set (the account was checked System-owned and empty before the call, so it cannot be larger).
   The bound is a constant, checked by the System call itself before the allocation. Extra heap over FROZEN: one 192 B
   Vec (plus allocator alignment) and an Option; stage helpers take `&Option`, return plain values, no other heap use.
   Attempt to find an input-dependent size: none (no account length of an input account is used as an allocation size).
   Heap headroom of the head ELF is not measured (see D1).
3. Order of checks on the created path (`require_program_owned_zeroed_copy_v1`, pair_forest.rs:435): owner
   (IncorrectProgramId), flags (InvalidAccountData), then len != 192 || not zero || not rent exempt
   (InvalidFreshAccount), the same as FROZEN `require_program_owned_zeroed` (pair_forest.rs:400 at frozen). The only
   difference is that the data borrow moves before the owner check (inside the call boundary); it can fail only on an
   outstanding mutable borrow of the checkpoint, and none exists (planner borrows are scoped and dropped; verified by
   reading `plan_fresh_program_pda` and the handler). Attempt: none constructible.
4. Existing (not created) path: `require_program_owned_zeroed` runs on the live account, unchanged text, no call
   precedes it (only `set_return_data`, which is not a CPI). `account_data_len_v1(checkpoint)` then reads the length;
   same value.
5. Panic/error equivalence on the write tail. FROZEN took master and checkpoint mutable borrows then `copy_from_slice`
   (panic on a length mismatch). HEAD checks ranges (`write_range_fits_v1`: start<=end, end-start==len, end<=data_len)
   then writes checkpoint then master through `write_account_data_v1`. Lengths are exactly 192 (checkpoint) and 384
   (master) by the zeroed check and `decode_master_account` before this point, so the range errors
   (InvalidFreshAccount, InvalidAccountType) are unreachable on accepted-to-here inputs and FROZEN's panic is too.
   Attempt: a checkpoint whose live length differs from the copy's length: the copy is taken after the last call and
   nothing calls between copy and write, so they cannot differ.
6. Planner. `plan_pair_forest_checkpoint_accounts_v1`, `decode_checkpoint_lanes_box_v1` (8 unrolled decodes, same
   order, same `?` errors), `require_alias_free` (`lane_keys_alias` -> `keys_repeat(count+2)`, a single error value
   InvalidArgument, same set of pairs) are unchanged from 17ac974ab2e (no hunks in this region 17ac..head) and each
   still returns one error value; all read accounts before the first call. `plan_fresh_program_pda` now uses
   `page_bytes_are_zero` instead of `iter().any(!=0)` (same predicate on the non-empty slice; length is checked first).

### A2. Observations that do not change a chain outcome
1. `pair_processor.rs` 10-line change (frozen..head; the file's only change since FROZEN): the custody CPI of the
   withdrawal becomes `runtime.invoke_signed_copy_two_v1(.., 0, 2)` (vault, destination data copies), and
   `validate_exact_withdrawal_delta_v1` takes those copies. NOT on the deployed entry path: it is reached only from
   processor.rs dispatch under `cfg(feature = "pair-afterstate-evidence")` for the magics
   POOL_V1_PAIR_PRIVATE_TRANSFER / POOL_V1_PAIR_WITHDRAWAL; Cargo.toml has pair-afterstate-evidence enabled only by
   itself and by `pair-afterstate-profile`; none of the three deployed features or their implied features enables it.
   (`pub(crate) mod pair_processor;` in lib.rs is ungated, so the file always compiles, but the entry is cfg-gated, so
   at the deployed features the dispatch returns InvalidInstructionData for those magics.) Reading of the change itself,
   for the undeployed build: copied accounts vault ([0]) and destination ([2]) are writable in the token transfer and
   the Token program changes token-account data, so a copy is the right source; the function holds three mutable data
   borrows (history, pool, marker) across the call on other accounts, and the copies borrow data only of vault and
   destination (account_write.rs comment states this); the rest of the validator is in vault.rs (another reviewer).
2. README at origin/future-version:evidence/.../r2f-cpi-read/README.md (c43f2c45551) describes 17ac974ab2e (two-account
   `invoke_signed_copy_two_v1` for the checkpoint, "payer and checkpoint" copies, 24 LiteSVM cases, CU +0.04%). It is
   stale for the head; its checkpoint rows (160-161, 263-266) no longer describe the code. The head commit messages
   say "Native tests 102 passed" only; no LiteSVM or ELF comparison is recorded for the head in what I read.
3. Comment at account_write.rs:30-33 says "no live borrow at the deployed features; pair_processor is undeployed". Agrees
   with the Cargo reading above.

## (B) Read-position table (checkpoint handler, at the head)
Calls in the handler: only the creation of the checkpoint, infos = [payer (W, signer), checkpoint (W), System (RO)]
in all branches: (create_account) or (transfer if deficit != 0, allocate, assign). The master and the 8 lanes are in
no call's account list. Reasons: (i) not passed, (ii) passed read-only, (iii) never-refreshed field.

| handler | file:line (head) | account | field | calls before it | reason claimed / found | verdict |
|---|---|---|---|---|---|---|
| checkpoint | processor.rs:550-563 (`plan_fresh_program_pda`), called from handler pair_forest.rs:3520 | checkpoint | key, executable, is_signer, is_writable, owner, data_len, data | none | no call precedes | holds |
| checkpoint | pair_forest.rs:3510 area, `require_payer_and_system_program` | payer, System | flags, owner, key | none | no call precedes | holds |
| checkpoint | processor.rs `fresh_account_creation_amounts_v1` (via `create_or_allocate_pda_copy_v1`, 664) | payer | is_signer, is_writable, executable, owner | none (before first call) | read at frozen position (in frozen the same checks are in `create_or_allocate_pda_with_rent` before its first call) | holds |
| checkpoint | same | System program | key, owner, flags | none | before first call; also (ii) passed RO and (iii) | holds |
| checkpoint | same | checkpoint | owner, data_is_empty, lamports | none (before first call) | FROZEN read lamports twice, both before the first call; HEAD reads once, same value | holds |
| checkpoint | `invoke_signed_copy_v1` after create_account, or after assign (account_write.rs) | checkpoint | owner, lamports, data | create_account; or transfer, allocate, assign | passed writable: value comes back as a copy from the LAST call of the branch, index 1 = checkpoint in [payer, account, system] | holds |
| checkpoint | `require_program_owned_zeroed_copy_v1` (pair_forest.rs:435) | checkpoint | owner, lamports, data | as above | on the copy (frozen order kept: owner, flags, len, zero, rent) | holds |
| checkpoint | same | checkpoint | executable, is_writable | creation | reason (iii) (read from the account) | holds |
| checkpoint | `checkpoint_zeroed_data_len_v1` (pair_forest.rs:3561) Some branch | checkpoint | data length | creation | `copy.copied_data.len()` | holds |
| checkpoint | same, None branch: `require_program_owned_zeroed`, `account_data_len_v1` | checkpoint | owner, flags, lamports, data | none (no call in that branch) | reason (i): no call precedes | holds |
| checkpoint | `write_checkpoint_accounts_v1` (pair_forest.rs:3609) | master | data length (`account_data_len_v1`) | creation | reason (i): master is in no call's infos | holds |
| checkpoint | same | checkpoint | `write_account_data_v1` (live data slice) | creation | frozen also wrote through the live AccountInfo after the call; length equal to the copy's | holds |
| checkpoint | planner reads of master and the 8 lanes (decode_master_account, decode_lane_account, require_alias_free) | master, lanes | all | none | before any call | holds |
| checkpoint | creation, payer data | payer | data | n/a | no read in HEAD (no copy, no borrow); FROZEN none | holds |

## (C) F1 and F2 status in this scope
- F1 (registry/entry data copied before owner/key checks): not in the checkpoint scope. The AS8C handler has no
  registry reads (registry slots exist only in the settlement dispatch). Nothing to close here; settlement reviewer.
- F2, checkpoint-creation part: CLOSED by a reading. The checkpoint creation now uses `invoke_signed_copy_v1`, which
  copies the created account (index 1) only; the payer is neither copied nor borrowed. The shared `Rent::get()`,
  payer, System and fresh-account checks are in the frozen order before the first call. The same single-account
  boundary is used for the deposit page and settlement marker (`create_or_allocate_pda_copy_v1`,
  `create_or_allocate_with_seed_copy_v1`; other reviewers), and `create_or_allocate_pda_copy_owner_and_account_v1` is
  initialize's (copies the payer's owner, not its data). I read only the checkpoint's use.
- Test evidence seen: processor.rs `create_or_allocate_pda_variants_agree_with_the_frozen_body` includes the case
  "System-owned signer payer that holds data, up to 40,000 B" against the frozen body, for the three creation
  variants, with call sequence and every account's final state compared. On the host a Vec allocation does not run out
  of heap, so this test shows the same result, calls and final accounts, not that no payer allocation occurs. The
  no-payer-copy fact rests on the source reading.

## (D) Could not decide
1. D1. Heap high-water of the head's checkpoint instruction on the SBF 32 KiB bump heap. By reading it is FROZEN's heap
   plus about 200 B. The feature `pool-heap-measure-audit` that would measure it is default-off, and I saw no recorded
   measurement for the head ELF. Because the checkpoint's allocations are all fixed-size (no input-dependent
   allocation), a single measured run on the created path settles it for every input. Rated low risk, not decided.
2. D2. Behaviour of the real SBF runtime for the borrow in `invoke_signed_copy_v1` after the call (data RefCell
   refreshed via the shared Rc by the SDK invoke) and the length refresh: read from the task's runtime facts, not from
   agave source; the README's LiteSVM runs (17ac, same copy of the same account) agree, none for the head.

## (E) Test gaps
1. No handler-level frozen-vs-head differential for the checkpoint (frozen handler text kept beside the head with the
   test runtime): the checkpoint pieces are tested separately (creation variants, `run_checkpoint` write stage,
   `page_zero_check_tests` for the copy zeroed check), but `checkpoint_zeroed_data_len_v1` (Some and None branches)
   and `create_checkpoint_account_if_needed_v1` have no test I could find that compares them to the frozen
   sequence as a whole.
2. No LiteSVM or ELF comparison for the head 43f80fd9d67 in the lane record (README is for 17ac974ab2e). Needed:
   checkpoint created / prefunded / precreated, plus a data-carrying payer on the prefunded case, frozen vs head.
3. No on-SBF heap measurement of the head for AS8C (see D1).
4. `pair_processor` change has no test on a deployed-feature build (it is not reachable there); its own test
   runtime got `test_cpi_copy_methods!()` only.
