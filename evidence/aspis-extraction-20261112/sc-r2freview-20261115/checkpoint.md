# R2F review, handler CHECKPOINT (AS8C) and the verifier CPI, registry reads

FROZEN 3d700effcab, NEW 17ac974ab2e. A reading of the source texts; nothing was run. Tests on listed inputs are the
README's, not mine. Features assumed: r1-split-checkpoint (which in Cargo.toml implies
pair-forest-verifier-lane-invariant-audit, so the deployed verifier call is the 7-meta / 8-info form),
pair-forest-source-invariant-audit, pair-forest-source-result-invariant-audit.

## Findings, ranked by on-chain effect

### F1. Registry and entry data are now copied (heap allocation) before any check of those accounts. Can change the error value of a rejected settlement.  [on-chain: error value / abort on rejection]

Where: `pair_forest.rs` `prepare_terminal_marker_v1` -> `read_terminal_dispatch_views_v1` (pair_forest_dispatch.rs, new
lines ~168-185) -> `account_data_or_empty_v1` does `accounts[i].try_borrow_data()?.to_vec()` for registry slot 0 and 1.

Frozen: `authenticate_verifier_selection_v1` (v1 and v2) first runs `require_readonly_registry_account` (owner and flags,
`InvalidVerifierRegistry` / `InvalidVerifierEntry`), in v1 also the address check, and only then borrows the data and
decodes it in place (no copy). A registry-slot account that is not owned by the registry program therefore never has its
data touched.

New: the copy runs for whatever account sits in the two registry slots, before the marker creation CPI and before the
owner/address checks (which now run later on the copies). The Pool uses the default `entrypoint!` allocator (no custom
heap found in programs/aspis-pool/src; reading: 32 KiB bump heap, never freed). A transaction that puts a large account
(for example any programdata account, a few hundred KiB) in a registry slot gets an allocation failure/abort in NEW
where FROZEN returns `InvalidVerifierRegistry` (or `InvalidVerifierRegistryAddress`). Same for an earlier-in-FROZEN
marker-creation CPI failure: FROZEN returns the System error, NEW aborts first.
Accept set: no change (a wrong registry account is rejected in both). Honest inputs: registry 128 B, entry 192 B (v1
sizes; v2 not checked), fine.
The README's "not reachable differences" paragraph covers outstanding borrows only; it does not mention allocation size.
Suggested test: LiteSVM settlement, registry slot = a 40 KB program-owned/any account, compare frozen and new ELF
result. Suggested fix: copy only after the owner/key check, or read the bytes through a borrow that is checked first
(or cap the copy at the exact registry/entry size and fall back to the frozen error when the length differs).

### F2. The payer's data is copied after every creation CPI. Can turn an accepted checkpoint into an abort, in one narrow branch.  [on-chain: accept -> abort]

Where: `invoke_signed_copy_two_v1` (account_write.rs) copies `account_infos[0]` (payer) and `[1]` (checkpoint), both with
`try_borrow_data().to_vec()`. `create_checkpoint_account_if_needed_v1` discards the payer copy (`(_, created)`).
Frozen never read the payer's data.
Branch: checkpoint address prefunded to at least the rent minimum (anyone can send lamports there), so `deficit == 0`:
no `transfer` from the payer, then `allocate` and `assign` (assign is the boundary, payer at index 0 is not in the
instruction's metas). The payer only has to be signer, writable, non-executable, System-owned. A System-owned payer
holding data larger than the free heap (reading: roughly 20-30 KB, not measured) is accepted by FROZEN and aborts in NEW.
In the `lamports == 0` and `deficit != 0` branches the System `transfer` from a payer with data fails in both programs
(System requires `from` to carry no data; my recollection of the System program, not checked in this repo), so the
difference is confined to the prefunded branch. Same boundary is used by initialize, deposit and settlement (other
handlers' reviewers). Not covered by the README's 24 LiteSVM cases (payers there carry no data). Liveness only, no
safety effect. Suggested fix: a boundary variant that copies owner and lamports for the payer without its data (the
checkpoint code never uses the payer's data).

### F3. Reorderings that need a state the earlier checks exclude (no change expected on any input)  [no on-chain effect found]

1. Existing-checkpoint branch: `require_program_owned_zeroed` now borrows data (`zeroed_values_of_account_v1`) before
   `require_program_account_values`. A borrow failure would come before `IncorrectProgramId`/`InvalidAccountData`.
   Needs an outstanding mutable borrow of the checkpoint; `plan_fresh_program_pda` borrows it shared just before and
   nothing holds a mutable one.
2. Writes: FROZEN took `master` and `checkpoint` mutable borrows (master first) before writing either; NEW borrows
   inside each write (checkpoint write, then master write). Same accounts, no live borrows, distinct keys: no error
   differs. A failure at the second borrow would leave the first write made, but the runtime discards it.
3. FROZEN `copy_from_slice` panicked on a length mismatch; NEW returns `InvalidFreshAccount` / `InvalidAccountType`
   from `write_range_fits_v1` (checks `end <= data_len`, not equality). Equality is established earlier for both:
   checkpoint by `require_program_owned_zeroed` (len == 192), master by `decode_pool_v1_pair_forest_master_v1`
   (`len != 384` rejects, read in pair_forest_accounts.rs). So the range check is unreachable (README says not tested).
4. `require_alias_free`, `decode_checkpoint_lanes_box_v1`, `require_checkpoint_distinct` (registry slice > 2 gives
   `InvalidArgument` first) were rewritten without loops. Each gives the same single error value as the frozen one, and
   all run after `require_unique_accounts` / with fixed slice lengths, so none can fire. Not re-derived beyond reading.
5. `process_instruction`: `get(..4).ok_or` became `len() < 4` then indexing; same error. `Rent::get()?` error path
   unchanged. (Dispatcher belongs to another reviewer.)

### F4. Items checked and found consistent

- Verifier CPI accounts: all seven metas are `new_readonly` (proof, master, checkpoint, lane, registry, entry, verifier
  checkpoint); the verifier program is in the infos only. The callee cannot change a read-only account (and the caller's
  view is not refreshed for them), so none of `close_checkpoint`, `write_zero_data`, `write_lamports` can reach any
  account whose owner, flags or data NEW read before the marker creation. Master, checkpoint and lane carry
  `is_writable = true` in the infos (outer transaction) but read-only metas; no consequence.
- The only call before the verifier CPI is the marker creation, whose infos are payer, marker, master (read-only signing
  base) and System; unique keys (`require_unique_accounts` in the layout) keep every viewed account out of that call,
  by the same reading.
- Checkpoint creation CPI: infos `[payer W+signer, checkpoint W, system RO]`. `master.data_len()` is read before it and
  master is not passed; payer/system/checkpoint values are read inside the helper before the first call.
- Copy indices: `create_or_allocate_pda_with_rent` passes `0, 1` against `[payer, account, system]` in the
  `create_account` branch and in the `assign` branch (last call); `(_, created)` takes index 1. The seed variant has
  `[payer, account, base, system]` and also `0, 1`. Positions match.
- Intermediate calls in the transfer/allocate/assign branch: reads of `account.lamports()` (twice in FROZEN) are both
  before the first call; NEW reads once, same value.
- Registry v1/v2 `*_values` functions follow the frozen order in the pieces I read (v1 in full; v2 only the entry
  section header, not the full body).

## Table (a): checkpoint, frozen order and errors vs NEW

| # | Step | Error | FROZEN | NEW |
|---|---|---|---|---|
| 0 | `Rent::get()` in dispatcher | sysvar error | before handler | same |
| 1 | `decode_pair_forest_checkpoint_instruction_v1` | its errors | yes | same |
| 2 | `require_exact_account_count(12)` | NotEnoughAccountKeys / InvalidArgument | yes | same |
| 3 | `require_unique_accounts` | InvalidArgument | loop | `keys_repeat` over plain keys, same order |
| 4 | `require_payer_and_system_program` | InvalidPayer, InvalidSystemProgram | on AccountInfo | `_values` on state, same order |
| 5 | planner: lane count, alias-free, master decode, 8 lane decodes, global root, checkpoint address, pure plan (StateHistoryMismatch), `plan_fresh_program_pda`, encodes | various | yes | same order (loops unrolled) |
| 6 | `plan_fresh_program_pda(checkpoint)` | InvalidFreshAccount | `any != 0` | `!page_bytes_are_zero` (same predicate) |
| 7 | system-owned: decode checkpoint image | StateHistoryMismatch | yes | same |
| 8 | `Rent::get()` in create | sysvar | yes | same |
| 9 | payer/system re-check | InvalidPayer / InvalidSystemProgram | yes | on values read at helper entry (no call between) |
| 10 | account owner System and data empty | InvalidFreshAccount | yes | on values read at helper entry |
| 11 | `create_account` or (`transfer` if deficit, `allocate`, `assign`) | CPI error | each `?` | same calls, last call is the copy boundary |
| 12 | NEW only: payer copy then checkpoint copy (shared borrows, data `to_vec`) | AccountBorrowFailed / heap abort | absent | after the last CPI (F2) |
| 13 | `require_program_account` (IncorrectProgramId, InvalidAccountData) | | before data borrow | after data copy on the existing path (F3.1); on values on the created path |
| 14 | data len == 192, zero, rent exempt | InvalidFreshAccount | on live account | on copy / direct read |
| 15 | NEW only: `write_range_fits_v1` checkpoint then master | InvalidFreshAccount, InvalidAccountType | absent (panic on mismatch) | before writes (F3.3) |
| 16 | borrow master mut, borrow checkpoint mut, copy both | AccountBorrowFailed | both borrows first | write checkpoint, then master (F3.2) |

Verifier CPI path (settlement stage 3), frozen vs NEW: `request.pool_program` mismatch; proof_transport_verifier
(split: missing checkpoint NotEnoughAccountKeys, then InvalidVerifierProofAccount); `require_verifier_program`;
`require_checkpoint_distinct`; registry authenticate; owner match; selection match; 4-key distinct; owner/flag checks;
then the invoke-time re-checks of verifier program, transport, distinct; slice pattern for registry (len != 2 error);
metas and infos; `clear_return_data`; invoke; return-data program/length/decode. NEW has the same list; the plan-time
and invoke-time account reads come from `views` read before the marker creation (F4), and the registry data copies
move before step 1 of that list (F1).

## Table (b): form-V reads moved before the first call

| Read | Account | Passed to an intervening call? | Field changeable by that call? |
|---|---|---|---|
| `master.data_len()` | master | no (checkpoint creation takes payer, checkpoint, system) | n/a |
| payer, system, checkpoint state/fresh values | payer W, checkpoint W, system RO | read just before the first call, not moved across one | n/a |
| terminal views: owner/flags of master, checkpoint, lane | master RO to marker creation (signing base); the others not passed | master read-only; marker call cannot change it | no |
| terminal views: owner/flags of registry, entry, verifier program, proof, verifier checkpoint | not passed to the marker call; RO to the verifier call | no | no |
| registry and entry data | same | same | no (but see F1: the read itself) |
| lane/page data_len (settlement) | lane RO to verifier, page not passed | no | no |

## Table (c): missed post-call reads

None found in the checkpoint handler: after the last creation CPI NEW reads only the checkpoint copy (owner, lamports,
data) and the payer copy (discarded). Flags and key are not refreshed by the runtime and are taken from the pre-call
state. In the verifier dispatch nothing of the accounts is read after the invoke (only return data). The writes still go
through the original AccountInfo's data slice after the CPI, as in FROZEN.

## Table (d): copy indices

| Call | account_infos passed | indices | Meaning |
|---|---|---|---|
| `create_or_allocate_pda_with_rent`, lamports == 0 | [payer, account, system] | 0, 1 | payer, account |
| same, prefunded (assign) | [payer, account, system] | 0, 1 | payer, account |
| `create_or_allocate_with_seed_with_rent` (marker) | [payer, account, base, system] | 0, 1 | payer, account |
| checkpoint helper | takes `(_, created)` | second | checkpoint copy |
