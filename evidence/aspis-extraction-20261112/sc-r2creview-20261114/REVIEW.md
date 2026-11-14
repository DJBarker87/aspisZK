# Round 2c reading review (Pool program, four handlers)

Range 8ba85f1946b..d78cbfaa403 (aspis-next). Reading review, nothing proved. Everything below is "a reading" of the
diff plus "tests on listed inputs". Deployed Pool features taken from the cu-bound reports:
`r1-split-checkpoint,pair-forest-source-invariant-audit,pair-forest-source-result-invariant-audit` (so
`pair-forest-account-evidence` and `pair-forest-verifier-lane-invariant-audit` are on; `pair-forest-direct-result-audit`,
`pair-forest-deposit-invariant-audit`, `pair-forest-history-page-invariant-audit`, `pair-forest-full-asf8-audit` are off).
Overflow checks off on chain.

## (A) Findings

### A1. Can change an on-chain outcome at the deployed features

None found for the four handlers, under the preconditions listed in A2. A reading found no changed order of checks, no
changed error value, no moved CPI, no changed byte or offset. The following are the points where an on-chain outcome
could differ if a precondition fails; each precondition is enforced by an earlier check in the same handler.

1. **Mutable borrows moved from before the CPI to the write (deposit, settlement, initialize, checkpoint).** Old code
   took `try_borrow_mut_data` on lane/page(/marker) before the token (or withdrawal) CPI; new code takes each borrow at
   its write, after the CPI. Outcome is the same only if (a) no borrow can fail and (b) the CPI cannot touch these
   accounts. (a) holds by a reading: every borrow in a validator (`try_borrow_data`) is a scoped local dropped before the
   write; (b) holds because `require_unique_accounts` runs first in every handler and the CPI account lists are
   disjoint slices. Dependence: the old text also acted as an aliasing guard (a held `RefMut` makes an invoke over the
   same account fail with a borrow error). The new text relies only on key uniqueness. Same outcome because duplicate
   keys are rejected earlier; if `require_unique_accounts` were ever weakened, the guard is gone.
2. **Fresh pages written as a 96/128-byte prefix instead of `fill(0)` plus header (deposit genesis/rollover, settlement
   genesis/rollover).** Same final page only if the page was entirely zero. Holds by a reading: system-owned pages are
   created by CPI (zero data) and then `require_program_owned_zeroed`; program-owned pages go through
   `plan_fresh_program_pda` (all-zero check, exact length) and `require_program_owned_zeroed`; terminal pages through
   `account_is_zeroed_program_page` (length equal to the page size, owner, all zero). Nothing writes the page between the
   check and the write; the CPIs in between do not receive the page. Length: the boundary slices `0..96`/`0..128`, old
   `fill` covered the whole page; a longer page would now be left with a nonzero tail, but every path requires exact
   page length. A 0-length or short page panics at the same kind of point (slice index) in both texts.
3. **`require_unique_accounts`, `require_checkpoint_distinct`, `require_alias_free` now reject longer lists outright**
   (`> 18`, `registry > 2`, `lanes > 8`) with the duplicate error, where old code accepted a long list of distinct keys.
   Unreachable: every caller first requires an exact count (deposit 8/10/11, init 14, checkpoint 12, terminal at most 18
   with split checkpoint, registry slice built as exactly 2, lanes exactly 8). Terminal at 18 is exactly the bound.
4. **`verifier_checkpoint` changed from `Option<&AccountInfo>` to a slice**, and with `r1-split-checkpoint` +
   lane-invariant audit the CPI vectors are built with `verifier_checkpoint[0]` unconditionally. Same result because
   `proof_transport_verifier` (called in the plan, before the invoke) returns `NotEnoughAccountKeys` for an empty slice,
   and the production caller passes `&accounts[i..i+1]` or `&accounts[..0]`. CPI account order checked token by token
   against the old `vec!` + `push`/`insert`: metas `[proof, master, checkpoint, lane, registry, entry, vcheckpoint]`,
   infos `[proof, master, checkpoint, lane, registry, entry, vcheckpoint, verifier_program]` in both.
5. **Stack-height check** is now compiled on every target; on chain `get_stack_height()` is unchanged, same error code
   (`CpiInvocationForbidden`). Host path is the constant (tests). No change on chain.
6. **Short instruction data**: `len() < 4` returns `InvalidInstructionData` before the dispatch, as `get(..4).ok_or(..)?`
   did, and the dispatch's `Rent::get()?` / `Clock::get()?` early exits still bypass the second `set_return_data(&[])`
   (outer `Err(err) => return Err(err)`). Same.

### A2. Cannot change an on-chain outcome, or only if a precondition above fails

- Marker/lane/master writes now copy to `data[0..N]` instead of `copy_from_slice` on the whole data; if data were longer
  than N the old text panicked (length mismatch), the new one writes a prefix. Lane (768), marker (208), master (384),
  checkpoint (192) are all checked exact length earlier in the handler. Unreachable.
- Deposit: `transfer_infos` built after the writable-page preparation (old: before). The only failing step is
  `exact_five_accounts`, which already passed inside `plan_legacy_deposit_transfer_from_identity_v1` on the same slice.
  Cloning `AccountInfo` has no effect.
- Deposit/terminal withdrawal plan: `data_is_empty()` of the vault authority is read before the other authority checks
  (old: last in the `||` chain). Pure read, cannot fail, so the first failing check and the error are unchanged.
- `1u8 << u32::from(lane_id)` for `1u8 << lane_id` (u8). With overflow checks off both mask the amount by 7; with
  checks on both panic. Same. (Sites: pair_forest.rs deposit and `validate_pair_forest_request_accounts_v1`.)
- Line shifts: every touched file changed lines above on-chain code, so panic locations (file:line:col) in the ELF move
  in all of `processor.rs`, `pair_forest.rs`, `pair_forest_dispatch.rs`, `vault.rs`, `registry.rs`, `history.rs`,
  `nullifier.rs`, `deposit_transport.rs`, `error.rs`, plus the statement crate files. Not a behaviour difference. Round
  record: Pool ELF 90ceb6ea67590a50..., CU delta -1,405 (transfer) and +137 (withdrawal) measured for ASQ8 only.
- Statement-crate changes (`poseidon2.rs`, `incremental_merkle.rs`, `pair_forest_accounts.rs`, `pair_tree_profile.rs`,
  `nullifier_marker.rs`, `spend.rs`) are linked into the Pool, and the verifier crate depends on `aspis-statement`
  too. I did not trace whether the verifier's call graph reaches `external_linear_lazy`, `internal_linear_lazy`,
  `hash_fields` or `permute_optimized`; if it does, the verifier ELF changes in this range even though no verifier file
  changed (see B2).

## (B) Lists

### B1. Differences found (reading)

1. `require_unique_accounts` / `require_checkpoint_distinct` / `require_alias_free`: new rejection of over-long lists
   (A1.3). Unreachable.
2. Old `ok_or(..)?` sites with `?` conversion are now explicit `match` returning `Err(X.into())`; same value.
   `split_pair_forest_terminal_bump_hints_v1` returns `Err(ProgramError::InvalidInstructionData.into())`, the identity
   conversion. Same.
3. Deposit `load_deposit_inputs_v1`: three `NotEnoughAccountKeys` checks for master/lane/page appear in the same order
   (indices 0,1,2) and before the master decode. Same.
4. Terminal stage 2: `plan_terminal_withdrawal_v1` and marker creation are in the old order (layout, payer check,
   marker plan, withdrawal plan, marker creation CPI, verifier call, result checks, images, withdrawal CPI, delta
   check, writes lane/page/marker, return data). Same order.
5. Old `process_pair_forest_terminal_with_verifier_v1` generic signature kept only under `cfg(any(test, feature =
   "pair-forest-full-asf8-audit"))`; deployed build uses the host trait. Same two calls.
6. No difference found in: initialize (check order, plans, images, CPIs in order master, lanes 0..7, vault; zeroed
   checks master then lanes; writes master then lanes 0..7), checkpoint (creation CPI, zeroed check, writes checkpoint
   then master), deposit/terminal page prefix bytes (history tests compare to `write_new_page_unchecked`).

### B2. Could not decide

- Stack frames, heap use and CU of the new stage functions at the deployed features. The round record states 28 SBF
  stack-offset messages, none in `aspis_pool`, but did not compare against a frozen build; deposit, checkpoint and
  initialize CU were not measured. A stack overflow or CU exhaustion would change an on-chain outcome. The array
  `[AccountInfo; 8]` in the verifier CPI (replacing a heap `vec!`) puts about 384 bytes on the stack of
  `invoke_pair_forest_terminal_with_runtime_v1`.
- Whether the verifier ELF changes through the shared statement crate (A2, last bullet).
- Settlement and deposit inputs on the real runtime: the state comparison covers the Pool test fixtures (22 accepted,
  1,061 rejected calls), not an exhaustive search.

### B3. New properties of the new text

- A single write boundary (`account_write::write_account_data_v1`) with `data[start..end].copy_from_slice(bytes)`;
  range errors panic inside it.
- Writes happen after the CPI and after every check, with no borrow held across a CPI (old held two or three).
- Fresh pages depend on an all-zero page invariant for byte equality (A1.2).
- Lane/page/marker write lengths depend on earlier exact-length checks (A2).
- `UNIQUE_ACCOUNTS_MAX = 18` is a new ceiling, equal to the largest legitimate list.
- `keys_repeat` is a single loop; termination: each iteration advances `right` or `left`, bounded by `count <= 18`
  (counts 0 and 1 return false without a comparison).

## (C) Shift-cast bounds (zk-73 `shift-cast-bounds.tsv`)

Sites in this round, checked against the code at d78cbfaa403:

| Listed site | At d78cbfaa403 | Verdict |
|---|---|---|
| incremental_merkle.rs:338 `level as u32` | line 338, `while canonical && level < POOL_V1_TREE_DEPTH` (=20) | bound holds |
| incremental_merkle.rs:423 | line 423, `for level in start_level..POOL_V1_TREE_DEPTH` | bound holds |
| pair_forest.rs:663 | line 663, `while failure == 0 && level < POOL_V1_PAIR_TREE_DEPTH` (=20, pair_tree_profile.rs:33) | bound holds |
| pair_forest.rs:716 | line 716, `while frontier_canonical && level < POOL_V1_PAIR_TREE_DEPTH` | bound holds |
| pair_forest.rs:1772 | now line 1708, `enumerate()` over `next_frontier` (array of 20) | bound holds; line number differs from the tsv because the tsv is at a later commit (rounds 2d/2e) |

Not in the tsv, in this round, lossless:

- incremental_merkle.rs:151 `carry_level as u32` in `append_one_core_v1`: guarded by `carry_level < POOL_V1_TREE_DEPTH &&`
  evaluated first (short circuit), so the cast sees at most 19. Holds.
- nullifier.rs:65 `(7 * (7 - group)) as u32`: `group` is a `usize` with `while group < 8`; amount at most 49 < 64. Holds.
  (The tsv says eleven sites; these are a twelfth and thirteenth in this range.)
- Widening conversions (`u32::from(INTERNAL_SHIFTS[i])` with `[u8; 15]` values at most 16, `u32::from(lane_id)`,
  `u32::from(output_lane)`) cannot truncate.

## Tests run (tests on listed inputs)

Harness: `git archive d78cbfaa403` of `crates/aspis-core`, `crates/aspis-statement`, `programs/aspis-pool`, the docs
crates they path-depend on, root `Cargo.toml` cut to those three members, `Cargo.lock` copied; offline, `--jobs 4`,
release. No repository file modified; target dirs outside the worktree.

- Token comparison, X8 kept bodies against pre-round text (`tokcmp/tokcmp.py`, output `tokcmp/output.txt`):
  `decode_pool_v1_pair_forest_lane_state_v1`, `encode_pool_v1_pair_forest_checkpoint_v1`,
  `plan_pool_v1_pair_forest_checkpoint_v1` and `PoolV1PairLeafWitnessV1::validate` bodies in X8's patches
  (f8c521f75ed) are token-identical (whitespace and comments stripped, name and `this`/`self` normalised) to the
  text at 8ba85f1946b and at 3d700effcabe.
- X8's tests for those four functions plus the round's own differential tests, with X8's two statement patches applied
  to d78cbfaa403 (`patch -p1`, applied cleanly): `runs/statement-overflow-off.txt` (14 passed) and
  `runs/statement-overflow-on.txt`. Pool crate lib tests: `runs/pool-overflow-on.txt`, `runs/pool-overflow-off.txt`
  (85 passed, 0 failed in each; statement subset 14 passed with overflow checks on and off). Pool tests ran with the deployed feature list and the frozen-copy-based differential tests the author added; the Pool X8 set does not cover this round's Pool functions.
- The X8 tests are for 4dceeaab48e files and were appended to the d78cbfaa403 files; they exercise the new text
  against kept frozen bodies for those four functions only.

## (D) Test gaps

- No differential test with the old and new handler text run side by side on every handler. The comparison used the
  existing Pool test fixtures only. Initialize and checkpoint have a state comparison via fixtures but no randomized
  differential.
- No test for borrow-failure or aliasing (the old borrows-before-CPI guard); a test with the same account passed twice
  is excluded by `require_unique_accounts`, which has its own test.
- Withdrawal plan helpers (`withdrawal_vault_authority_v1`, `withdrawal_vault_address_ok_v1`,
  `withdrawal_plan_from_checked_values_v1`) and `exact_five_*accounts` have no direct differential test. Hints `Some`
  vs `None` and the order of authority/destination/vault checks are covered only through plan tests.
- `require_zero`, `account_key_or_zero`, `keys_repeat` boundary counts: covered through `require_unique_accounts`
  (counts 0..18) only.
- `verifier_selection_from_entry_v2` and registry v1/v2 slice-pattern replacements: no differential test.
- `write_deposit_accounts_v1` rollover/genesis against a page that is not zero: no test (the invariant is relied on).
- No SBF-stack or CU check for deposit, checkpoint, initialize.

## Extra item: frozen deposit write sequence (3d700effcab), read from the frozen source before reading Y3

Source read: `programs/aspis-pool/src/pair_forest.rs` `process_pair_forest_deposit_with_runtime_v1` (frozen lines
988-1196) and `processor.rs` `create_or_allocate_pda{,_with_rent}`. My list, in order. "Account" is an index into
`accounts`; page index is 2 (genesis, same page) or 3 (rollover). All checks are before step 1 and are omitted here.

Layouts: genesis 10 accounts (0 master, 1 lane, 2 page, 3 mint, 4 source, 5 authority, 6 vault, 7 token, 8 payer, 9
system); same page 8 accounts (3..7 as above); rollover 11 accounts (0 master, 1 lane, 2 current page, 3 next page, 4
mint, 5 source, 6 authority, 7 vault, 8 token, 9 payer, 10 system).

1. Sysvar read `Rent::get()` (inside `create_or_allocate_pda`), only if the page is system-owned (genesis or
   rollover). Not an account write.
2. Only if preparation is `CreateOrAllocateSystemOwned` (page owned by System, empty), page account P = accounts[2]
   (genesis) or accounts[3] (rollover), payer = accounts[8] or [9], system = accounts[9] or [10]:
   - if `P.lamports() == 0`: CPI `invoke_signed` System `create_account(payer -> P, required_lamports, 8256, pool
     program)` signed with the page PDA seeds. Moves `required_lamports` from payer to P, sets size 8256 and owner.
   - else: if `deficit = required.saturating_sub(P.lamports()) != 0`: CPI `invoke` System `transfer(payer -> P, deficit)`
     (lamport move). Then CPI `invoke_signed` System `allocate(P, 8256)`, then CPI `invoke_signed` System `assign(P,
     pool program)`.
   (`required_lamports = rent.minimum_balance(8256).max(1)`.)
3. Zeroed check on P (`require_program_owned_zeroed`): owner, exact length, all zero, rent exempt. Read only.
4. Mutable data borrows acquired: lane = accounts[1], then page = P. No write.
5. CPI `invoke` SPL Token `TransferChecked`, accounts [source accounts[token_start+1], mint [+0], vault [+3], authority
   [+2], token program [+4]] (token_start is 3 for genesis/same page, 4 for rollover), `amount` as u64, `decimals`. Moves
   tokens source to vault, no lamports of the Pool.
6. `validate_exact_deposit_delta_v1`: reads source and vault token data, checks the balances. No write.
7. Data write: accounts[1] (lane), bytes `[0, 768)` = `next_lane_image`.
8. Page write by mode:
   - FreshGenesis: accounts[2] `[0, 8256)` zero fill; then `[0,4)` magic; `[4]` version; `[5]` capacity log2; `[6]`
     digest encoding version; `[8,40)` lane key; `[40,48)` page number 0 LE; `[48,56)` first sequence 0 LE; `[56,58)`
     filled = 2 LE; `[64,96)` canonical old lane root; `[96,128)` canonical new root.
   - ExistingSamePage: accounts[2] `[64+32*filled, 96+32*filled)` canonical new root; then `[56,58)` `filled+1` LE.
   - FreshRollover: accounts[3] `[0, 8256)` zero fill; `[0,4)`, `[4]`, `[5]`, `[6]`, `[8,40)` lane key, `[40,48)` next page
     number, `[48,56)` first sequence = `append.root_sequence`, `[56,58)` filled = 1, `[64,96)` canonical new root.
9. Return `Ok(())`. No lamports write outside step 2 (the Pool has no direct lamports write).

Comparison with Y3's `reference-frozen-3d700effcab.txt` (AS8D section; read after the list above):

- Y3's data writes match mine for all three modes: lane `[0,768)`; genesis page header, `[64,96)`, `[96,128)`; same page
  `[64+32*filled, 96+32*filled)` then `[56,58)`; rollover `[0,96)` after normalisation. Y3's fill(0) is `[0, len)` and
  its normalisation drops it as checked zero; I record it as `[0, 8256)` and agree on the justification.
- Y3 lists the token `invoke` and the delta validation before the lane write, as I do.
- Difference 1: Y3's AS8D path lists only the token CPI as "other" and the data writes. It does not list the page
  creation CPIs of step 2 (System `create_account`, or `transfer` plus `allocate` plus `assign`), which are the only
  lamport moves and happen before the token CPI. Under the stated purpose (write order), these CPIs matter for the
  order claim "no write or lamport move after a failing check" and for rollback.
- Difference 2: Y3 notes the two mutable borrow sites (lines 1168, 1169) in its borrow inventory but not as a step in
  the path; in the frozen text they sit between the page preparation and the token CPI. This is the ordering that round
  2c changed.
- No difference in byte ranges, accounts, or order of data writes. I did not read Y3's reference for settlement.
