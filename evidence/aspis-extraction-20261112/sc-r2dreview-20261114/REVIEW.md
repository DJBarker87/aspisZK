# Reading review of round 2d (Pool, programs/aspis-pool/src/pair_forest.rs)

Status: a reading review, nothing proved. Range d78cbfaa403..4dceeaab48e, one file, 306 lines added and 77 removed.
Reviewer lane: Stream C reviewer for zk-db. Deployed Pool features read from the round record:
`r1-split-checkpoint, pair-forest-source-invariant-audit, pair-forest-source-result-invariant-audit` (so the
deposit decoder is `decode_lane_account`, the terminal one `decode_lane_bytes_from_program_invariant_v1`, the page
validator `validate_root_page_bytes`; the three audit-variant validators I read also require exact lengths).
Overflow checks off on chain, on in tests. "Frozen" below means the pre-round text at d78cbfaa403 (the record's
base); the true frozen 3d700effcab write sequence is covered by zk-73's Y3 record and was not re-derived here.

Method: read the full diff and every function it touches; read the premise functions the round relies on
(`require_program_owned_zeroed`, `decode_master_account`, `decode_lane_account`, `decode_lane_bytes_from_program_invariant_v1`,
`validate_root_page_bytes`, `account_is_zeroed_program_page`, `plan_pair_forest_spend_layout_v1`, `select_deposit_page_mode_v1`,
`classify_nullifier_marker_account_v1`, `decode_pool_v1_pair_forest_{master,lane_state}_v1`, `root_page_append_one_v1`);
token-compared the code lines (comments and whitespace stripped) of the commit diff against the record's
`patches/pool__pair_forest.patch`: identical, only comment wording differs. Harness: `harness.rs`, outputs
`out-overflow-on.txt`, `out-overflow-off.txt` (std only, rustc -O, both overflow settings).

## (A) Findings

### A1. Can change an on-chain outcome at the deployed features

1. None found on an input the old text accepts. A reading: every new check is a conjunction of `start <= end`,
   `end - start == bytes_len`, `end <= data_len` over values that, at each site, are pinned by an earlier check that
   the old text already performs (table below). Tests on listed inputs (harness part 1: 46,656 cases of
   data_len/start/end/bytes_len including usize::MAX edges, both overflow settings, panics caught from
   `data[start..end].copy_from_slice(bytes)`): `write_range_fits_v1` is true exactly when the old boundary body does
   not panic. Part 2: for the same-page append over every u16 `filled`, the fit check against an 8,256 byte page is
   true iff `filled <= 255`, first failure at 256.

2. Question (a). On every input where the old code would fail at a write by panic, the new pre-check returns an
   error instead, so the outcome class changes (abort with panic log to error return with code), as the round
   record says. I could not construct such an input at the deployed features: each premise below holds on the path
   to the write. So (a) is a statement about inputs that, by this reading, do not exist; if a premise below were
   wrong, the new error value is the one in the table, not a panic, and that would be a difference.

   | Write | Length pinned by (old text) | Pinned before any CPI that could matter? | New error | Old failure if pin were wrong |
   |---|---|---|---|---|
   | init master 0..384, lanes 0..768 | `require_program_owned_zeroed` len == exact, `InvalidFreshAccount`, run after the creation CPIs | yes, no CPI after | `InvalidFreshAccount` | slice panic |
   | checkpoint image 0..192 | `require_program_owned_zeroed(...,192,...)` after the creation CPI | yes | `InvalidFreshAccount` | slice panic |
   | checkpoint master 0..384 | `decode_master_account` (len != 384 gives `InvalidAccountType` via the decoder's `WrongLength` map) in the planner, before the creation CPI; master is not in the CPI | yes | `InvalidAccountType` | slice panic |
   | deposit lane 0..768 | `decode_lane_account` (decoder checks `bytes.len() != 768` first) in `load_deposit_inputs_v1`; lane not in the token CPI or the page-creation CPI | yes | `InvalidAccountType` | slice panic |
   | deposit genesis page 0..128, rollover 0..96 | `require_program_owned_zeroed(...,8256,...)` after the creation CPI | yes | `InvalidFreshAccount` | slice panic |
   | deposit same page root `64+32f..+32`, counter `56..58` | `validate_root_page_bytes` len == 8,256 and `filled == slot+1` with next root on the same page (`select_deposit_page_mode_v1` branch `next page == current page`), so `f <= 255` | yes | `InvalidAccountType` | slice panic (f=256 would not fit) |
   | settlement lane 0..768 | `decode_lane_bytes_from_program_invariant_v1` len == 768 | lane is read-only input to the verifier CPI; a non-owner cannot resize | `InvalidAccountType` | slice panic |
   | settlement genesis page 0..128 | `account_is_zeroed_program_page` (owner and len == 8,256) in the layout | yes | `InvalidAccountType` | slice panic |
   | settlement same page | as deposit, via `validate_lane_current_page` with the same slot argument (`current_location.page == next_location.page`) | yes | `InvalidAccountType` | slice panic |
   | settlement rollover page 0..96 | layout requires `account_is_zeroed_program_page(next)` and `is_writable`, else `InvalidFreshAccount` | yes | `InvalidFreshAccount` | slice panic |
   | settlement marker 0..208 | `classify_nullifier_marker_account_v1` requires a program-owned marker to have len == 208; a system-owned empty one is created (CPI, 208 bytes) then re-classified | yes; marker is not in the verifier or token CPI account lists | `InvalidNullifierMarkerAccount` | slice panic |

   The error the new check returns for a malformed account at a site is the error the old text returns for the same
   malformed account of that role where that pin is checked, as the record's table states. I confirmed the error
   names against the code for each row. One wording point in the record: for the settlement genesis page the new
   error is `InvalidAccountType`, which is what the old text returns for a page that is not an exact zeroed page
   (the branch falls to `validate_lane_current_page`), not what `account_is_zeroed_program_page` itself says. This
   is a different path reaching the same value, and unreachable at the write anyway.

3. Question (d), order. The new checks sit at the head of each write stage, after every other check and CPI of the
   handler, and before the first write. Old text: no check between the last prior check and the first write except
   the boundary's own borrow error. So on every input that reaches the write stage and passes the premises, the
   first error is unchanged (no new check can fire before an old one). Within the new checks the order is lane,
   page, marker (settlement) and checkpoint image, master (checkpoint); this differs from nothing observable
   because all of them are unreachable at the deployed features. For initialize the nine fit checks are an `&&`
   chain evaluated in write order, master first; a short account at any position gives the single
   `InvalidFreshAccount`, as the old text would have reached a panic at the first short one.

4. Question (c), same lengths and no realloc or CPI in between. Yes at the Rust level: every `data_len()` call is
   made in the write stage itself, immediately before the first write, with no CPI between the read and the write.
   (The round record says "before the handler's first boundary call"; that is what the code does.) The premise
   pinning the length was established earlier, with CPIs in between at deposit, settlement and (create CPI before
   the pin) checkpoint and initialize; the CPIs involved are System creation of other accounts, the token transfer,
   the verifier call, none of which can resize an account that the Pool owns and that is not in its own account
   list. I did not find a Pool-side realloc (`grep realloc` empty at 4dceeaab48e).

### A2. Differences that need a state not reachable by reading, recorded because they are real on the new text

5. Borrow state. `AccountInfo::data_len()` is `self.data.borrow().len()` (solana-account-info 2.3.0 lib.rs:93-95),
   which panics if the data `RefCell` is mutably borrowed. The old text reached the same accounts only through
   `try_borrow_mut_data`, which returns `AccountBorrowFailed` if any borrow is outstanding. Harness part 3 shows both
   behaviours on a RefCell. So if a mutable data borrow of lane, page, marker, master, checkpoint or an initialize
   account were live at the write stage, the old text returned an error where the new text panics. I found no such
   borrow: the only non-test `try_borrow_mut_data` in the Pool crate is the boundary, which drops its guard before
   returning; `vault.rs:783` is `#[cfg(test)]`; `pair_processor.rs` borrows are in the legacy path the record says
   is not reached. Duplicate accounts (shared RefCell) are rejected by `require_unique_accounts` before the write
   stage in all four handlers. Same-class panic site, no reachable input.

6. Index moved earlier. `accounts[writable_page_index]` (deposit), `accounts[page_index]` and
   `accounts[layout.marker_index]` (settlement), `accounts[...]` in initialize and checkpoint are evaluated before the
   first write now. An out-of-range index is a panic in both texts; before it was after the lane write (a rollback
   either way) and now it is before it. Reaching it needs a short account list, which `require_exact_account_count`
   rejects earlier. No outcome difference by reading.

7. Pure computation moved earlier. `new_root_page_prefix_two_v1`, `new_root_page_prefix_one_v1`,
   `root_page_append_one_v1` (and `verified_afterstate` copy in settlement) now run before the lane write.
   `root_page_append_one_v1` has the only arithmetic that could trap: `header.filled + 1` (u16). It traps (overflow
   checks on, harness part 2: at filled=65535) and wraps (off). `filled` is capped at 256 by
   `validate_root_page_bytes` (`filled > 256` is `StateHistoryMismatch`) and further by the `filled == slot+1`
   check, so it is at most 255 on the same-page path. Unchanged arithmetic; only its position moved.

## (B) Lists

Differences found (text level, none reachable):
- D1. Panic-to-error at a malformed write range (record states it; no reachable input found).
- D2. Borrow-outstanding: error to panic (item 5; no reachable input).
- D3. Index, page-bytes and afterstate evaluation before the lane write instead of after (items 6, 7).
- D4. Settlement and deposit write paths now go through `write_root_page_v1` with the same calls, same arguments,
  same order (read against the old branches one by one: genesis `0..128`, same-page root then counter, rollover
  `0..96`, settlement pages at `accounts[3]` or `accounts[next_index]`).
- D5. The deposit page error is chosen by mode (`InvalidFreshAccount` for fresh, `InvalidAccountType` for same page).

Could not decide:
- U1. Whether the true frozen text (3d700effcab, rather than d78cbfaa403) has the same behaviour on malformed
  writes. I relied on zk-73's Y3 record for the frozen-to-d78 write sequence and did not rederive it.
- U2. SBF stack frames. `RootPageWriteV1` (Copy enum, up to 130 bytes of array) and the 3-tuple from
  `terminal_page_write_v1` add locals to `write_terminal_accounts_v1` and `write_deposit_accounts_v1`. The record
  says both builds print the same 28 stack-offset messages, none in `aspis_pool`; I did not rebuild with
  cargo-build-sbf (Mac-only, brief), so the frame sizes are from the record only.
- U3. Whether the record's source tree for the Pool ELF measured (sha256 6302e355...) is byte-identical to
  4dceeaab48e; I checked the patch text against the commit diff only (code tokens equal).

New properties of the new text:
- N1. Every `data_len()` read now sits after the handler's last CPI and before its first write, so gate (viii) holds
  textually; in the Aeneas emission the same sites are reads after a cross-program call. The F2 finding
  (f2-fidelity-pool: emitted reads after a CPI see the pre-call account) therefore applies to the new reads too: the
  new `data_len` of the created checkpoint (checkpoint), of the created fresh page (deposit genesis and rollover),
  of the created marker (settlement) and of the nine created initialize accounts would read pre-call lengths in the
  emitted model and fail the new check with `InvalidFreshAccount` or the marker error where Rust passes. The Rust is
  correct there because the SDK refreshes the slice after `invoke`; the model is not until the F2 fix. Round 2d
  adds sites of the class F2 counted at eight (the existing `require_program_owned_zeroed` and the marker re-
  classify are two of them). I did not check whether F2's count of eight was taken before or after these reads.
- N2. The boundary's contract text (account_write.rs doc comment) still states the range precondition as a caller
  obligation; the code now discharges it at the four handlers' call sites, so the comment is stale (file unchanged,
  record says so).
- N3. Initialize `initialize_writes_fit_v1` uses literal `FOREST_FIRST_LANE_ACCOUNT_INDEX + k` and `lane_images[k]`
  for k = 0..7; `lane_images` is indexed 0..7 exactly as the write function does. If it ever held fewer than 8
  entries both panic, the new one before any write.
- N4. Line shift (brief item 7): the round's first edit is at line 1278 and every function below it moves down by
  a fixed amount (+ about 306 lines by the end). Panic locations carry file:line:col, so ELF bytes of every
  later panic site change. Not a behaviour difference. Functions above 1278 (decoders, planners at 400-1100) keep
  their lines.

## (C) Shift casts

zk-73's `shift-cast-bounds.tsv` lists three `pair_forest.rs` sites: lines 663, 716, 1772 (the loop `for (level, node)
in afterstate.next_frontier.iter().enumerate()` with `next_pair_index >> (level as u32)`). None lies in a function
this round changes. Lines 663 and 716 are above the round's first edit; line 1772 is in
`validate_afterstate_frontier`-class code between the changed deposit and settlement hunks and is not touched by
any hunk. I checked the stated bound at 1772 against the code (`next_frontier` is an array of
`POOL_V1_PAIR_TREE_DEPTH` = 20 entries, so `level < 20`): it holds by reading. I did not re-derive 663 and 716.
The round adds no `as u32` shift (`grep 'as u32'` on the diff: none).

## (D) Test gaps

- T1. No X8 old-body differential exists for round 2d's functions. The X8 tests at a2e8a2a9e20 in
  `pair_forest.rs` cover `account_is_zeroed_program_page`, `require_program_owned_zeroed` and the lane decoder;
  none keeps an old copy of `write_deposit_accounts_v1`, `write_terminal_accounts_v1`, the checkpoint tail, or the
  initialize write stage, so item 6 of the brief (token comparison of a kept old body) cannot be run for them.
- T2. The author's tests (`x2d_write_range`, three tests) cover: the fit predicate against a slice oracle over
  10,000 small combinations plus two extremes; page fit up to the last slot; initialize with each of nine accounts
  one byte short. Not covered: deposit, checkpoint, or settlement write stage with a malformed account (the
  error values `InvalidAccountType`, `InvalidFreshAccount`, `InvalidNullifierMarkerAccount` returned by the new
  checks are never asserted for those handlers); the mutably-borrowed account case (item 5); a settlement call
  with a rollover page at length 8,255.
- T3. The 1,083-call handler comparison and the 88 Pool tests exercise accepted and rejected inputs through the
  public handlers only; by the record's own account every rejected call has the same error as before, which is the
  right evidence for question (b) and (d) on those inputs, and says nothing about the unreachable region.
- T4. Question (b) tests on listed inputs: the 22 accepted calls (initialize, deposits genesis, checkpoint,
  settlement paths) pass the new checks. No accepted ROLLOVER deposit or settlement is in the recorded accepted
  set that I could find in the record; the rollover branch was read, not run through a handler.

## Spot-check of zk-73's account of gate (v)

Claim: gate (v) fails on 4dceeaab48e because code moved and locals were renamed with unchanged write sequences.
A reading supports it for the two handlers asked about.
- Checkpoint: the write call sequence is checkpoint `0..192` then master `0..384`, as in d78cbfaa403. The new text
  binds `checkpoint_data_len`, `master_data_len` and evaluates `planned.checkpoint_image.len()` /
  `planned.next_master_image.len()` before the first write; in the emission these add bindings so the bytes
  locals shift from `s, s1` to `s2, s3`, which a text comparison of call tokens would flag. The arguments are the
  same account, range and array.
- Deposit: the page write branches are removed from `write_deposit_accounts_v1` and live in `write_root_page_v1`
  with the same calls in the same order (compared against the old diff lines one branch at a time). The page bytes
  are chosen by a three-way match before the lane write, so Aeneas's tail duplication gives three lane writes in
  that definition. Sequence per mode: lane `0..768`, then page (genesis `0..128`, same page root then `56..58`,
  rollover `0..96`). Unchanged from the base.
- Settlement was not asked but reads the same way: lane, then `write_root_page_v1`, then marker.
Not verified by me: the emission-level result of the sequence-form gate (I read the record, not the Lean).
