# Round 2f FIX re-read, SETTLEMENT handler (ASQ8), Pool

HEAD READ: 43f80fd9d674de13ff952d2b94e1be9dc2096c40 (origin/aspis/r2f-cpi-read-20261114), provisional.
Reference: FROZEN 3d700effcab. Chain read: 093bd37aef4, 304f292cb4d, fda1d4e36a8, 43f80fd9d67.
Deployed features assumed: r1-split-checkpoint (which enables pair-forest-verifier-lane-invariant-audit and
pair-forest-account-evidence), pair-forest-source-invariant-audit, pair-forest-source-result-invariant-audit. Overflow checks off.
Wording: these are readings of the source and tests on listed inputs. I ran no tests and no build. Scratch copies of the
head and frozen files are in scratchpad/r2ffix/h and /f; I compared every function in the five scope files by a
whitespace-and-comment-normalised text diff (split.py) and read each changed one.

## (A) Findings, ranked (by whether they can change an on-chain outcome at the deployed features)

None found that changes accept/reject, error code, written bytes or lamports moved. Observations, in rank order:

### N1 (could not decide, heap margin only): settlement heap use differs in both directions, not measured
New heap bytes at head: marker creation copy (208 B, only when the marker is created in this instruction), vault and
destination copies after the Token CPI (2 x 165 B, withdrawal only). Worst case about 538 B. Bounds, each fixed before the
allocation: the marker copy's length is what the System call just set (exact_bytes = 208, a constant of the call);
the two token copies are 165 B each because `plan_legacy_withdrawal_transfer_from_identity_v1` runs
`parse_legacy_token_account_v1` (exact length 165, else error) on both accounts before CPI 1 and the Token program does
not resize them. No account data whose size the submitter controls is copied (the F1/F2 shapes are gone).
Heap removed at head: in `invoke_pair_forest_terminal_with_runtime_v1` (deployed feature set) frozen built `vec![..6 metas..]`
then `push` and `vec![..7 infos..]` then `insert`, so the bump allocator never freed the pre-growth buffers (reading: roughly
1 KiB or more); head builds the 7 metas exactly and holds the 8 infos in a stack array. So the net direction at head is
probably less heap, but I did not measure. A flip would need a transaction within about 1 KiB of the 32 KiB limit. No input constructed.
The default-off `pool-heap-measure-audit` build exists; I saw no recorded figure for a settlement (create + withdraw) in what I read.

### N2 (no outcome change at the deployed set): the three mutable borrows now follow the Token CPI (the earlier F3, unchanged by the fix)
Frozen: `try_borrow_mut_data` of lane, page, marker before the withdrawal CPI, held across it. Head: each borrow at its write
(`write_account_data_v1`), and lengths read earlier through `try_borrow_data` (`account_data_len_v1`, the fix's change: the error on
an outstanding mutable borrow is AccountBorrowFailed, as the frozen mut-borrow returned, not a panic). Differs only if one
of the three accounts has an outstanding borrow. Nothing in the Pool holds one there; none of the three is in the Token CPI
metas; `require_unique_accounts` (18-key cap, exact count checked first at `plan_pair_forest_spend_layout_v1`) rejects aliases.
The head's own test (`settlement_write_stage_errors_and_borrowed_accounts`) shows the changed point (a held shared borrow now fails at that write, after earlier writes,
not before any); every such error aborts the instruction, so the earlier writes roll back. Attempt to construct a differing input: no
CPI-free way for a caller to place an outstanding borrow in this program. None found.

### N3 (no outcome change): three new error returns before the first write where frozen would have panicked in `copy_from_slice`
Lane (`InvalidAccountType`), page (`page_error`), marker (`InvalidNullifierMarkerAccount`). Lengths are fixed earlier: lane by
the lane decoder (exact length) and the lane is passed read-only to the verifier CPI only; page by `account_is_zeroed_program_page`
(exact length) or `validate_root_page_bytes` (exact length); marker by classify/recheck (exact 208) or, when created, by the System
call. A panic and an error both abort the instruction. No accepted input reaches them.

### N4 (written bytes, same on listed inputs): fresh page receives only its prefix; frozen zeroed the whole page first
Genesis and rollover pages are checked all-zero, exact length, program-owned and writable in the layout stage before CPI 1.
The page is in no CPI's account list (marker infos [payer, marker, master, System program]; verifier infos [proof, master, checkpoint,
lane, registry, entry, verifier checkpoint, verifier program]; Token infos [vault, mint, destination, authority, token program]),
the Pool owns it, and `require_unique_accounts` keeps it distinct. The prefix bytes were compared with
`write_new_page_unchecked` on 400 constructed inputs and the append bytes on all filled counts (tests `x2c_page_write_tests`). Header
bytes 7 and 58..64 stay zero as before. Genesis passes (lane key, 0, 0, lane.tree.root, next_root), rollover (lane key, page_number,
next_pair_index, next_root): the frozen arguments.

### Other reshapes read, no difference found
Slice patterns and `ok_or` to length checks (registry v1/v2, vault five-account helpers, layout); the lane-bytes helper
(`decode_lane_bytes_from_program_invariant_v1`, the deployed decoder: first failing byte check, then first failing frontier level with its
frozen error); `require_unique_accounts` (pairwise scan in the frozen order, cap 18, padded key array); the six pairwise
key comparisons in the dispatch plan; `require_checkpoint_distinct` (a registry slice longer than 2 now returns InvalidArgument; only
caller passes 2); `validate_root_page_bytes` loop (first non-canonical root still ends in InvalidAccountData before any out-of-range index);
`process_instruction` dispatch helper (a sysvar `?` error still returns without the second return-data clear); `next_pair_forest_lane_v1`
shift as `level as u32`. The verifier-call account order (metas and infos) is the frozen one.

## (B) Read-position table (every read after a call in the settlement path, head)

Calls: CPI1 = marker creation (System; only when the marker is System-owned and empty). Metas: payer WRITABLE, marker WRITABLE,
master READ-ONLY signer (the create_with_seed base), System program in infos only (executable). In the prefunded branch: Transfer
(payer, marker writable), then AllocateWithSeed and AssignWithSeed (marker writable, base read-only). CPI2 = verifier: all seven metas read-only.
CPI3 = Token TransferChecked (withdrawal only): vault WRITABLE, destination WRITABLE, mint read-only, authority read-only signer.
Handler = process_pair_forest_terminal_with_host_v1 (pair_forest.rs:2284); line numbers are in h/ copies of the head files, named per file below.

| handler | file:line at head | account | field | call(s) before it | reason claimed / found | verdict |
|---|---|---|---|---|---|---|
| settlement | pair_forest_dispatch.rs plan (proof_transport_verifier, require_verifier_program) | proof | key, executable, is_signer, is_writable | CPI1 | not passed to CPI1 (i) | holds |
| settlement | same | verifier_program | key, executable, is_signer, is_writable, owner | CPI1 | not passed to CPI1 as an info (i) (the System call's infos are [payer, marker, master, System program]) | holds |
| settlement | same | verifier checkpoint | owner, flags, key | CPI1 | not passed (i) | holds |
| settlement | plan_pair_forest_terminal_dispatch_with_bytes_v1 | master | owner, executable, is_signer, key | CPI1 | passed read-only as the base (ii); key/flags also (iii) | holds |
| settlement | same | forest checkpoint, lane | owner, executable, is_signer, key | CPI1 | not passed (i) | holds |
| settlement | registry.rs authenticate_verifier_selection_v1/v2 (called from the plan) | registry, entry | owner, is_writable, executable, is_signer, key, DATA (borrow, decode) | CPI1 | not passed to CPI1 (i); read live at the frozen position, no copy | holds (this is F1's account pair) |
| settlement | pair_forest_dispatch.rs authenticated.matches_verifier_owner | verifier_program | owner | CPI1 | (i) | holds |
| settlement | nullifier.rs recheck_pair_forest_nullifier_marker_copy_v1 (via processor.rs create_pair_forest_nullifier_marker_if_needed_v1) | marker | owner, data (empty / length 208 / zero / decode) | CPI1 (marker passed writable) | comes from `invoke_signed_copy_v1` copy (index 1 = marker) after the last call of the branch, in the frozen check order | holds |
| settlement | same | marker | lamports (rent.is_exempt) | CPI1 | from the same copy; when no creation happens no call precedes and it is read live | holds |
| settlement | nullifier.rs recheck_..._copy_v1 | marker | is_writable, executable, is_signer | CPI1 | (iii) | holds |
| settlement | pair_forest_dispatch.rs invoke_pair_forest_terminal_with_runtime_v1 (pre-CPI2 checks: proof owner/flags only when not r1-split, require_checkpoint_distinct, registry slice length) | proof, checkpoint, lane, registry, entry | keys, flags | CPI1 | (i) or (iii) | holds |
| settlement | pair_forest.rs verify_terminal_v1 validate_authenticated_terminal_result_v1 | master, checkpoint, lane | key | CPI1, CPI2 | (iii) | holds |
| settlement | pair_forest.rs write_terminal_accounts_v1 (`account_data_len_v1`) | lane | data length | CPI1, CPI2 | passed only to CPI2, read-only (ii); not passed to CPI1 | holds |
| settlement | same | page (accounts[3] or [4]) | data length | CPI1, CPI2, CPI3 | not passed to any call (i) | holds |
| settlement | same (`created_or_account_data_len_v1`, created case) | marker | data length | CPI1 | taken from the creation's copy (`Some(len)`) | holds |
| settlement | same (`created_or_account_data_len_v1`, existing case) | marker | data length | CPI2, CPI3 (no CPI1 call is made for it) | not passed to CPI2/CPI3 (i); no creation, so no CPI1 either | holds |
| settlement | same, `write_account_data_v1` x 3 | lane, page, marker | mutable data borrow and write | CPI1, CPI2, CPI3 | borrow of live account; none of the three is passed writable to a later call (lane read-only in CPI2; page none; marker none after CPI1) | holds |
| settlement | pair_forest.rs settle_terminal_withdrawal_v1 -> vault.rs validate_exact_withdrawal_delta_v1 | vault | data (parse, authority, amount) | CPI3 (passed writable) | from `invoke_signed_copy_two_v1` copy index 0 (infos = [vault, mint, destination, authority, token program]) | holds |
| settlement | same | destination | data (parse, mint, amount) | CPI3 (passed writable) | copy index 2 | holds |
| settlement | same | mint, vault, destination, authority, token program | key | CPI3 | (iii) | holds |
| settlement | vault.rs plan values `vault_before`, `destination_before` (not a read after a call) | vault, destination | data at plan time | none before the plan | plan runs before CPI1 in frozen and head; `vault_after`/`destination_after` are plan values compared with the post-CPI3 copies | holds (same position as frozen) |
| settlement | pair_forest.rs write stage reads of lane tree and page header | lane (decoded value), page header (decoded value) | decoded pre-call | CPI1, CPI2, CPI3 | decoded before any call; neither account passed writable | holds |

No read of payer or System program account fields after CPI1 (the payer and System checks run before CPI1 and again at the start of the creation function, before its first call).
Reads outside the deployed feature set (not built): in the `not(r1-split-checkpoint)` branch `derive_pair_verifier_account_claim_v1(verifier_program, proof)` reads live; neither account is passed to CPI1, so (i) would hold. Mention only.

## (C) F1 and F2 status in this scope

F1 (registry/entry data copied to the heap before the owner and key checks): CLOSED in this scope. `read_terminal_dispatch_views_v1`
and the view structs no longer exist at head (grep of all scope files). The settlement's whole dispatch is the frozen code again:
`authenticate_verifier_selection_v1/v2` borrow the data only after `require_readonly_registry_account` and the address checks,
exactly as frozen; the only edits are slice-pattern-to-length-check and `match` for `?`. The only `to_vec` calls in the scope outside tests are
`account_write.rs` (the five boundary copies), `pair_forest_dispatch.rs` request/statement bytes (frozen), none on a registry slot. So a large registry or entry
account again reaches the registry error at the frozen point. Attempt to construct a differing input: registry slot with 10 KiB data and a wrong owner, in
the v1 and v2 paths: the check sequence matches frozen; no differing input.

F2 (payer data copied by the creation boundary): CLOSED for the settlement marker creation. `create_or_allocate_with_seed_copy_with_rent_v1`
uses `invoke_signed_copy_v1(.., index 1)` (marker only) on the last call of each branch; no payer data is copied, and `payer.owner` is not re-read
after a call. Prefunded marker with deficit 0 and a data-carrying System-owned payer: no copy of the payer, the Transfer is skipped as frozen. Attempt: same
input as the earlier F2 (80-byte nonce-account payer, prefunded marker); no differing path.

## (D) Could not decide

1. Heap: see N1. Needs the `pool-heap-measure-audit` figure for a settlement with marker creation plus withdrawal at frozen and head. Direction by reading favours head (less heap), not measured.
2. SBF stack frames: head adds stage helpers with `#[inline(always)]` bounds, a `[Pubkey; 18]` key array, a stack `[AccountInfo; 8]` and returns structs by value
   (`TerminalInputsV1`, `TerminalVerifiedV1` hold Boxes). I read no compiler output for frame sizes or the 4 KiB frame/stack-depth warnings. Not decidable from source.
3. The agave refresh rule is taken from the brief (writable, non-executable accounts passed in account_infos). I did not re-read cpi.rs for whether "writable" is the
   callee instruction meta or the caller's flag. The table holds under either reading because the accounts passed read-only in the metas (master, CPI2 accounts, mint, authority) are
   also not refreshed under the meta reading, and under the flag reading master is WRITABLE at transaction level only if the transaction marked it so; if refresh followed the
   caller's flag, master's owner/lamports/data could be refreshed by CPI1, but System cannot change a Pool-owned account that is not in its metas as writable, so no value changes. No finding.

## (E) Test gaps (tests I read; none run)

1. No test covers heap exhaustion at all (native tests have no heap limit); the F1/F2 closures rest on the code reading and the differentials, not on a heap-limited run of the settlement. The settlement's differentials use small registry data; an input with an oversized registry/entry slot and a bad owner is not in the settlement tests I read.
2. No test of a settlement with a data-carrying System-owned payer and a prefunded marker (F2's shape) on the settlement path; the creation differential (`create_or_allocate_with_seed_copy_agrees_with_the_frozen_body`) runs on its own fixtures.
3. No recorded heap high-water figure for the settlement from `pool-heap-measure-audit` at frozen vs head.
4. The test runtime refreshes only writable non-executable passed accounts (per the commit message), but its writable flag comes from the fixture, not from the instruction metas; a test with an account writable in the caller but read-only in the metas is not among those I read.
5. Borrowed-account tests exist for the write stage only (N2); no test with an outstanding borrow at the Token CPI.
