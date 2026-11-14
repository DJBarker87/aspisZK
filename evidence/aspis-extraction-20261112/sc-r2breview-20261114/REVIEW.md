# Reading review of round 2b (verifier program), 2c4e41d232e..8ba85f1946b

Status: a reading, plus tests on listed inputs. Nothing proved. Reviewer: Stream C reviewer, Mac only, 14 November 2026.
Round record read: `evidence/aspis-extraction-20261112/onchain/README-stage2b.md` and `rewrites2/` (origin/future-version).
Diff read in full: 19 files, 973 insertions, 149 deletions. Deployed configuration read as: verifier program crate
`programs/r1-cost-probe` with feature `aspis` (which turns on `pool-adapter` and `one-tx`), overflow checks off.

What I ran (all on the Mac, release profile, `--jobs 4`, offline, target dirs outside the worktree and not committed):

| Run | Result |
|---|---|
| The author's new test modules (`ok_or_explicit_match`, `counted_loop_form`, `expand_values_indexed`, `decoder_loop_form`, `error_log_literals`, `close_checkpoint_write_boundary`), overflow checks ON and OFF | all pass; `harness/round-tests-output.txt` (core, statement, verifier crate, program crate with overflow OFF) and `harness/program-author-tests-overflow-on.txt` (program crate, ON) |
| My own extra differential tests (`harness/append_*.rs`, 8 test functions over 6 files) for functions the author's tests do not reach, overflow ON and OFF | all pass; `harness/extra-tests-output.txt` |
| Standalone differential of the old and new compile-time decoder (`harness/deployment_ids_diff.rs`), 1.5 million strings, overflow ON and OFF | equal on every string; `harness/deployment_ids_diff_output.txt` |
| Program crate lib suite, pre-round tree and round tree, `--features aspis` and `--features pool-adapter,private-leaf-salts`, overflow ON | aspis: 25 failing in both trees, the same 25 names (64 passed before, 68 after); two-transaction: 89 passed before, 95 after, 0 failing in either; `harness/program-suite-output.txt` |
| X8's differential modules (patches of f8c521f75ed) applied to the round tree | 12 pass in each overflow setting; see (D) item 6 |
| Token comparison of X8's kept old bodies against pre-round and frozen text | `harness/x8_tokencmp_output.txt` |

Environment note: on macOS the program crate does not link its test binary because of `#[link_section = ".rodata..."]`
on two statics; in my scratch copies only I commented those two attributes out. Nothing in the repository was changed.
The 25 failing aspis tests are two-transaction tests (the README says so; the whole-adapter fixture test builds a
57,607-byte proof, the one-transaction format is 55,815), failing identically before and after.

## (A) Findings

### A1. Findings that can change an on-chain outcome at the deployed features

I found none that changes an accept or reject decision, an error value or an error code on a reachable path, by a
reading and by tests on listed inputs. Four things come closest and are stated here so that the lead can rule on them.

1. Compute cost moves, so the compute-budget edge moves. The author reports +1,234 CU on each recorded payment
   (1,184,299 to 1,185,533 and 1,181,418 to 1,182,652), all of it from `expand_values` (+1,386, one added range check
   per value, 455 values per payment). I did not re-measure this. A proof that sits within about 1.4 thousand CU of
   whatever limit the transaction runs under would flip from accepted to out of compute. For the recorded payments the
   margin is large (the verifier alone is about 1.19 M CU), so I rate this as an edge case, not a finding. I cannot say
   from a reading what the worst-case proof costs.
2. `error()` in `lib.rs` now logs `error_log(e)`, a literal, instead of `format!("r1:error:{:?}", e)`. The log bytes are
   the same (test `error_log_literals`, all eight variants, and `Error` is derived `Debug` on unit variants). The old
   path allocated a `String` from the bump heap; the new one does not. After `error()` the instruction returns
   `InvalidInstructionData` and nothing else runs (deployed call sites: `.map_err(super::super::error)?` at r1_pool_adapter_owned.rs 558 and 565, inside `stage2_owned`; each returns at once). The only way
   an outcome could differ is a rejection that happens with the heap already full to within the size of that string:
   the old code would then abort on allocation failure, the new one would return `InvalidInstructionData`. Both reject;
   only the code of the failed transaction differs, and only at heap exhaustion. Acceptance is unaffected.
3. Under `one-tx` the lifecycle code and the dispatch arms for first bytes 4, 5 and 6 are removed from
   `r1_pool_adapter::process`. Reachability checked on the round tree: `process` is called from `lib.rs` lines 80 and
   117 only, each directly after `if !pool_route::admitted(data) { return Err(InvalidInstructionData) }`; `admitted`
   accepts exactly `[3,10]`, `[3,11]`, data starting `ASQ8` (first byte 0x41) and `is_close_checkpoint` data (first
   byte 7). So no byte 4, 5 or 6 reaches `process` on chain, before or after. A direct call of `process` (tests only)
   with such a byte now falls through to `stage2` instead of the lifecycle handler. I tested `is_close_checkpoint`
   exhaustively against the old text (A-list below); I did not enumerate `admitted`'s `starts_with` and equality arms
   beyond reading them (that function is unchanged).
4. `lib.rs` and `r1_pool_adapter.rs` gain non-test functions (`error_log`, `write_zero_data`, `write_lamports`) at
   the end of the file, after every item above them, and the lifecycle items lose their code under `one-tx`. This changes
   the ELF (the author says so). It is not a behaviour difference, and no line above on-chain code moves (see A2).

Per function, with the attempt to construct a differing input. "same" means tests on listed inputs found no difference.

| Function (file) | Change | Reading | Attempt to differ |
|---|---|---|---|
| `secure_circle_point_from_parameter` (core/circle.rs) | `ok_or(SingularParameter)?` to match | argument is a unit variant, no effect; same early return | parameters 0, 1, i, -i (singular), 20,000 random: same |
| `scan_slot_base`, `scan_slot` (candidate.rs) | 4 `ok_or(Error::Parse)?` to matches | same error, same order (base limbs 0..26, then three K values); match arms `Some(_) => {}` | 20,000 openings x 4 slots, both results hit more than 1,000 times: same |
| `wide_view` (candidate.rs) | `ok_or` to match inside the struct literal | the match sits in `inactive`, after `y1` and before `round0`, so the field evaluation order, and which index panic comes first, is kept | my test, 6,000 proofs at six length classes including every short length: same result, same panic message |
| `check_values`, `expand_semantic`, `expand_values` (compact.rs) | `ok_or` to match / let-else; counted indexed loop; parameter renamed `encoded` | see below for `expand_values` | author's tests plus mine: same results and same output buffer |
| `relation_view`, `final_rounds`, `parse_packed_shape` (one_tx.rs) | match; `iter().any` to `!= [0u8; 7]` | `final_rounds`: `c0` then `c2` parse before `scalar_k`, as before, so the transcript is mutated at the same point | my tests (results, panic messages, and the transcript state after a successful call), overflow ON and OFF: same |
| `parse_shape` (candidate.rs) | `iter().any(x != 0)` to `proof[9..16] != [0u8;7]` | length is checked first by the same `||` chain, so the slice cannot panic; `[u8] != [u8;7]` is element-wise | every byte 0..20 x five values, ten length classes, 4,000 random: same |
| `validate_record_fields`, `parse_record`, `parse_record_at`, `ValidatedRecord::decode_k` (validated-decode copy) (r1_wire.rs) | `ok_or` to match / let-else | errors `NonCanonical{row,value}`, `InvalidRow`, `Length{row}` unchanged; the eager argument of each is a field copy or index, never arithmetic (the one with arithmetic, `offset_values + value` in the first `decode_k`, is not touched) | author's tests; mine for `decode_k` with offsets up to `usize::MAX` and N = 1, 2, 4: same |
| `echeck` (verifier.rs) | `ok_or` to let-else | same | author's test: same |
| `polynomial` (verifier.rs) | `(0..7).rev().fold` to counted loop | i = 6..0, same additions, same order | author's test, X8's test |
| `selected_mask_linears`, `state_only_selected_mask_value`, `state_only_statement_points`, `Selectors::expand`, `composition_parts` (two loops), `reconstruct_10` | `(a..b).rev()` to `let mut i = n; while i > 0 { i -= 1; .. }` | see loop checks below | author's tests; X8's tests |
| `scalar_factor` (weights.rs) | `(0..4).fold` to `while s < 4` | s = 0..3 in order, block expression followed by `.mul_m31(QUARTER)` | my test and X8's: same |
| `factored_s2_libra_weights` (weights.rs) | local `weights` renamed `libra_w` | rename only; no other use of the name in the function | my test against the old text: same |
| `evaluate_state_only_poseidon_oracle_projected` (state_only_poseidon.rs) | two folds to written-out additions | `full_low` adds rows 1, 9, 10 in that order; `internal_low` adds rows 2 to 8 inclusive in order; same additions from `QM31::ZERO` | my expression test, X8's whole-function test |
| `decode_digest_canonical` (atomic_statement.rs) | eight `ok_or` to matches in an array literal | elements evaluated left to right, first non-canonical word returns the same error | author's test, 200,000 inputs: same |
| `decode_lane_from_pool_release` (r1_pool_adapter.rs) | `iter().any(!=0)` to `!= [0u8; HEADER-73]` | same slice `bytes[73..HEADER]` at the same place in the `||` chain; lengths equal by construction (a type error otherwise) | my test: every header byte 0..HEADER+8 x four values, short and long lengths: same |
| `scan_proof_buffer` (one-tx copy), `stage2_owned`, `validate_asq8` | `ok_or` to match | arguments are unit variants; for `scan_proof_buffer` and `stage2_owned` the `checked_add` is on constants / lengths | no focused test; the program suite (below) |
| `is_close_checkpoint` (pool_route.rs) | `(1..=32).contains(&data[1])` to `1 <= data[1] && data[1] <= 32` | `data.len() >= 3` guards both | my exhaustive test over data[0], data[1] in 0..=255 and tails 0..40 plus lengths 0..3: same |
| `close_checkpoint` (r1_pool_adapter.rs) | let-else to `len != 2`; value comparisons; `ok_or` to match; three writes through `write_zero_data`, `write_lamports` | see below | author's 240-case test with held borrows: same result and same account bytes and lamports |
| `authenticate_invariant_release_registry` (r1_pool_adapter_owned.rs) | v2 branch and v1 tail moved into two `#[inline(always)]` helpers | text read against the old function: statements unchanged, same order, same errors; helper arguments are exactly the locals the two bodies use (compiles, so no other local is used) | two-transaction suite compares the owned adapter against the unchanged `r1_pool_adapter_original.rs` on fixtures with the immutable-deployment flag: 95 passed |
| decoder in `deployment_ids.rs` | digit search to ASCII ranges; flag loops; fixed panic text | compile-time only: `program_id` and `deployment_id` are called only in two `static` initialisers (r1_pool_adapter.rs 80-85), read at runtime through `black_box` | 1.5 million strings (round trips of 300,000 random 32-byte values, one-character mutations, truncations, extensions, prefixes of 0..13 ones, every single byte), both overflow settings; const-evaluation of both on the devnet id; the three deployment strings decode to the same bytes |

`ok_or` sites. Counting `-` lines with `ok_or(` in the diff gives 31 rewritten sites (30 in the round plus the one in
`close_checkpoint`, which the README books under item C). Every error argument is a unit variant or a struct literal of
copies (`Error::Length { row: self.row }`, `NonCanonical { row, value }`), so eager versus lazy evaluation cannot show:
there is no call, no arithmetic, no index in any rewritten argument. The `?` after `ok_or` was the identity conversion
in every case (the new `return Err(e)` would not compile otherwise, and the build and tests do compile).

Loop checks, each iterator-to-counted-loop change:

| Site | Old | New | Direction, bounds, 0 and 1 | Exits |
|---|---|---|---|---|
| `selected_mask_linears` | `(0..ROUNDS).rev()` | `variable = ROUNDS; while variable > 0 { variable -= 1; .. }` | visits ROUNDS-1 .. 0; the `if variable != 0` sees the same values; ROUNDS is the array length | no `break` or `continue` in the body |
| `state_only_selected_mask_value` | `(0..DEGREE).rev()` | same form | DEGREE-1 .. 0 | none |
| `state_only_statement_points` | `(0..z.len()).rev()` | same form, `z.len()` = 10 | 9 .. 0 | none |
| `Selectors::expand` | `(0..len).rev()` | same form, `len` = 1, 2, 4, 8 | len-1 .. 0; the first write `weights[2*(len-1)+1]` is at the same point, so an `N` too small panics at the same index, first | none |
| `composition_parts` x2 | `(0..semantic.len()).rev()`, `(0..poseidon.len()).rev()` | same form | lengths 0 and 1 give zero and one passes; the second `let mut index` shadows the first, neither is read after its loop | none |
| `reconstruct_10` | `view[..9].iter().rev().fold(view[9], ..)` | `acc = view[9]; i = 9; while i > 0 { i -= 1; acc = acc.add(acc).add(view[i]) }` | i = 8 .. 0 (old: view[8] .. view[0]); `view[..9]` could not panic on a `[_;16]` and `view[i]` cannot | the old fold had none |
| `polynomial` | `(0..7).rev().fold` | `i = 7; while i > 0 { i -= 1; .. }` | 6 .. 0; the counter's type is inferred as `usize` from `field(bytes, i)` | none |
| `scalar_factor` | `(0..4).fold` | `s = 0; while s < 4 { ..; s += 1 }` | ascending 0..3, as before | none |
| `expand_values` | `chunks_exact(16).zip(out.chunks_exact_mut(32))` | `chunks_exact(16).enumerate()` with `out[32*k..32*k+32]` | see below | none |
| poseidon `full_low`, `internal_low` | folds over `[1,9,10]` and `2..=8` | written-out sums | order kept | none |

No `find`, `any`, `all` or `position` short-circuit was converted to a loop in this round. (The two `any` sites are
`iter().any(!=0)` over a byte range, replaced by an array comparison in `parse_shape`, `parse_packed_shape` and
`decode_lane_from_pool_release`; both forms visit every byte of an already length-checked slice and neither has a
side effect, so the short-circuit point is not observable.) After every counted loop, the loop variable's name is not
read again in the function (checked on the tree text), so the new function-scope `let mut` does not change a later use.

`expand_values`. Old: after the length checks the zip of the two chunk iterators runs `len/16` times. New: `k` runs over
the same `len/16` chunks and `out[32*k..32*k+32]`. With `encoded.len() % 16 == 0` and `out.len() == 2 * encoded.len()`
(both checked first, unchanged) the range ends at most at `32*(len/16) = out.len()`, so the added range check cannot
fire, and `32*k+32` cannot wrap (it is at most `out.len()`). The check on `2 * encoded.len()` is unchanged and wraps
or panics identically in both. Tested on 13 lengths x 4 extra x 3 fills and every length class of `out`, overflow ON
and OFF, comparing the result and the whole buffer. The author says the added check costs the 1,386 CU; that is the
only reason this is a "new property" below.

`close_checkpoint`. Old `let [checkpoint, base] = accounts else { NotEnoughAccountKeys }` matches only slices of length
exactly 2, so every other length returns `NotEnoughAccountKeys`; new `if accounts.len() != 2 { NotEnoughAccountKeys }`
is the same set. `checkpoint.owner != program_id` (reference against reference) and `*checkpoint.owner != *program_id`
compare the same `Pubkey` values. The total is computed from `base.try_lamports()?` then `checkpoint.try_lamports()?`
before any write, in the same order, and the error `ArithmeticOverflow` has no effect. The three writes keep their
order (data zero fill, checkpoint lamports 0, base lamports total); each borrow guard is dropped before the next
write, as before (the old temporaries die at the end of their statements; the new guards die at the end of their
helper); a failed borrow returns the same `ProgramError` through `return Err(err)` instead of `?` (`From` is the
identity). The checks stay before the writes and in the same order; `data[2..]` indexing and `create_with_seed` are on
unchanged lines in the unchanged part. The 240-case test includes held borrows on the checkpoint data, on the base
lamports and on the checkpoint lamports.

Overflow checks. At the deployed settings arithmetic wraps. None of the changed arithmetic can wrap: every `-= 1` is
guarded by `> 0`, `s += 1` stops at 4, `32*k+32` is bounded above, and the decoder arithmetic is evaluated at compile
time on values below the bounds the old loop had. The one place where the old text had an overflow-dependent panic in
a rewritten function, `0xa0 + row` in `Transcript::absorb`, is not touched (it only panics under checks ON for a row
of 96 or more; `final_rounds` uses `ROW_ROUND + b`, which is small).

### A2. Findings that cannot change an on-chain outcome

- Line and column positions (item 7). Every hunk that changes the line count is at the end of its file, below every
  on-chain item (candidate.rs, compact.rs, r1_wire.rs, verifier.rs, circle.rs, state_only_hiding.rs,
  state_only_prefix.rs, atomic_statement.rs, the two terminal files, lib.rs, r1_pool_adapter.rs); one_tx.rs,
  weights.rs, state_only_poseidon.rs, pool_route.rs, r1_pool_adapter_owned.rs and r1_checkpoint_tests.rs keep their
  line counts. One exception:
  `deployment_ids.rs` gains 51 lines at the top and changes lines 4 to 36. That file has no runtime panic site (its
  decoder is evaluated at compile time), so no panic location in the ELF comes from it. Edited lines that carry
  runtime index or `unwrap` sites, from `harness/panic_loc_shift.py` (`harness/panic_loc_shift_output.txt`, a rough
  regular-expression pass; the author's matches the other edited lines in line and column): compact.rs 131 (new
  `out[32*k..]` site), weights.rs 238 (`scalar_factor`, columns +19), pair_forest_semantic_terminal.rs 186-189
  (`reconstruct_10`), state_only_poseidon.rs 595-597 (the `local[row]` sites), pool_route.rs 13 (two `data[1]`
  sites instead of one), r1_pool_adapter.rs 257 and 1035 (`accounts[0]`, `accounts[1]`, after a length check; the
  compiler should drop the bounds check). Their `file:line:col` constants change in the ELF. Not a behaviour change.
  The candidate.rs, r1_wire.rs, verifier.rs and one_tx.rs rewrites keep every index and `unwrap` site at its old line
  and column in the regular-expression pass (the author's "line- and column-preserving" claim, read for these files).
- `deployment_id` now panics with a fixed text at compile time. A build-time diagnostic only.
- The two helpers of the registry split and the two `write_*` helpers are `#[inline(always)]`; the registry function
  stays `#[inline(never)]`, so the frame that held both branches before still holds them (the new helper takes
  `registry_program: Pubkey` by value, a 32-byte copy). The author's ELF builds exist; I did not look at stack-frame
  warnings.

## (B) Lists

Differences found (none changes an accepted or rejected decision on the deployed path):
1. CU: +1,234 per recorded payment, from `expand_values` (author's figure, not re-measured).
2. Failure log path: no heap allocation for the `r1:error:...` line; same bytes; error code differs only at heap
   exhaustion on a rejection.
3. Under `one-tx`: first bytes 4, 5, 6 of `process` go to `stage2` instead of the lifecycle handlers; unreachable behind
   `admitted`. Tests that call `process` directly changed accordingly (the lifecycle test is gated out).
4. `deployment_id` panic text (compile time).
5. ELF panic-location constants of the sites listed in A2, plus removed lifecycle code.
6. Test inventory: pre-round aspis suite 64 passed, 25 failed; round tree 68 passed, 25 failed (same names). Four
   more passed: six tests added by the author, two lifecycle tests gated out under `one-tx` (one in the main adapter
   module, one in `r1_pool_adapter_original`).

Could not decide by this reading:
1. The compute-budget edge (A1.1): the worst-case CU of an accepted proof, and which transaction limit applies.
2. The heap-exhaustion corner of the log change (A1.2): whether any reachable rejection can occur with that little heap
   left. I think not, but I did not measure the high-water mark on rejection paths.
3. SBF stack frames after the registry split and the inlined write helpers: needs the build output.
4. `admitted` was not re-tested; it is unchanged.
5. The one-transaction `stage2_owned` / `validate_asq8` / `scan_proof_buffer` paths have no whole-adapter differential
   test in the aspis configuration (A: the fixture test fails before and after on the 57,607-byte proof). Their changes
   are `ok_or` to match with unit-variant arguments, which I read as the same.

New properties of the new text:
1. `expand_values` has a bounds check per chunk (cannot fire; shown above).
2. Counted loops use `usize` counters with `-= 1` after a `> 0` test, so they cannot underflow at either overflow
   setting; the old `Rev<Range>` had no counter arithmetic in the source.
3. Several functions gain function-scope loop variables (`variable`, `exponent`, `coordinate`, `index`, `i`, `s`) that
   shadow nothing used afterwards.
4. The 31 rewritten `ok_or` sites now return from a `match` arm or a `let ... else`; the path has the same shape
   (`Err(e)` at the same point, no conversion call).
5. Under `one-tx` the lifecycle items, `LifecycleKind` and three dispatch arms do not exist; the item-level `cfg`
   attributes sit on the same lines as the old attributes (the diff shows `#[derive(..)] #[cfg(not(feature = "one-tx"))]`
   and `#[cfg(not(feature = "one-tx"))] impl LifecycleKind`; `derive` before `cfg` compiles, as the program-crate tests
   with `--features aspis` show).
6. `deployment_ids` gains four `pub(crate)` const helpers (`base58_digit`, `mul_add_58`, `leading_ones`, `leading_zeros`);
   `program_id` stops at the first error through a flag and its error order is unchanged (invalid character, then
   "exceeds 32 bytes", then length mismatch).
7. The in-file test copies in `deployment_ids.rs` appear twice in the program crate (the file is included by both
   `r1_pool_adapter.rs` and `r1_pool_adapter_original.rs`), so its two new test modules run twice.

## (C) Shift-cast bounds (`rewrites/shift-cast-bounds.tsv`)

Of the eleven listed sites, those in files this round touches, checked on the round tree text:

| Site | Stated bound | Check | Holds |
|---|---|---|---|
| `crates/aspis-r1-cost-probe/src/weights.rs:392` | `bit < 16`, `for bit in 0..16` | line 392 is `for g in 0..12 { for bit in 0..16 { if S2_INACTIVE_MASKS[g]&(1<<(bit as u32))!=0 ..`; the mask array is `[u16;12]`, so `1<<(bit as u32)` is a `u16` shift by at most 15, below the width | yes |
| `crates/aspis-statement/src/pool_v1/pair_forest_semantic_terminal.rs:216` | `level < 20`, `for level in 0..20` | line 216 is `((index >> (level as u32)) & 1)` inside `for level in 0..20` (line 212); `index` is `u64` | yes |
| `.../pair_forest_semantic_terminal.rs:915` | `level < 20`, sole caller at :978 inside `while level < 20` | `grep` finds one call site, line 978, inside the `while level < 20` loop at line 977; the function is also `#[cfg(any(test, feature = "pool-v1-pair-forest-packed-digest-selector-tensor-audit"))]`, so it is not in the deployed build | yes |
| `programs/r1-cost-probe/src/r1_pool_adapter.rs:456` | `level < 20`, sole caller `lane_frontier` (:474) inside `while level < POOL_V1_PAIR_TREE_DEPTH` | `lane_frontier_node` is called once (line 475) inside the `while level < POOL_V1_PAIR_TREE_DEPTH` loop (line 474); `POOL_V1_PAIR_TREE_DEPTH = POOL_V1_TREE_DEPTH = 20` (format.rs 28, pair_tree_profile.rs 33); `next_leaf_index` is `u64` | yes |

The line numbers in the TSV (taken at aspis-next 0e08c52c3ca) match the round tree for these four; this round adds no
line above them. The other seven listed sites are in files this round does not touch (incremental_merkle.rs, the Pool
program, transport.rs, the prover) and I did not check them.

## (D) Test gaps

1. Changed functions with no differential test in the round and none from X8: `scan_proof_buffer`, `stage2_owned`,
   `validate_asq8`, `is_close_checkpoint`, `decode_lane_from_pool_release`, `ValidatedRecord::decode_k` (the
   validated-decode copy, which the deployed build uses) and the registry split. I added tests for `parse_shape`, `wide_view`, `relation_view`,
   `final_rounds`, `parse_packed_shape`, `scalar_factor`, `factored_s2_libra_weights`, the poseidon sums,
   `decode_k`, `decode_lane_from_pool_release` (header) and `is_close_checkpoint` (exhaustive); they are not in the
   repository, only in `harness/`. Still without a test: `scan_proof_buffer`, `stage2_owned`, `validate_asq8`, and the
   registry split under the aspis configuration.
2. The aspis-configuration whole-adapter differential (`owned_adapter_native_differential_six_fixtures_and_1200_mutations`)
   fails before and after because its fixtures are two-transaction (57,607 bytes). So nothing in the aspis suite
   compares the changed one-transaction adapter with an unchanged oracle. The two-transaction suite does (owned against
   the unchanged `r1_pool_adapter_original.rs`), and it compiles the same registry and `validate_asq8` text.
3. The deployed build enables `validated-decode`; the crate test run in the program crate under `aspis` compiles it, but
   the round's own `r1_wire` test calls `parse_record`, `validate_record_fields` and `parse_record_at` only, not the
   changed `decode_k`.
4. The decoder test covers strings of length at most 2 exhaustively and 20,000 random strings; my standalone run adds
   round trips of 300,000 random 32-byte values and boundary lengths. No test compares the evaluated static (the two
   devnet ids) in the built ELF; the author's ELF is not byte-identical to the frozen one and the decoder runs only at
   compile time, so a changed decoder would show in the id bytes of `.rodata`, not in code. I compared the decoded bytes
   (`3710c11e...`, `8309a3c9...`, `1f6ecab6...`).
5. `close_checkpoint` test: the case matrix has no case with the checkpoint and base sharing one `AccountInfo`
   (duplicate accounts); the key check `create_with_seed(base.key, ..) != checkpoint.key` makes equal accounts
   impossible for a non-empty seed.
6. X8's modules for round-2b functions (`state_only_selected_mask_value`, poseidon, `composition_parts`,
   `Selectors::expand` sizes, `wide_view`, `parse_shape`, `relation_view`, `final_rounds`, `parse_packed_shape`,
   `scalar_factor`, `polynomial`): the kept old body of each is token-identical (whitespace and comments stripped) to
   the pre-round text at 2c4e41d232e and to the frozen text at 3d700effcab, and different from the round text, as it
   should be (`harness/x8_tokencmp_output.txt`; the function name token is skipped, `pub` and `#[inline]` attributes
   are outside the extracted text). X8's input descriptions (README of f8c521f75ed) reach the edges: limbs 0, 1, 2, p-2,
   p-1 with probability 3/8, non-canonical p, p+1, 2^31, 2^32-1 for parsers, every short length class for the views,
   Horner lengths 0 to 4. Result of running them on the round tree:

   the eight X8 patches for round-2b files apply cleanly to the round tree (8ba85f1946b, test code appended). Running
   `differential_` in the three crates, overflow ON and OFF, release: core 1 passed; statement 4 passed (three X8 modules
   plus one older `differential_` test); verifier crate 7 passed (X8's seven); no failures
   (`harness/x8-tests-on-8ba-output.txt`). So X8's modules pass against the round's bodies, for the 11 functions above.

## Files

`harness/gen.py` and `apply.sh`: build the extra test modules (old text copied from 2c4e41d232e) and append them to a
scratch tree. `harness/append_*.rs`: the generated modules. `harness/deployment_ids_diff.rs`: standalone decoder
differential (`rustc -O -C overflow-checks=on|off`). `harness/x8_tokencmp.py`, `harness/panic_loc_shift.py`: scripts.
`harness/*output.txt`: outputs. No target directories are committed.
