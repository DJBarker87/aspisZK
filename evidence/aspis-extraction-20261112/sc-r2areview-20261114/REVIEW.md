# Round 2a review (shift amounts typed u32, CM31::inv) and COPY_PATTERNS

Reviewer: Stream C reading review. Ranges: bbda463e20c..6eccfb5dfa2 (2a), 6eccfb5dfa2..2c4e41d232e (COPY_PATTERNS). This is a reading plus tests on listed inputs. Nothing proved.

## (A) Findings

### A1. Can change an on-chain outcome at aspis, overflow checks off

None found. For every changed shift, the amount is either a literal (now `31u32`, `9u32`, `1u32`, `4u32`, `8u32`, `10u32`, `20u32`), a widening `u32::from(u8)`, or a cast `as u32` of a loop-bounded usize. With overflow checks off, a shift masks its amount to the width of the left operand, and `n as u32` and `n` have the same low 6 bits for every usize n, so old and new agree for every amount (shift_harness.rs, checks off: 0 differing cases over amounts 0..199, 255, 256, 2^31, 2^32, 2^32+3, 2^32+64, usize::MAX, and every u8). A literal amount of the other integer type gives the same shift. Type inference of the left operand is not changed by the amount's type (the literal on the left of `1 << (bit as u32)` is fixed by its `&` partner `u16`, `M31(1 << 10u32)` by the `u32` field).

`CM31::inv`: the body is `inv_with`'s body with `inverse(norm)` replaced by `norm.inv()` (M31::inv). Same operation order (norm = a*a + b*b; inv_norm; a*inv_norm; (-b)*inv_norm). The zero panic stays inside M31::inv (`assert!(self.0 != 0, "inverse of zero")`), at the same source location. The `r0-op-count` count at M31::inv entry happens once on both paths. No new branch or index.

COPY_PATTERNS: see A3.

### A2. Cannot change an on-chain outcome (changes ELF bytes or tests only)

1. Panic-location column shifts (item 7), where a panic site lies to the right of a lengthened token on the same line (line numbers do not move anywhere; every production edit is a one-line-for-one-line replacement, and added code is at file ends after all on-chain code):
   - crates/aspis-r1-cost-probe/src/weights.rs:392 (the `m[bit]` index site moves right by 9 columns; `bit` became `(bit as u32)` to its left).
   - crates/aspis-statement/src/pool_v1/pair_forest_copy_terminal.rs `Selectors::row`: `self.low[row & 15]` moves 3 columns.
   - crates/aspis-statement/src/state_only_poseidon.rs:330: `SHIFTS[lane - 1]` moves 10 columns (`u32::from(` now precedes it).
   - crates/aspis-core/src/field.rs:391 (`CM31::inv`): one line replaced by one longer line holding two statements; the `.mul`, `.add`, `.neg` calls carry no panic sites, and M31::inv's own assert keeps its location. The inlined arithmetic is now in `inv`'s own body, not `inv_with`'s, so any debug-info or inlining difference is a code-layout change only.
2. Items whose old text is a macro-free token change only: fibre_point, merged_level, base_query, base_fold, merged_keys, merged_tree (one_tx.rs tests copy too, line 1666), qm31_div_pass, Variant::final_len, add_value_lanes, validate_transition, link_weight, accumulate_endpoint_selector_tensor_basis. No panic site lies right of an edited token in any of them, except those listed above.
3. `append_level_packed_selector_tensor` is `#[cfg(any(test, feature = "pool-v1-pair-forest-packed-digest-selector-tensor-audit"))]`: not in the deployed configuration.

### A3. COPY_PATTERNS (6eccfb5dfa2..2c4e41d232e)

Checked element by element with cmp_patterns.py (in this directory; copies of the old file, new file and the author's literal test file next to it): 14 patterns in old and new, with the three constants expanded (`PATTERN_U8_ALL_ZERO` = [0;16] u8, `PATTERN_U8_ALL_ONE` = [1;16] u8, `PATTERN_U32_ALL_ZERO` = [0;16] u32) the `kinds`, `columns` and `offsets` arrays of every pattern equal the old literal arrays: `True`. The author's literal-array copy in `pair_forest_copy_terminal_constants_literal_test.rs` also equals the old text (`True`). Outside COPY_PATTERNS the new constants file differs from the old only by the appended comment and three constants (diff printed by the script). Types: the arrays' declared field types are `[u8;16]`, `[u8;16]`, `[u32;16]`, matching the constants. After the change, no other all-equal sixteen-entry array remains in the constants file (scripted check). The three constants are placed at the end of the file; `const` use sites inline them, so no run-time read or branch is added. The generator change (array_text) panics on an unnamed equal-entry array rather than printing a literal, and prints named constants for the three cases; the generator is not run on chain.
Test added: `pv_aspis_r2s_copy_patterns_equal_the_literal` (test-only, appended after on-chain code).

## (B) Lists

Differences found:
- Behaviour at deployed features: none.
- With overflow checks ON only, and only for an amount n >= 2^32 on a usize amount cast with `as u32`: the old text panics, the new shifts by n mod 2^32. No site can reach this (C below).
- Column shifts in panic locations: A2.1.
- The literal `1 << 10u32` and `1 << 20u32`: type of the left operand unchanged (u32, from `M31(..)`).

Could not decide:
- Whether the round's ELF byte-identity gate accounts for the column shifts in A2.1; not read here.
- No build to SBF was run here (Mac, no cargo-build-sbf run), so ELF-level claims are about source reading only.

New properties of the new text:
- Every shift amount in these functions is now u32-typed at the call site, so a future change of the amount's variable type cannot silently change the shift type.
- `CM31::inv` no longer calls `inv_with` (no function pointer); `inv_with` remains for other callers (field.rs:2260). The two bodies must be kept in step by hand (comment says so; the test guards it).
- `PATTERN_*` constants are now part of the table's definition; changing one changes many patterns.

## (C) Shift-cast bound check

Listed sites in this round (shift-cast-bounds.tsv, future-version):
- crates/aspis-r1-cost-probe/src/transport.rs:9, `2*self.folds()`, listed in {2,4}. Holds: `folds()` at line 8 returns `if self == Self::S1 { 1 } else { 2 }`, so the amount is 2 or 4; the left operand is a usize `1024` (return type), so `1024 >> 2` or `>> 4`.
- crates/aspis-r1-cost-probe/src/weights.rs:392, `bit` < 16. Holds: `for bit in 0..16` (usize because `m[bit]` indexes), shifting a `u16` (`S2_INACTIVE_MASKS: [u16;12]`) mask by an in-range amount below 16.
- crates/aspis-statement/src/pool_v1/pair_forest_semantic_terminal.rs:216, `level` < 20. Holds: `for level in 0..20`, usize (used as `source.frontier[level]`, `level < carry`); shifted left operand `index` is `source.next_pair_index`, u64, so level < 20 < 64.
- crates/aspis-statement/src/pool_v1/pair_forest_semantic_terminal.rs:915, parameter `level`. Holds for its only caller (line 978 inside `while level < 20`, `let mut level = 0usize`); that function is cfg(test or audit feature), not deployed, so the bound is not load-bearing on chain.
Not listed, but widening: `link.weight_level` is `u8` (pair_forest_copy_terminal.rs:100), `SHIFTS` is `[u8;15]` (max 16). Widening to u32 cannot truncate; the u8 could be any of 0..255 for a weight_level in a malformed table, in which case old and new text agree under both checks settings (u8 harness, all 256 values), and in the generated COPY_LINKS table every weight_level is in 0..19 (counted by grep over the constants file at 2c4e41d232e).
No bound in the tsv failed.

## (D) Test gaps

- No X8 differential test (a2e8a2a9e20) covers any function in this round, apart from `Selectors::expand` (not changed here). There is no frozen-body copy for fibre_point, merged_level, base_query, base_fold, merged_keys, merged_tree, qm31_div_pass, final_len, inactive_tensor, link_weight, validate_transition, internal_linear_lazy, add_value_lanes. Existing tests call them (callers listed by grep: domain.rs, multiproof.rs, one_tx.rs tests, sampler.rs, weights.rs, copy_terminal tests at line 1350, relayer_finalized_evidence) but none compares old and new text.
- The author's CM31::inv test (field.rs `cm31_inv_direct_call`): vectors, edges (0, 1, P-1, P/2, 0x40000000), 64x64 grid, 2^16 random, zero, and an ignored exhaustive run over (v,0) and (0,v) for every nonzero v. I ran it in release with overflow checks ON (both tests passed, 293 s); OFF: both tests passed too (390 s). It does not cover general (a,b) with both nonzero beyond the random sample; the identity is a textual one so this does not leave a gap in the reading.
- No test for token-level equality of old and new text; this review did that by reading only (diff above).
- The harness here (shift_harness.rs) copies the shift forms, not the repo functions.
