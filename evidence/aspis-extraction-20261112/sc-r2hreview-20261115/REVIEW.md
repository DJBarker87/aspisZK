# Round 2h review (shared code, verifier side). A reading, with tests on listed inputs. Nothing proved.

Hashes read (the branch was amended and rebased while I worked):
- First read: 3f609822675 (part 1), f0b57a47776 (part 2), base cfcb11d3f2a.
- Final read, used for everything below: origin/aspis/r2h-shared-20261115 = cf9838a697c. Part 1 = 6d17913cc58, part 2 = cf9838a697c, base aspis-next 2fb55442b62.
- cfcb11d3f2a..2fb55442b62 is insertions only (cfg(test) modules and test files; the only lib.rs additions are a `#[cfg(test)] mod differential_hook` appended after the last item and a `#[cfg(test)] #[path] mod` after the last item of r1_pool_adapter.rs). No production line moves there.
- Between f0b57a47776 and cf9838a697c the production hunks are textually the same as first read (same one-line matches, same scan text).

## (A) Findings, ranked by whether they can change an on-chain outcome (aspis, overflow checks off)

A1. Can change an on-chain outcome: none found. A reading of each rewrite, plus tests on listed inputs (below), shows the same result, the same panic message, and the same state on every input tried.

- QueryScan::scan (r0_transcript.rs:202-214). Old: `for candidate in query_words(block)` (array by-value iterator). New: `let words = query_words(block); let mut i = 0usize; while i < 8 { let candidate = words[i]; ... i += 1; }`.
  - Indices and order: i runs 0..7 in order, the same eight words as the array iterator. `words` is `[u32; 8]`, so `words[i]` with i < 8 cannot go out of range. This is the only new index; it has a loop-guard bound and no value dependence. It is a new panic location in the source, unreachable; in the ELF it may be elided or may leave an unreachable bounds-check site. That is a codegen question for the ELF diff, not a behaviour difference.
  - Early exit: `return true` is unchanged and fires at the same word with the same state (draws, accepted, accepted_len) because the increment is after the body and the body has no `continue`. I checked: no `continue` in the body. The `i` increment is skipped on return only, which is unobservable.
  - Duplicates: the `contains` over `accepted[..accepted_len]` and the push are token-identical. Duplicates in-block, against accepted, and both, give the same state (tests below).
  - Lengths 0 and 1: there is no variable-length input. The word count is the constant 8. For the state, accepted_len = 0 and 1 are in the tests (every len 0..=24).
  - Overflow checks OFF: `i += 1` reaches at most 8 (no wrap). `self.draws += 1` and `self.accepted_len += 1` are unchanged text. At draws = usize::MAX-k the guard `draws == 64` is an equality test, so the state is unreachable from the API (private fields), but the harness drove it: OFF wraps in both, ON panics "attempt to add with overflow" in both, with the same state-at-panic result.
  - Panic points: slice `accepted[..accepted_len]` with accepted_len 23 or 24 panics "range end index N out of range for slice of length 22" in both (unreachable state; compared).
  - Token compare: the author's kept old body in tests.rs (frozen_scan) equals the cfcb/2fb text token for token (whitespace and `//` comments stripped), checked by script.
- CM31::from_le_bytes, QM31::from_le_bytes (field.rs 415, 420, 1126-1127). `x?` on Option became `match x { Some(v) => v, None => return None }`. In an `Option`-returning function `?` is `match Try::branch(x) { Continue(v) => v, Break(r) => return FromResidual::from_residual(r) }`, and `from_residual(None)` is `None`. The None path returns `None`, the Some path yields v. Evaluation order is the same: in QM31 the call `CM31::from_le_bytes(&bytes[0..8])` sits first on its original line with its text and column, so `bytes[0..8]` / `bytes[8..16]` slice-index panic locations keep file:line:col (line 1126, 1127; column of the slice expression is unchanged because the call text starts at the same column). Short slices panic with the same message (tests below).
- CodeField::try_inv for CM31, QM31, WideExact (scalar.rs 63, 80, 99). Same transformation. The `let _count` guard in the r0-op-count feature (not in the deployed build) is declared before the changed line, so early-return drop order is the same. None arises only from the inner `try_inv`, so the None path is the same.
- Non-canonical inputs: CM31::from_le_bytes goes through M31::from_le_bytes, which returns None for v >= P (untouched). For try_inv the field limbs are raw `u32` (M31 pub); I drove limbs >= P (0x7fffffff, 0x80000000, 0xffffffff). Same output in both, including `None` for (P,0), (0,P), (P,P) and the overflow-dependent results: (0xffffffff, 0xffffffff) gives `Some(2^30,2^30)` with overflow OFF and an "attempt to subtract with overflow" panic with overflow ON, identically in old and new.

A2. Profile, features, and Cargo.toml. Cannot change an on-chain outcome, with one check:
- crates/aspis-statement/Cargo.toml: 23 lines changed, 23 added, all `#` comment lines. I filtered out every comment line from the diff of both Cargo.toml files (statement and r1-cost-probe) and nothing else remained. No feature list, dependency, or profile key changed. Cargo.lock is not in the diff. Hunks have equal line counts.
- Profile: the workspace Cargo.toml (cf9838a697c) has no `[profile.release]` section; its only profile entries are `overflow-checks = true` for aspis-r1-cert-check and aspis-r1-cert-build, which the verifier does not depend on. programs/r1-cost-probe/Cargo.toml has no profile. So the binary of record's overflow checks follow the cargo-build-sbf default (release, OFF). Not changed by this round. (I did not read the build-sbf wrapper itself; that is the lead's pin.)
- I confirmed from the diff that the `aspis` feature list in programs/r1-cost-probe/Cargo.toml is not in the diff.

A3. Comment-only claim ("comment fixes, line counts kept"). Holds for the verifier-side round files. Every hunk of the commit outside the two named rewrites (five `?` sites plus scan) is in the set {`//`, `///`, `#` lines}; each such hunk has equal old and new line counts (`-N +N` in `git diff -U0`), checked on all 14 production files; the test modules are appended at the end of field.rs, r0/scalar.rs and r0_transcript/tests.rs with nothing after them (field.rs hunk @@ -3758,0 +3759; scalar.rs @@ -105,0 +106; the 2fb inserts into lib.rs are after the last item). So no panic file:line:col moves in any file for this round. A comment-only edit can still change the ELF if it is a doc comment on an item that carries `#[track_caller]` or `#[doc]`-driven attributes; none of the edited comments is on such an item (they are `///` on digest_into, mle_at, verify_counting outcome and `//` comments inside bodies).
Note, not a defect: three of the rewritten comments make factual claims about the build ("`fast-kmul` on in the deployed verifier build, off in the Pool's"; "on in the deployed verifier build through optimized-terminal"). The first is consistent with programs/r1-cost-probe `aspis` list (fast-kmul present) and programs/aspis-pool/Cargo.toml (no fast-kmul feature on aspis-core, only pool-v1-kernel on statement). The pair-forest-* features are all in `optimized-terminal` (r1-cost-probe Cargo.toml lines 56-65, which I read), and `aspis` lists optimized-terminal at line 19. I did not trace every one of the thirteen labels to its feature (see B).

## (B) Lists

Differences found: none.
- Tests on listed inputs: 0 differences in all runs below.

Could not decide:
1. Whether the ELF changes only by the +35 CU stated and the scan loop (I did not build an ELF; no build-sbf here). The `words[i]` bounds check may or may not remain in the SBF image.
2. Whether each of the thirteen "FUTURE-VERSION EXPERIMENT" label rewrites states a true feature fact (I verified fast-kmul, fast-prepared, fast-square, lazy-horner, lazy-boundary, validated-decode, one-tx are in the `aspis` list; I did not check that each labelled item is reached by the deployed build).
3. Whether the Pool build (whose aspis-core features differ from the verifier) executes the changed `?` sites: from_le_bytes and try_inv are shared aspis-core code, so the Pool ELF may change if it links them. The task says verifier side; the Pool consequence is for the lead's ELF identity gate.

New properties of the new text:
- scan has one source-level index `words[i]` (i < 8, array of 8) where the old text had an iterator. Constant loop bound 8, no value-dependent branch or index added.
- The five `?` sites contain no remaining `Option::branch`/`from_residual` call (intended aim; the harness cannot show externals tables).
- scan's header and `i += 1; }` share lines with other tokens (rustfmt would reformat them); a later rustfmt would move lines. Not a behaviour change.

## Harness (scratchpad/r2h/harness)
- Source: harness/src/main.rs, Cargo.toml. Old = aspis-core at 2fb55442b62 (renamed aspis-core-old), new = aspis-core at cf9838a697c, both by path, features `r0`. The `old/` and `new/` directories are `git archive` copies of crates/aspis-core with only the package header and dev-dependencies edited (workspace inheritance removed). scan is private, so both scan bodies are copied from the two commits' r0_transcript.rs into the harness with block_rank and query_words copied.
- Built release with `--jobs 2`, once with overflow-checks ON, once OFF (`CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS`), offline; the harness prints which mode it ran. target/ and binaries deleted.
- Outputs: harness/o_on.txt, harness/o_off.txt (and trimmed out_on.txt/out_off.txt from the first run).
- Coverage, each run (identical counts in ON and OFF):
  - scan: 1,699,330 compares of (result or panic message, full state). States: accepted_len 0..=24 (23 and 24 are unreachable and panic on the slice), draws 0..=70 and usize::MAX-8, -7, -1, MAX. Blocks: all-zero, all-0xff, dups of accepted words, in-block dups, bound edges (2^18-1, 2^18, 2^18+1, u32::MAX, 2^31), 40 random. All 4140 set-partition equality patterns of the eight words (restricted growth strings) with four high-bit masks from ten states. 300,000 whole sampler runs of up to 8 blocks with low-entropy words.
  - from_le_bytes (CM31 and QM31 each): 2,520,072 compares, lengths 0..=20 with edge limbs (0, 1, P-1, P, P+1, 2^31, 2^32-1, ...), plus every position of a single non-canonical limb. Old outcomes: 324,498 Some, 1,155,518 None, 1,040,056 panic (short slice).
  - try_inv: 6,000,008 compares over CM31, QM31, WideExact, raw limbs including non-canonical (ON: 3,765,824 Some; OFF: 4,720,024 Some; 1,279,976 None; the ON difference is panics on overflow, equal in old and new). Structured zero and near-zero inputs printed in the output files.
- Attempts to construct a differing input: for scan, states at every boundary of the two guards (accepted_len = 22, draws = 64, both, and just short), duplicates in every position, accepted_len beyond 22 for the panic point, draws at usize::MAX for overflow; for the byte decoders, each limb position non-canonical, lengths shorter than 8 and 16; for try_inv, zero in every component. No differing input found.
- Wall time about 75 s (OFF) and 115 s (ON) each, single thread, small memory; peak RSS not measured.

## (C) Shift-cast bound check
I read shift-cast-bounds.tsv (origin/future-version). Its sites are in aspis-statement pool_v1, aspis-pool, r1_pool_adapter.rs:456, aspis-r1-cost-probe transport.rs:9 and weights.rs:392, and aspis-prover. None is in field.rs, r0/scalar.rs or r0_transcript.rs, and this round's rewrites contain no shift or narrowing cast. weights.rs:392 (bit < 16, `for bit in 0..16`) sits in a file this branch touches, but only a doc-comment line (358) changes, so that site is not part of this round. No verdict is needed for this round; I did not re-check weights.rs:392's bound.

## (D) Test gaps
1. Author's scan tests (r2h_query_scan_differential) use only reachable states (accepted_len <= 22, draws <= 64, draws >= accepted_len). They do not drive the panic points or overflow (accepted_len > 22; draws near usize::MAX). My harness covers them; the author's tests do not, and the author's runs are ON-only (cargo test), not OFF.
2. Author's tests run under the test profile only; none compares with overflow checks OFF. My harness ran both.
3. No test compares ELF bytes or CU; the +35 CU is the author's round gate.
4. try_inv tests of the author use the in-crate Frozen trait; I did not read all 194 lines for non-canonical raw limbs (my harness covers them).
5. try_inv with r0-op-count on (`_count` guard) is not covered by either; not in the deployed build.

## Lead's delta check of the rebase (zk-db)

The rebase from cfcb11d3f2a to 2fb55442b62 was checked independently. `git diff cfcb11d3f2a f0b57a47776` and
`git diff 2fb55442b62 cf9838a697c` were compared after removing `index` and `@@` lines, and their +/- lines match
in the same 14 files (637/54). One context line differs, at the end of field.rs, where the r2h test module now comes
after the verifier-tests module differential_qm31_shift_edits. In QM31::from_le_bytes the text up to and past
`&bytes[0..8]` and `&bytes[8..16]` is unchanged, so the slice-index panic file:line:col does not move. The CM31 and
try_inv rewrite lines have no index on the changed line. zk-73 reports both Pool ELFs are unchanged by part 1 and the
Pool unchanged by part 2. Neither was rebuilt here.
