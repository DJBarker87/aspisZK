# Round 2h (shared code): `?` on Option, the query scan loop, and comments on deployed code

Status: target not yet established. A record of source edits, tests, builds and emissions; nothing in it is a proof.

Lane R2H, for the lead of the Aspis one-transaction verifier (session zk-73), 15 November 2026.

## 1. Commits

Code branch `aspis/r2h-shared-20261115` (pushed), cut from aspis-next `cfcb11d3f2a752bddd83d28fc5c0fe77f2b52d8d`:

| Commit (checked, base cfcb11d3f2a) | Rebased onto aspis-next 2fb55442b62 (section 7) | Content |
|---|---|---|
| `3f6098226751568504128e13a6661f27f8dfe33a` (part 1) | `6d17913cc586fcba6a806b5815fa06de7979a5e2` | `?` on Option as a one-line `match` in `CM31::from_le_bytes`, `QM31::from_le_bytes` and the three `CodeField::try_inv` impls; comment corrections; differential tests |
| `f0b57a47776ef1ceb9abef55212763cde17bb92d` (part 2) | `cf9838a697cbdc129812d8d7b90d8237a0825a51` (branch head) | `QueryScan::scan` as a counted loop; differential test |

Part 2 is a separate commit, as the lead asked, so that part 1's ELF check stands alone. Every check in this record
ran on the checked commits; section 7 shows that the rebased commits carry the same production text.

Files that rounds 2f and 2g change (`git diff --name-only cfcb11d3f2a origin/aspis/r2g-deposit-20261115` and the same
for `origin/aspis/r2f-cpi-read-20261114`): `crates/aspis-statement/src/pool_v1/incremental_merkle.rs`,
`programs/aspis-pool/Cargo.toml`, and `programs/aspis-pool/src/{account_write,history,nullifier,pair_forest,
pair_processor,processor,vault}.rs`. Neither commit touches any of them, so the later rebase onto 2f/2g has no
overlap. Comments found in those files are listed in section 4.3 and left.

## 2. Source edits

### 2.1 `?` on Option (part 1)

No line of any file moves; every edit replaces the text of one line.

| Site (cfcb11d3f2a) | Old | New |
|---|---|---|
| `crates/aspis-core/src/field.rs:415` | `let a = M31::from_le_bytes(a_bytes)?;` | `let a = match M31::from_le_bytes(a_bytes) { Some(v) => v, None => return None };` |
| `field.rs:420` | `let b = M31::from_le_bytes(b_bytes)?;` | `let b = match M31::from_le_bytes(b_bytes) { Some(v) => v, None => return None };` |
| `field.rs:1126` | `let c0 = CM31::from_le_bytes(&bytes[0..8])?;` | `let c0 = CM31::from_le_bytes(&bytes[0..8]); let c0 = match c0 { Some(v) => v, None => return None };` |
| `field.rs:1127` | `let c1 = CM31::from_le_bytes(&bytes[8..16])?;` | `let c1 = CM31::from_le_bytes(&bytes[8..16]); let c1 = match c1 { Some(v) => v, None => return None };` |
| `crates/aspis-core/src/r0/scalar.rs:63` (CM31) | `let inverse = <M31 as CodeField>::try_inv(norm)?;` | `let inverse = match <M31 as CodeField>::try_inv(norm) { Some(v) => v, None => return None };` |
| `r0/scalar.rs:80` (QM31) | `let inverse = <CM31 as CodeField>::try_inv(norm)?;` | `let inverse = match <CM31 as CodeField>::try_inv(norm) { Some(v) => v, None => return None };` |
| `r0/scalar.rs:99` (WideExact) | `let inverse = <QM31 as CodeField>::try_inv(norm)?;` | `let inverse = match <QM31 as CodeField>::try_inv(norm) { Some(v) => v, None => return None };` |

One deviation from the shape in the brief, at `field.rs:1126-1127`. Those two lines hold slice indexing
(`&bytes[0..8]`, `&bytes[8..16]`), whose panic location (file, line and column) is stored in the ELF. A
`match CM31::from_le_bytes(&bytes[0..8]) {..}` would move the index expression six columns right. The call was
therefore left exactly as it was, with the `match` on its result after it on the same line, so every column of the
indexing is unchanged. The panic messages printed by the local test runs confirm the column: the new code panics at
`field.rs:1127:44`, the column of `[` in the frozen line. Lines 415, 420, 63, 80 and 99 hold no expression that can
panic, so the direct form is used there. `M31::from_le_bytes` and every other function are untouched.

`r0/scalar.rs` is compiled into both programs (aspis-core declares `pub mod r0;` and `pub mod scalar;` without any
`cfg`, and both programs link aspis-core). Where it is reached:
- verifier: the four `from_m31` impls are emitted (rows.tsv of `W/x7/runs/4dceeaab48e`). The four `try_inv`
  impls (lines 46, 61, 75, 92) are in the verifier's Charon output with bodies, because Charon translates the methods
  of a trait impl it reaches, but Aeneas emits none of them (not in Funs.lean, not in rows.tsv). The externals table
  lists them anyway: its caller column for `Option::branch` and `FromResidual::from_residual` names `scalar.rs:63`,
  `:80`, `:99` beside the four `field.rs` sites. That is why the two rows can only leave the verifier's table when all
  seven sites are rewritten.
- Pool: nothing from `r0/scalar.rs` is in the Pool's emission or its externals table; the Pool's table has no
  `branch` or `from_residual` row.

### 2.2 `QueryScan::scan` (part 2)

`crates/aspis-core/src/r0_transcript.rs`, lines 203 and 212 only:

```
203 old:         for candidate in query_words(block) {
203 new:         let words = query_words(block); let mut i = 0usize; while i < 8 { let candidate = words[i];
212 old:         }
212 new:         i += 1; }
```

The body (204-211) is unchanged, including the early `return true`. It has no `continue`, so the increment at the
end of the body runs after every word that does not return. `query_words` (array `map`) is unchanged. Indexing
`words[i]` is a new bounds check at line 203; `i < 8` and the array length 8 make it unreachable, and the built
program has no new panic location for it (`.rodata` and `.data.rel.ro`, where panic locations live, keep their sizes,
0x46d8 and 0xf38; section 5.2).

## 3. Tests (Mac, Rust only; toolchain 1.94.1, `--release`)

### 3.1 Differential tests

Each compares the new body with the body at cfcb11d3f2a, copied verbatim into the test module: the same value, or a
panic in both with the same message (compared through `catch_unwind`; the locations differ only because the copies
sit in the test module). All are appended after the last line of their file, so no production line moves.

| Test (file) | Inputs | Cases |
|---|---|---:|
| `r2h_cm31_from_le_bytes_equals_frozen` (end of `field.rs`) | band {0, 1, P-2, P-1, P, P+1, P+2, 2^32-1} (P = 2^31-1 is the brief's 2^31-1) crossed over both limbs at length 8 and with 1..16 trailing bytes; every short length 0..7 of each band pair; 10^6 random at length 8 (callers pass 8: `QM31::from_le_bytes` and `verify.rs:273`, `chunks_exact(8)`); 10^5 random at lengths 0..24 | 1,101,600 (26,436 with both panicking) |
| `r2h_qm31_from_le_bytes_equals_frozen` (end of `field.rs`) | band crossed over all four limbs at length 16 (4,096); every length 0..15 over the band of the first two limbs; lengths 8..15 over the band of the second component; lengths 17..40; 10^6 random at length 16 (every caller passes 16); 10^5 random at lengths 0..40. Compared both with the verbatim frozen body (which calls the current CM31 decoder) and with the whole frozen decoder (frozen QM31 over frozen CM31) | 1,108,192 (28,662 with both panicking) |
| `r2h_cm31_try_inv_equals_frozen` (end of `r0/scalar.rs`) | canonical edge limbs {0, 1, 2, 3, P/2, P-2, P-1} crossed; every (v, 0) and (0, v) for v < 2^16 and for the top 2^16 values below P; 10^6 random | 1,262,193 |
| `r2h_qm31_try_inv_equals_frozen` | edge limbs crossed over four limbs (2,401); 10^6 random; frozen body and the frozen chain over frozen CM31 | 1,002,401 |
| `r2h_wide_try_inv_equals_frozen` | {0, 1, 2, P-2, P-1} crossed over all eight limbs (390,625); 10^6 random; frozen body and the frozen chain | 1,390,625 |
| `r2h_scan_random_blocks_equal_frozen` (end of `r0_transcript/tests.rs`) | 271,082 whole sampler runs from the default state, as `r0_challenge_queries` and `queries_from_pairs` drive the scan (up to eight blocks, stop on `true` or at 64 draws), 1,000,003 calls; 200,000 random reachable states with one random block. Result and the whole state (accepted, accepted_len, draws) compared after every call | 1,200,003 calls (349,618 returned true) |
| `r2h_scan_branches_and_early_return_positions_equal_frozen` | early return at every word position 0..7 by accepted_len reaching 22 and by draws reaching 64, and the no-early-return case (position 8), each with the expected result asserted too; all 3^8 patterns of new word / word equal to an accepted one / word equal to an earlier word of the block, with and without bits above 2^18; boundary words 0, 1, 2^18-1, 2^18, 2^18+1, 2^32-1, 2^32-2^18 | 13,263 |

The try_inv tests also check that the result is `None` exactly at zero (317, 1 and 1 zero inputs).

Planted violations (each test first shown to fire, `results/local-r2h-tests-planted-commit*.txt`):
- part 1: `None => return Some(..ZERO)` at `field.rs:420` and at `scalar.rs:63`, `:80`, `:99`, and
  `bytes.get(0..8).unwrap_or(&[0u8; 8])` at `field.rs:1126` (changes the panic): all five tests FAIL (the last on the
  panic message: "range start index 8 ..." against "range end index 8 ...");
- part 2: `while i < 7` and `words[7 - i]`: both scan tests FAIL each time.
The real bodies were then restored by copy and the tests pass (`results/local-r2h-tests-commit2.txt`: 7 passed).

### 3.2 Crate test suites

| Run | Tree | Result | Peak RSS | Wall |
|---|---|---|---:|---:|
| `cargo test --release -p aspis-core` | part 1 | all binaries ok (292 lib tests pass, 2 ignored) | 0.78 GB | 23 s |
| same, `--features r0,fast-kmul,fast-prepared,fast-square,lazy-horner` (the deployed aspis-core set) | part 1 | ok (292 lib) | 0.79 GB | 19 s |
| `cargo test --release -p aspis-statement` | part 1 | ok (289 lib tests and the integration tests) | 0.76 GB | 35 s |
| `cargo test --release -p aspis-core` | part 2 | ok, 321 tests in all binaries | 0.80 GB | 22 s |
| same, deployed aspis-core features | part 2 | ok, 325 tests | 0.79 GB | 18 s |
| `cargo test --release -p aspis-statement` | part 2 | ok, 310 tests | 0.74 GB | 33 s |

Summaries: `results/local-*.summary.txt`. The sparse checkout of the code worktree was widened locally (not
committed) with the workspace members and test data the two crates need: `audit/poseidon-pair-probe`, `xtask`,
`docs/research/v8-r0-zk-20261009/{refine,z4,c3/check,c3/build}`, `results/r0-{opening,codes,samplers}-20261009`.

## 4. Comments on deployed code (part 1, text only)

Deployed configuration: the verifier program with features `aspis`, overflow checks off; the Pool with
`r1-split-checkpoint,pair-forest-source-invariant-audit,pair-forest-source-result-invariant-audit`. Evidence for
"compiled in" is the resolved SBF feature set of each program (`W/x7/runs/4dceeaab48e/tree/*-sbf-pkgfeatures.txt`,
cargo tree with the platform tools' cargo; copies in `results/tree/`). Evidence for "reached" is the verifier's
emission at the deployed configuration (`W/x7/runs/4dceeaab48e/verifier`: Charon `--start-from` the program entry,
`--mir built`, so an `#[inline(always)]` function is still a declaration): a function is reached when it is a
declaration of that emission (rows.tsv) and a type when it is in Types.lean. These emissions stand for cfcb11d3f2a
(the on-chain sources are unchanged since 4dceeaab48e; the head's own emission `W/sc-x7gates/x7/runs/0e08c52c3ca`
agrees, section 6).

Every changed comment block keeps its line count, and every file its line count. The new text says what the code is
and that it is in the deployed build, without internal labels.

### 4.1 Table

The full table (file, lines, old text, new text, evidence) is `comment-table.tsv`: 39 rows, 23 changed.

Changed:
- (a) `crates/aspis-statement/Cargo.toml` 27-29, 31-33, 37-38, 40-41, 43-44, 46, 48-52, 59-61, 65-66: "Audit-only"
  removed. All twelve `pool-v1-pair-forest-*-audit` features of aspis-statement are in the deployed verifier build
  (nine named by `optimized-terminal` in `crates/aspis-r1-cost-probe/Cargo.toml:56-66`, three implied:
  packed-digest, copy-selector-tensor-basis, copy-pattern-basis). `programs/r1-cost-probe/Cargo.toml:71` enables
  `optimized-terminal` on its dependency unconditionally. Code under eleven of them is in the verifier emission
  (sites in the table). The exception is `binary-copy-weights-audit`: enabled, but its function `add_binary_weight`
  is not reached, because the deployed Copy terminal goes through `accumulate_endpoint_selector_tensor_basis`, which
  uses `selected_binary_weight`. Its new text says both. None of them is on in the Pool (aspis-statement has
  `pool-v1-kernel` only there).
- (b) `crates/aspis-r1-cost-probe/Cargo.toml` 54-55, the `optimized-terminal` comment: no longer "the selected
  V7/R117 bundle" and "the isolated R1 protocol is unproved", but "part of the deployed `aspis` build" and "nothing
  about the verifier is proved yet".
- (c) thirteen "FUTURE-VERSION EXPERIMENT" labels on items the deployed verifier compiles and reaches:
  `digest.rs:9` (Digest32::digest_into), `field.rs:461` (PreparedQm31Multiplier::mul, fast-prepared), `:953`
  (QM31::mul, fast-kmul), `:990` (QM31::mul_add, lazy-horner), `:1031` (QM31::square, fast-square),
  `fast_pairing.rs:265` (KbyKDot, the one named in the brief: a type of the emission, with new, push, finish and
  value emitted; used by the relation weights' `digit_dot`), `multiproof.rs:196` (Counted), `r1_semantic.rs:128`
  (semantic_boundary, lazy-boundary), `:193` (semantic_value, lazy-horner), `r1_wire.rs:290` (decode_k,
  validated-decode), `weights.rs:358` (the impl block of `mle_at`), `programs/r1-cost-probe/src/lib.rs:16`
  (SolanaDigest::digest_into), `programs/r1-cost-probe/src/r1_pool_adapter_owned.rs:589` (stage1, one-tx).
  The aspis-core items are not compiled the same way in the Pool (aspis-core has no features there); where that
  matters the new text says "in the deployed verifier build".

Kept (the labelled item is not in the deployed program): `candidate.rs:91` (canonical_scan_words, dead code),
`:332` (merkle_tail_single_pass, dead code), `fast_pairing.rs:127` (Dot::push_limbs), `:194` (EbyKDot::push_lean),
`:288` (KbyKDot::push_lean), `:310` (k_mul_sixteen), `multiproof.rs:209` (verify_counting), `:252`
(verify_counting_direct), `r1_wire.rs:73` (validate_record_fields_lean, dead code), `weights.rs:440`
(detail-phases), `programs/r1-cost-probe/src/lib.rs:137`, `:144`, `:148`, `:157`, `:161` (inside the
`cfg(not(feature = "pool-adapter"))` entry, not compiled with `aspis`), and the five labels under `tools/` (host
measurement tools; two are runtime label strings).

### 4.2 Not changed: the lead may want to decide

- `crates/aspis-statement/Cargo.toml:24-25` (`pool-v1-kernel`): "Frozen verifier builds do not enable it." The
  deployed verifier does enable it (`programs/r1-cost-probe/Cargo.toml:72`). The sentence probably means the older
  `programs/aspis-verifier`, which enables it only under its probe features, so it is ambiguous rather than false.
  Left.
- `programs/r1-cost-probe/src/lib.rs:1`, the crate doc of the deployed program: "UNPROVED R1 COST PROBE. Local
  measurement entrypoint only." Not a "FUTURE-VERSION EXPERIMENT" label, so outside the brief's item (c), but it
  misdescribes the deployed entry point.
- `description` in `programs/r1-cost-probe/Cargo.toml:6` and `crates/aspis-r1-cost-probe/Cargo.toml:6` ("UNPROVED
  R1 COST PROBE ..."): package metadata, not comments.
- `crates/aspis-r1-cost-probe/src/fast_pairing.rs:170` "Candidate exact accumulator" (EbyKDot, which is reached).

### 4.3 Comments in files that rounds 2f/2g change (recorded, left)

`programs/aspis-pool/Cargo.toml` at cfcb11d3f2a. The deployed Pool's resolved features are `pair-forest-account-
evidence, pair-forest-source-invariant-audit, pair-forest-source-result-invariant-audit,
pair-forest-verifier-lane-invariant-audit, r1-split-checkpoint` (`results/tree/pool-sbf-pkgfeatures.txt`). Against
that:
- 19-20 `pair-forest-account-evidence`: "Production-inactive ... Release builds leave it disabled." It is on in the
  deployed Pool (through r1-split-checkpoint and pair-forest-verifier-lane-invariant-audit).
- 22-24 `pair-forest-verifier-lane-invariant-audit`: "an audit-only verifier lane-invariant reader". On in the
  deployed Pool.
- 26-28 `r1-split-checkpoint`: "R1 split verification ...", an internal label, on a feature the deployed Pool uses.
- 52-53 `pair-forest-source-invariant-audit`, `-source-result-invariant-audit`: "Default-off local CU variants ...
  They are not release features until Rust-to-Lean/Aeneas closure." Both are in the deployed feature list.

## 5. Built programs (build host, through `fv_slot.sh`)

Trees `W/r2h/src-3f609822675` and `W/r2h/src-f0b57a47776`, made by `host/r2h_tree.sh` (W/fv_frz_tree.sh with every
write under W/r2h) from `git archive <commit> crates programs tools Cargo.toml Cargo.lock`. Archive sha256: part 1
ae21cacec59168d4d1bff12fec92ff881889d84c390f3b7f1b279de88b2ed232, part 2
9b532d69062fba7a6656d53b7b5169752bb39d3e7b383a4336262dd44001d661 (both equal to the archive of the same commit made on
the Mac). Files sha256 (fv_frz_tree method): 1a20e986... and 302011103d....

The builds are the NX9 check's step 1 (scratchpad `nx9-trace-check.sh`), as `host/r2h_builds.sh`. It uses copies of
`W/fv_frz_build.sh` and `W/fv_pool_build.sh` (`host/r2h_frz_build.sh`, `host/r2h_pool_build.sh`) that differ only in
writing their output and cargo target directories under W/r2h (AGENT-COMMON: write only under your own directory).
They keep the tool (cargo-build-sbf 3.1.13), environment, command lines and flags. The measurement verifier is built
with features `aspis` and the round gate's ids (Pool 37hdATMk..., registry 9pWwAcBg...); the Pool with the deployed
feature list.

| Commit | Verifier ELF | Pool ELF |
|---|---|---|
| head (expected) | 33d66a28424051e56a2d33dadc5f29c717abbc5ff81e6023ada1987dd9d628ea | 6302e3550929733736a07d035084438eb5dbf3397d856bb3a20613a938f7a83a |
| part 1, 3f609822675 (`R2H-c1-builds-1`) | 33d66a28424051e56a2d33dadc5f29c717abbc5ff81e6023ada1987dd9d628ea, 955,280 bytes: **identical** | 6302e3550929733736a07d035084438eb5dbf3397d856bb3a20613a938f7a83a, 321,240 bytes: **identical** |
| part 2, f0b57a47776 (`R2H-c2-builds-1`) | 02ce4424722f7232966d19cc5080a3c1908542b153cfb6723c78e2d7cb4d5a17, 955,216 bytes: **differs** | 6302e3550929733736a07d035084438eb5dbf3397d856bb3a20613a938f7a83a: identical |

The X7 driver's own SBF step (section 6) built both programs of each tree a second time, in other target
directories, and gave the same four hashes.

### 5.1 Part 1: behaviour gate by identity

Both programs are byte-identical to the head's, so for part 1 the identity is the round's behaviour gate. The full round
gate was not run for part 1: AGENTS.md (verification cadence, rule 5) forbids an unchanged rerun, and the programs it
would test are the head's.

### 5.2 Part 2: what differs in the verifier ELF

`results/elf-c2/` holds `text.diff`, `sections-{old,new}.txt` and the changed function before and after
(`host/r2h_elfdiff.py`, llvm-objdump of the platform tools, run on the Mac on copies of the two ELFs). The disassemblies
were compared after normalising the operands that move when code shifts: pc-relative call targets, `lddw` addresses and
objdump's branch annotations. The result: 113,615 against 113,607 instructions, and every difference lies in one
function, starting at 0xd7ee8: 162 against 155 instructions up to its `exit`. Its constants identify it as
`QueryScan::scan` with `query_words` inlined (`accepted_len` at +0x58 compared with 22, `draws` at +0x60 compared
with 64). `.text` is 0x40 bytes (8 instructions) shorter, and every later section moves by 0x40 with an unchanged
size. The ELFs carry no function symbols, so the function is identified by its constants and its address only.

### 5.3 Part 2: round gate (`R2H-c2-gate-1`)

`W/fv_round_checks.sh` (the lead's script, unchanged), as lane F3 ran it for round 2g: `bash fv_slot.sh R2H-c2-gate-1
10800 bash fv_round_checks.sh r2h-f0b57a47776 r2h/src-f0b57a47776 <R2H-c2-meas verifier> <R2H-c2-pool Pool>`, cap 6 GiB
(`host/r2h_chain_gate.sh`). Exit 0, wall 37:26.72, scope memory peak 4,104,155,136 bytes; last line `status: PASSED`
(`results/gate-c2/steps.txt`):
- unit tests of the verifier crate 69 pass, core 294 pass (2 ignored), statement 295 pass, client configuration 15 pass;
- program tests: deployed settings, 93 tests, the same 25 failing as the base, no base test with a changed outcome, the
  2 absent tests the intended ones; two-transaction settings, 95 tests, 0 failing; Pool crate 88 pass; integration
  tests 9 binaries ok;
- recorded payments and redirect attempts with the deployed, frozen and round Pools. The replay tool's non-zero exits
  with the frozen and round Pools are by design, as at the freeze;
- mutant campaign: observed run byte-identical to the frozen gate's (156,706 lines), deployed run verdicts identical,
  0 nonzero marks;
- worst-case runs: seven scenarios with the frozen Pool and with the round's Pool.

### 5.4 Part 2: compute against the head

`host/r2h_compute_cmp.py` compares every run of this gate with the same run of `W/rounds/nx8`, the round gate run at the
head's ELFs (verifier 33d66a28, Pool 6302e355). Table: `results/gate-c2/compute-against-nx8.tsv`, 120 runs.
- Every run that executes the round verifier costs exactly **+35** compute units: 24 replay runs and 56 worst-case
  runs. Runs that do not execute it change by 0: the control run with the deployed verifier, the rejected
  pinned-format buffer, and the frozen-verifier side of the worst-case runs.
- In all 120 runs the errors are identical, and in all 84 runs that record a post-state hash it is identical.
- Recorded payments, deployed Pool: transfer 1,282,585 to 1,282,620, withdrawal 1,289,105 to 1,289,140.
- Heaviest worst case (head's Pool): **1,263,741 to 1,263,776, +35, +0.0028 percent** (limit 1 percent). With the
  frozen Pool, the heaviest proof with a one-lamport marker goes from 1,263,588 to 1,263,623.

Per function (`R2H-trace-1`, `host/r2h_trace.sh` and `host/r2h_trace_count.py`, `results/trace-c2/`). The method is
the lead's `W/fv_opt_prof.sh`. The round tree's own `one_tx_worst` was built with LiteSVM register tracing, in a copy of
the tree (`W/r2h/src-trace`, the litesvm line given `register-tracing`; the gated tree untouched). One traced run of the
heaviest scenario (withdrawal at page rollover, N = 255, seed 60) was made per verifier ELF, each with the head's Pool.
Instructions executed inside the function at 0xd7ee8 (its body: the instructions reachable from its start by
fall-through and jumps, up to `exit`):

| Verifier | Executed instructions, whole verifier | Inside the scan function | verifier_cu (tool) |
|---|---:|---:|---:|
| head 33d66a28 | 1,018,829 | 2,207 | 1,189,150 |
| round 02ce4424 | 1,018,864 | 2,242 | 1,189,185 |
| change | +35 | **+35, +1.59 percent** (limit 5 percent) | +35 |

The whole-verifier change equals the change inside the function, as the disassembly diff predicts. The post-state hash
of both runs is the same (ce59efaf...). Both limits hold: 0.0028 percent on the heaviest case and 1.59 percent on the
function. The working target of about 300 compute units per rewritten function is met (35).

## 6. Emissions (X7 driver)

Driver: a copy of `W/x7/bin` under `W/r2h/x7/bin`, so that the gate set is that of the reference run
`W/x7/runs/4dceeaab48e`. The copy differs only in output paths (W/r2h/x7), attempt names (R2H-X7-*) and the memory
caps (6 GiB emission, 4 GiB SBF); the diff is `host/x7-bin/diff-against-W-x7-bin.txt` and the changed scripts are in
`host/x7-bin/`. Runs: `bash W/r2h/x7/bin/fv_emit_candidate.sh r2h/src-<commit> r2h-<commit> --ref 4dceeaab48e`,
both programs. The Pool was run too, because `field.rs` reaches it (the Pool emission contains `M31::from_le_bytes` and
other `field.rs` functions).

The comparison tool `host/r2h_x7_compare.py` matches externals rows by path and kind and Lean declarations by their
Rust name, and normalises paths in the gate lines. It was first run on the two emissions that stand for the head:
`W/x7/runs/4dceeaab48e` and Stream C's `W/sc-x7gates/x7/runs/0e08c52c3ca` (`results/x7-refs/summary.txt`). They agree
on everything except the source hash of `trace::value` (a comment, 4dceeaab48e to 0e08c52c3ca) and timings.

| Item | Head (both emissions) | Part 1 (r2h-3f609822675) | Part 2 (r2h-f0b57a47776) |
|---|---|---|---|
| verifier externals.tsv rows | 50 | 48 (`Option::branch`, `FromResidual::from_residual` removed) | 45 (and array `into_iter`, `IntoIter::next`, type `IntoIter` removed) |
| verifier Funs.lean declarations changed | - | 2: `CM31::from_le_bytes`, `QM31::from_le_bytes` | 3: the two, and `QueryScan::scan` (loop body, loop, function) |
| verifier FunsExternal_Template / TypesExternal_Template | 40 / 9 | 38 / 9 | 36 / 8 |
| verifier Types.lean | 223 | unchanged | unchanged |
| verifier rows (translates / elaborates) | 1,355 (1,353 / 1,355) | same; 9 to 10 rows changed only in their source hash or text (the functions whose comments or `?` lines changed) | same; 12 to 13 rows |
| verifier native compile against the translator's library | 0 errors | 0 errors | 0 errors |
| Pool externals, Funs, Types, templates, rows, native | 69 rows, 0 errors | identical | identical |
| gates.txt (15 lines) | (i) to (iv'), (vi), (vii), (viii) pass; (v) verifier pass, Pool FAIL | identical | identical |
| run status | 1 | 1 | 1 |

Gate (v) on the Pool fails in the same way in both head emissions: its text-form reference has been outdated since
round 2d; R2F/R2G use a sequence form. Since the gate lines are identical, this round changes no gate outcome. Each run
exits 1 because of that line. Every other step exits 0.

The stack-offset comparison against the reference's SBF builds (`stack-compare.tsv`, compiler stack-frame messages of
the 34 verifier and 28 Pool functions that report one) is "same" for every function in both runs.

The scan now emits as `scan_loop (self) (words : Array U32 8) (i : Usize)` with `Array.index_usize words i`, and the
`ControlFlow` of `Option::branch` is gone from the two decoders (`results/x7-c2/c2-vs-c1/lean-verifier.diff.txt`,
`results/x7-c1/c1-vs-0e08c52c3ca/lean-verifier.diff.txt`). The scan's emitted declarations are unchanged in number, and
no new external appears.

Gate (ix) (dropped give-back) and the other gates added for rounds 2f/2g are not part of this driver's gate set and
were not run. The changed Lean has no mutable borrow: the scan updates `accepted` with `Array.update` and returns the
state by value.

### 6.1 Rows that left the verifier's externals table (for the soundness lead's trust-map changelog, zk-11)

`results/externals-removed-for-trust-map.tsv`. All are std:
- `core::option::{impl Try for Option<T>}::branch` (function): part 1;
- `core::option::{impl FromResidual<Option<!>> for Option<T>}::from_residual` (function): part 1. Its callers were the
  four `field.rs` sites and `r0/scalar.rs:63`, `:80`, `:99`; ASPIS-PIN-RULES section 5 names it as the row that a
  caller list had missed;
- `core::array::iter::{impl IntoIterator<T, IntoIter<T, N>> for [T; N]}::into_iter` (function): part 2;
- `core::array::iter::{impl Iterator<T> for IntoIter<T, N>}::next` (function): part 2;
- `core::array::iter::IntoIter` (type): part 2.

The Pool's table is unchanged (it never had these rows). The research trust maps were not edited.

## 7. Rebase onto aspis-next 2fb55442b62 (the lead's request)

aspis-next moved by fast-forward from cfcb11d3f2a to 2fb55442b62: Stream C's differential tests, all under
`cfg(test)`, appended at the ends of files. Every check above ran on the base cfcb11d3f2a (commits 3f60982 and
f0b57a4), and those results stand. Both commits were then rebased:

| | Part 1 | Part 2 |
|---|---|---|
| checked (base cfcb11d3f2a) | `3f6098226751568504128e13a6661f27f8dfe33a` | `f0b57a47776ef1ceb9abef55212763cde17bb92d` |
| rebased (base 2fb55442b62) | `6d17913cc586fcba6a806b5815fa06de7979a5e2` | `cf9838a697cbdc129812d8d7b90d8237a0825a51` |

The branch `aspis/r2h-shared-20261115` now points at cf9838a697c (force-pushed with lease). The pre-rebase commits stay
on origin as `aspis/r2h-shared-prerebase-20261115`. Each commit message gained one sentence naming the checked commit
and the rebase.

- The only conflict was at the end of `crates/aspis-core/src/field.rs`, where both sides appended a test module. It was
  resolved with Stream C's module (`differential_qm31_shift_edits`) first and this round's
  (`r2h_from_le_bytes_differential`) after it.
- `git diff 2fb55442b62 cf9838a697c --name-only` lists the same 14 files as `git diff cfcb11d3f2a f0b57a47776`, all
  this round's, and the `+`/`-` lines of the two diffs are identical line for line.
- `git diff f0b57a47776 cf9838a697c` has no removed line. Its added lines are, as a multiset, exactly the lines
  cfcb11d3f2a..2fb55442b62 adds. File by file, the rebased text is the pre-rebase text with one block inserted
  (insert-only, checked with difflib). In the five files that both sides touch, the block starts after the last
  pre-rebase line, or in `field.rs` after line 3510 and before this round's test module. So the non-test text of every
  file equals the pre-rebase commit's.
- The round's tests pass on the rebased commit (`results/local-r2h-tests-rebased.txt`: 7 pass; aspis-core lib 294 pass,
  2 ignored).

No ELF was rebuilt for the rebase. Everything Stream C added is `cfg(test)`, so neither program's build input changes
beyond test code, which is not compiled into the SBF build. The lead stated this and said no rebuild was needed. The
verifier and Pool ELF hashes of section 5 therefore stand for the rebased commits; that is an inference from cfg(test),
not a measurement.

## 8. Host attempts

Every heavy step ran through `W/fv_slot.sh` (MemorySwapMax 0, caps as listed). Table: `receipts.tsv`
(`host/r2h_receipts.sh`):

| Attempt | Exit | Wall | Peak RSS (kB) | Scope peak (bytes) | Cap |
|---|---|---|---:|---:|---|
| R2H-cmp-refs-1 | 1 | 0:00.34 | 39,756 | 29,302,784 | 2G (script bug: a lambda returning a bare tuple; fixed, rerun as -2) |
| R2H-cmp-refs-2 | 0 | 0:00.22 | 30,572 | 31,973,376 | 2G |
| R2H-c1-builds-1 | 0 | 3:28.86 | 650,716 | 1,446,776,832 | 4G |
| R2H-c2-builds-1 | 0 | 3:45.05 | 651,076 | 1,442,836,480 | 4G |
| R2H-X7-r2h-3f609822675-emit | 1 (gate (v) Pool line, as at the head) | 18:08.58 | 3,382,992 | 3,031,244,800 | 6G |
| R2H-X7-r2h-3f609822675-sbf | 0 | 5:10.11 | 648,716 | 1,236,000,768 | 4G |
| R2H-cmp-c1-1 | none | - | - | - | killed by my client-side `timeout 110` while it waited for a slot; no scope started, nothing ran |
| R2H-cmp-c1-2 | 0 | 0:00.68 | 31,224 | 32,866,304 | 2G |
| R2H-c2-gate-1 | 0 | 37:26.72 | 1,743,848 | 4,104,155,136 | 6G |
| R2H-cu-c2-1 | 0 | 0:00.06 | 12,144 | 7,061,504 | 2G |
| R2H-X7-r2h-f0b57a47776-emit | 1 (same) | 16:41.46 | 3,383,880 | 3,161,595,904 | 6G |
| R2H-X7-r2h-f0b57a47776-sbf | 0 | 2:28.98 | 651,732 | 1,235,292,160 | 4G |
| R2H-trace-1 | 0 | 5:01.65 | 638,304 | 2,485,022,720 | 4G |
| R2H-cmp-c2-1 | 0 | 0:01.21 | 31,292 | 34,172,928 | 2G |

No memory event (high, max, oom) in any scope. Swap was 0 by construction (MemorySwapMax=0). No process was acted on.
Host writes: `W/r2h/` (trees, out, target, x7, traces, cmp, logs), the receipts, and, through the lead's round
gate script, `W/rounds/r2h-f0b57a47776` and its cargo target directories `W/target/native-*-r2h/src-f0b57a47776`. Free
disk on the host (shared with the other leads) was 92 GB at the start and 73 GB after the trace job. The target directories under W/r2h (sbf builds, native-trace 692 MB) and the traces
(212 MB) are left for the lead's review and can be deleted after it.

Scripts: `host/` (every script written for this lane, including the X7 copies). The scratchpad template
`nx9-trace-check.sh` was used as given, through `r2h_builds.sh`.

## 9. Not done, open

- Part 1's full round gate: not run, by AGENTS.md, since both ELFs are identical (5.1).
- No ELF rebuild after the rebase (section 7).
- The newer gates (ix), (iv-c), (viii') and the sequence form of (v) were not run on these emissions (section 6).
- The comments listed in 4.2 and 4.3 are unchanged: 4.3 lies in files that rounds 2f/2g change; 4.2 is outside the
  brief's items or ambiguous.
- The trust-map changelog entries (6.1) are for zk-11; research was not edited.
- Rebase onto R2F/R2G: no file overlaps theirs (section 1).
