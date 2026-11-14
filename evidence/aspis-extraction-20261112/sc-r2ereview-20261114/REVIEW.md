# Round 2e reading review (aspis-next 4dceeaab48e..4e8dec876c7, follow-up ..0e08c52c3ca)

Reviewer: Stream C, lane from zk-73, reporting to zk-db. A reading, plus tests on listed inputs: host `cargo check` over a feature matrix and a host release object comparison. No SBF build was made (Mac only). Nothing proved.

Scope of the round, from `harness/round-diff.patch` (whole range, three files plus the tool manifest): `crates/aspis-r1-cost-probe/Cargo.toml` (new feature `trace = []`; `required-features` of examples `native_gate` and `authenticated_tx2_gate` gain `"trace"`), `crates/aspis-r1-cost-probe/src/trace.rs` (the four `cfg(feature="prover")` / `cfg(not(...))` attributes become `trace`), `tools/r1-cost-probe/Cargo.toml` (dependency features `["prover"]` become `["prover","trace"]`). No function body changed. trace.rs stays 15 lines before and after, so no panic location moves. The commit message of 4e8dec876c7 says "the privacy harness enables trace explicitly"; that edit is not in either commit and I found no such harness in the tree at 0e08c52c3ca (see B2).

## (A) Findings

### A1. Can change an on-chain outcome at the deployed features: none found

* Feature graph (`harness/deployed-feature-set-{old,new}.txt`, from `cargo tree -p aspis-r1-cost-probe-program --features aspis`, resolver 2): the cost-probe lib is built with `default, final-pair-expansion, fold-shared, lazy-boundary, lazy-horner, merkle-in-place, merkle-single-pass, optimized-terminal, private-leaf-salts, program-build, tight-base, tight-weights, validated-decode`, identical at 4dceeaab48e and 0e08c52c3ca. Neither `prover` nor `trace` (nor `r1p-check`) is present. `default = ["private-leaf-salts"]`, so no default enables either. In the root workspace the only dependent of the crate is programs/r1-cost-probe (its dependency line sets `optimized-terminal`, `program-build`); no other workspace member enables `prover` or `trace` on it, so unification inside the workspace does not switch it on. The Pool does not depend on the crate. The tools are a separate workspace (`tools/r1-cost-probe` has its own `[workspace]`).
* Before and after, at those features, `trace::value` compiles to the `cfg(not(...))` branch `let _ = (tag,index,x);`, `VALUES` and `take` are absent, and every `trace::value` call site is unchanged text. No call site changes state in either direction. The `#[inline(always)]` function has no index, shift, unwrap or arithmetic, so no panic exists to move.
* Host release objects, `-C codegen-units=1 -C overflow-checks=off --emit=obj,llvm-ir`, same path via symlink so the crate metadata hash is the same: `aspis` features and `private-leaf-salts` only: .o and .ll are byte-identical old vs new (`harness/host-release-object-hashes.txt`; aspis .o b488f3d8..., .ll 6aa2d788...). This agrees with zk-73's identical ELF hashes for 4dceeaab48e and 4e8dec876c7. It is a host aarch64 result, not an SBF result; the reading above is what carries over to SBF.
* Added manifest lines cannot reach the ELF: declaring a feature and editing `required-features` of examples does not change the lib's feature set, `-C metadata` or any source token at the deployed features.

### A2. Cannot change an on-chain outcome

1. `trace` alone does not compile, and `aspis,trace` does not either. trace.rs uses `std::thread_local!` and `std::cell`, but `extern crate std;` in lib.rs is gated on `feature = "prover"`, and `trace = []` does not imply it. `cargo check -p aspis-r1-cost-probe --features trace` and `--features aspis,trace` fail with E0433 (`std` unresolved), E0425 (`VALUES`) (`harness/check-matrix-lib.txt`). `prover,trace` and `r1p-check,trace` compile. Every consumer in the tree (the two examples, the tool) enables `prover` as well, so nothing builds today, but the feature as documented ("records ... in a thread-local") is not self-contained. Two repairs: gate `extern crate std` on `any(feature="prover", feature="trace")`, or declare `trace = ["prover"]`. Either choice changes the crate's lib.rs or Cargo.toml and would need the same identical-object check.
2. Client configuration, crate level: with `r1p-check` alone (so `prover` on, `trace` off) the lib now has no `VALUES` (0 occurrences in the .ll against 4 before; .ll differs, 207,234 vs 203,831 lines) and `trace::value` is a no-op. This is the stated intent. Records `take()` would return are now always empty in that build; the only `take()` callers in the tree (src has none; `native_gate`, `authenticated_tx2_gate`, `tools/r1-cost-probe/src/bin/one_tx_worst.rs`) require or enable `trace`, so no tree caller silently reads an empty record. `tests/shared_point_contraction_equivalence.rs` re-exports only `trace::value`, which exists in every configuration.
3. Client configuration, tool level: `tools/r1-cost-probe` now enables `["prover","trace"]` unconditionally and has no feature to turn `trace` off. Its `r1p-check` feature forwards `aspis-r1-cost-probe/r1p-check` but trace stays on, so every binary of the tool, including `devnet_spend`, keeps the thread-local write exactly as before 2e. The commit message says "a release client keeps no record"; that holds for the crate built with `r1p-check` alone, not for any binary of this tool. If the client that is translated or shipped is a tool binary, nothing changed for it. The write is unbounded (a `Vec` push per `value`, drained only by `take`) in binaries that never call `take`; pre-existing.
4. Any build with `prover` but without `trace` (for example `prover aspis` used by an out-of-tree harness or driver) loses its records, with no compile error. Out-of-tree drivers under docs/ pin older cost-probe copies or paths (`features = ["prover"]` in cu-bound3/4/5 drivers); not built, not checked.

### (B) Lists

B1. Differences found (reading, plus host objects):
* At the deployed features: none (objects byte-identical on host, tokens identical).
* `prover` without `trace`: thread-local and records removed (A2.2, A2.4). Intended.
* `trace` without `prover`: does not compile (A2.1). New configuration, was not selectable before.
* Tools: example `native_gate` now needs `trace` too, `authenticated_tx2_gate` likewise; tool dependency gains `trace`. Only these.

B2. Could not decide:
* The "privacy harness enables trace explicitly" statement: no such change in the diff and no harness in the tree at 0e08c52c3ca (privacy work lives on other branches/out of tree). Whether that harness still obtains records cannot be checked here.
* SBF object identity: not rebuilt here (cargo-build-sbf not used); relied on zk-73's hashes plus the host comparison and the source reading.
* `native_gate`: needs `audit-eight-way`, which is a compile_error together with `prover`; it was not buildable before and is not now (checked: `prover,trace,audit-eight-way` fails with that compile_error in old and new alike). Its cfg correctness was therefore read only.
* `tools/r1-cost-probe` was not compiled (needs litesvm and solana crates; not attempted offline).

B3. New properties of the new text:
* A feature `trace` exists, independent of `prover`, but requires `prover` in practice (A2.1).
* `trace::take` exists only under `trace`; anything calling it needs the feature, enforced by compile error rather than by a silent empty return.
* The tool crate pins `trace` on for every binary.

### (C) Shift-cast bounds

zk-73's `shift-cast-bounds.tsv` lists no site in this round (it covers rounds 2a, 2c and the prover rewrite; the listed files are incremental_merkle.rs, pair_forest_semantic_terminal.rs, pair_forest.rs, r1_pool_adapter.rs). The round changes no function body and trace.rs has no shift or cast. Nothing to check.

### Item 6 (X8 differential tests)

No target: no function body changed, so the old-body comparison has nothing to compare. The tests I ran instead are the feature-matrix checks and object comparison above.

### (D) Test gaps

* No test builds the on-chain program at SBF and compares the ELF with the pre-round ELF for this round (zk-73's hash record covers 4e8dec876c7 only, and not the follow-up 0e08c52c3ca by name in what I was given; the follow-up touches only the crate manifest's example lines and the tool manifest, which I read as not reaching the lib).
* No check that `trace` builds alone (A2.1); a CI line `cargo check -p aspis-r1-cost-probe --features trace` would have caught it.
* No test asserting that `take()` returns non-empty under `trace` after a verify, or that the privacy harness enables it.
* Matrix runs (`harness/check-matrix-alltargets.txt`): `--all-targets` fails identically in old and new in the configurations I could compare (missing fixtures in my partial extraction, example `proof_size_s2`, and test `aspis_one_tx_statement_binding` unresolved import without `prover`); these are not new errors of the round. `--lib` passes for default, `aspis`, `prover`, `prover,trace`, `r1p-check`, `r1p-check,trace`, `prover,aspis`.

Harness notes: crates were extracted with `git archive` from 4dceeaab48e and 0e08c52c3ca into the scratchpad with a trimmed workspace member list; target dirs deleted/not committed.
