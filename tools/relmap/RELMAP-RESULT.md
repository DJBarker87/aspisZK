Carried 736 files (A: 93, B: 605, C: 3, D: 12, E: 23); default delta 681 modules (92 repaired + 589 new -> 9,846 default total); quick list 28 modules (9,867 quick total); check failures: 0; open questions: 4 (folder names, `pin3-con`/`quick-pin3` placement, historical `w32_*.py` CLI defaults, `HEADLINES.tsv` 4th column).

# gm-relmap Result (`codex/release-map-20261207` -> `archive wip/privacy/release-map`)

## 1. Script, Tables, and Selection Deltas
- Repeatable driver: `tools/relmap/relmap.py` (`--build-map`, `--apply`, `--check`, `--all`, `--source-rev <rev>`) driven by `tools/relmap/DIRMAP.tsv` and `tools/relmap/RELMAP.tsv` (736 rows, source `1d186245e5e`, base `2f3cf56c78a`).
- `build/proofs/selection/SELECTION.tsv`: untouched (9,257 rows).
- `build/proofs/selection/SELECTION-RELEASE-DELTA.tsv`: 681 rows (92 repaired published modules verified against `W32-SOURCES.tsv` `published_sha256` before replacement + `PlatformWord` + 588 unique `W32I-DEFAULT-LEDGER.tsv` modules).
- `build/proofs/selection/SELECTION-QUICK.tsv`: 28 rows (4 `ProverAspis.*` repinned to `build/proofs/frozen-pin/pin/packages/client-quick/src/ProverAspis/*.lean` with `2f3cf56c78a` sha256s; 3 `quick-restated` overrides in `proofs/prover-rust/quick-restatements/`; 4 `WrapAspis.*` in `proofs/extracted/page-wrapper/WrapAspis/`; 17 quick-only privacy modules in `proofs/privacy/real-prover/`).
- `build/proofs/selection/HEADLINES.tsv`: 46 rows with added `tip_path` column resolving every default (24) and quick (22) headline module to its new path.

## 2. Destination Layout & Deviations from Proposal
- `proofs/foundations/platform-word/` (1): `PlatformWord.lean` (as proposed).
- `proofs/prover-rust/` (12 new folders, 540 files): `pin3-con/` (11), `quick-pin3/` (6), `attempt-core/` (193, merging `lean/` + 2 `lean/vendor-complete-v2/` files with 0 collisions), `attempt-model/` (5), `attempt-effects/` (151), `attempt-glue/` (64), `stage-5-7/` (24), `stage-7-sumcheck/` (9), `stage-8-prelude/` (16), `stage-8-opening/` (34), `attempt-bridge/` (24, merging `lean-join/` + `lean-repair/` per `new-readmes/proofs.md`), `quick-restated/` (3, separated to avoid colliding with default `writers/lean/`).
- `proofs/privacy/real-prover/` (6 subfolders, 68 files): `assembly/` (12, merging `lean-asm*`), `all-slots/` (10), `final/` (3), `publication-fixes/` (28: 20 default + 8 quick-only), `page-final/` (6 quick-only), `platform-free/` (9: 6 default + 3 quick-only).
- `proofs/extracted/page-wrapper/WrapAspis/` (6: 4 modules + 2 Aeneas templates) and `build/proofs/emission/page-wrapper/` (6: `RECEIPTS.md` + `recipe/*`, as proposed).
- `history/w32-records/` (23, Kind E): `w32/*.py` (6), `W32-GUIDE.md`, `W32-SCOPE.md`, `W32I-RESULT.md`, `W32*-LEDGER.tsv` (5), `W32-SOURCES.tsv`, `W32-CONE.tsv`, `*Paths.txt`/`*_paths.txt` (7). Omitted `W32A-RESULT.md` and `W32C-RESULT.md` (not `W32-*.md`; contain local workstation paths).
- Every new folder has a plain-English `README.md` using status `"closed pending audit"` (0 uses of `"proved"`/`"established"`).

## 3. Checks (`python3 tools/relmap/relmap.py --check`, exit 0, 0 failures)
- SHA-256 equality: 736/736 destinations match `RELMAP.tsv` and `1d186245e5e` blobs; all 92 published files matched `published_sha256` before replacement.
- Uniqueness & ledgers: every module in `W32I-DEFAULT-LEDGER.tsv` (588 unique; 2 duplicate rows in source ledger had latest hash matching blob) and `W32I-QUICK-LEDGER.tsv` (2,055 unique) resolves to 1 path; void `lean-b3/R2LInterfaces.lean` excluded.
- Imports: 0 unresolved imports across all 705 carried Lean modules in their respective default/quick universes.
- Two-version rule: only the 3 `quick-restated` modules (+ 4 `ProverAspis.*` emission files) differ across environments; 0 duplicates within either environment.
- Old-layout paths: 0 active code references in `proofs/` or `build/`; 2 comment-only Lean mentions (`R2LRepairMaskFrames.lean:17`, `R2LS57Bridge.lean:10`), 10 Markdown notes in `build/proofs/emission/page-wrapper/{EMITREC-RESULT,OVERLAY,RECEIPTS}.md`, and 12 archived files in `history/w32-records/` (historical ledgers/tables + `w32_cone_check.py`, `w32_direct_uses.py`, `w32_sources_check.py`).
- Protected trees (`crates/`, `programs/`, `xtask/`, `Cargo.toml`, `Cargo.lock`, `SELECTION.tsv`): 0 changes vs `2f3cf56c78a`. Host-identifier grep: 0 hits.

## 4. Open Questions for the Landing Lead
1. **Stage folder names**: confirm `proofs/prover-rust/{pin3-con,quick-pin3,attempt-core,attempt-model,attempt-effects,attempt-glue,stage-5-7,stage-7-sumcheck,stage-8-prelude,stage-8-opening,attempt-bridge,quick-restated}` and `proofs/privacy/real-prover/{assembly,all-slots,final,publication-fixes,page-final,platform-free}` (editable in `tools/relmap/DIRMAP.tsv` before re-running `relmap.py --all`).
2. **`pin3-con` and `quick-pin3`**: placed as sibling folders under `proofs/prover-rust/`; alternatively `pin3-con` could fold under `proofs/prover-rust/folded-sumcheck/con/`.
3. **Historical `w32_*.py` scripts**: carried byte-for-byte in `history/w32-records/`; `w32_cone_check.py` and `w32_sources_check.py` retain pre-repin default CLI paths (`artefact/selection/SELECTION.tsv`, `evidence/r2l-pin3-20261202/w32/`). Keep archived or update after landing?
4. **`HEADLINES.tsv` schema**: added a 4th column `tip_path` to record the new module paths; confirm whether downstream audit scripts expect 3 or 4 columns.
