Carried 771 files (A: 93, B: 630, C: 3, D: 12, E: 24, F: 6, G: 3); quick list: 53 rows (9,892 quick total); headlines: 40 rows (22 default, 18 quick); check failures: 0; left out: 5 superseded Fix31 modules, 3 withdrawn W32iQuick modules, 6 job result notes, 1 superseded Fix31 scope doc, and 24 runner manifests/paths/scripts (plus W32A/W32C reports with local paths).

# gm-relmap2 Result (`codex/release-map-20261207` -> `archive wip/privacy/release-map`)

- **Status**: closed pending audit and the release rebuild.
- **Source**: `archive wip/privacy/pv-release-src` (`2513c67a0b9`), base public `main` (`2f3cf56c78a`), prior release-map tip (`c1d984d50ef`).
- **Driver**: `python3 tools/relmap/relmap.py --all --source-rev 2513c67a0b9` (driven by `tools/relmap/DIRMAP.tsv` and `tools/relmap/RELMAP.tsv`).

## 1. New Layout Additions & Selection Tables
- **`proofs/privacy/real-prover/`** (+28 carried, -3 withdrawn `W32iQuick*` removed -> 93 modules total):
  - `release/` (5): `Fix32RelBrowser.lean`, `Fix32RelExhibit.lean`, `Fix32RelRust.lean`, `Fix32RowDerivations.lean`, `Fix32ObjCoreEq.lean` (with plain-English `README.md` citing approval list, scope doc, and wallet commit `280434a9ef7` rebuild requirement).
  - `page-object/` (12): `Fix31Obj{DigestPack,DigestPrep,DigestROM,DigestVerify,DigestWire,Wrapper}.lean`, `Fix32ObjWrapper.lean`, `Fix32Wrap{Equiv,Theorem}.lean`, `Fix32ObjCore{,Pack,Verify}.lean`.
  - `store-and-randomness/` (9): `Fix31Live{Store,NoTerm,PerCall,Campaign,PvFinal,Exhibit}.lean`, `Fix32Live{NoTerm,PerCall,Campaign}.lean`.
  - `bound/` (2): `Fix31BoundArith.lean`, `Fix31RelBound.lean`.
- **`history/audits/privacy-page-31-33/`** (Kind F, 6): `AUDIT{31,32,33}-REPORT.md` and `Audit{31,32,33}Check.lean` (witness modules excluded from all selection tables).
- **`history/w32-records/`** (Kind E, 24): added `HEADLINES-WITHDRAWN.tsv` (+1).
- **`docs/privacy/real-prover/`** (Kind G, 3): `OWNER-APPROVAL-LIST.md` (cited `.lean` paths deterministically rewritten to new layout), `check_owner_approval_quotes.py`, `SCOPE-PAGE-PRIVACY.md`.
- **`build/proofs/selection/SELECTION-QUICK.tsv`**: 53 rows = exact transitive import closure of the 18 quick headlines (4 `ProverAspis.*` repinned at `2f3cf56c78a`, 3 `quick-restatements` overrides, 4 `WrapAspis.*`, 42 quick-only privacy modules including the 4 `Fix32ObjCore*` modules).
- **`build/proofs/selection/HEADLINES.tsv`**: 40 rows with `tip_path` (22 `default` + 17 `Fix32*` `quick` + `Fix32ObjCoreEq` / `PTOP.R2L.Fix32.privacy_browser_page_release_core` `quick`).
- **`build/proofs/selection/SELECTION-RELEASE-DELTA.tsv`**: unchanged (681 rows; 0 default-environment modules changed between `1d186245e5e` and `2513c67a0b9`).

## 2. Files Left Out and Why
- **Superseded `Fix31` modules not imported by any release headline (5)**: `lean-fix31/Fix31BoundTheorem.lean`, `lean-fix31/Fix31ObjTheorem.lean`, `lean-fix31/rel/Fix31RelBrowser.lean`, `lean-fix31/rel/Fix31RelExhibit.lean`, `lean-fix31/rel/Fix31RelRust.lean`.
- **Withdrawn `W32iQuick*` wrappers removed from `proofs/privacy/real-prover/platform-free/` (3)**: `W32iQuickFixQuick.lean`, `W32iQuickFixWrap.lean`, `W32iQuickPvFinal.lean` (withdrawn in `HEADLINES-WITHDRAWN.tsv` and dropped from `SELECTION-QUICK.tsv`).
- **Superseded scope doc (1)**: `lean-fix31/SCOPE-PAGE-PRIVACY.md` (superseded by `lean-fix32/SCOPE-PAGE-PRIVACY.md`).
- **Job result notes (6)**: `FIX31{A,B,J}-RESULT.md`, `FIX32-OBJCORE-RESULT.md`, `FIX32-RESULT.md`, `lean-fix32/FIX33DOC-RESULT.md` (intermediate job logs, not release artifacts).
- **Runner manifests / paths / `*_lane_run.py` scripts (24)**: 9 in `audit{31,32,33}/`, 9 in `lean-fix31/`, 6 in `lean-fix32/` + `lean-fix32/core/` (build-host runner plumbing, not proof/audit artifacts), plus `W32A-RESULT.md`, `W32C-RESULT.md` (local workstation paths) and void `lean-b3/R2LInterfaces.lean`.

## 3. Checks & Receipts (0 Failures)
- `python3 tools/relmap/relmap.py --check --source-rev 2513c67a0b9`: exit 0, 0 failures (771/771 SHA-256 verified; 0 unresolved imports across default & quick; 53/53 quick rows in exact import closure; 40/40 headlines resolve; 0 active old-layout paths in `proofs/`/`build/`/`docs/`; 0 host-identifier / `file://` hits).
- `python3 docs/privacy/real-prover/check_owner_approval_quotes.py --check`: exit 0 (`OK: 35/35 Lean blocks match their cited source files and line ranges.`).
- Protected trees (`crates/`, `programs/`, `xtask/`, `Cargo.toml`, `Cargo.lock`, `README.md`, `build/proofs/selection/SELECTION.tsv`): 0 diffs vs `2f3cf56c78a`.
- Folder READMEs (`proofs/privacy/real-prover/{,release,page-object,store-and-randomness,bound}/README.md`, `docs/privacy/real-prover/README.md`, `history/audits/privacy-page-31-33/README.md`, `history/w32-records/README.md`): status `"closed pending audit and the release rebuild"`, 0 occurrences of `"proved"`/`"established"`, 0 host identifiers.
