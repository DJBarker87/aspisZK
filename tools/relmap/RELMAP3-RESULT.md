A commit 4ce2c096c28 (docs corrected at 4940f4ecb0e, checker 35/35 Lean blocks + 29/29 cross-version citations; rsup closure PASS); carried 772 files (A: 93, B: 631, C: 3, D: 11, E: 24, F: 7, G: 3); quick rows: 42; redirect-support rows: 10; headline rows: 40 (22 default, 18 quick); check failures: 0; left out: WrapAspis package (6), FixWrapEquiv/FixWrapTheorem (2), Fix31Obj* (6), Fix32Wrap*/Fix32ObjWrapper (3), Fix32ObjCore/Fix32ObjCoreEq (2), Fix32RelBrowser/Fix32RelExhibit (2), Fix31LiveExhibit/Fix31LivePvFinal (2), Fix32QClass*/Fix32QCoin* (8), WrapDPostEq/WrapDPostDistinct/WrapDExhibit (3), lean-fix35/* (6 + doc), Rel2Fix35Equiv (1), plus prior superseded Fix31/W32iQuick/runner/note files.

# gm-relmap3 Result (`codex/release-map-20261207` -> `archive wip/privacy/release-map`)

- **Status**: closed pending the release rebuild.
- **Source**: `archive wip/privacy/pv-release-src` (`4ce2c096c28`, adding `w32/SELECTION-QUICK-REDIRECT-SUPPORT.tsv` on top of `2f4ce7b8e6d`; Part A items 1–3 already committed at `4940f4ecb0e`), base public `main` (`2f3cf56c78a`), prior release-map tip (`c04d60795b5`).
- **Driver**: `python3 tools/relmap/relmap.py --all --source-rev 4ce2c096c28` (driven by `tools/relmap/DIRMAP.tsv` and `tools/relmap/RELMAP.tsv`).

## 1. Carried Layout & Selection Tables
- **`proofs/privacy/real-prover/`** (93 modules total, 0 `WrapAspis` references):
  - `release/` (7): `Rel2Defs.lean`, `Rel2NonceFile.lean`, `Rel2RelRust.lean`, `Rel2RelBrowser.lean`, `Rel2Exhibit.lean`, `Fix32RelRust.lean` (retained as the WrapAspis-free ancestor imported by `WrapDRel` and `Rel2Defs`, row 30 of `SELECTION-QUICK.tsv`), `Fix32RowDerivations.lean`.
  - `page-object/` (4): `WrapDCore.lean`, `WrapDRel.lean`, `Fix32ObjCorePack.lean`, `Fix32ObjCoreVerify.lean`.
  - `redirect-support/` (10 modules + 2 support files): `RSupQClass{Base,Grammar,Pack,Verify}.lean`, `RSupQCoin{Base,Bytes,Programs,Main}.lean`, `RSupWrapDPost.lean`, `RSupWrapDPostDistinct.lean`, `CARRIED-NAMES.tsv`, `check_rsup_closure.py` (paths rewritten; `VERDICT=PASS_WRAPASPIS_FREE_CLOSURE`).
  - `store-and-randomness/` (7): `Fix31Live{Store,NoTerm,PerCall,Campaign}.lean`, `Fix32Live{NoTerm,PerCall,Campaign}.lean`.
  - `bound/` (2), `publication-fixes/` (26), `page-final/` (6), `platform-free/` (6), `assembly/` (12), `all-slots/` (10), `final/` (3).
- **`proofs/extracted/page-wrapper/WrapD/`** (Kind D, 6 files) + **`build/proofs/emission/page-wrapper/`** (5 recipe/receipt files): replaces retired `WrapAspis/` (deleted).
- **`history/audits/privacy-page-31-34/`** (Kind F, 7 files): `AUDIT{31,32,33,34}-REPORT.md` and `Audit{31,32,33}Check.lean` (replaces `privacy-page-31-33/`; witness modules excluded from all selection tables).
- **`docs/privacy/real-prover/`** (Kind G, 3 files): corrected `OWNER-APPROVAL-LIST.md` (cited `.lean` paths rewritten to new layout), `check_owner_approval_quotes.py`, corrected `SCOPE-PAGE-PRIVACY.md` (no build-folder WASM/JS hashes; explicit not-yet-deployed notice for `cf78a80c7ce` + `2e72c4532a4`; `wrapDPostProgExplicit` read-list record note).
- **`build/proofs/selection/SELECTION-QUICK.tsv`**: 42 final rows re-pointed (`ProverAspis.*` at repinned `client-quick`; exact import closure of the 18 quick headlines; quick universe 9,881 modules).
- **`build/proofs/selection/SELECTION-QUICK-REDIRECT-SUPPORT.tsv`**: 10 `RSup*` rows (the remaining 1,800 modules of their 1,810-module closure are already in `SELECTION`/`DELTA`/`QUICK`; rsup universe 9,891 modules).
- **`build/proofs/selection/HEADLINES.tsv`**: 40 rows with `tip_path` (22 `default` + 18 `quick` over `WrapDCore`, `WrapDRel`, `Rel2NonceFile`, `Rel2RelBrowser`, `Rel2Exhibit`, `Rel2RelRust`).
- **`build/proofs/selection/SELECTION-RELEASE-DELTA.tsv`**: unchanged (681 rows; `WrapD`, `Rel2`, `Fix35`, and `RSup` are quick-side, 0 default-environment modules changed).

## 2. Files Left Out of `proofs/` and Selection Tables
- **Retired `WrapAspis` chain (removed from `proofs/`)**: `WrapAspis/*` (6), `FixWrapEquiv`, `FixWrapTheorem`, `Fix31Obj*` (6), `Fix32WrapEquiv`, `Fix32WrapTheorem`, `Fix32ObjWrapper`, `Fix32ObjCore`, `Fix32ObjCoreEq`, `Fix32RelBrowser`, `Fix32RelExhibit`, `Fix31LiveExhibit`, `Fix31LivePvFinal`.
- **Unimported / retired modules in A (not carried)**: `lean-fix35/*` (`Fix35Defs`, `Fix35ImplicationCheck`, `Fix35RelBrowser`, `Fix35RelCore`, `Fix35RelExhibit`, `Fix35RelRust`, `OWNER-APPROVAL-LIST.md`), `lean-final2/Rel2Fix35Equiv.lean`, `lean-wrapd/{WrapDExhibit,WrapDPostEq,WrapDPostDistinct}.lean`, `Fix32QClass*` (4), `Fix32QCoin*` (4), plus prior superseded `Fix31` (5), withdrawn `W32iQuick*` (3), job result notes, and runner manifests/paths/scripts.

## 3. Checks & Receipts (0 Failures)
- `python3 tools/relmap/relmap.py --check --source-rev 4ce2c096c28`: exit 0, 0 failures (772/772 SHA-256 verified; 0 unresolved imports across default, quick, and redirect-support; 42/42 quick rows in exact closure; 10/10 redirect-support rows verified; 40/40 headlines resolve; **0 `WrapAspis` imports or identifiers outside comments in any carried Lean file under `proofs/`**; 0 forbidden retired modules; 0 active old-layout paths; 0 host-identifier / `file://` hits).
- `python3 docs/privacy/real-prover/check_owner_approval_quotes.py --check`: exit 0 (`OK: 35/35 Lean blocks and 29/29 cross-version citations match their cited sources and line ranges.`).
- `python3 proofs/privacy/real-prover/redirect-support/check_rsup_closure.py`: exit 0 (`VERDICT=PASS_WRAPASPIS_FREE_CLOSURE`).
- Protected trees (`crates/`, `programs/`, `xtask/`, `Cargo.toml`, `Cargo.lock`, `README.md`, `build/proofs/selection/SELECTION.tsv`): 0 diffs vs `2f3cf56c78a`.
- Folder READMEs updated (`proofs/privacy/real-prover/{,release,page-object,redirect-support,store-and-randomness,bound}/README.md`, `proofs/extracted/page-wrapper/README.md`, `docs/privacy/real-prover/README.md`, `history/audits/privacy-page-31-34/README.md`): status `"closed pending the release rebuild"`; `release/README.md` states `PTOP.R2L.Rel2.privacy_browser_page_release`, all 43 hypotheses by class, and the not-yet-deployed notice.
