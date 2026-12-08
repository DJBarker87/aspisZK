modules carried 84 (82 of the clean pass + AspisRRPageOut3ReleaseAudit + AspisRRPageOut3ContractShape), byte-identical to source 84 of 84, name collisions 0, unresolved imports 0, old-name imports 0, compiled 84 of 84, environment RRCARRY_SINGLE_ENVIRONMENT_OK, axiom audit 9 declarations: no sorryAx / ofReduceBool / trustCompiler (3 headlines: 3 standard + 62 translated-Rust library and host functions each; 6 numeric and contract-shape theorems: 3 standard only), tables written 2 (SELECTION-QUICK-REDIRECT-PAGE.tsv 84 rows, HEADLINES-REDIRECT-PAGE.tsv 9 rows), scan hits 0

# RRCARRY result, 8 December 2026 (redirect page-function chain carried into the unified tree)

Status: closed pending the release rebuild and the redirect lane's final audit. Carry and check record; no proof was written or changed.

## 1. What was carried
Source: branch `aspis/rr-rehome-20261207` at `9c618a9fc03` (the first pass of this job used `55d50b3fb66`; the 83 files of that pass are identical at `9c618a9fc03`, which adds only `AspisRRPageOut3ContractShape` and a longer `RR3-PAGEOUT-RECORD.md`). Files taken by list: the 82 modules of the clean pass (names from `RR3-PAGEOUT-RECORD.md`, `clean1-001` to `082`), `AspisRRPageOut3ReleaseAudit`, `AspisRRPageOut3ContractShape`, and `RR3-PAGEOUT-RECORD.md`. Nothing else from the branch. All 26 hand-over rows (`SELECTION-INPUT.tsv`) are in the 82; their sha256 equal the hand-over list. The 82 sha256 prefixes equal the record's receipts. For all 84 modules the sha256 of the tree file equals the sha256 of `git show 9c618a9fc03:lean/refine/<module>.lean` (script, 0 differences). Destination `proofs/redirect-resistance/page-function/`, flat, same file names.
Collisions: each name checked against every `.lean` file in the tree: 0. Scan (home paths, URL schemes for files, e-mail, IP addresses, remote-login commands, host and user names) over the 84 modules, the record, the README, the tables, ledger, sums and axiom file: 0 hits; the record needed no replacement.

## 2. Imports (script)
Every import of every carried module resolves to a tree module (66 distinct tree modules) or to another carried module; unresolved 0. Old names (WrapAspis.*, Fix32ObjCore, Fix32ObjCoreEq, Fix32WrapEquiv, FixWrapEquiv, Fix32QClass*, Fix32QCoin*, WrapDPostEq, WrapDPostDistinct): 0 imports. One name looks similar and is a different, existing tree module: `AspisRRPageOutCore` imports `Fix32ObjCoreVerify` (`proofs/privacy/real-prover/page-object/`). `AspisRRPageOut3Call` imports `RSupWrapDPostDistinct` (the tree's new name).

## 3. Compile (runner revision 7, `tools/pinrep/manifest_rrcarry.json`, path file `tools/pinrep/rrcarry_paths.txt`)
Root `OFFLOADS/codex-rr-carry-20261208/objects` (first in the path file, then the lines of `quickext_paths.txt`); sources staged by copy from the tree. Tree revision `e6029d060f6` plus the carried files. MemoryHigh 6G, MemoryMax 8G, swap 0, -M7000. Free disk before: 88 GiB (floor 66).
| target | exit | wall | peak RSS | swap | revision |
|---|---|---|---|---|---|
| 83 modules, `run` 1 | 0 each | sum of walls 441.8 s (all 84 rows: 450.1 s) | max 6,656,264 KiB (`AspisRRPageOut3PrepProg`) | 0 | e6029d060f6 |
| `AspisRRPageOut3ContractShape`, `run` 2 (the other 83 skipped, unchanged) | 0 | 8.31 s | 6,413,380 KiB | 0 | e6029d060f6 |
Longest single wall 23.74 s (`AspisRRIdxFinalAvg`). Ledger `build/proofs/pinrep/LEDGER-rrcarry.tsv` (84 rows, all exit 0, swap 0). Root sealed with 84 objects: `SHA256SUMS-rrcarry.txt` sha256 `bb749772f4353d81a9614cdff5d8fa5a1aae6931de24ace7733872789c1969fb`; digest over sorted object hashes `bcca5f9cef4153b8b05014978ec372d286331ae1f56025740d42b3ee6b092c6f`. The source lane's own clean pass also got 82 of 82.

## 4. Environment check (`tools/pinrep/rrcarry_env_check.py`, adapted from `quickext_env_check.py`; output `RRCARRY-ENV-CHECK.txt`)
Closure of the 84 modules (`tools/pinrep/rrcarry_gap.py`, from import lines): 8,542 modules, 8,458 non-chain. Prover-dependent 2,011, all loaded from roots 0 to 2 (rrcarry, quickext, pinrep-quick: 0 / 12 / 1,999). STALE_PROVER_CONE_OBJECTS=0, STALE_CROSS_ROOT_EDGES=0, MISSING_NO_OBJECT_IN_ANY_ROOT=0 (the 7 old names of the QUICKEXT run are no longer imported). One version per module: first hit in path order; 7 modules exist in both quickext and pinrep-quick (WrapD.Funs, .FunsExternal, .Types, .TypesExternal, WrapDCore, RSupWrapDPost, RSupWrapDPostDistinct), the quickext copy is first, as in QUICKEXT. VERDICT=RRCARRY_SINGLE_ENVIRONMENT_OK. Gap computation: 5 gap modules, the same 5 that QUICKEXT carried (objects in the quickext root).

## 5. Axioms (runner `audit`, exit 0, 2.52 s, 6,295,952 KiB, swap 0; `build/proofs/pinrep/RRCARRY-AXIOMS.json`)
| declaration | axioms | beyond propext, Classical.choice, Quot.sound |
|---|---|---|
| redirect_resistance_wallet7_table | 65 | 62 |
| redirect_resistance_wallet7_compiled | 65 | 62 |
| redirect_resistance_wallet7_averaged_public_aux | 65 | 62 |
| walletTotalError7_001_le_two_pow_neg100 | 3 | 0 |
| walletTotalError7_002p20_le | 3 | 0 |
| walletTotalError7_zero_ws_le | 3 | 0 |
| pfMass_pageOutBudget_le_two_pow_neg52 | 3 | 0 |
| walletTotalError7_linear_bound | 3 | 0 |
| walletTotalError7_contract_shape | 3 | 0 |
No sorryAx, ofReduceBool or trustCompiler. The 62 are translated Rust library and host functions (alloc.*, core.*, solana_*, zeroize.*, BoxArray.*, Pair.*, Slice.*, getrandom_1.*, AspisX1.*), the same count the source lane reports; they are assumptions about the Rust library and Solana crates, not proved here. The runner reported "ok=False" for the three headlines only because those 62 are not on its default allowlist.

## 6. Tables and tool changes
`build/proofs/selection/SELECTION-QUICK-REDIRECT-PAGE.tsv` (84 rows, rule `redirect-page-function`, environment quick), `HEADLINES-REDIRECT-PAGE.tsv` (9 rows: the three wallet7 headlines, the four numeric theorems, the two contract-shape theorems). `HEADLINES.tsv` and `SELECTION.tsv` unchanged. `tools/relmap/relmap.py --check`: Failures 0 without any change to relmap (it does not read the new folder or tables). New tools: `rrcarry_gap.py`, `rrcarry_env_check.py`, `rrcarry_binders.py`, manifests `manifest_rrcarry.json`, `audit_manifest_rrcarry.json`, `rrcarry_paths.txt`.

## 7. Hypotheses of redirect_resistance_wallet7_table (script `rrcarry_binders.py`)
93 binders: 37 data and carriers, 56 hypotheses:
distinct wc hseen0 harrayMap contents_exact reserve72 hco htz hrange hpair sortTotal sortAdopted dedupTotal dedupAdopted intoIter mt1 mt2 mt3 zRow hrev htry_arr hclone hopt64 hunwrap guard2 hRevSpec row32 row64 hasref32 hAlloc57 halloc havail8 hA_avail haw hae returned htg hg4 havBelow havFail hinitEmpty hok ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone hrowsTag hearly hsuff hw hs hc hA hdom

## 8. Is there one theorem that composes the headline with walletTotalError7? No.
`walletTotalError7 b m initLen seenCard` is defined in `AspisRRPageOut3Final7Num.lean` line 42 as `walletExplicitError7 b m initLen seenCard + ((35 * b.calls : Nat) : Q) * capMax * pfMass (pageOutBudget b)`. The headline (`AspisRRPageOut3Final7.lean`, theorem at line 961, bound at lines 1075 to 1076) is `mass(redirect) <= walletExplicitError7 b schedule.length (initial.nonces.length + simInitial.nonces.length) (seen s0).card + ((35 * b.calls : Nat) : Q) * capMax * pfMass (pageOutBudget b) + permMean (... witnessAdvantageAnyX ...)`. The programming-failure term is already a plain product there (the permMean of it is collapsed inside the proof by `hpf_le`); only the witness term is a permMean. So the headline's first two terms equal `walletTotalError7 b schedule.length (initial.nonces.length + simInitial.nonces.length) (seen s0).card` by unfolding. No theorem states this, and no file mentions `walletTotalError7` together with the headline (`AspisRRPageOut3Audit` and `ReleaseAudit` only `#check` and `#print axioms` them separately). `ContractShape` needs `m <= 2^20`, `initLen <= 2^32`, `1 <= calls`; the headline has `hseen0`, `hw`, `hs`, `hc` but nothing for `schedule.length <= 2^20`, `simInitial.nonces.length` (only `initial.nonces = []`) or `1 <= b.calls`. This is a gap in what a reader can quote, to go to the redirect lane.

## 9. Second carry (final tip 0c1c485b23f)

Status: closed pending the release rebuild. Carry and check record; no proof was written or changed. This section supersedes the statement in section 8 that no theorem composes the headline with `walletTotalError7`: `AspisRRPageOut3Contract` now does (section 9.2). Sections 1 to 8 describe the first carry at `9c618a9fc03` and are kept as they were.

### 9.1 Files changed (source: `aspis/rr-rehome-20261207` at `0c1c485b23f`, old layout `lean/refine/`)
All 84 carried modules were compared by sha256 with `git show 0c1c485b23f:lean/refine/<module>.lean`: 79 identical, 5 different, plus 1 new. Carried exactly those 6 and the record.
| file | old sha256 | new sha256 |
|---|---|---|
| AspisRRPfMassCoin.lean | 893fdfce7d7241073e19cb789e2ed79c8359c9afb77076d0ed7245afb6db3653 | 899775d8203e5d3a0d1f63d45bc99e0a4b399a4ebeca7db0c25e33a2034558fc |
| AspisRRPfMassTop.lean | c783bfb7edcbab03d05f4c4959c08588227720c6b8cdff6d9c993c100f64fe11 | 15815aa413f14697761fa4f796b0a8fca5c2b3240a6e903f6adcdd9d74480d22 |
| AspisRRPfMassCall.lean | 4bb560483bc9c1b9cc65cf44d3e7d1ce9511b09fbe29ab6410ee4a95ce98ce76 | 895733567e1468bce97abc619d4f040cd8bf88bad7251919ee30d9d891353c84 |
| AspisRRPfMassBound.lean | 7fe7b2f6256b7e0919d0224e5242dbc34ba9111a019aee1284a6872f47fb288b | d51c46814bce705c0abf2442a35206c8649e2102cc21c2d62a1be6853f768a02 |
| AspisRRPageOut3Final7Num.lean | d46d517e486432dcc9f82a491a873315633578e650b5e2e17e04bd1dc9d642a8 | cd9f7be4feeac42ab5c1a226b181adde5fd1f50fe1c393271ef46301e00073fa |
| AspisRRPageOut3Contract.lean (new) | none | 3bdfade04f0a67cb16afe70b7fa8e1bcdf766ddc4714fdc0ac61b3084c24ae15 |

`AspisRRPageOut3Final7Num`: the only difference is one doc comment, `95 / 100` to `96 / 100` (diff, 1 line); no statement changed. The four `AspisRRPfMass*` files each lose the single line `set_option maxHeartbeats 800000`; nothing else (diff, 1 line each). `AspisRRPageOut3Final7`, `AspisRRPageOut3Audit`, `AspisRRPageOut3ReleaseAudit` and `AspisRRPageOut3ContractShape` are byte-identical to the first carry (their sources did not change; they were recompiled only because they import a changed module). `RR3-PAGEOUT-RECORD.md` also changed (from `docs/research/future-version/refine/` at the source tip: a new "compose1" section, +12 lines); it is carried, the hand-over table `SELECTION-INPUT.tsv` is not. The four hashes of the first four rows equal those given in the lane's message. Scan (home-directory paths, URL schemes for files, e-mail addresses, host and user names) over the new and changed files and the README: 0 hits. A record RR-HOSTILE-AUDIT-4 is not in the source tree at `0c1c485b23f` (searched by name); the README quotes its scope statements from the lane's message.

### 9.2 The new leaf `AspisRRPageOut3Contract` (namespace `AspisRRPageOut3Contract`, imports `AspisRRPageOut3Final7`, `AspisRRPageOut3ContractShape`)
`redirect_resistance_wallet7_contract` (line 79), `redirect_resistance_wallet7_contract_compiled` (line 216), `redirect_resistance_wallet7_contract_averaged_public_aux` (line 348). Hypotheses: those of the headline plus `hm_len : schedule.length ≤ 2 ^ 20` (averaged: `∀ i ∈ Phi.weights.map Prod.fst, (sched i).length ≤ 2 ^ 20`, line 451), `hinit_sim : simInitial.nonces.length ≤ 2 ^ 32` (lines 181, 311, 452), `hc1 : 1 ≤ b.calls` (lines 182, 312, 453). `hseen0`, `hw`, `hs`, `hc` and `hinitEmpty` were already premises. Conclusion (lines 190 to 210 of the first theorem): `lawPage.mass (fun d => IdxRedirectContract ...) ≤ ((b.work + b.submissions + b.calls : ℚ) / (2 : ℚ) ^ 100) + permMean (...witnessAdvantageAnyX...)`. The witness term is the headline's, unchanged and not bounded in Lean. Proof: the headline, then `walletTotalError7_contract_shape` with `initLen = initial.nonces.length + simInitial.nonces.length`.

### 9.3 Recompile (runner revision 7 `11a6a063781d`, `tools/pinrep/manifest_rrcarry2.json`, path file `tools/pinrep/rrcarry2_paths.txt`)
Root `OFFLOADS/codex-rr-carry2-20261208/objects`, first in the path file, followed by the 14 lines of `rrcarry_paths.txt`. Set R by script from import lines: the 6 changed or new modules plus every module of the folder that imports one of them directly or through other folder modules: 10 modules (`AspisRRPfMassCoin`, `Top`, `Call`, `Bound`, `AspisRRPageOut3Final7`, `Final7Num`, `Audit`, `ContractShape`, `Contract`, `ReleaseAudit`). The sources of those 10 only were staged; every other module was loaded from the first carry's root. Revision: tree `ad7b3b6ec68` plus the carried files. MemoryHigh 6G, MemoryMax 8G, swap 0, -M7000. Free disk before: 91 GiB (floor 66).
| target | exit | wall | peak RSS | swap | revision |
|---|---|---|---|---|---|
| R, 10 modules, `run` | 0 each (10 of 10) | sum of walls 59.04 s | max 6,424,992 KiB (`AspisRRPageOut3Final7`) | 0 | ad7b3b6ec68 |
Ledger `build/proofs/pinrep/LEDGER-rrcarry2.tsv` (10 rows). Root sealed with 10 objects: `SHA256SUMS-rrcarry2.txt` sha256 `50cd8e79beb27f993a770847ce14964e6086090000b869bb0347205fe7b0a1eb`; sha256 of the sorted object hashes concatenated `2621890ab1c6a21bdf626fa0a95d0d7bb877702815cd11692437519e12bf447d`.

### 9.4 Environment check (`tools/pinrep/rrcarry2_env_check.py`, output `build/proofs/pinrep/RRCARRY2-ENV-CHECK.txt`)
Same closure table and import edges as the first carry (the new leaf imports only folder modules, so the closure of non-folder modules is unchanged: 8,458). Roots in order: rrcarry2, rrcarry, quickext, pinrep-quick, older. Result: R_NOT_LOADED_FROM_NEW_ROOT=0 of 10; the other 75 folder modules all load from the first carry root (0 exceptions), the new root holds no object outside R; prover-dependent modules from roots 0 to 3: 2,011 of 2,011 (0 / 0 / 12 / 1,999); STALE_PROVER_CONE_OBJECTS=0, STALE_CROSS_ROOT_EDGES=0, MISSING=0; the same 7 modules exist in both quickext and pinrep-quick (quickext first, as before). VERDICT=RRCARRY2_SINGLE_ENVIRONMENT_OK.

### 9.5 Axioms (runner `audit`, exit 0, 2.56 s, 6,294,452 KiB, swap 0; `build/proofs/pinrep/RRCARRY2-AXIOMS.json`, revision `ad7b3b6ec68`)
13 declarations: the 3 wallet7 headlines and the 3 new contract theorems 65 axioms each (3 standard + 62 beyond); `walletTotalError7_001_le_two_pow_neg100`, `walletTotalError7_002p20_le`, `walletTotalError7_zero_ws_le`, `pfMass_pageOutBudget_le_two_pow_neg52`, `walletTotalError7_linear_bound`, `walletTotalError7_contract_shape` and `AspisRR.PfMass.pfMass_table_bound` 3 each (propext, Classical.choice, Quot.sound only). No sorryAx, ofReduceBool or trustCompiler. The 62 are the same set in all six large theorems, equal to the first carry's set for the table headline, and all are translated Rust library and host functions (prefixes Array, AspisX1, BoxArray, Pair, Slice, alloc, core, getrandom_1, solana_pubkey, solana_sdk_ids, zeroize); the runner reports ok=False for those six only because they are not on its default allowlist.

### 9.6 Tables and relmap
`SELECTION-QUICK-REDIRECT-PAGE.tsv`: 85 rows (was 84); sha256 and commit refreshed for the 5 changed modules and `from` set to `aspis/rr-rehome-20261207@0c1c485b23f` for those 5 and the new row; the other 79 rows are unchanged (their files are identical at both tips). `HEADLINES-REDIRECT-PAGE.tsv`: 12 rows (was 9; +3 contract theorems). `tools/relmap/relmap.py --check`: Failures 0.

### 9.7 What is not done
The audit record RR-HOSTILE-AUDIT-4 is not in this tree. The witness term is not bounded numerically. The release rebuild of the unified tree is not part of this carry. No full-folder manifest replay was run (unchanged modules were not recompiled, as the rules require).
