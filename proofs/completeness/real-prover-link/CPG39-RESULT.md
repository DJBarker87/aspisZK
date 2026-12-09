# CPG39-RESULT: recompile of the completeness link and verifier bridge against the G39 zero-padded folded tree

Modules in S: 13. Compiled unchanged: 13. Repaired: 0. Left out: 0. Statement changes: 0. Environment verdict: SINGLE_ENVIRONMENT_G39_OK. Audit: 29 of 29 declarations present, 0 sorryAx / ofReduceBool / trustCompiler, axiom sets identical to the CPPORT audit. Link table rows now: 95 (none removed).

## What was checked

Tree: branch `codex/cp-g39-20261207`, unified release tree d529d2c3b72 (CPPORT objects of eda951367f2 plus G39 up to 5f2fb7623ae). The 20 G39-changed modules come from `git diff --name-only eda951367f2 5f2fb7623ae -- proofs/completeness` (listed in RECORD-G39.md). `tools/cpport/g39_affected.py` walks the import lines of the 95 port modules and of the 119 modules in the old port root. Result: S is 13 port modules, listed with the changed module each reaches in `G39-AFFECTED.tsv`. No upstream module recompiled by the port (the 25 G32 to G36 modules and 4 refusal-transport modules) reaches a G39-changed module, so none of them is stale. The other 82 port modules are not in S and keep their objects in the old port root.

S, in the order built: CpAlignFrontOpenings, CpAlignHeader, CpAlignMerkleTrees, CpAlignTranscript, CpLinkG37bBridge, CpTraceBlocks, CpTraceCoins, CpAlignPreludeCoins, CpTraceComposed, CpAlignComposed, CpAlignSlicerPVSim, CpAlignC1Encode, CpAlignHelperC2.

## Result per module

All 13 compiled with exit 0 and no source edit. Source sha256 in `build/proofs/selection/SELECTION-COMPLETENESS-LINK.tsv` is therefore unchanged (all 95 rows re-hashed against the files: 0 mismatches).

Why no statement changed: `grep` for `HonestWordPacking` finds no occurrence in `proofs/completeness/real-prover-link/`. `CpAlignMerkleTrees.root2_pvsim_eq_g32` and `foldRow_folded_eq_layerN` quantify over an arbitrary leaf function `v : Nat -> Folded` with the hypothesis `hpay : forall i < 2^18, d3.payload i = encodeFolded (v i)`; they never name the wrapped tree. They are true of the corrected tree as well as of the old one, but nothing here proves that instance. The obligation that remains for the alignment worker is to instantiate `v` with `HonestFoldedPadded.foldedPadded (vRule P)` and show `d3.payload i = encodeFolded (foldedPadded ... i)` for all i < 2^18, using `foldedPadded_of_lt` below 65,536 and `foldedPadded_leafInput_of_ge` / `encodeFolded_zero` from 65,536. That is a new argument about the padded leaves and was not attempted. No module imports the padded definition yet.

The quoted theorems `CpTrace.emitted_freshWallet_complete_and_g32_accepts_{transfer,withdrawal}` and the two `CpAlign` aligned statements consume G32 `completeness_wallet_full` / `wAttemptFull_accepts`; the G39 record states these two are character-identical. The G32 theorems `attemptRefusedFull_iff` and `wAttemptFullGen_causal_spec` changed in G39 (folded to foldedPadded in `openRule`); no port module quotes or restates them.

## Environment

Path file `tools/cpport/cpg39_paths.txt`: own root `OFFLOADS/codex-pv-cpg39-20261207/objects`, then `OFFLOADS/codex-g39-zero-padding-20261207/objects`, then the lines of `tools/cpport/cpport_paths.txt`. Check: `tools/cpport/cpg39_env_check.py` (the CPPORT check plus four G39 checks). Output: OWN_OBJECTS=13, TRANSITIVE_TOTAL=7267, ProverAspis.* four of four from the pinrep default root with sha match, STALE_CROSS_ROOT_EDGES=0, STALE_PROVER_CONE_OBJECTS=0, UNKNOWN_IMPORT_METADATA=0, G39_CHANGED_NOT_FROM_G39_OR_OWN=0 (all 20 loaded from the G39 root; 19 also have older copies in the G32, fee-w16 or old port roots, which the path order shadows), S_NOT_FROM_OWN=0, G39_DEPENDENT_FROM_OLDER_ROOT=0. VERDICT=SINGLE_ENVIRONMENT_G39_OK.

## Receipts (BUILD_USER@BUILD_HOST, `lane_run.py` revision 7 11a6a063781d, format pin3, MemoryHigh 6G, MemoryMax 8G, swap 0, -M7000, disk floor 66 GiB; revision cp-g39-d529d2c3b72)

| Target | Exit | Wall (s) | Peak RSS (KiB) | Swap |
|---|---:|---:|---:|---:|
| 13 modules of S, five parallel at most (per-module rows in `CPG39-LEDGER.tsv`) | 0 | sum 115, max 40.44 (CpTraceBlocks) | max 6,727,500 | 0 |
| axiom audit, 29 declarations (`lane_run.py audit`) | 1 (see below) | 2.96 | 6,552,812 | 0 |
| `lane_run.py seal`, 13 objects | 0 | n/a | n/a | n/a |
| `docs/completeness/completeness_rows.py check` | 0 | local | n/a | n/a |
| `tools/relmap/relmap.py --check` | 0 | local | n/a | n/a |

Seal: `objects/SHA256SUMS` sha256 2b3e15bde803fc46ecd10b676519ced8ebd51c0cfb90a3e41286f1556cffb480. Host free disk after the run: 89 GiB. No job was killed and none was rerun.

Audit: the runner exits 1 because its allowlist is only propext, Classical.choice and Quot.sound, and the translated Rust externals (for example `core.num.U16.count_ones`, `alloc.vec.Vec.dedup`) are not on it; this is the same list the CPPORT audit recorded as 52 non-standard translated externals. `AXIOMS.json` has 29 of 29 declarations; no declaration has sorryAx, ofReduceBool or trustCompiler; the axiom set of every declaration equals the one in the CPPORT audit. The externals are assumed translated-library behaviour, not proved here.

## What this does and does not show

Shown: the 13 stale port modules compile against the G39 objects with the sources unchanged, and the single-version environment holds with the G39 chain loaded. Not shown: that the third-tree alignment holds on the zero-padded leaves (see above); that any theorem about the real prover's tree has been connected to `foldedPadded`; nothing about the 82 port modules outside S beyond the CPPORT receipts.

Reproduce: `python3 tools/cpport/g39_affected.py <module-name-list>`, then `tools/cpport/wave_build.py` with `--paths-file tools/cpport/cpg39_paths.txt`, then `tools/cpport/cpg39_env_check.py`.
