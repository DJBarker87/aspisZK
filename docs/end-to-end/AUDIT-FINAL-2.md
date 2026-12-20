# Independent Final Re-Audit: End-to-End Soundness (`e2e-sound` at `2f28b26bb16`)

- **Audit branch**: `e2e-reaudit` (branched from `e2e-sound`, commit `2f28b26bb163a42a95786029ed504092e3c32640`)
- **Comparison baseline**: pre-repair commit `6635ac3c7ef0f395672b46125d4f1078d9ccead7` (`AUDIT-FINAL.md`)
- **Pinned release baseline**: frozen HVZK `main` line commit `1b85fbcc3012a1ca8d856d671a4f215c82cd5d79` (`10,335` replayed base modules)
- **Owner scope (13 December 2026)**: F1 funds custody and UTXO conservation together with F2 knowledge soundness and redirect resistance, native SOL vaults only, targeting `1b85fbcc301` (duplicate-salt / Faerie Gold issue in scope: fake payments possible, no theft). F3 privacy and SPL token vault exhaustiveness are outside scope for this theorem.
- **Targets audited**:
  1. `AspisE2E.TheoremA.theoremA5` (`proofs/end-to-end/E2ETheoremA5.lean:131-328`)
  2. `AspisE2E.TheoremB6.theoremB6_unified` (`proofs/end-to-end/E2ETheoremB6.lean:206-785`)
  3. `AspisE2E.TheoremB6.theoremB6_inMemory` (`proofs/end-to-end/E2ETheoremB6.lean:791-876`)
  4. Conditional non-vacuity modules: `AspisE2E.TheoremA5ConditionalNonVacuity.nonvacuity_theoremA5_conditional` (`proofs/end-to-end/E2ETheoremA5ConditionalNonVacuity.lean:1108-1370`) and `AspisE2E.TheoremB6ConditionalNonVacuity.nonvacuity_theoremB6_conditional` (`proofs/end-to-end/E2ETheoremB6ConditionalNonVacuity.lean:561-1091`)
  5. Sharp-bound and event-comparison modules: `E2EHarvestExactSound.lean`, `E2ETheoremB6WalletBound.lean`, `E2ETheoremB6Release.lean`, `E2EExtractionEventProbe.lean`, plus V6–V9 witnesses and the `1b85fbcc301` translation recipe (`build/proofs/emission/`)
- **Independent probe module**: `proofs/end-to-end/audit/AuditFinal2Indep.lean` (SHA-256 `a92d3f712cd58f22618ea5be2ccf517e6ae94b8e782e52aeecad1f50791bdd69`; `.olean` SHA-256 `de90709988633e98df93c01faf4c503cbe2b2dbe9c3c723d274cec86f626a6a2`, `1,197,312 B`; imports zero prior audit files)
- **Probe compile receipt** (against the fresh clean-replay object directory and pinned `1b85fbcc301` objects only, `lean -j1 -M7000 -DElab.async=false`, cgroup `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`): exit status `0`, `0` errors, `0` warnings, wall time `10.00 s`, peak RSS `7,017,408 KiB` (`6.69 GiB`), swaps `0`.

---

## Executive Verdict and Findings Summary

**Verdict: RELEASE-READY** (for the native-SOL F1+F2 soundness scope pinned to `1b85fbcc301`, subject to the named cryptographic assumptions, the adopted runtime and toolchain rows, the single explicit non-adopted premise `HonestProverAllocSucceeds` on `theoremB6_*`, and the out-of-scope disclosures in §(e)).

All three blocking findings from `AUDIT-FINAL.md` (`F-1`, `F-2`, `F-3`) have been repaired and independently verified without reusing any build artifact or report from the repair job. First (`F-1`), a fresh clean replay from an empty object directory against the pinned `1b85fbcc301` objects only (`9,569` base `.olean` files verified byte-identical to `OBJECTS.sha256`, zero stacked `LEAN_PATH` directories, `-j1`, capped scopes) compiled `1,133 / 1,133` dirty modules with `0` failures and `0` swaps (peak RSS `7,079,432 KiB` / `6.75 GiB`), including all three headline theorems, both conditional non-vacuity modules, `E2ETheoremB6Release`, `E2EExtractionEventProbe`, and all V6–V9 witnesses; every key `.olean` digest matches deterministically byte-for-byte. Second (`F-3`), the appended 8th conclusion conjuncts on `theoremA5` and `theoremB6_*` bound the structurally identical LHS event, domain, adversary, and budget (`AuditFinal2Indep`: `lhs5_eq_lhs8=true`, `lhs4_eq_lhs8=true`), reuse the pre-existing `exactSoundCost` (`E2EHarvestExactSound.lean`, unchanged since 13 December 2026) and `walletTotalError7_linear_bound` (`AspisRRPageOut3ContractShape.lean`, unchanged since `1b85fbcc301`), trace `9063 / (10000 * 2^105)` to the Circle STARK 22-query combinatorial soundness ratio `C(9557, 22) / C(262144, 22)`, and achieve **`104.141939` bits** on `theoremA5` and **`103.102108` bits** on `theoremB6_*` at `Q = b.work = 2^64, k = NU = 2^20` (clearing the 100-bit target by more than `3.10` bits with the honest union bound retained). Third (`F-2`), running `export-hvzk.sh`, `run_all.sh` (`ASPIS_TOOL_HASHES=record`), and `verify-hvzk.py` from a fresh archive export of `1b85fbcc301` completed with `exit=0` (`883.86 s`, peak RSS `2.71 GiB`, `0` swaps) and confirmed `ALL 18 INPUTS BYTE-IDENTICAL (14 generated, 2 shared, 2 hand-authored)`; both hand-authored `WrapD` bridge files contain `0` Lean axioms and are labelled explicitly. One non-blocking ledger precision note (`F-6`) is recorded for two 4th-decimal rounding typos on secondary sub-table rows in `SOUND-LEDGER.md`.

| ID | Status | Disposition of `AUDIT-FINAL.md` / New Finding | Primary location(s) |
|---|---|---|---|
| **F-1** | **NOT AN ISSUE** | **Repaired and independently verified.** Clean coherent replay from an empty object directory against pinned `1b85fbcc301` objects only passed `1,133 / 1,133` dirty modules (`10,702` total in-repo closure, `0` failures, `0` swaps, peak RSS `6.75 GiB`), including `E2ETheoremA5`, `E2ETheoremB6`, `E2ETheoremA5ConditionalNonVacuity`, `E2ETheoremB6ConditionalNonVacuity`, `E2ETheoremB6Release`, `E2EExtractionEventProbe`, and all V6–V9 witnesses. `nonvacuity_theoremB6_conditional`'s statement is byte-identical to `6635ac3c7ef`; `nonvacuity_theoremA5_conditional` changed only the projection index `.2.2.2.2.2.2.1` for the appended 8th conjunct. | `proofs/end-to-end/E2ETheoremA4WitnessV6.lean:870-900`, `proofs/end-to-end/E2ETheoremA5ConditionalNonVacuity.lean:1108-1370`, `proofs/end-to-end/E2ETheoremB6ConditionalNonVacuity.lean:561-1091`, `proofs/end-to-end/E2EConditionalDriverSupport.lean:1-794`, `proofs/end-to-end/E2EConditionalSevenRound.lean:1-787` |
| **F-2** | **NOT AN ISSUE** | **Repaired and independently verified.** Fresh `export-hvzk.sh` export of `1b85fbcc301` re-run through `run_all.sh` (`ASPIS_TOOL_HASHES=record`) and `verify-hvzk.py` exited `0` (`883.86 s`, peak RSS `2,839,672 KiB`, `0` swaps) and confirmed `18 / 18` inputs byte-identical (`14` generated, `2` shared, `2` hand-authored). Branch Rust, `verifier.json`, and extracted `.lean` files have `0` lines of diff against `1b85fbcc301`. Both hand-authored bridge files (`WrapD/{TypesExternal,FunsExternal}.lean`) declare `0` Lean axioms (verified by inspection and programmatically in `Lean.Environment`) and are honestly labelled in `build/proofs/emission/README.md:12-14`, `page-wrapper/README.md:7`, and `verify-hvzk.py:36-42`. | `build/proofs/emission/export-hvzk.sh:1-7`, `build/proofs/emission/run_all.sh:1-37`, `build/proofs/emission/verify-hvzk.py:1-42`, `build/proofs/emission/HVZK-SHA256SUMS:1-18`, `build/proofs/emission/page-wrapper/emit.sh:40-59`, `proofs/extracted/page-wrapper/WrapD/{TypesExternal,FunsExternal}.lean` |
| **F-3** | **NOT AN ISSUE** | **Repaired and independently verified.** Appended 8th conjuncts on `theoremA5`, `theoremB6_unified`, and `theoremB6_inMemory` bound the exact same LHS event, domain, adversary, and budget (`AuditFinal2Indep`: `lhs5_eq_lhs8=true`, `lhs4_eq_lhs8=true`). `exactSoundCost` (`E2EHarvestExactSound.lean:26-32`, untouched since 13 Dec 2026) and `theftSha6` (`E2ETheoremB6WalletBound.lean:1080-1088`) trace directly to proved Circle STARK and wallet-bound theorems. Exact rational arithmetic and Lean bit certificates confirm **`104.141939` bits** on `theoremA5` and **`103.102108` bits** on `theoremB6_*` (`103.309948` bits under `t + Q_hkdf = 2^64`). Non-SHA oracle counts (`Q_P_adv`, `Q_P_hon`, `QA`, `t`, `Q_hkdf`) remain reader-chosen numeric arguments (extractor/Pool Poseidon2 search allowances are proved and added inside Lean). | `proofs/end-to-end/E2ETheoremA5.lean:243-246,310-327`, `proofs/end-to-end/E2ETheoremB6.lean:197-201,536-537,728-784`, `proofs/end-to-end/E2EHarvestExactSound.lean:26-62`, `proofs/end-to-end/E2ETheoremB6WalletBound.lean:1080-1088,1408-1456`, `proofs/end-to-end/E2ETheoremB6Release.lean:17-78`, `proofs/end-to-end/E2EExtractionEventProbe.lean:31-110` |
| **F-4** | **PLAUSIBLE** | **Inherited conditional-witness fidelity notes remain unchanged (non-headline).** `E2EValidWithdrawalExecutes.lean`, `E2EConditionalV2Registry.lean`, `E2EConditionalForgery.lean`, `E2EConditionalForgeryProof.lean`, and `E2EAdoptedRows20261219.lean` had `0` edits in `6635ac3c7ef..2f28b26bb16`. The non-headline fidelity notes from `AUDIT-B13` / `AUDIT-B14` (`B13-2`, `B13-3`, `B13-4`, and `SourceStartClean.hInitInsts`) still stand and do not affect `theoremA5`, `theoremB6_unified`, or `theoremB6_inMemory`. | `proofs/end-to-end/E2EValidWithdrawalExecutes.lean:725-765,1148-1204`, `proofs/end-to-end/E2EConditionalV2Registry.lean:388-460`, `proofs/end-to-end/E2EAdoptedRows20261219.lean:550` |
| **F-5** | **NOT AN ISSUE** | **Axioms, transitive closure, and premises verified clean.** `#print axioms` and `Lean.collectAxioms` give `89` axioms on `theoremA5` and `nonvacuity_theoremA5_conditional`, and `114` axioms on `theoremB6_unified`, `theoremB6_inMemory`, and `nonvacuity_theoremB6_conditional` (strictly `3` Lean core + frozen `1b85fbcc301` Aeneas externals; `0` forbidden, `0` unexpected module). `theoremA5` has `0` unadopted premises; `theoremB6_*` have `0` unadopted-hidden premises and exactly one explicit named non-adopted premise (`HonestProverAllocSucceeds`, exact discrete sizes `816 B`–`16 MiB`). | `proofs/end-to-end/E2ETheoremA5.lean:131-328`, `proofs/end-to-end/E2ETheoremB6.lean:206-876`, `proofs/end-to-end/audit/AuditFinal2Indep.lean:125-295` |
| **F-6** | **CONFIRMED** | **Minor documentation rounding typos in two secondary sub-table rows of `SOUND-LEDGER.md` (non-blocking).** Exact rational arithmetic confirms both headline figures (`104.141939` bits and `103.102108` bits) to all six decimal places, but two secondary rows in `SOUND-LEDGER.md` §27.1 differ at the 4th decimal place: line `3202` lists `theftSha6 b` as `2^-41.129612` (`105.129612` bits) whereas the exact value is `2^-41.129608` (`105.129608` bits), and line `3206` lists the `t + Q_hkdf = 2^64` variant as `2^-39.309545` (`103.309545` bits) whereas the exact value is `2^-39.309948` (`103.309948` bits). Neither affects any Lean theorem or headline claim. | `docs/end-to-end/SOUND-LEDGER.md:3202,3206` |

---

## (a) Independent Clean Coherent Replay (`F-1`)

### 1. Environment, Pinned Roots, and Preflight Integrity (Zero Reused Repair Objects)

The clean replay ran independently on the dedicated Linux x86_64 build host (`Lean 4.36.0-rc2`, commit `b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a`, binary SHA-256 `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00`) from a newly created **empty** object directory (`OFFLOADS/e2e-reaudit-20261219/replay/objects`). Nothing from the repair job's object directory or any prior `e2e-*` directory was placed on `LEAN_PATH`.

Exact ordered `LEAN_PATH` roots (`11` directories, strictly single-pin `1b85fbcc301`):

1. `OFFLOADS/e2e-reaudit-20261219/replay/objects` (verified empty before launch; receives newly compiled dirty/overlay `.olean`s)
2. `OFFLOADS/mainreplay-20261210/stage/objects` (verified `10,335/10,335` clean replay of `1b85fbcc301`; `STAGED.sha256` SHA-256 `9d56fa68d2f56301983580e75b5639bd1dbc19c8b9e63ae92fc9998842e234ff`, `OBJECTS.sha256` SHA-256 `6d72200855c30a2e7876c3527269c5f7186972706f6483d7cf31399cc2c35957`, `MODULES.tsv` SHA-256 `174890d76afcbccd3b80561c1a0b82f5d989f7c742e62e3af26cfd6807ce7666`)
3. `OFFLOADS/base-20261125/work2/aeneas-direct` (Aeneas Lean library at `0d21a9ec7bbbb110110cacc14464a47fd71c8705` + `build/base/aeneas-discriminant.diff`)
4. The `8` pinned Lake package object directories under `OFFLOADS/base-20261125/work2/aeneas/backends/lean/.lake/packages/<pkg>/.lake/build/lib/lean` (`LeanSearchClient`, `Qq`, `aesop`, `batteries`, `importGraph`, `mathlib`, `plausible`, `proofwidgets`; exact revisions in `build/base/PINS.tsv`)

Preflight checks verified before launching compilation:
- **Source revision**: `2f28b26bb163a42a95786029ed504092e3c32640` (`e2e-sound` / `e2e-reaudit`).
- **Base object verification**: every one of the `9,569` unchanged `1b85fbcc301` base modules in the transitive closure had its source SHA-256 matched byte-identically against `STAGED.sha256` and its on-disk `.olean` SHA-256 verified byte-identically against `OBJECTS.sha256` (`0` mismatches, `0` missing `.olean`s).
- **Dirty/overlay set**: `1,133` modules (`1,114` added since `1b85fbcc301`, `7` modified since `1b85fbcc301`, `12` transitively dirtied), verified acyclic and SHA-256-matched after staging from the local git worktree:
  - *Modified (`7`)*: `AspisRRPageOut3Contract`, `AspisRRPageOut3Final7`, `E2ECampaignConservation`, `E2ELeafProvenanceInvariant`, `E2ENativeDebitsJoin`, `E2ENativeFaithfulJoin`, `E2ESplDebitsJoin`.
  - *Transitively dirtied (`12`)*: `AspisRRPageOut3ContractShape`, `AspisRRPageOut3Final7Num`, `E2EExtractionCampaign`, `E2EExtractionRestated`, `E2EF16BoundCorollary`, `E2EF16NonVacuityAudit`, `E2ENativeExhaustedJoin`, `E2ENativeMultiIxSolvency`, `E2ENativeWithdrawNonVacuity`, `E2EPoolLedgerRefinement`, `E2ERuntimeFaithfulVaultEffect`, `E2ETerminalRootAcceptance`.
- **Execution policy**: each dirty module compiled singly with `lean --root=<replay>/src -j1 -M7000 -DElab.async=false` inside `systemd-run --user --scope --quiet -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 -p TasksMax=256`, with host-wide concurrency capped at `≤ 2` Lean processes.

### 2. Clean Replay Receipts

Overall clean replay (`receipts.tsv` SHA-256 `bdde19aefb0d91dd85e998bb1f3be354efe67fa3308ceffcd4bdc896ee77e217`):
- **Result**: **`1,133 / 1,133` PASS (`exit=0`)**, `0` failures, `0` swaps.
- **Resources**: summed per-module wall time `4,424.44 s` (elapsed wall `3,619.54 s`), peak single-module RSS **`7,079,432 KiB` (`6.75 GiB`, `E2ETheoremA5ConditionalNonVacuity`)**, max single-module wall `162.90 s` (`E2EPortHM1Funs`), total new `.olean` bytes `822,519,848 B` (`784.42 MiB`).

| Target module | Total in-repo closure | Pinned `1b85fbcc301` base | Dirty/overlay compiled | Status | Sum wall (s) | Peak RSS (KiB) | Swaps | New `.olean` (MiB) |
|---|---:|---:|---:|---|---:|---:|---:|---:|
| **`E2ETheoremA5`** (`theoremA5`) | `6,161` | `5,539` | `622 / 622` | **PASS (`exit=0`)** | `2,432.21` | `6,060,840` (`E2EPortHL5Accts`) | `0` | `535.43` |
| **`E2ETheoremB6`** (`theoremB6_unified`, `theoremB6_inMemory`) | `10,638` | `9,539` | `1,099 / 1,099` | **PASS (`exit=0`)** | `4,200.75` | `7,062,528` (`E2ETheoremB6AbortCapped`) | `0` | `721.90` |
| **`E2ETheoremA5ConditionalNonVacuity`** | `10,681` | `9,563` | `1,118 / 1,118` | **PASS (`exit=0`)** | `4,320.94` | `7,079,432` (`E2ETheoremA5ConditionalNonVacuity`) | `0` | `758.93` |
| **`E2ETheoremB6ConditionalNonVacuity`** | `10,693` | `9,569` | `1,124 / 1,124` | **PASS (`exit=0`)** | `4,373.91` | `7,079,432` (`E2ETheoremA5ConditionalNonVacuity`) | `0` | `772.79` |
| `E2ETheoremB6Release` | `10,639` | `9,539` | `1,100 / 1,100` | **PASS (`exit=0`)** | `4,204.39` | `7,062,528` (`E2ETheoremB6AbortCapped`) | `0` | `722.23` |
| `E2EExtractionEventProbe` | `10,639` | `9,539` | `1,100 / 1,100` | **PASS (`exit=0`)** | `4,204.51` | `7,062,528` (`E2ETheoremB6AbortCapped`) | `0` | `722.22` |
| `E2ETheoremA4WitnessV6` | `6,170` | `5,539` | `631 / 631` | **PASS (`exit=0`)** | `2,467.24` | `6,060,840` (`E2EPortHL5Accts`) | `0` | `542.21` |
| `E2ETheoremA5WitnessV7` / `V8` / `V9` | `10,647`–`10,649` | `9,539` | `1,108`–`1,110` | **PASS (`exit=0`)** | `4,245.75`–`4,259.55` | `7,062,528` | `0` | `733.24`–`738.92` |
| `E2ETheoremB6WitnessV6` / `V7` / `V8` / `V9` | `10,652`–`10,658` | `9,545` | `1,107`–`1,113` | **PASS (`exit=0`)** | `4,243.99`–`4,283.94` | `7,062,528` | `0` | `732.74`–`746.30` |
| **`AuditFinal2Indep`** (independent probes on clean objects) | `10,696` | `9,569` | `1,127 / 1,127` | **PASS (`exit=0`)** | `10.00` (self) | `7,017,408` | `0` | `1.14` (self) |

Key individual module receipts from the independent clean replay (every `.olean` digest matches the deterministic clean build byte-for-byte):

| Module | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Source SHA-256 (12) | Clean `.olean` SHA-256 (12) |
|---|---:|---:|---:|---:|---|---|
| `E2EHarvestExactSound` | `0` | `2.71` | `5,100,092` | `0` | `9f86cdaa1edc` | `639f09e0b5b5` |
| `E2EAdoptedRows20261219` | `0` | `4.60` | `5,750,940` | `0` | `2451bc474f9f` | `a67d655ab982` |
| `E2ETheoremA5` | `0` | `3.53` | `5,702,668` | `0` | `f71476ae5bcf` | `24a7abe3e8fa` |
| `E2EExactAllocStage8` | `0` | `37.50` | `6,602,108` | `0` | `61ecc7f80230` | `49898fdb0ed0` |
| `E2ETheoremB6AbortCapped` | `0` | `12.69` | `7,062,528` | `0` | `c1c5fb0e16b5` | `26b152bcf8f0` |
| `E2ETheoremB6WalletBound` | `0` | `16.33` | `7,053,388` | `0` | `a93f9aba74e2` | `d41e1ac27ea0` |
| `E2ETheoremB6` | `0` | `8.30` | `6,980,056` | `0` | `27d321716521` | `145c04324dd8` |
| `E2ETheoremB6Release` | `0` | `3.64` | `6,933,696` | `0` | `e64b38b08091` | `c40b824d83a8` |
| `E2EExtractionEventProbe` | `0` | `3.76` | `6,931,864` | `0` | `c12f069fc36b` | `3bc8e34e9a87` |
| `E2ETheoremA4WitnessV6` | `0` | `5.11` | `5,742,512` | `0` | `1ea844ab02a5` | `8277946421d0` |
| `E2ETheoremA5WitnessV7` | `0` | `4.46` | `6,950,856` | `0` | `a698659a5ccf` | `6ef859064893` |
| `E2ETheoremB6WitnessV7` | `0` | `8.11` | `7,004,256` | `0` | `0b97a3ee0a89` | `8269ae9a7aa3` |
| `E2EConditionalDriverSupport` | `0` | `8.68` | `7,010,852` | `0` | `a253290ec24f` | `9ce240d39421` |
| `E2EConditionalSevenRound` | `0` | `14.99` | `7,072,848` | `0` | `d85114a2716a` | `2c2d453042ec` |
| `E2ETheoremA5ConditionalNonVacuity` | `0` | `16.76` | `7,079,432` | `0` | `e48ff65f19dc` | `8a12d69abd74` |
| `E2ETheoremB6ConditionalNonVacuity` | `0` | `8.22` | `7,034,828` | `0` | `e9a277617da4` | `48ea0b9554bb` |
| `AuditFinal2Indep` | `0` | `10.00` | `7,017,408` | `0` | `a92d3f712cd5` | `de9070998863` |

---

## (b) Unrounded Sharp Bounds, Constant Provenance, and Event Comparison (`F-3`)

### 1. Before / After Statements (`6635ac3c7ef` → `2f28b26bb16`)

Diff inspection (`git diff 6635ac3c7ef..2f28b26bb16` on `E2ETheoremA5.lean`, `E2ETheoremB6.lean`, `E2ETheoremB6AbortCapped.lean`, and `E2ETheoremB6WalletBound.lean`) together with programmatic `Lean.Expr` structural equality checks in `AuditFinal2Indep.lean:257-285` establish that **no premise, quantifier, carrier, domain, adversary class, failure event, or budget changed** on any of the three headline theorems:

1. **`AspisE2E.TheoremA.theoremA5`** (`proofs/end-to-end/E2ETheoremA5.lean:131-328`):
   - *Before (`6635ac3c7ef`)*: `TheoremA5Statement` concluded `7` conjuncts (nullifier `Nodup`, native vault shape/rent, verifier program-ID binding, the rounded bound `((Q + k) / 2^100) + kappa (Q + k * 1111) + epsP2Coll Q_P_tot`, the rounded bound `((Q + k) / 2^100) + epsP2Coll Q_P_tot`, tracked `PathLedger`, and universal `PathLedger`).
   - *After (`2f28b26bb16`)*: retains all `7` prior conclusions verbatim and appends an 8th conjunct on the exact same LHS (`lhs5_eq_lhs8 = true`):
     ```lean
     campaignMass (domV D d adv k) g
       (TheoremA3Bad D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
         pool token system (cellBytes1 ∘ dc) cellLamports fullTs campTxs natives) ≤
       exactSoundCost Q k + epsP2Coll Q_P_tot
     ```
2. **`AspisE2E.TheoremB6.theoremB6_unified` and `theoremB6_inMemory`** (`proofs/end-to-end/E2ETheoremB6.lean:197-201,536-537,728-876`):
   - *Before (`6635ac3c7ef`)*: both theorems concluded `7` conjuncts, bounding `badMass5` (the `unifiedSeedMass b.calls Phi_real lawSeed` probability of `unifiedBad5`) by `b5ExactBound` (conjunct 4) and `b5D4Bound` (conjunct 5).
   - *After (`2f28b26bb16`)*: retains all `7` prior conclusions verbatim and appends an 8th conjunct on the exact same LHS (`lhs4_eq_lhs8 = true`):
     ```lean
     badMass5 ≤ b6SharpBound NU Q_P_f1 QA Q_P_theft t Q_hkdf (seen s0).card b
     ```
     (`theoremB6_inMemory` is an `abbrev` instantiating `theoremB6_unified` with `inMemoryPairKeyStore` and `[]`, inheriting the identical 8th conjunct with `(seen s0).card = 0`).

### 2. Provenance of `exactSoundCost` and the `9063 / (10000 * 2^105)` STARK Constant

- **Not newly introduced or weakened**: `proofs/end-to-end/E2EHarvestExactSound.lean` was introduced in the initial unification commit `cfafeaabb30` (13 December 2026) and has `0` lines of diff in `cfafeaabb30..2f28b26bb16`.
- **Actual theorem for `BadExtractV`**: `AspisE2E.CostK.rust_exact_sound` (`E2EHarvestExactSound.lean:34-62`, `19` axioms: `3` Lean core + `4` `AspisShared` + `12` `AspisX1`) proves `AspisBlitzRustFinal.rustCampaignMass D d adv k g ≤ exactSoundCost Q k`, which equals `campaignMass (domV D d adv k) g (BadExtractV D d adv k)` by `campaignMass_eq_rustCampaignMass`.
- **Exact definition** (`E2EHarvestExactSound.lean:26-32`):
  ```lean
  exactSoundCost Q k =
    6 * (Q + (k + 1) * 1111)^2 / 2^256 + kappa (Q + (k + 1) * 1111) +
    Q * (9063 / (10000 * 2^105)) + k * ((151 / 1000) / 2^100) + k / 2^126 +
    Q * (9063 / (10000 * 2^105)) + k * ((151 / 1000) / 2^100) + kappa (Q + k * 1111)
  ```
- **Trace to the frozen Circle STARK verifier soundness bound**:
  1. `AspisBlitzRustClean.rust_campaign_soundness_split_filter3_clean` (`proofs/soundness/rust-verifier/src/AspisBlitzRustCleanFinal.lean:26-40`) bounds the Rust verifier campaign mass by the model verifier's `AspisRR.RoundKSC2.nodeCampaignWin` plus one copy of `Q * capMax + k * verifierCharge40 + kappa (Q + k * 1111)`.
  2. `AspisRR.RoundKSC5.campaign_count_final` (`proofs/soundness/verifier-and-pool/refine/AspisRRKSC5Final.lean:39-46`) bounds `nodeCampaignWin` by `6 * (Q + (k + 1) * 1111)^2 / 2^256 + kappa (Q + (k + 1) * 1111) + Q * capMax + k * verifierCharge40 + k / 2^126`.
  3. `AspisPerStep.RowStarts.capMax` (`proofs/foundations/relayer-updates/AspisRowStarts.lean:73-76`) is the maximum per-query error over all challenge-sampler classes of the Circle STARK verifier. `AspisNumeric.capMax_eq` (`proofs/foundations/core/AspisNumeric.lean:74-90`) proves `capMax = UnifiedQueryDensity.queryCap`, which is defined in `proofs/foundations/core/R1UnifiedQueryDensity.lean:32` as the exact 22-query combinatorial soundness ratio `C(9557, 22) / C(262144, 22)` (over evaluation domain size `2^18 = 262,144` with at most `9,557` bad positions). Using `R0C.SlackBits.bad_query_count` (`proofs/foundations/core/R0C/SlackBits.lean:12-14`) and `R0C.SlackObstruction.query_count` (`proofs/foundations/core/R0C/SlackObstruction.lean:23-25`), `AspisNumeric.queryCap_eq` (`AspisNumeric.lean:36-41`) computes the exact rational fraction and `AspisNumeric.capMax_le_tight` (`AspisNumeric.lean:92-93`) proves `capMax ≤ 9063 / (10000 * 2^105)` (matched from below by `capMax_ge` at `9061 / (10000 * 2^105)`). Likewise `AspisNumeric.verifierCharge40_le` (`AspisNumeric.lean:159-160`, from `verifierCharge40_le_tight` at `:153-157`) proves `verifierCharge40 ≤ 151 / (1000 * 2^100)`.
  4. Summing the two `Q * capMax` terms yields the total per-query coefficient `2 * 9063 / (10000 * 2^105) = 1.8126 / 2^105 = 0.05664375 / 2^100`. Machine-checked in `AuditFinal2Indep.probe3_capMax_stark_provenance`.

### 3. Provenance of `theftSha6` Coefficients

`theftSha6 b` (`proofs/end-to-end/E2ETheoremB6WalletBound.lean:1080-1083`) is defined as:
```lean
(b.work + b.submissions + b.calls : ℚ) / 2^100 - walletMarginB5 b +
  (1 / 10^5) * (((b.work + 1526 * b.calls : Nat) : ℚ) + b.submissions + b.calls) / 2^100
```
Its exact coefficients `(28565 * b.work + 301868 * b.submissions + 965383 * b.calls) / (10^6 * 2^100)` (`E2ETheoremB6Release.wallet_coefficients`) trace directly to two pre-existing proved theorems:
1. **`AspisRRPageOut3ContractShape.walletTotalError7_linear_bound`** (`proofs/redirect-resistance/page-function/AspisRRPageOut3ContractShape.lean:365-404`, unchanged since `1b85fbcc301`): sums `14` proved term-by-term linear bounds (`Klevel_linear_bound`, `term2RootMulti_linear_bound`, `B4Prime_linear_bound`, `term4B3w_linear_bound`, `term5SwapMulti_linear_bound`, `term6Eps0_linear_bound`, `seven_calls_capMax_linear_bound`, `walletRareEventBound_linear_bound`, `const_and_calls190_linear_bound`, `calls_KpolePageOut_linear_bound`, `pageKeyHopBoundPageOut_linear_bound`, `pageStoreFreshBound_linear_bound`, `pageNonZeroExtra_linear_bound`, `pfMass_summand_linear_bound`) to prove:
   `walletTotalError7 b m initLen seenCard ≤ (28555 * b.work + 301858 * b.submissions + 950113 * b.calls) / (10^6 * 2^100)`
   (equivalently `(b.work + b.submissions + b.calls) / 2^100 - walletMarginB5 b`, where `walletMarginB5` in `E2ETheoremB5Theft.lean:88-91` has complementary coefficients `971445`, `698142`, `49887` over `10^6 * 2^100`).
2. **`observe_escape_bound_sigmaD`** (`proofs/end-to-end/f2-restate/F2MorningObserveEscapeBound.lean:195-281`): bounds oracle-domain escape by `(1 / 10^5) * ((b.work + 1526 * b.calls) + b.submissions + b.calls) / 2^100 = (10 * b.work + 10 * b.submissions + 15270 * b.calls) / (10^6 * 2^100)`.
3. Adding the two proved bounds produces `28555 + 10 = 28565`, `301858 + 10 = 301868`, and `950113 + 15270 = 965383` over `10^6 * 2^100`. Machine-checked in `AuditFinal2Indep.probe3_theftSha6_provenance`.

### 4. Independent Exact Rational Recomputation (`Q = b.work = 2^64, k = NU = 2^20`)

Recomputed independently with Python `fractions.Fraction` and `decimal.Decimal` (`prec = 50`) and machine-checked in Lean (`E2ETheoremB6Release.{a5_release, b6_release}` and `AuditFinal2Indep.{probe3_a5_exceeds_104_14_bits, probe3_b6_exceeds_103_10_bits, probe3_b6_alt_hkdf_exceeds_103_30_bits}`) at `Q = b.work = 2^64`, `k = b.calls = b.submissions = 2^20`, `nPre = nCamp = 2^19`, `NU = 2^20`, `nNotes = 2^20`, `QA = Q_P_adv = t = Q_hkdf = 2^64`, and `Q_P_hon = 2^30`:

| Bound / Component | Exact value (decimal) | Binary exponent | Bits (`log2(work / bound)`) | Lean check |
|---|---:|---:|---:|---|
| `theoremA5` legacy rounded `(Q + k)/2^100 + epsP2Coll` | `1.455191522837 × 10^-11` | `2^-36.000000` | `100 - 8.20 × 10^-14` (`> Q/2^100`) | `a5_release` |
| **`theoremA5` sharp `exactSoundCost + epsP2Coll`** | **`8.242750482171 × 10^-13`** | **`2^-40.141939`** | **`104.141939`** (`> 104.14`) | `a5_release`, `probe3_a5_exceeds_104_14_bits` |
| `theoremB6_*` F1 `exactSoundCost (b.work + 28424750·k) k` | `8.242763800477 × 10^-13` | `2^-40.141937` | `104.141937` | — |
| `theoremB6_*` F1 `epsP2Coll (Q_P_f1)` | `1.128474582160 × 10^-36` | `2^-119.415037` | `183.415037` | — |
| `theoremB6_*` F2 `theftSha6 b` | `4.156754584993 × 10^-13` | `2^-41.129608` | `105.129608` *(note F-6)* | `probe3_theftSha6_provenance` |
| `theoremB6_*` F2 `epsB4 (NU, QA + 101k)` | `4.276423552103 × 10^-50` | `2^-164.000000` | `228.000000` | — |
| `theoremB6_*` F2 `epsP2Coll (Q_P_theft)` | `1.128474582178 × 10^-36` | `2^-119.415037` | `183.415037` | — |
| `theoremB6_*` F2 `epsHKDFKeyIndepSha256 (2^20, 2^64, 2^64)` | `4.547473508865 × 10^-13` | `2^-41.000000` | `105.000000` | — |
| `theoremB6_*` F2 `freshNzFailBound (k, 0)` | `4.484155019020 × 10^-44` | `2^-144.000000` | `208.000000` | — |
| `theoremB6_*` F2 `freshNzFailBound (k, 2^80)` | `6.462348535571 × 10^-27` | `2^-87.000000` | `151.000000` | — |
| **`theoremB6_*` sharp `b6SharpBound` (`t = Q_hkdf = 2^64`, `seen ≤ 2^80`)** | **`1.694699189433 × 10^-12`** | **`2^-39.102108`** | **`103.102108`** (`> 103.10`) | `b6_release`, `probe3_b6_exceeds_103_10_bits` |
| *Alt: `b6SharpBound` (`t + Q_hkdf = 2^64`, `seen ≤ 2^80`)* | `1.467325513990 × 10^-12` | `2^-39.309948` | `103.309948` *(note F-6; `> 103.30`)* | `probe3_b6_alt_hkdf_exceeds_103_30_bits` |

### 5. Assessment of `E2EExtractionEventProbe.lean` (F1 vs F2 Events)

`proofs/end-to-end/E2EExtractionEventProbe.lean` proves three results at the shared extractor interface `extF D c`:
- `fresh_iff` (`:31-51`, `3` axioms): on a common journal `J` and coins `c`, `FreshFailureC` holds iff there is an accepted submission whose parsed statement `s` is outside both `deliveredBook` and `ownBook` and on which `nodeFails` holds.
- `rust_iff` (`:58-81`, `19` axioms): on the real campaign, `BadExtractV` holds iff some accepted run in `campaignRunsV` fails `extF D c` on the actual ghost log, with no freshness filter or delivered-book exclusion.
- `node_without_fresh` (`:86-110`, `3` axioms): separates `nodeFails` from `FreshFailureC` on an unparseable synthetic empty-statement journal, and explicitly notes (`:83-85`) that the verifier rejects empty statements so the record is not a reachable campaign.

Audit assessment: `E2EExtractionEventProbe`'s formal claim is accurate within its stated scope. To strengthen the journal-level separation beyond empty statements, `AuditFinal2Indep.probe4_delivered_parsed_statement_excluded_from_freshFailure` (`3` axioms) proves that even when `realSourceParser.parse pub.statement = some s` succeeds, placing `pub` in `deliveredBook` (as a delivered honest-wallet reply) excludes that submission from `FreshFailureC`. At the full campaign level, `TheoremA3Bad` and `poolTheftWin` are genuinely distinct: unaided forgery on a non-honest note triggers `TheoremA3Bad` without triggering `poolTheftWin`, whereas key-recovery or Poseidon2-collision theft of an honest note triggers `poolTheftWin` with valid witness extraction (`¬ BadExtractV` and `¬ TheoremA3Bad`), and F1 evaluates `BadExtractV` in the real world whereas F2 bounds `FreshFailureC` in the HVZK-simulated oracle table. Keeping the union bound is sound and yields `103.10` bits.

---

## (c) Independent `1b85fbcc301` Translation-Recipe Verification (`F-2`)

### 1. Fresh Export and End-to-End Regeneration Receipt

1. Locally ran `build/proofs/emission/export-hvzk.sh .` to produce `public-1b85fbcc301.tar` (SHA-256 `4e8bcb5761a5b1ebcf41ad6d5651586f9e96a69a33e15f35b06057b79f404339`) and verified `git get-tar-commit-id` = `1b85fbcc3012a1ca8d856d671a4f215c82cd5d79`.
2. Verified `git diff 1b85fbcc301 HEAD -- crates programs xtask build/proofs/emission/config proofs/extracted build/proofs/frozen-pin/pin/packages/client-quick/src/ProverAspis` has `0` lines (all 51 previously stale Rust files and `verifier.json` match `1b85fbcc301` verbatim).
3. Ran `run_all.sh` with `ASPIS_TOOL_HASHES=record` (and pinned translators `charon` `57aa2359bb3e...`, `charon-driver` `6a6552bce70d...`, `aeneas` `230ee9f0c490...`) on the dedicated Linux x86_64 build host inside a capped scope (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `TasksMax=256`):
   - **Exit status**: `0`
   - **Elapsed wall time**: `883.86 s` (`14:43.86`)
   - **Peak RSS**: `2,839,672 KiB` (`2.71 GiB`)
   - **Swaps**: `0`
   - **`verify-hvzk.py` output**: `ALL 18 INPUTS BYTE-IDENTICAL (14 generated, 2 shared, 2 hand-authored)`
   - **`comparison.tsv` SHA-256**: `9ac4acad93037582f21d72506400645c989f338ce46930e796a9eb9111fe1434`
   - **`WrapD` LLBC SHA-256**: `95d90797f5a1cb6645bcb15c9673b2b05a89c29d2c78c80b378b5d9c49f72f55` (`LLBC_HAS_ERRORS=False`)

| Package / Namespace | Files (`18` total) | Classification | Verified byte-identical? |
|---|---|---|---|
| `verifier` (`AspisX1`) | `Funs`, `Types`, `FunsExternal`, `TypesExternal` (`4`) | Generated by Charon + Aeneas | **YES (4/4)** |
| `pool` (`AspisX2`) | `Funs`, `Types`, `FunsExternal`, `TypesExternal` (`4`) | Generated by Charon + Aeneas | **YES (4/4)** |
| `client-quick` (`ProverAspis`) | `Funs`, `Types`, `FunsExternal`, `TypesExternal` (`4`) | Generated by Charon + Aeneas | **YES (4/4)** |
| `wrapper` (`WrapD`) | `Funs`, `Types` (`2`) | Generated by Charon + Aeneas | **YES (2/2)** |
| `shared` (`AspisShared`) | `FunsExternal`, `TypesExternal` (`2`) | Checked shared partition (`package.py`) | **YES (2/2)** |
| `wrapper` bridge (`WrapD`) | `FunsExternal`, `TypesExternal` (`2`) | Hand-authored zero-axiom bridge | **YES (2/2)** |

### 2. Inspection of the Two Hand-Authored `WrapD` Bridge Files

Direct source reading of `proofs/extracted/page-wrapper/WrapD/TypesExternal.lean` (`64` lines) and `proofs/extracted/page-wrapper/WrapD/FunsExternal.lean` (`278` lines), corroborated by a programmatic `Lean.Environment` scan in `AuditFinal2Indep.lean:155-163` (`WrapD bridge axiom declarations: 0`), confirms:
- `WrapD/TypesExternal.lean` contains strictly `12` `abbrev` re-exports mapping `WrapD` external types onto `ProverAspis` and `_root_.getrandom_1.error.Error` (`0` axioms).
- `WrapD/FunsExternal.lean` contains strictly structural enum/record converters (`WrapD.Bridge`), the Rust default `Digest32::digest_into` body (`toProverDigest`, matching `crates/aspis-core/src/digest.rs:13-15`), and `10` forwarding `def`s delegating to `ProverAspis` (`0` axioms).
- Both files are honestly labelled as hand-authored bridge modules (not Charon/Aeneas output) in `build/proofs/emission/README.md:12-14`, `build/proofs/emission/page-wrapper/README.md:7`, and `build/proofs/emission/verify-hvzk.py:16-20,36-42`.

---

## (d) `#print axioms`, Transitive Closure, and Premise Tables (`F-5`)

### 1. `#print axioms` and Per-Module Axiom Classification

Verified both via `#print axioms` and via `Lean.collectAxioms` + `env.getModuleIdxFor?` in `AuditFinal2Indep.lean` directly on the fresh clean-replay object directory:

| Target | Total axioms | Lean core | `AspisShared` | `AspisX1` | `AspisX2` | `ProverAspis` | `WrapD` | Forbidden / Unexpected |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `AspisE2E.TheoremA.theoremA5` | **`89`** | `3` | `6` | `27` | `53` | `0` | `0` | **`0`** |
| `AspisE2E.TheoremB6.theoremB6_unified` | **`114`** | `3` | `6` | `27` | `53` | `25` | `0` | **`0`** |
| `AspisE2E.TheoremB6.theoremB6_inMemory` | **`114`** | `3` | `6` | `27` | `53` | `25` | `0` | **`0`** |
| `nonvacuity_theoremA5_conditional` | **`89`** | `3` | `6` | `27` | `53` | `0` | `0` | **`0`** |
| `nonvacuity_theoremB6_conditional` | **`114`** | `3` | `6` | `27` | `53` | `25` | `0` | **`0`** |
| `AspisE2E.CostK.rust_exact_sound` | `19` | `3` | `4` | `12` | `0` | `0` | `0` | `0` |
| `ReleaseBounds.{wallet_coefficients, a5_release, b6_release}` | `3` each | `3` | `0` | `0` | `0` | `0` | `0` | `0` |
| `ExtractionEventProbe.{fresh_iff, node_without_fresh}` / `rust_iff` | `3` / `19` | `3` | `0` / `4` | `0` / `12` | `0` | `0` | `0` | `0` |

Transitive constant closure check (`AuditFinal2Indep.lean:206-254`):
- `theoremA5`: `15,366` constants, `0` forbidden hits (`ProverAllocAvailable`, `FwalletAllocAbort`, `rngCapAllocAbort`, `ValidWithdrawalExecutes`, `SameHashBytes`, `ClaimsBoxOK`, `Completeness*`), `HonestProverAllocSucceeds` absent from type and closure (`false`).
- `theoremB6_unified`: `30,459` constants, `0` forbidden hits, `HonestProverAllocSucceeds` present directly in theorem type (`true`), invokes `Fwallet` and `rngCapOf5` directly (`true`).
- `theoremB6_inMemory`: `30,484` constants, `0` forbidden hits, `HonestProverAllocSucceeds` present directly in theorem type (`true`), invokes `Fwallet` and `rngCapOf5` directly (`true`).

### 2. Premise Tables (`theoremA5` and `theoremB6_*`)

#### `AspisE2E.TheoremA.theoremA5` (`E2ETheoremA5.lean:131-328`)

| Premise / Binder | Category | Adoption Date / Verification Status |
|---|---|---|
| `{S}`, `dc`, `lc`, `D`, `d`, `cellBytes1`, `refBytes`, `select`, `step`, `nPre`, `nCamp`, `state`, `padding`, `Q`, `k`, `pool`, `token`, `system`, `master`, `masterBytes`, `cellLamports`, `deployState`, `runner`, `rootEnv`, `natives`, `Q_P_ext`, `g` | Parameter | Chosen by the reader (`runner` has `0` `Prop` fields). |
| `ContractAny`, `ContractReserve`, `borrow`, `deref` | Adopted row | `4 / 9–10 / 12 Nov 2026` (`[class-level]` trust-boundary / SDK delegations; no allocation-success claim). |
| `rows : DoubleSpendRowsE2E` (`36` fields) | Adopted row + Parameter + Experiment condition | `[per-text]`: `ownerRow` (8 Dec), `hLamportsCarried` (9 Dec), `bytesRow` totality (19 Nov). `[class-level]` (4/10/12 Nov): 22 SDK/CPI/write-boundary fields. Structural/parameter: `hPoolNeSys`, `hPoolNeTok`, 9 transition fields. |
| `StdBoxArrayFromVec8Preserve Lane12` (V1) | Adopted row | `19 Dec 2026` (`[per-text]`, value preservation only, no success claim). |
| `1 ≤ nCamp`, `1 ≤ k`, `(eval H driver).1.length ≤ Q`, verifier invocations `≤ k` | Experiment condition / Parameter | Adversary campaign length, SHA-256 query cap, and verifier invocation cap. |
| `AdoptedTxRows` | Adopted row + Experiment condition | `preprocess13` (4 Nov `[class-level]`); `FailedTransactionRow43`, `EntryOwner8`/`EntryData`/`EntryLamports`, `AllCallsSucceeded` (18 Nov), `AtomPoolOwnerWrite` (8 Dec), `ClusterRentMinAt`, `NestedPoolGateS` (9 Dec), `WriteOwnAccountBoundsRow`, `ZRowS`, `ZeroAssignAtomRow` (11 Dec), `RuntimeFaithfulPool33S` (8–13 Dec) (`[per-text]`); `TreeEndpoints` (structural). |
| `PreprocessFeePayerOwnerRow`, `SignedCopyCpiReadbackRow32`, `AgaveExecutesPoolEntrypointRow`, `OnReplies log (CpiReturnDataAttributionRow dc lc)` | Adopted row | `14 Dec 2026` (`[per-text]`; last two form the trusted toolchain boundary). |
| `SignedCopyOwnerAndAccountReadbackRow32` on committed Pool `AS8I` roots (V2) | Adopted row | `19 Dec 2026` (`[per-text]`; replaces `hInitBody`). |
| `∃ pre initTx rest, fullTs H = pre ++ initTx :: rest ∧ Nonempty (SourceStartClean pool master masterBytes initTx)`, `hNatRent`, `hNatInit` | Experiment condition | Deployment-history and native-SOL vault rent-exemption setup (`SourceStartClean` holds `0` V1/V2 fields). |
| `Bounded.CollisionBound ... NotePreimage.commit` + `campaignMass` SHA-256 ROM | Crypto | Poseidon2 CR (adopted 9–10 Dec 2026) and SHA-256 random-oracle model. |
| **Unadopted premises on `theoremA5`** | **Unadopted** | **`0`** |

#### Additional Premises on `theoremB6_unified` and `theoremB6_inMemory` (`E2ETheoremB6.lean:206-876`)

`theoremB6_unified` carries every F1/Pool premise above plus the rows below (`theoremB6_inMemory` instantiates `stStore`, `seen`, `availState`, `ioOk`, `ioNext`, `wc`, `s0`, and `hseen0` with `inMemoryPairKeyStore` and `[]`):

| Additional Premise / Binder (B6) | Category | Adoption Date / Verification Status |
|---|---|---|
| Carriers, schedules, drivers, budgets (`1 ≤ NU`, `1 ≤ nCamp`, `b.submissions = nPre + nCamp`, `b.work + 1526 * b.calls ≤ 2^100`, `b.submissions ≤ 2^100`, `1 ≤ b.calls ≤ 2^20`), `t`, `Q_hkdf`, `QA`, `Q_P_adv`, `Q_P_hon` | Parameter | Reader-chosen parameters, carriers, and budgets. |
| `contents_exact`, `hco`, `htz`, `hrange`, `sortTotal`, `sortAdopted`, `dedupTotal`, `dedupAdopted`, `zRow`, `revBits`, `row32`, `row64`, `hasref32` | Adopted row | `[per-text]`: `16 Nov`, `19 Nov`, `1 Dec`, `7 Dec 2026` (`OWNER-APPROVAL-LIST.md`; `contents_exact` preserves contents on any non-panicking return with no success claim). |
| **`hAlloc : HonestProverAllocSucceeds`** (V3 `reserve72`, V4 `Stage57ExactAllocRequirements`, V5 `Stage4AllocSuccess`, V6 `Stage8ExactAllocRequirements`) | **Explicit named premise (NOT adopted)** | **Owner 19 Dec 2026 (16 Dec rule stands: allocation-success rows are never adopted soundness rows).** Narrowed to the exact discrete call-site buffer sizes in `ProverAspis/Funs.lean`, from `816 B` up to `16,777,216 B` (`16 MiB` for `1,048,576 × 16 B` `QM31`). |
| `hnonempty`, `wc`, `hseen0`, `hok`, `hNotesCap`, `fullDrvFn` + `hFullDrvEq`, `hDomV`, `hA_avail`, `hdistinct`, `hreturned`, `hwt`, `het`, `hmu`, `hnu`, `hguards`, `hC` on `toOwnDriver6`, `hdom`, `hWithin`, `hKey`, `hRowKey`, `hViewIndep`, `hPlanOf`, `hSaltsOf` | Experiment condition | Schedule, store, interpolator, budget, domain, and view-independence preconditions (`wc`, `hseen0` discharged in `theoremB6_inMemory`; V7 `ProgReadsBounded 1587` constructively proved via `toOwnDriver6`). |
| `Bounded.CollisionBound ... nullifierPair`, `KDFRandomOracle`, `HKDFKeyIndependence`, `unifiedSeedMass` SHA-256 ROM | Crypto | Poseidon2 CR (9–10 Dec 2026), SHA-256 KDF ROM (10 Dec 2026), HKDF-SHA256 PRF key independence (13 Dec 2026), SHA-256 random-oracle model. |
| **Unadopted-hidden premises on `theoremB6_*`** | **Unadopted-hidden** | **`0`** (exactly **`1`** explicit non-adopted premise: `HonestProverAllocSucceeds`) |

---

## (e) Plain-Language Statement of What Is Proved

Aspis is a shielded pool for native SOL on Solana built around a Circle STARK over the Mersenne prime field `M31` (`p = 2^31 - 1`). Charon and Aeneas translate the Rust source code of the on-chain verifier, the on-chain pool program, the browser prover, and the browser payment wrapper into Lean 4, and the emission recipe reproduces all `14` generated Lean files byte-identically from the frozen `1b85fbcc301` commit alongside `2` checked shared external files and `2` hand-authored zero-axiom wrapper bridges. Two composed soundness theorems sit over those Lean translations: an unaided funds theorem (`theoremA5`), which covers an attacker operating without honest wallets, and a unified multi-user soundness theorem (`theoremB6_unified`, together with its concrete in-memory nonce-store instance `theoremB6_inMemory`), which joins funds custody and copy-attack resistance in one adaptive campaign.

The unaided funds theorem proves that an attacker cannot forge native SOL withdrawals, spend the same note twice, or violate UTXO conservation on any pool initialised cleanly on chain. Deterministically, every committed nullifier recorded for each pool master is unique, every tracked native SOL vault keeps its pool ownership and rent-exempt lamport floor, and every accepted verifier call binds the pool and registry program identifiers checked by the verifier. Probabilistically, an attacker who makes at most `Q` SHA-256 queries and calls the verifier at most `k` times across a campaign succeeds in draining a tracked native SOL vault without a valid spend witness, or in violating tree-root history or same-note conservation, with probability at most `exactSoundCost Q k + 3 · Q_P^2 / (2 · (2^31 - 1)^8)`, where `Q_P` is the total Poseidon2 query budget including the extractor's own `4 · (nPre + nCamp)` lookups. At `Q = 2^64` and `k = 2^20`, this proved failure probability is at most `8.24 × 10^-13` (`2^-40.14`), giving `104.14` bits of classical attack-work security.

The unified multi-user theorem proves both funds conservation and theft resistance when honest wallets publish proofs for up to `2^20` payments across up to `2^20` users while an attacker inspects every published proof, copies or modifies any proof, and adaptively chooses which payment each honest wallet proves next. The attacker and the honest wallets share one SHA-256 oracle, one campaign ledger, and one probability space. The theorem bounds the joint probability that either an unaided conservation failure occurs or the pool accepts any payment that steals an unspent honest note or redirects an honest spend. At an attacker SHA-256 budget of `2^64`, `2^20` honest wallet calls, `2^20` verifier submissions, `2^20` users, and `2^64` HKDF computation time and oracle queries, the proved joint failure probability is at most `1.69 × 10^-12` (`2^-39.10`), giving `103.10` bits of classical attack-work security (`103.31` bits when total HKDF work `t + Q_hkdf` is capped at `2^64`), clearing the 100-bit release target with the union bound kept intact.

Both theorems rest on three explicit trust boundaries. First, they model SHA-256 as a random oracle and assume three standard cryptographic hardness bounds: bounded Poseidon2 collision resistance for tree compression, note commitments, and nullifier keys; key-recovery hardness of the Poseidon2 key derivation in the random-oracle model; and HKDF-SHA256 pseudorandom-function key independence across users. Second, they take owner-adopted specifications for the opaque Solana runtime, Solana SDK, and Rust standard-library functions left untranslated by Charon and Aeneas, together with the trusted toolchain boundary stating that the Solana validator executes the deployed pool and verifier programs in agreement with their Lean translations. Third, `theoremB6_unified` and `theoremB6_inMemory` carry one explicit, non-adopted premise (`HonestProverAllocSucceeds`) stating that the honest client device's heap allocator succeeds on the exact finite buffer sizes requested by the browser prover, from `816` bytes up to one `16` MiB `QM31` buffer.

Four boundaries lie outside the proved theorems and accompany this release claim. The campaign execution model covers single-instruction transactions with non-pool CPI subtrees and excludes multi-instruction transactions that interleave several pool or foreign instructions in one atomic transaction. Lean verifies the Charon and Aeneas translations of the Rust source rather than compiled Solana sBPF bytecode, so equivalence between the Rust source and the deployed ELF binaries (and binding of the opaque program identifiers to the deployed binary bytes) sits inside the trusted toolchain boundary. Custody and vault solvency are proved for native SOL vaults only, leaving SPL token vaults for later work. Finally, adaptive multi-user privacy (zero-knowledge) sits outside this soundness theorem, and the pinned `1b85fbcc301` code precedes the duplicate-salt (Faerie Gold) fix, so an attacker can create a duplicate-salt deposit that misleads a recipient about receiving a spendable payment without being able to steal funds from the pool.
