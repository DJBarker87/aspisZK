Proved (compiled and sealed against the HVZK pin `codex/hvzk-pin-20261209` `e8b9f0a16db`, cone root `OFFLOADS/hvzk2-20261209/cone-root` built 8475/8475, QUICK prover, wasm32 page): all 19 end-to-end modules of `wip/e2e-exh` (15 under `proofs/end-to-end/` plus the four `proofs/sequence-invariants/` modules `PoolCombinedNative32`, `PoolDispatchAndInit6`, `PoolInvocationEnv7`, `PoolNativeLamportBounds32`) compile unchanged in statement on that pin, 19 of 19 with exit 0, and the `#print axioms` audit is identical to the round-5 result: 94 theorems in `E2EExhAudit` and 25 in `E2EAudit`, each with exactly the same axiom set as before, 0 `sorryAx`, no new axioms. The non-vacuity witnesses (`faithfulPoolVaultBundle_nonvacuous_deposit6` and the real 15-account withdrawal witnesses) compile. What is assumed about the runtime and the SDK is exactly as in `E2E-EXH-RESULT.md` (nothing was added, nothing was discharged by this retarget). Retargeting changes no theorem; it shows that the HVZK change to the verifier translation does not reach any statement the end-to-end modules use.

# E2E-EXH retarget onto the HVZK pin (job son-e2ehvzk, 10 December 2026)

## 1. Target and environment

- Source revision: branch `wip/e2e-exh-hvzk` at `cdbbf15d62c` (the merge `6514f03ddc4` of `wip/e2e-exh` `fa89a7642c6` onto the HVZK pin `e8b9f0a16db`, plus one docstring commit). The sources compiled are the files at that revision.
- Root: `OFFLOADS/codex-e2e-hvzk-20261210/objects` (format `pin3`, 19 `.olean`s, sealed read-only) first, then exactly the entries of `OFFLOADS/hvzk2-20261209/cone-root/paths.txt`. No pnland or pin3 root is on the path.
- Cone root object prefixes (sha256): `ProverAspis/Funs.olean` `0ff162fc2329a415`, `AspisX1/Funs.olean` `2cf401a90220f1a2`, `AspisX2/Funs.olean` `910d1db8b4912226` (the AspisX2 prefix is the one the earlier e2e-exh roots used).
- Translation sources in the worktree against the cone root's build record (`MODULES.tsv`): `AspisX1/Funs.lean` `cd85f8284baf3a88ece093936449caabc8fde9c9efa743b03899f7b81593ec1c` matches; `ProverAspis/Funs.lean` `4e780457d2e2d011f9db33c9c396470d8089a3cef16b250c57a7069db54880ca` matches. The cone root does not rebuild `AspisX2` (it carries the pre-built object); the pool translation named by the earlier target is `proofs/extracted/pool-v2-notes/src/AspisX2/Funs.lean` `b4cfd4762703045fa87e7a599f5e67f73cd4bfb34f28f9569c06101c58b79708` (the worktree also holds `proofs/extracted/frozen-pin/pool/src/AspisX2/Funs.lean` `3d2be81f94df...`; which of the two built the cone root's pre-built `AspisX2` object was not determined here, only that its olean prefix equals the one of the earlier rounds). Neither file changed between pin-next `2e674fa393c` and `e8b9f0a16db` (`git diff` over `proofs/extracted` shows only `AspisX1`). The earlier target text named `AspisX1/Funs.lean` `a29cb39935ac...`; on the HVZK pin it is `cd85f828...`.
- Runner: `tools/pinrep/lane_run.py` revision 9, sha256 `a4552d8136e88e79bf105dfb1e9464cde053edf76fa573aa7519c8ce837470a7` (identical to the shared copy). `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `-M7000`, `cpu_quota=150%`, `nice=19`, `disk_floor_gib=60`, one compile at a time. Host free disk after the run: about 66 GiB (floor 60).
- Registry note: the cone root had neither a `.format` file nor a registry line, so the runner refused it. One line `project-offloads/hvzk2-20261209/cone-root/objects<TAB>pin3` was appended to the shared `ROOT-FORMATS.tsv` (append only, nothing else touched). The cone root itself was not modified.

## 2. What the HVZK pin changed in the import closure of the e2e modules

Command: `git diff --stat 2e674fa393c e8b9f0a16db -- proofs/` (78 files), then the import closure of the 19 modules (resolved by module path, `proofs/` preferred; 4,119 files) intersected with the changed files. Seven closure files changed:

| File | Change | Used by e2e statements? |
|---|---|---|
| `proofs/extracted/relayer-base/verifier/src/AspisX1/Funs.lean` | Source line numbers in doc comments (rust `r1_wire.rs`, `pair_forest_copy_terminal.rs`) and ONE semantic change: `aspis_statement.pool_v1.pair_forest_copy_terminal.copy_residual` now computes `unmuted := sub q22 q23`, then `q24 := mul producer_denominator consumer_denominator`, then returns `mul q24 unmuted` (the pole fix) | `AspisX1` and the R0P files are reached by `E2EVerifierSoundness` only transitively (it imports `AspisBlitzRustCleanFinal`, `AspisSemanticPublicProjection`, `GSByteJointSpendExtractor`, `SpendRelation`), and from there by `E2ESplCustodyBridge` and the joins downstream. No file under `proofs/end-to-end/` mentions `copy_residual`; all compile unchanged. |
| `proofs/extracted/relayer-base/verifier/src/AspisX1/Types.lean` | Doc comment line numbers only | no |
| `proofs/foundations/core/R0P/Copy.lean`, `LogUpChain.lean`, `proofs/foundations/relayer-updates/R0P/SemDegFamilies.lean` | Copy-row residual refactor (`copyResidualUnmuted`, `copyDenomProd`, new `copy_residual_eq_zero_iff`, `vdeg_copyResidual` etc.) | Reached only through the soundness chain imported by `E2EVerifierSoundness`; no e2e statement names these definitions |
| `AspisHonestCopyZero`, `AspisSemanticCopyTransport`, `AspisSemBCopyResidual` (`proofs/soundness/verifier-and-pool/refine/`) | Proof adjustments for the above | same |

`AspisX2` (pool), `PoolInvocationEnv7`, `E2EVerifierSoundness`'s direct imports other than the above, and every `contracts/` file in the closure are unchanged. All objects of the closure come from the cone root (every external import of the 19 modules, 33 module names, was found there).

## 3. Compile receipts (one module at a time, dependency order)

All 19 targets: exit 0, swap 0, no `sorry`, no error. Total wall time 113.8 s. Peak RSS is the Lean process peak from the runner receipt (about 4.5 to 5.7 GiB, all below the 8 GiB cap). Runner exit 0.

| Target | Exit | Wall (s) | Peak RSS (KiB) | Swap | Source sha256 (prefix) | Closure sha256 (prefix) |
|---|---:|---:|---:|---:|---|---|
| `E2ENativeCounterexample.lean` | 0 | 3.05 | 4,672,760 | 0 | `c2ddd207920d` | `65bf08a93a9e` |
| `E2ENativeDispatchExhaustiveness.lean` | 0 | 4.65 | 4,794,248 | 0 | `da1fc6d4c263` | `2fe51c68e1f5` |
| `E2EVerifierSoundness.lean` | 0 | 4.27 | 4,878,088 | 0 | `ee9af257a54a` | `316078a8f660` |
| `E2ERequestCodecBridge.lean` | 0 | 7.67 | 4,493,268 | 0 | `b491bc4d3ce7` | `dc3237b52773` |
| `E2ESplCustodyBridge.lean` | 0 | 2.74 | 5,139,596 | 0 | `0c2e6d2a6e04` | `8328abd3b4fa` |
| `E2ENativeDebitsJoin.lean` | 0 | 2.80 | 5,175,112 | 0 | `1927ba4485ab` | `2ae8761decb6` |
| `E2ENativeExhaustedJoin.lean` | 0 | 4.27 | 5,212,084 | 0 | `2748b43c6228` | `95788ea2b6ac` |
| `E2ENativeWithdrawNonVacuity.lean` | 0 | 4.69 | 5,224,568 | 0 | `0d020f7d571c` | `2162919bb335` |
| `E2ENativeMultiIxSolvency.lean` | 0 | 2.45 | 5,155,004 | 0 | `4d97d5ad1962` | `f5831f60e740` |
| `E2EForeignPoolCpis.lean` | 0 | 18.98 | 5,117,396 | 0 | `745497f85b8d` | `29639032b397` |
| `PoolCombinedNative32.lean` | 0 | 5.25 | 4,754,560 | 0 | `37aab21346da` | `3d030d87cd83` |
| `PoolDispatchAndInit6.lean` | 0 | 2.91 | 4,873,660 | 0 | `654d188fc80c` | `b49c936a7271` |
| `PoolInvocationEnv7.lean` | 0 | 6.09 | 4,973,504 | 0 | `c4429324c7cc` | `11f5f5cf1744` |
| `PoolNativeLamportBounds32.lean` | 0 | 3.11 | 4,721,572 | 0 | `7d9d30180a18` | `44d5cceebb83` |
| `E2ERuntimeFaithfulVaultEffect.lean` | 0 | 23.82 | 5,687,996 | 0 | `e8ae357be672` | `8f62f65c3c3d` |
| `E2ENativeFaithfulJoin.lean` | 0 | 5.41 | 5,274,152 | 0 | `c850da566331` | `250c6bb73185` |
| `E2ENativeDepositNonVacuity.lean` | 0 | 5.89 | 5,264,764 | 0 | `f0bae8bea463` | `6d8085a84778` |
| `E2EExhAudit.lean` | 0 | 3.39 | 5,149,404 | 0 | `6b6de2c6bf8a` | `f95bcc1a9c41` |
| `E2EAudit.lean` | 0 | 2.38 | 5,128,008 | 0 | `9d6cead80bc7` | `972fc538338b` |

Sealed with `lane_run.py seal`: 19 `.olean`s, `.format` `pin3`, `.sealed`, directory mode `dr-xr-xr-x`; checksums in `objects/SHA256SUMS` (for example `E2EExhAudit.olean` prefix `8f221fbd3fa7`).

## 4. Docstring changes (item 3) and statement changes

Docstring-only edits at commit `cdbbf15d62c`; the statements are untouched (`git diff` shows 5 doc lines in `E2ERuntimeFaithfulVaultEffect.lean` and 1 in `PoolNativeLamportBounds32.lean`, all inside `/-- ... -/` or `/-! ... -/` comments):

- `UnsignedCopyTwoVaultReadback` (`E2ERuntimeFaithfulVaultEffect.lean:202`): "EXPLICIT MISSING FACT (NOT-YET-ADOPTED row ...)" is now "ADOPTED ROW (owner, 9 Dec 2026) ... (repaired text; the round-4 text is discarded)".
- `ClusterRentMinAt` (`E2ERuntimeFaithfulVaultEffect.lean:264`): "EXPLICIT MISSING FACT (NOT-A-ROW ...)" is now "ADOPTED ROW (owner, 9 Dec 2026)".
- `PoolLamportsCarried` (`PoolNativeLamportBounds32.lean:27`): docstring now begins "ADOPTED ROW (owner, 9 Dec 2026)".
- Module header notes at `E2ERuntimeFaithfulVaultEffect.lean:66` and `:68` carry the same wording.

Theorem statements changed by this retarget: none. No proof had to be edited either: the only compile breakage expected from the HVZK pin did not occur.

Reading note for `E2E-EXH-RESULT.md` sections 1 to 4: where they call these three facts "missing", "not yet adopted" or `NOT-A-ROW`, read "ADOPTED ROW (owner, 9 Dec 2026)", as that document's own adoption record says. The `NOT-A-ROW` success premises on opaque SDK calls in its section 4 stay open and are unchanged.

## 5. `#print axioms` audit against rounds 4 and 5

Compared per theorem against the sealed round-5 receipt (`E2EExhAudit`, 94 theorems) and the earlier `E2EAudit` receipt (25 theorems), by parsing the runner output with the runner's own axiom pattern:

- `E2EExhAudit`: same 94 theorem names, 0 differences in any theorem's axiom set. Distinct axioms 76: 3 Lean standard (`propext`, `Classical.choice`, `Quot.sound`), 6 shared SDK externals, 12 `AspisX1` externals, 55 `AspisX2` externals (counts as in `E2E-EXH-RESULT.md` section 5; every name in this run is in that list).
- `E2EAudit`: same 25 theorem names, 0 differences (90 distinct axioms: the same families, 27 of them `AspisX1` because it includes the verifier-soundness theorems).
- 0 `sorryAx`, 0 `Lean.ofReduceBool`, 0 `Lean.trustCompiler`, no new axiom in either audit. The non-standard axioms are the translation's opaque external functions and types, as before.

## 6. Non-vacuity witnesses

All compile and are in the audit with the standard-plus-externals axiom sets above: `faithfulPoolVaultBundle_nonvacuous_deposit6`, `native_debits_backed_unaided_exhausted_faithful_multiIx_nonvacuous_deposit6`, `native_debits_backed_unaided_exhausted_faithful_nonvacuous_deposit6` (real AS8D native deposit), `vault_projected_nativeWithdraw_nonvacuous_real15`, `runtime_tx_model_nativeWithdraw_nonvacuous_real15`, `native_debits_backed_unaided_exhausted_nonvacuous_real15`, `native_debits_backed_unaided_exhausted_faithful_multiIx_nonvacuous_real15` (real 15-account withdrawal), `multiIx_two_vault_ops_in_one_tx_nonvacuous`, `native_debits_exhausted_nonvacuous_k2`. They remain non-vacuous relative to the listed SDK rows and the `NOT-A-ROW` opaque premises of `E2E-EXH-RESULT.md` section 4, exactly as before.

## 7. Not done / limits

- No new theorem was proved; this is a retarget and a build record. Nothing was run on the Mac.
- The e2e theorems still talk about the pool translation `AspisX2` and the verifier translation `AspisX1` as they are; the HVZK pole fix reaches `AspisX1` only through `copy_residual`, which no e2e statement mentions. Whether the verifier-soundness chain of the HVZK pin proves what `E2EVerifierSoundness` assumes about it is not re-examined here; that module compiled unchanged.
- `ProverAspis` is not used by any of the 19 modules.
