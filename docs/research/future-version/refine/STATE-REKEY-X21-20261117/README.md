# STATE re-key on X21 — 17 November 2026

Status: target not yet established.

Nothing in this record is a proof. This records compilation of unchanged landed statements on the new environment, with existing caller, runtime and library assumptions retained.

Merged origin/future-version first, fast-forward to `9d89456a34e61ab35750a46e7ab6a578ae69f6dd`. Stream A records read at `25bd7c2f8ac972b41b9167eb1766fa75d33c40fb` on origin/aspis/rekey-x21-20261117. Pin: `25693841f3e5e57814811a6a05ccb14d4147b957`; adopted X21 cutover: ASPIS-PIN-RECORD.md. All 26 landed `AspisState*.lean` modules and their transitive imports are inventoried in [PLAN.json](PLAN.json), including dependency order, source hashes and source revision.

**25 PASSED, 0 FAILED, 1 BLOCKED.** No proof-only repairs were needed, proposed or applied. All 26 source file hashes still equal the merged committed sources; statements, signatures, hypotheses and limits are unchanged. No statement-survival finding arose in attempted files. Blocked statements have no new X21 receipt.

The blocked module is `AspisStateTerminalBounds9`. Its dependency chain includes `AspisMarkerFullFold33 → AspisMarkerPrepareFold33 → AspisPoolCopiedDeltaPhysical → AspisPoolPhysicalSettlement → AspisPoolStepWorld → AspisPoolPlanWorld → AspisPoolFixedIds` (the complete graph is in PLAN.json). These modules are absent from Stream A's accepted overlay. CommonAgreement and PublicAgreement are also unlanded in Stream A, but neither is in this STATE closure. Their candidate patches were not used. Resolving FixedIds and recompiling its dependent chain is the next prerequisite for TerminalBounds9.

## Literal environment

Every module record, including BLOCKED, carries this exact LEAN_PATH:

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
```

The soundness lead's STATE overlay is `/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21`. Place it before `/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21`, then the sealed pool-bind path. It contains only the 25 accepted STATE outputs; no blocked output was admitted. Stream A was read only.

## Checks and receipts

[PREFLIGHT.json](PREFLIGHT.json) checks every available repository dependency against Stream A source/object hashes and records all missing dependencies. An empty STATE overlay was required initially. The path guard first rejected a planted REBUILD-X20 root, then accepted the real path. No REBUILD-X20 root, old program root or unpatched Aeneas library build is on LEAN_PATH. Only individually admitted objects in Stream A are reused.

[RESULTS.json](RESULTS.json) retains each exact command, source hash/revision, exit, wall time, RSS, cgroup peak, zero-swap limits and logs. Each module used one serial `STATEREKEY-…` scope through `fv_slot.sh`, FV_CAP_G=8, MemoryHigh=6 GiB, MemoryMax=8 GiB, MemorySwapMax=0; recipe `lean -j1 -M7000 -DElab.async=false`. The 25 source compiles and their separate `#print axioms` inspectors exited 0. Peak RSS was 4,766,560 KiB; no swap or OOM kill was recorded. No failed compile was retried and no package-wide replay ran.

[AXIOMS.json](AXIOMS.json) maps every observed external to existing declaration/trust-row attribution. Four STATE-reached externals absent from Stream A's successful audit union are attributed in [TRUST-ADDITIONS.json](TRUST-ADDITIONS.json) to the existing Pool trust map: runtime stack height, the transaction-level height constant, array equality and Clock.get. The unmapped-axiom check rejects a planted unknown name before accepting the real inventory. Only the three standard logical axioms and recorded emitted externals occurred. These external assumptions remain; no assumption was discharged. The audits cover definitions, theorems and opaque declarations owned by each successful module.

[GUARD.json](GUARD.json) records capped attempt `STATEREKEY-stale-excluded-1794942517833515553`: importing unavailable `AspisPoolFixedIds` fails with the expected unknown-module-prefix diagnostic, so no stale object supplies it. It also verifies 55 sealed X21 program artifacts against Stream A's committed hashes and the exact pool-bind path hash `f622813c50e1b0cbf0055854cd0ef93a2f3619084e0254638e54e0672a905a5d`. [FINAL.json](FINAL.json) checks unchanged program objects and Stream A dependency objects, and absence of blocked STATE outputs.

## Dependency order and outcomes

| Order | Module | Result | Attempt / blocker | Wall | RSS KiB |
| ---: | --- | --- | --- | --- | ---: |
| 1 | `AspisStateMarkerAdmission` | PASSED | `STATEREKEY-r1-01-1794942381580112778` | 0:03.52 | 2761416 |
| 2 | `AspisStateRuntimeLogs5` | PASSED | `STATEREKEY-r1-02-1794942385198195526` | 0:09.03 | 2840124 |
| 3 | `AspisStateSystemFundingGap10` | PASSED | `STATEREKEY-r1-03-1794942394322643099` | 0:04.08 | 4697524 |
| 4 | `AspisStateFreshExclusion6` | PASSED | `STATEREKEY-r1-04-1794942398495293757` | 0:05.96 | 2752412 |
| 5 | `AspisStateMarkerPost` | PASSED | `STATEREKEY-r1-05-1794942404555964503` | 0:03.13 | 2759832 |
| 6 | `AspisStateWriteLogs5` | PASSED | `STATEREKEY-r1-06-1794942407780378255` | 0:04.79 | 2793992 |
| 7 | `AspisStateHandlerLogs5` | PASSED | `STATEREKEY-r1-07-1794942412669627746` | 0:04.73 | 2796416 |
| 8 | `AspisStateRealisationSizeFinding` | PASSED | `STATEREKEY-r1-08-1794942417511301313` | 0:04.03 | 4693220 |
| 9 | `AspisStateWriteModel` | PASSED | `STATEREKEY-r1-09-1794942421637384729` | 0:02.59 | 2749204 |
| 10 | `AspisStateDispatcherLogs5` | PASSED | `STATEREKEY-r1-10-1794942424319246575` | 0:03.79 | 2770196 |
| 11 | `AspisStateRuntime6` | PASSED | `STATEREKEY-r1-11-1794942428220211253` | 0:04.28 | 4698472 |
| 12 | `AspisStateScope5` | PASSED | `STATEREKEY-r1-12-1794942432596818545` | 0:04.85 | 4696616 |
| 13 | `AspisStateLogAudit5` | PASSED | `STATEREKEY-r1-13-1794942437570314930` | 0:06.55 | 4722824 |
| 14 | `AspisStateOwnerEndpoint7` | PASSED | `STATEREKEY-r1-14-1794942444210226456` | 0:04.16 | 4701300 |
| 15 | `AspisStatePayerBoundary8` | PASSED | `STATEREKEY-r1-15-1794942448474056706` | 0:05.32 | 4701152 |
| 16 | `AspisStateRuntimeTests6` | PASSED | `STATEREKEY-r1-16-1794942453885066598` | 0:04.04 | 4700848 |
| 17 | `AspisStateTerminalRoute6` | PASSED | `STATEREKEY-r1-17-1794942458029994077` | 0:04.34 | 4700436 |
| 18 | `AspisStateVerifierFold7` | PASSED | `STATEREKEY-r1-18-1794942462454958289` | 0:09.87 | 4766560 |
| 19 | `AspisStateSystemSigner9` | PASSED | `STATEREKEY-r1-19-1794942472439899180` | 0:04.70 | 4701692 |
| 20 | `AspisStateTokenExtraction9` | PASSED | `STATEREKEY-r1-20-1794942477227095247` | 0:08.01 | 4758196 |
| 21 | `AspisStateWriteExclusion8` | PASSED | `STATEREKEY-r1-21-1794942485332935140` | 0:04.06 | 4701444 |
| 22 | `AspisStateSeededMarker9` | PASSED | `STATEREKEY-r1-22-1794942489495928388` | 0:04.38 | 4695640 |
| 23 | `AspisStateTokenLogs9` | PASSED | `STATEREKEY-r1-23-1794942493967088724` | 0:04.89 | 4702808 |
| 24 | `AspisStateWriteBounds9` | PASSED | `STATEREKEY-r1-24-1794942498963071625` | 0:04.28 | 4704740 |
| 25 | `AspisStateTerminalBounds9` | BLOCKED | `AspisMarkerFullFold33`, `AspisMarkerPrepareFold33`, `AspisPoolCopiedDeltaPhysical`, `AspisPoolFixedIds`, `AspisPoolPhysicalSettlement`, `AspisPoolPlanWorld`, `AspisPoolStepWorld` | — | — |
| 26 | `AspisStateTokenStage9` | PASSED | `STATEREKEY-r1-26-1794942503342930089` | 0:04.24 | 4702416 |

## Handoff and limits

The soundness lead can use the overlay above for its thirteen waiting non-STATE modules. Those importers were not recompiled here: there was no source repair requiring their receipts, and Stream A owns that pass. TerminalBounds9 remains blocked on FixedIds and the intervening modules. No new semantic finding, Rust change, runtime test, source emission, deployment or wallet operation was performed. Previous STATE findings and existing contract hypotheses remain as written; successful compilation does not establish them or the security target.

Status: target not yet established.

Landing review: `review_landing.py HEAD origin/future-version` exited 0 at `9e537f74ed7b0657f672b6d348323494a8947bf0`; no outside-path edits, conflicts, attribution lines, unsound constructs or raised limits. The records-only diff has no changed Lean source, so the checker's 0-of-0 compile count is not the STATE replay; actual receipts are in RESULTS.json. See [LANDING-REVIEW.json](LANDING-REVIEW.json).

Status: target not yet established.
