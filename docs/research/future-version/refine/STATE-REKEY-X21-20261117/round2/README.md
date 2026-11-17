# STATE-REKEY round 2 — 17 November 2026

Status: target not yet established.

Merged origin/future-version first, fast-forward from eeedfc7d0bc to `17feb42db4ebf2f0b082858dd9610ac9c7bf709d` on aspis/state-20261117. Stream A round 5b's accepted objects and source hashes were used by reference. Nothing here is a proof.

**1 PASSED: AspisStateTerminalBounds9; 0 FAILED; 0 BLOCKED.** The repository import graph has no importer of this module, including no STATE importer. PLAN.json contains its transitive repository dependency closure, dependency order, source hashes and admitted object hashes. The other 25 STATE receipts from round 1 are reused; cumulative STATE status is 26 passed, 0 failed, 0 blocked.

No source or proof repair was needed. No binder was added. The narrow exception was unnecessary: the unchanged module compiles against the repaired FixedIds chain. SIGNATURES.json contains complete identical before/after signatures for every definition/theorem, with old/new source SHA256 `33e3b5cfc3f7df5d082474188974fb51ba6a59116c3ca080588d38a73ab29212`. SIGNATURE-DIFF.patch is empty because zero signature bytes changed. EXTRACT-SIGNATURES.py checks the full file against the previous STATE commit; every hypothesis, conclusion, body and limit remains byte-identical. No statement-survival finding arose.

## Environment and validation

The literal LEAN_PATH used for both compile and axioms audit was:

```text
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
```

The accepted STATE overlay is `/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21`, before Stream A and the sealed X21 environment. TerminalBounds9 object SHA256: `3f3e7637fdc0094e0225fe2eb35f10032346e3012d957b3607e2aa138d01bbb0`. Stream A's earlier copy is shadowed by this new STATE output. W/p0/rekey was read only; host writes stayed under W/state-rekey except receipts written by the required scope service.

Attempt `STATEREKEY-r2-TerminalBounds9-1794943968436144866`: compile exit 0 and all-owned-definition/theorem axioms audit exit 0, wall 0:06.83, peak RSS 4,739,948 KiB, swaps 0. COMPILES.json preserves commands, full logs and scope receipts: Lean -j1 -M7000 -DElab.async=false, timeout 600 seconds, FV_CAP_G=8, MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax=0. No resource increase or package-wide replay ran. Existing unused-simp warnings were retained.

PREFLIGHT.json verifies every reused repository object against accepted round 1 / Stream A round 5b receipts and verifies the sealed program artifact hashes and pool-bind path hash. The stale-path guard rejects a planted REBUILD-X20 root and accepts the real path; STATE objects cannot shadow Stream A dependencies. FINAL.json confirms dependencies and sealed artifacts stayed unchanged. The patched x20/aeneas-objs library is explicitly part of the adopted X21 environment; no retired program root is admitted.

AXIOMS.json retains the existing trust attribution for all 56 external axioms and three standard logical axioms. The axiom union equals Stream A's prior accepted audit of this exact module; a planted unknown axiom is rejected. COLLECT.py reproduces that comparison and attribution. These external contracts and existing caller/runtime/library assumptions remain conditional; none is discharged by compiling this module.

## Handoff

The blocked compile is resolved; the soundness lead can use the STATE overlay above. No new SDK hypothesis, source emission, Rust change, runtime test, deployment or wallet operation was performed. The existing real-SDK contract, caller/runtime and frozen-deployment/security joins remain obligations. No further STATE re-key compile is blocked in this scope. Next step: lead review of the receipt and use of the overlay in downstream work.

Status: target not yet established.

Landing review of `8d875f3480b` against origin/future-version exited 0; LANDING-REVIEW.json preserves the command, tool hash and output. It reports no outside-path changes, conflicts, attribution lines, unsound constructs or raised limits. Its 0-of-0 source count reflects a records-only diff; the actual unchanged-source X21 receipt is COMPILES.json.

Status: target not yet established.
