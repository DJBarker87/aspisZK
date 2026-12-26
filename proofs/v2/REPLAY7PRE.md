# REPLAY7PRE: preliminary clean-room replay of the V2-PIN-5 selection

Status: measured replay, 23 December 2026. This is a preliminary run made before the final audit to find breakage early. It is not the release replay.

Source revision: branch `v2-128-prereplay7`, base commit `c353c1732ca`, plus the edits listed under "Changes made" (committed with this record). Toolchain: Lean 4.36.0-rc2 (commit b35cb10c), Aeneas backend rev 0d21a9ec, the nine library pins of the V2-PIN-5 record (verified on the build host before the run). Translations: verifier `Funs.lean` 323ccaad, prover 6dd16b61, Pool 5b6689ea, client dd53cea7. Host: `BUILD_HOST`, user `BUILD_USER`, a fresh scratch directory, deleted afterwards.

Pre-checks: `pin_check5.sh` 38 passed, 0 failed; `pin_check15.sh` 10 passed, 0 failed; `build_manifest.py --check` OK (2,278 modules, 337 headline rows); `SELECTION-COUPLING.tsv` OK (146 modules).

## What was compiled

Every module was compiled from an empty object directory inside its own scope (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`), Lean `-j1`, at most two workers. Per-module exit, wall time, peak RSS and swaps are in `replay7pre/runs.tsv` (4,438 rows).

| Lane | Modules | Exit 0 | Failed | Sum of wall time (s) | Peak RSS (KiB) |
|---|---|---|---|---|---|
| main (2,183 fast + 95 Part14 chunks) | 2,278 | 2,278 | 0 | 39,637 | 7,195,096 |
| coupling | 35 | 35 | 0 | 88 | 5,203,348 |
| coupling3 | 77 | 76 | 1 | 221 | 5,333,476 |
| coupling5 | 34 | 34 | 0 | 96 | 5,645,948 |
| cp9 cone (clientproof2 to 9, ext8, balanced B12 cone) | 1,226 | 1,226 | 0 | 7,959 | 7,178,616 |
| arith cone | 788 | 788 | 0 | 5,299 | 7,177,436 |
| Total | 4,438 | 4,437 | 1 | | 7,195,096 |

Swaps: 0 in every row. The cone lanes compile Pin5 and balanced-B12 modules again under different externals, so the 4,438 rows are not 4,438 distinct modules. `SELECTION-V2.tsv` (2,278 rows) is the main lane; `SELECTION-COUPLING.tsv` (146 rows) is the three coupling lanes.

The one failure is `UsableGap` (coupling3, exit 1, 2.41 s): `change` expects `MultiRho3.traceOrder` and finds `sequential.perm`. It is a `coupling2` module (`coupling2/UsableGap.lean`) that the manifest places in the `coupling3` lane, and it blocked no module. REPLAY6 recorded the same failure with the same source hash `b4c8f958...` of the module, so it is carried over, not new.

## Axioms

`replay7pre/axioms.tsv` has one row per headline declaration (337 rows: 335 PASS, 2 FAIL under the allow-list). Each module was imported in one run with `#print axioms`; no row contains `sorryAx`, `Lean.ofReduceBool` or `Lean.trustCompiler`.

| Theorem | Lane | Axioms | Allow-list |
|---|---|---|---|
| `V2.Funds11.v2_theoremA5_pin5` | main | 74 | PASS |
| `V2.Funds12.v2_theoremA5_pin5` | main | 74 | PASS |
| `V2.Funds12.v2_theoremA5_pin5_call` | main | 74 | PASS |
| `V2.Funds11.v2_theoremB6_pin5` | main | 74 | PASS |
| `V2.Funds12.v2_theoremB6_pin5` | main | 74 | PASS |
| `V2.Funds12.v2_theoremB6_pin5_level` | main | 74 | PASS |
| `V2.Compose.v2_composed_security_pin5` | main | 105 | PASS |
| `V2.ClientProof.RealWallet9.v2_composed_security_real_wallet` | cp9 cone | 103 | FAIL: 1 axiom not allow-listed |
| `V2.ClientProof.RealWallet9.real_wallet_privacy_with_discrepancy` | cp9 cone | 40 | FAIL: 1 axiom not allow-listed |
| `V2.Coupling.Fifteen.Arith.discrepancy_eq_zero` | arith cone | 19 | PASS |

The single axiom outside the allow-list is `AspisV2Client.f5w24_prover.wallet_driver.Selected`, the client-only opaque driver type that `CLIENTPROOF7.md` already records among the client axioms. `ALLOWLIST.tsv` has no client profile, so I left both rows as FAIL instead of adding one. The two Marker-uniqueness rows (see below) are the only rows whose profile I changed.

## Deviations from a literal clean-room run

1. The cone lanes (cp9, arith) need a different external set from the main tree, so they were built in their own object directories. Their shared base (`PIN5_BASE`, the BCH-link libraries, and the remaining main modules) is a set of symbolic-link views of the main lane's objects compiled in this run from the same source bytes (`replay7pre/lane_libs.py`). They are not compiled again in the cone lanes.
2. The cp9 lane ran as several attempts. After each fix the already compiled packages (`pin5_below9`, `bal9`, `pin5_above9`, `vref9`, `main_cone9`) were copied from the previous attempt of this same replay into the next one, instead of being recompiled. Their `.time` records are the ones from the attempt that compiled them. The last attempt compiled the join9 remainder, the client chain and proof2 to proof9 from empty directories.
3. The `VREF` source set (268 modules) was staged from current main sources because `compose/refine9.sha256` is stale (see below).

## Changes made (all mechanical; no theorem statement changed)

- `replay/build_manifest.py`, `replay/stage_pin7.py` (new), `replay/HEADLINES.tsv`, `replay/SELECTION-V2.tsv`: the manifest now matches the JOINT tree. `AspisV2Pool/FunsExternal.lean` is b4c8f958, the new `AspisV2Pool/JointAliases.lean` is 4fc494c0, and 44 existing rows changed hash. Eleven modules were added (JointAliases, six funds11, four funds12). Fifteen headline rows were added (six funds11/funds12 composed theorems, four arith, three `Obligations8`, two `RealWallet9`); arith and the two client lanes are marked as cone lanes and excluded from the main-lane module membership check. The previous error in `review/sources.py` on `funds2.RuntimeRows24` came from these JOINT hash changes.
- `replay/HEADLINES.tsv`: the two `funds2.MarkerUniqueness24` headlines changed audit profile from `pool_host` to `joint_pool_verifier_adapter`. After JOINT these Pool externals carry the shared root names (`solana_hash.Hash.to_bytes`, `core.str.converts.from_utf8`, and so on) that `ALLOWLIST.tsv` lists under `verifier_host` and `verifier_adapter_host`. This changes which allow-list the audit applies, not the axioms found.
- `clientproof9/cone_build9.py`: the generated `Compose` source called `funds_pin5_w24_joint rt.sdk rt.joint (rt.history s)`; `rt.joint` no longer exists. Now `funds_pin5_w24_joint rt.sdk (rt.history s)`.
- `replay7pre/cp9_lane.sh` (new, derived from `clientproof9/check.sh`): renames the clientproof6 module `Stages` to `ClientStages` (it collides with `V2.Refine.Stages`), makes the `runs.tsv` hash check and the VREF Types hash loop non-fatal, and can reuse the packages named above.
- `replay7pre/overlay_joint.sh` (new): in the staged `coupling15/Pool15.lean`, `AspisV2Pool.solana_sha256_hasher.hashv` and `AspisV2Pool.solana_hash.Hash.to_bytes` become the unprefixed names. After JOINT, `AspisV2Pool/Funs.lean` calls the shared externals by root name, and `JointAliases` aliases are definitionally equal but a syntactic `rw` in `Pool15.marker` no longer matched.
- `replay7pre/lane_libs.py`, `replay7pre/audit_replay7pre.py` (new): link views and the multi-lane axioms auditor.

## Failures met on the way, with causes

- `cp9` / `vref9`: the first attempt staged `OnlineReports`, `OnlineRoots` and `OnlineSlices` from an older source list and failed on a missing import (`unknown module prefix 'OnlineParents'`). The TIDY10 rename (commit 910ff83f98f) changed these three files and `iff/TopIff` and `rev/WireBound`, so `compose/refine9.sha256` (5 entries) and the `iff/Pin3*` rows of `compose5/verifier-runs.tsv` are stale. Workaround: the 268-module list is taken from current main sources, and the three files above were taken from the staged main tree.
- `cp9` / `main_cone9`: `compose.Compose` failed on `rt.joint` (fixed above).
- `cp9` / `join9`: `Pool15` failed on the `rw` described above (fixed above).
- `UsableGap` as above, carried over from REPLAY6.

The sha comparison against `clientproof9/runs.tsv` reports five differences: `compose/Security`, `compose/Compose`, `compose/NonVacuity` (post-JOINT patched sources), `proof6/Stages` (the rename), `proof6/Evaluation` (its import of `Stages`). One more, `join/src/Pool15.lean`, differs from `coupling15/runs.tsv` because of the overlay.

## Left for the lead (non-mechanical)

1. `AspisV2Client.f5w24_prover.wallet_driver.Selected` needs an explicit allow-list entry (or a client profile) before the two `RealWallet9` rows pass; that is a trust-boundary decision.
2. `UsableGap` belongs to the `coupling2` model and cannot compile in the `coupling3` lane; the manifest should list it in its own lane or retire it.
3. `compose/refine9.sha256`, `compose/refine9.py` and `compose5/verifier-runs.tsv` need regenerating after the TIDY10 rename. The clientproof9 cone also still carries a patched `compose/{Security,Compose,NonVacuity}` that is not the file in the main tree.
4. The clientproof9 `Stages` collision (`ClientStages`) and the `proof6/lib` before `vref9/lib` ordering are worked around only in `replay7pre/cp9_lane.sh`; the repository scripts are unchanged.
5. This run covers the V2-PIN-5 selection as staged here. It does not replace the final coherent release replay, and it does not show that clientproof10 (running elsewhere) is consistent with these cones.
