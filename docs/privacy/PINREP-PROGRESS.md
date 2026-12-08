# gm-pinrep Progress Log

> Note added 8 December 2026. This is a dated record of work done on 7 December 2026, when the prover had two builds. The release of 8 December 2026 retires the default build (`client-default`) and keeps the build the page uses (`client-quick`). Mentions of the default build below describe what was run at the time; its translation and the proofs compiled against it are kept in the archive and are not part of this release.

- **Branch**: `codex/pin-repair-20261207` (base `455241fce7b`, pushed to `archive wip/privacy/pin-repair`)
- **Runner**: `tools/pinrep/lane_run.py` (rev 7, `11a6a063781d`), format `pin3`, `6G / 8G / MemorySwapMax=0 / -M7000`, `disk_floor_gib: 66`

## Layer Status

| Layer / Milestone | Status | Modules Green / Total | Notes |
|---|---:|---:|---|
| Part 1: client-default `ProverAspis` (4 modules) | DONE | 4 / 4 | Re-emitted `proofs/extracted/relayer-base/client-default/src/ProverAspis/*.lean` |
| Part 1: Direct affected modules (`AFFECTED-DIRECT-ORDER.tsv` sets (i) + (ii)) | DONE | 427 / 427 | All dropped rows removed; `reserve72` replaced by standalone `I2.StdVecTryReserveExactRows72Success`; zero new library rows |
| Part 1: Full default cone (`SELECTION.tsv` + `SELECTION-RELEASE-DELTA.tsv` PA-cone) | DONE | 2,143 / 2,143 | Root `project-offloads/codex-pv-pinrep-default-20261207/objects`, `EXIT=0`, total wall `5,716.60s`, max wall `83.22s` (`ValidJoin44e.lean`), peak RSS `6,685,620 KiB` (`R2LRepairJoinBranches.lean`), `swap=0` |
| Part 2: Quick cone | DONE | 2,079 / 2,079 | `EXIT=0`, sealed |
| Part 3: Headline diff, 40-row axiom audit, env checks (both modes), root seals, final report | DONE | 40 / 40 | See `PINREP-RESULT.md`; both roots sealed; env verdicts OK; stale 0 |

## Next Module / Action

- None in this job. Landing lead: `PINREP-G37-READY.md` (20 object hashes), roots are sealed.

## Stopped Modules

- None (`0` stopped).
