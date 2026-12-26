# UNIFY10: the V2-PIN-5 proof stack on one set of externals

Target on [V2-PIN-5](V2-PIN-5.md): overall security above 128 bits without grinding, verification and settlement in one transaction. This job changes no on-chain code and adds no axiom. It puts the clientproof10 cone, `compose`, `compose5/6`, `funds11/12`, `couple12`, `proof9`, `proof10`, `link10` and the complete10 modules into one build on the unified externals (`ca5064dafc4`, which removed `joint` / `JointExternalAgreement24`). The result is a pre-release build, not the release replay.

## 1. Statement changes (before and after)

| Item | Before | After |
|---|---|---|
| `Experiment.Runtime.joint` and the `joint`/`ext` parameters of `Satisfier10`, `SatisfierSpend10`, `SpendLinked10`, `jointWithdrawalClosed` | `JointExternalAgreement24` | removed; the statement is proved by `rfl` on the unified externals. Nothing else in these statements changed. |
| `Runtime.replay` (`compose/Security.lean`) | `∀ s q ∈ spends, ∀ c, Invoked q c → c.actual → ∃ i, matchesCall ∧ logged` | `∃ cpi : CpiAt, (∀ s q ∈ spends, ∃ c, InvokedAt (cpi s q) q c ∧ c.actual) ∧ ∀ s q ∈ spends, ∀ c, InvokedAt (cpi s q) q c → c.actual → ∃ i, matchesCall ∧ logged` |
| `Linked.Withdrawal.Visible` as the `vis` premise of `rt1`, `spend_security`, `v2_composed_security_real_wallet_serial` | all `Invoked` calls | `∃ id accounts, VisibleAt id accounts b z` (one executed call exists; every call executed on `(id, accounts)` is visible). `Visible` stays for `compose/NonVacuity`. |
| `jointWithdrawal` (compose5), `jointWithdrawalClosed` (compose6) | `F.Runtime ↔ Agreement k` / `↔ TwoSliceAgreement k` / `↔ (∀ c, Invoked … c → c = signedCall)` | `Agreement k → F.Runtime`, `TwoSliceAgreement k → F.Runtime`, and `∃ id accounts, InvokedAt id accounts … signedCall ∧ ((∀ c, InvokedAt id accounts … c → c = signedCall) → F.Runtime)` |
| `link_record`, `spend_security_linked` | premise `two : TwoSliceAgreement (keys s)` | no such premise; `LinkRecord.2` is the `∃ id accounts, VisibleAt` form |
| B6 privacy conjunct (`funds11/12.ComposedSoundness`) | `Close … privacyLimit`, `privacyLimit < 620901/10^45` | `Close … privacyLimitWithSeed`, `< 620902/10^45`, `< dy 130`: `privacyLimitWithSeed = 620901/10^45 + 1/2^211`. Required by the seed-collision coupling of the balanced simulator; matches the 19 December privacy-campaign decision. This is a constant change in the conclusion, not a weaker claim about the campaign. |
| COUPLE12 (`funds12`) | as in [COUPLE12](COUPLE12.md) | integrated unchanged: restated over `interact12`; the work premise `wireAccounted` takes `simWorldLaw12`. |

The new `replay` premise is implied by the old one (`Runtime.ofReplayAll`), so every theorem that took `rt : E.Runtime` is at least as strong as before. Theorems with an `E.Runtime` premise were not edited.

## 2. TwoSliceAgreement

`TwoSliceAgreement k` (compose6/OtherCalls) says that every call `c` with `Invoked (withdrawal k) c` carries the fixture live-tree bytes and proof bytes. `Invoked` quantifies over every program id and every account slice that reproduces `(q.data, q.ret)`; the return payload omits the 848-byte live tree and the 65,372-byte proof, so a second accepting call on another slice cannot be excluded. It is therefore not provable from the old `Runtime.replay`.

The runtime only replays the CPI that executed. `funds12/CpiContext` proves `invokedOn_unique`: two calls executed on the same accounts and request are equal (from `AspisV2/Funs.lean`, `323ccaad`). `Runtime.replay` is now stated on the executed context (`InvokedAt`, definitionally `InvokedOn`), and `link_record` takes the context `(id, accounts)` of `signedCall` from `jointWithdrawalClosed` and applies `invokedOn_unique`. Outcome: `TwoSliceAgreement` is discharged for the pinned withdrawal and no longer a premise of `link_record` or `spend_security_linked`; `TwoSliceAgreement k → F.Runtime` is kept as a corollary. A premise remains in `Runtime` itself: the `∃ cpi` / executed-call field, the same runtime-to-experiment harness link recorded for `acceptedOn` in [REFEREE-FUNDS13](REFEREE-FUNDS13.md). For the pinned withdrawal it is supplied by `signedInvocation`. For an arbitrary runtime it is a named hypothesis, not proved.

## 3. Retired and moved

* Retired: `link10/pre`, `pre.sha256`, `stage_link10.py`, `audit_link10.py` (the cone and COMPOSE now share the unified externals).
* `UsableGap` removed from `SELECTION-COUPLING.tsv`: a coupling2-model module outside `coupling3/reproduce.sh`, imported by nothing, not a headline; it failed in the coupling3 lane on a `change` expecting `MultiRho3.traceOrder`.
* REPLAY7PRE workarounds now in scripts: `Stages` renamed `ClientStages`, `rt.joint` removal, unprefixed Pool15 names, `proof6/lib` before `vref9/lib` ordering, the stale `compose/refine9.sha256` rows (recomputed), `compose5/verifier-runs.tsv` (255 of 268 rows refreshed from the build; 13 rows name modules the cone builds from the MAIN versions, see section 5, and were left as before), the client allow-list profile for `AspisV2Client.f5w24_prover.wallet_driver.Selected` (`replay/ALLOWLIST.tsv`, `audit_replay6.py`).
* `OpenHash.AspisV2Prover.beforeOpening` declared by two generator runs (`ArithGeneralise`, `OpenHashRefine9`): the two terms were compared before renaming and have equal type and value hashes (2526126617, 467176662), so they are the same declaration. `OpenHashRefine9` now imports `ArithGeneralise` and the generator skips existing names.
* `join10/Accepted14` declares its own `V2.Compose.Call`, which clashes with `compose.Adapter`; the audit is therefore two modules, `AuditUnify10` and `AuditFresh10`.

## 4. Build (measured, BUILD_HOST, each compile in a `systemd-run --user --scope` with `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`)

Driver: `clientproof10/check.sh`. Source revision of the last compile: `7ee7fec2cfc93432e24b525f3e29b665ecebb121` (sources of `link10`, `funds12`, `compose6`, `compose5`, `compose`, `clientproof10` as committed there). Every module compiled exit 0, zero swaps. The cone has 274 `main_cone10` modules, 64 `join10`, 118 `arith10`, 253 `vref10`, 474 + 102 + 9 package modules below and above, plus the client chain.

| Target | exit | wall (s) | peak RSS (KiB) | swaps |
|---|---|---|---|---|
| `SpendLinked10` | 0 | 9.40 | 5,623,864 | 0 |
| `AuditUnify10` | 0 | 1.77 | 5,456,868 | 0 |
| `AuditFresh10` | 0 | 1.63 | 4,960,276 | 0 |
| `Satisfier10`, `SatisfierSpend10`, `RealWalletCoupling10`, `AuditClientTen` | 0 | 2.2, 2.5, 2.0, 1.9 | about 5.3 million | 0 |

The other per-module rows are in `clientproof10/runs.tsv`, `unify10/runs.tsv` and `link10/runs.tsv`.

Deviations, stated so that the build is not read as a release replay:
* The build was assembled in about twenty-five incremental resumes that reused objects; the source digest columns identify what each object was compiled from. The [release replay](MAINCAND.md#lean-replay) started with an empty work directory.
* Cone packages write to one shared `cone_lib` (Lean resolves a module through the first search-path root that has its directory, so split namespace roots failed). Each package still keeps its own `src`, `logs` and `lakefile`.
* Stale pre-pin3 PIN5 sources (matched by digest in `port5b/nolib-excluded.tsv`) are replaced by the MAIN versions. `fwd8.Withdrawal8` has a `decide` that checks the stale fixture; it is identical in both and is not needed by the composed theorems; no proof was deleted.

## 5. Axioms audit

`#print axioms` for each headline (`unify10/axioms.tsv`): none contains `sorryAx`, `Lean.ofReduceBool` or `Lean.trustCompiler`; all contain `propext`, `Classical.choice`, `Quot.sound`, `alloc.vec.Vec.into_boxed_slice`, `alloc.vec.Vec.try_reserve_exact`, `alloc.collections.TryReserveError` and `BoxArray…try_from`, plus the existing opaque Aeneas externals. No axiom was added.

| Headline | names |
|---|---|
| `Funds11.v2_theoremA5_pin5`, `Funds11.v2_theoremB6_pin5` | 74, 74 |
| `Funds12.v2_theoremA5_pin5`, `_call`, `v2_theoremB6_pin5`, `_level` | 74 each |
| `Compose.v2_composed_security_pin5` | 88 |
| `RealWallet10.v2_composed_security_real_wallet`, `real_wallet_privacy10` | 89, 26 |
| `SatisfierSpend10.v2_composed_security_real_wallet_serial`, `spend_security` | 89, 89 |
| `SpendLinked10.link_record`, `spend_security_linked` | 74, 89 |
| `RealWallet9.v2_composed_security_real_wallet`, `real_wallet_privacy_with_discrepancy` | 89, 26 |
| `Coupling.Fifteen.Arith.discrepancy_eq_zero`, `Complete.fresh_driver_noPublication_bound` | 19, 19 |

## 6. Remaining

Open: the empty-directory release replay of this closure; the `∃ cpi` executed-call field of `Runtime` for arbitrary runtimes; the Step 3 liveness and SDK rows as hypotheses; the premises of [CP10FIX](CP10FIX.md) and [COUPLE12](COUPLE12.md).
