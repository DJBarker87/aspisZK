# AUDITFIX: corrections following the independent joint audit

Target on [V2-PIN-5](V2-PIN-5.md): overall security above 128 bits without grinding, verification and settlement in one transaction. This job answers [REFEREE-JOINT-HEADLINES](REFEREE-JOINT-HEADLINES.md). It changes statements and records in `docs/v2-128` only; it adds no axiom, no `sorry`, no adopted row, and it does not change the target. Fixes 4 to 7 of the audit (valid range of `Q` and `k`, the campaign-point figure of the redirect conjunct, `Qpriv`/`Npriv` relations, per-submission work-normalised figures of the level-form theorems) were not implemented by decision of the lead; no campaign, multi-user or level-form figure is added to any document, and the existing level-form theorems are not cited as headlines.

## 1. Status of the sixteen fixes

| Fix | Status | Where |
|---|---|---|
| 1 open links named | done (documentation) | section 5 |
| 2 Poseidon2 and nullifier assumptions as games with a work meter | done (Lean) | section 2 |
| 3 which `chronoConservation` terms are proved | done | section 2.3 |
| 4, 5, 6, 7 | not implemented (lead decision) | none |
| 8 `Reduction` replaced by `SerialReduction` plus `GamesFor` | done (Lean) | section 3 |
| 9 witness-only theorems labelled | done (documentation) | section 5 |
| 10 satisfier with a result-dependent client | blocked | section 6 |
| 11 R9 gap | done: sources identical, hash check added | section 4 |
| 12 generated statements committed, audit extended, records reconciled | done | section 7 |
| 13 `link_record` scope | done (documentation) | section 5 |
| 14 coherent replay | not part of this job (AGENTS.md: one replay after the focused targets) | none |
| 15 completeness scope | done (documentation) | section 5 |
| 16 transfer-shape joint completeness | not done | section 6 |

## 2. Fix 2: the Poseidon2 and nullifier assumptions as games

### 2.1 Poseidon2

Before (`funds11/OrderedHistory.lean`, `Poseidon2OptionB3Bound`), a premise on the law of the experiment in question:

`mass law (fun ω => wins24 … allowance (ledgerQueries24 ops (events ω) (extW ω))) ≤ epsP2Coll24Real (external + allowance)`

for the particular `law`, `events`, `extW`, `external` and `allowance` of the `OrderedNoteContext`. Nothing tied `external` or `allowance` to work actually done by the algorithm `(events, extW)`.

After, `Poseidon2OptionB3Game meter ops`, the same form as `OwnerNfPre`/`NullifierCR` in `redirect2/OwnerGame.lean`:

`∀ Ω law events extW t, ledgerWithin meter law events extW t → mass law (wins24 … t (ledgerQueries24 ops (events ω) (extW ω))) ≤ epsP2Coll24Real t`

with `LedgerMeter` an abstract judgment `meter Ω law events extW cost`, and `ledgerWithin meter … t := ∃ cost, meter … cost ∧ ∀ ω, cost ω ≤ t`. The context `OrderedNoteContext meter …` (and `GenesisOrderedNoteContext`) holds `poseidon2 : Poseidon2OptionB3Game meter modelPoseidon24Ops` and a new field `paid : ledgerWithin meter E.law events (fun s => derivedExtW E s (offers s)) (external + allowance)`. The old on-law form is the theorem `Poseidon2OptionB3Game.bound`; `seqPoseidon2Break24_mass_le_game` and `chronoFailure_mass_le` use it. The meter is abstract, so `paid` is an assumed judgment about the experiment, in the way `wireAccounted` is for the redirect conjunct. It is satisfied in the witness modules by `sparseLedgerMeter` (`funds11/NonVacuity.lean`), under which the ledger algorithm is accepted only when every outcome costs at least `2^96` evaluations or the winning set has mass at most `2^-160` (both derived there, not assumed); this is a non-vacuity witness.

### 2.2 Nullifier

Before (`compose/Security.lean`), `CryptoAssumptionsD1.nullifier` and `GamesFor.nullifier` bounded `mass E.law (E.collision key salt)`, a probability on the experiment's own law, for billed programs `key`, `salt`.

After, `NullifierGameD1 sched target Q k t`: for every pair of programs `key`, `salt` (functions of the oracle table only) with billed work at most `t` on every table, `mass (gameLaw h Q) (collisionAt sched target key salt) ≤ level (t + Extract10.overhead h k)`, where `gameLaw h Q` samples the wallet keys and the table uniformly and independently, and the statement mentions only the schedule and the target. `Experiment.collision_le` derives the old bound on `E.law` by averaging over the coins; `redirect_serial_le` and `redirect_le` use it. The fixed-program instances `Poseidon2W24.collision` (`compose/Withdrawal.lean`) and `Poseidon2W24Pair.collision` (`funds11/NonVacuity.lean`) are now stated as `NullifierGameD1`, which is a stronger premise of those witness-only theorems than the bound for the one literal pair of programs they had before.

### 2.3 What `chronoConservation` proves

The bound `starkTerm Q k + shaTerm Q + epsP2Coll24Real (external + allowance)` has two proved terms and one assumed term. `starkTerm Q k + shaTerm Q` is proved from the verifier model (`soundness`). `epsP2Coll24Real (external + allowance)` is the Poseidon2 game applied to this experiment through the assumed judgment `paid`; its numerical form is the generic ideal-permutation capacity extrapolation, retained as an assumed named hypothesis, as for `OwnerNfPre` and `NullifierCR`. No claim in this record rests on a value of `external` or `allowance`.

## 3. Fix 8: the composed headlines

Before: `v2_composed_security_pin5 (rt : E.Runtime) (C : E.Coupling) (A : E.Reduction t) (crypto : E.CryptoAssumptionsD1 t) : E.Security t`. The field `reads` of `Experiment.Reduction` is not satisfied in any spend instance in the repository.

After: `v2_composed_security_pin5 (rt) (C : E.Coupling) (A : E.SerialReduction t) (crypto : E.GamesFor A) : E.Security t`, proved by `compose_of_serial`. `SerialReduction` has the field `serialEq` only, and `Satisfier10` builds one with a satisfying `GamesFor`. The same change applies to `v2_composed_security_of_sim`, `v2_composed_security_real_wallet`, `satisfier_security`, `spend_security` and `spend_security_linked`. The previous statements are kept as `v2_composed_security_pin5_opening`, `v2_composed_security_of_sim_opening` and `v2_composed_security_real_wallet_opening`. The premises of the game inside `GamesFor` are those of section 2.2.

## 4. Fix 11: the R9 gap

`xclient/closure_check.py` and `xclient/closure-sources.sha256` list the SHA-256 of the 419 files of `aspis-core`, `aspis-statement`, `aspis-prover`, `aspis-r1-cost-probe` and the root `Cargo.toml`, which is the build the Charon run of `emit.sh` takes as input (the manifest path `crates/aspis-r1-cost-probe/Cargo.toml`; `v2-browser-wallet` is not part of it). With `--replay` the script rebuilds the emission input from `git archive` of revision `494779e9bae` and `overlay.py`, and compares it with the manifest and with `candidate.sha256`. Result: the 419 files are byte-identical between the emission input and client R9. Two differences remain outside the emitted build: `Cargo.lock` (patch version of `serde_json`, 1.0.151 against 1.0.150; no `serde_json` identifier occurs in the emitted Lean, which the check tests) and `v2-browser-wallet/src/local_payment_v2.rs`, which is not a translated function. `pin_check15.sh` has a new check 11 calling the script. The real-wallet theorems cover the translated `client_wallet` and `wallet_driver` functions (the 44 functions of `xclient/functions.tsv`) only; the browser wallet, relayer and the rest of the wallet service are outside them.

## 5. Documentation fixes (1, 3, 9, 13, 15)

Open links. In the funds11/funds12 headlines the fields `genesis`, `history`, `roLogged`, `submittedOfSpend`, `postAuthHistory`, `chargeLe` and `paid` are open runtime or model links. They are discharged only inside the witness modules (`NonVacuity`, `Step3Discharge`, `Satisfier10`, `SatisfierSpend10`, `SpendLinked10`) for the pinned fixtures, and are hypotheses of every headline; none of them is a proved property of the deployed runtime.

Witness-only theorems. `satisfier_security`, `spend_security`, `spend_security_linked`, `link_record` and the Step 3 rows are non-vacuity witnesses: `h = m = k = 1`, work `256`, a constant adversary, a fixed-script client, and rows that are witness-only. They show that the premises of the headlines can be met together for one fixture; they are not a security result for any adversary, and the word "security" in their names does not describe their content. `link_record` takes `∃ cpi` (an executed call) as a hypothesis for any runtime other than the pinned withdrawal, where `signedInvocation` supplies it.

Completeness. `composed_noAcceptedPublication_le`, `fresh_driver_noPublication_bound` and `composed_real_withdrawal_joint` cover one payment, the honest prover, a fresh random-oracle table and no adversary, with failure probability about `2^-27.8`. They say nothing about an adaptive campaign. `composed_real_withdrawal_joint` covers the pinned withdrawal witness (`realPay`, `realArgs`) only.

## 6. Not done

Fix 10. `RealWalletExecution.observe_eq_drive` equates `PMF.pure (E.observe z.2 x log)` with `Client.drive … (record (E.plan x).client [] []) z.2 []`. For a client whose output depends on the prover result, `drive` binds `receipt H hooks j (s 0) d plan`, which runs the translated `attempt` and `store` hooks through `reserveRun`; showing the right side is a point mass equal to `E.observe` requires evaluating the pinned prover's `Result` values, which are built from the opaque extern constants of the translation. A stub hook would satisfy the structure but would not be the real prover, so it would not answer the audit. No satisfier was built; `Satisfier10` remains the fixed-script instance and is labelled so. The alternative named by the audit, restating `Experiment.observe` as a kernel (FIX11 obligation 4), is a change of the experiment interface and was not attempted here.

Fix 16. No transfer-shape or second-withdrawal joint completeness instance was built.

## 7. Fix 12: generated statements and records

`compose/Experiment.lean`, `compose/Compose.lean` and `compose/Live.lean` in this directory are now the text the cone build produces (`clientproof9/cone_build9.py` patch functions are the identity on the committed text); previously the repository held the unpatched statements and `cone_build9/10` rewrote them in the staged copy, so the audited statement was not the committed one. `audit10` (`unify10/audit_unify10.py`) now lists the new and changed headlines, and `AuditUnify10` and `AuditComplete11` ran with these sources (`auditfix/axioms.tsv`). `COUPLE12.md` records that `cone_build10.py` excluded `funds12.ComposedSoundness` and `funds12.Step3Discharge`; the driver in this tree lists `funds12.ComposedSoundness`, `Step3Discharge` and `Isolation` as targets and `couple12` in `REPO_LINEAGE_DIRS`, so that sentence is out of date and `UNIFY10.md` is consistent with the driver. A coherent replay of that cone has not been run (fix 14).

## 8. What ran

Focused compiles on the build host in a fresh object directory layered on the objects of the earlier replay through `LEAN_PATH` (nothing written into the earlier directory), each in its own capped scope (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`), one job at a time: 68 modules (the 67 dependents of `compose.Security` and `funds11.OrderedHistory`, plus the audit modules), all exit 0, swap 0, peak RSS at most 6.32 GB (`funds11/OrderedHistory`, 99.7 s), total about 575 s. Per target: `auditfix/runs.tsv`. Axioms: `auditfix/axioms.tsv`; none of `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`. The counts equal the earlier audit (74 for the funds headlines, 88 for `v2_composed_security_pin5`, 89 for the real-wallet and spend theorems, 3 for `Poseidon2OptionB3Game.bound` and `seqPoseidon2Break24_mass_le_game`, 7 for `collision_le`). The replay is a focused compile against cached objects, not a coherent release rebuild. `pin_check5.sh`: 38 passed; `pin_check15.sh`: 11 passed.
