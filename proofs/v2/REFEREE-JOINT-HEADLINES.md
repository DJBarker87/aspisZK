# Independent joint audit of the V2 headline theorems (`V2-PIN-5`, client `R9`)

Filed as `REFEREE-JOINT-HEADLINES.md`: `REFEREE-JOINT.md` already holds the earlier referee report on `JOINT.md` (other records link to it), so it is kept unchanged.

Auditor: Claude Sonnet, not an author of the audited modules. Source revision audited: `c5a005ea729` (branch `128-bit`). Read-only on proofs; no Lean build, no `#print` run. Everything below is **source inspection** of the committed `.lean` files, the Python patch scripts that generate the compiled text, and the committed axiom tables. Measured: `bash docs/v2-128/pin_check5.sh .` gave 38 passed, 0 failed; `bash docs/v2-128/pin_check15.sh .` gave 10 passed, 0 failed. The committed axiom tables (`unify10/axioms.tsv`, `complete/axioms-audit11.tsv`, `funds12/axioms.txt`, `couple12/axioms.txt`, `link10/axioms.tsv`, `clientproof10/axioms.tsv`) contain no `sorryAx`, `Lean.ofReduceBool` or `Lean.trustCompiler`; I did not regenerate them.

The objective is more than 128 bits of classical security without grinding. Section 3 shows that the level-form redirect bounds correspond to 126.4, 127 and (against adversary queries) about 114.5 bits, and that the composed claims rest on premises that no satisfier discharges for a real prover-driven wallet. Nothing in this audit lowers the target.

## 1. Verdicts

| Headline | Verdict | Fixes |
|---|---|---|
| `Funds12.v2_theoremA5_pin5`, `_call` | ACCEPT-WITH-FIXES | 1, 2, 3, 4, 14 |
| `Funds12.v2_theoremB6_pin5` | ACCEPT-WITH-FIXES | 1, 2, 3, 5, 6, 9, 14 |
| `Funds12.v2_theoremB6_pin5_level` | ACCEPT-WITH-FIXES (do not cite as 128-bit) | 5, 6, 7 |
| `Funds11.v2_theoremA5_pin5`, `v2_theoremB6_pin5` | superseded by funds12; no separate verdict | 13 |
| `Compose.v2_composed_security_pin5` | ACCEPT-WITH-FIXES as a model theorem; REJECT as a 128-bit headline | 6, 7, 8, 12 |
| `RealWallet10.v2_composed_security_real_wallet` | ACCEPT-WITH-FIXES | 8, 9, 10, 11, 12 |
| `RealWallet10.real_wallet_privacy10` | ACCEPT-WITH-FIXES | 9, 10, 11, 12 |
| `SatisfierSpend10.v2_composed_security_real_wallet_serial` | ACCEPT-WITH-FIXES | 9, 10, 12 |
| `SatisfierSpend10.spend_security` | ACCEPT as a non-vacuity witness; not a security headline | 9, 12 |
| `SpendLinked10.link_record` | ACCEPT-WITH-FIXES | 12, 13 |
| `SpendLinked10.spend_security_linked` | ACCEPT as a non-vacuity witness; not a security headline | 9, 12 |
| `Complete.composed_noAcceptedPublication_le` | ACCEPT-WITH-FIXES | 15 |
| `Complete.composed_real_withdrawal_joint` | ACCEPT-WITH-FIXES | 15, 16 |

Numbered fixes are in section 6.

## 2. Premise classification (item a)

Classes: P = proved in the cone; ROW = adopted owner row; CRYPTO = named cryptographic assumption; DEV = named device premise (`HonestDeviceAllocations`, `VerifierAllocations`, `WalletOutputDeterministic`); OPEN = open link or modelling boundary.

**`v2_theoremA5_pin5` / `_call` (funds12).** `GenesisExecutedTraceRuntime` (`funds12/CpiContext.lean:1446`) fields:
`sdk : AdoptedV1SdkRows24` ROW (V1 SDK/SPL rows, owner 20 Dec and earlier);
`alloc : VerifierAllocations` DEV;
`genesis : ∀ s, ∃ sPre, As2iGenesis24 …` OPEN (a statement about every sample of the experiment, including adversarial ones; it is what the pool execution model must satisfy);
`history : ∀ s, PhysicalHistoryW24 …` OPEN (same remark; the Pool model's physical execution);
`roLogged : ∀ s q ∈ spends, VerifierRoLogged24 …` OPEN (equivalent to `SHA H ∧ TraceSound H z ∧ TraceContains`; this is the random-oracle instantiation of the SHA-256 calls of the executed verifier);
`submittedOfSpend` OPEN (every settled spend's executed call is one of the `k` calls in `G.submittedCalls`; a game-definition boundary, but it ties the model's `k` to the real settled transactions and is not proved);
`Asq2VerifierCpiRow24` is used inside `acceptedW24On_of_genesis_history` (ROW, the 20 Dec/21 Dec adopted readback row).
`ctx : GenesisOrderedNoteContext`: `postAuthHistory` OPEN, `chargeLe` OPEN (a bound on the ledger transcript's Poseidon2 charge), `poseidon2 : Poseidon2OptionB3Bound E.law …` CRYPTO in name, but see fix 2.

**`v2_theoremB6_pin5` (funds12)** adds `C : E.Coupling` (OPEN modelling premise: `honest`, `model`, `marginal`, `asks`; `marginal` is a `Close … 2^-211` statement after the cone patch, see section 5), `paid : wireAccounted` (the extractor's work is accounted in an abstract `Meter`; OPEN game-definition boundary), `pre : OwnerNfPre meter` and `cr : NullifierCR meter` (CRYPTO, owner decision 10 Dec "standard assumptions named, bounded, cited"; these quantify over every law, algorithm and work bound, which is the correct game form).

**`Compose.v2_composed_security_pin5`.** `rt : E.Runtime` (`compose/Security.lean`, patched statement in UNIFY10 section 1): `sdk` ROW, `alloc` DEV, `history` OPEN, and `replay : ∃ cpi, (executed call exists) ∧ (every executed call matches a client submission and is logged)` OPEN (the "∃ cpi executed-call field" that UNIFY10 section 6 lists). `C : E.Coupling` OPEN. `A : E.Reduction t` OPEN (see fix 8). `crypto : E.CryptoAssumptionsD1 t`: `Extract10.Pre` and `Extract10.PRF` are CRYPTO games; the `nullifier` field is a bound on `mass E.law (E.collision key salt)` for the experiment's own law (fix 2).

**`real_wallet_privacy10`, `v2_composed_security_real_wallet`.** Add `exec : RealWalletExecution` (OPEN/DEV: `observe_eq_drive` equates `PMF.pure (E.observe …)` with `Client.drive …`, which forces the worker scheduling distribution to be a point mass; this is the named premise `WalletOutputDeterministic` of `complete/SchedulerDeterminism.lean`), `alloc : HonestDeviceAllocations10` DEV, `published : DurablePublicationContract` DEV, `honest : HonestInputPrecondition10` P (discharged on the pinned withdrawal witness).

**`spend_security`.** Adds `hist`, `vis` (derived from the Step 3 record in `link_record`), `crypto : CryptoAssumptionsD1 256` for the toy experiment `E1`.

**`link_record`, `spend_security_linked`.** Add the Step 3 rows `Environment`, `TokenCalls`, `PageCalls`, `Creation`, `VerifierLiveness`, `RegistryAuthCalls`, `sysvarLivenessRow`, and `spec : SHA (extendLog poolContinuation)`. These are liveness/witness rows. The owner decision of 16 December allows them for witnesses only; they appear here only in witness theorems, which is acceptable, but then these two theorems are not security statements (fix 9).

**`composed_noAcceptedPublication_le`, `composed_real_withdrawal_joint`.** `HonestDeviceAllocations lo hi`, `VerifierAllocations` DEV; the joint instance fixes `u`, `valid`, `pub_v`, `o` and `CommonCaller` to the wallet's own statement (`WalletCaller.lean`).

## 3. No hidden conclusion, joint satisfiability, arithmetic (items b and c)

### 3.1 Premises that restate the conclusion

* `Poseidon2OptionB3Bound E.law ops events extW external allowance` (`funds11/OrderedHistory.lean:480`) is the statement `mass E.law (wins24 …) ≤ epsP2Coll24Real (external + allowance)`. `chronoFailure_mass_le` then bounds the chronological-conservation failure by `starkTerm + shaTerm + epsP2Coll24Real(external+allowance)` by adding `missed_le` to exactly this premise (the final `linarith only [hUnion, missed_le, hP2]` in `funds11/ComposedSoundness.lean`). The third term of `chronoConservation` is therefore the premise itself. The premise is a bound on the probability of an event under the experiment's own law; it has no work meter and no quantification over adversaries, and `external` is a free number not linked to any work performed in the experiment. This is the same shape as a CR assumption only if `external` is read as a budget that the adversary respects, and the theorem does not enforce that. By contrast `OwnerNfPre`/`NullifierCR` (`redirect2/OwnerGame.lean:146,160`) quantify over `d μ a t` with `within meter`, which is the correct game form.
* `CryptoAssumptionsD1.nullifier` (`compose/Security.lean:194`) has the same defect: `mass E.law (E.collision key salt) ≤ level (t + overhead)` is an assumption on the experiment's law, so `resistance`'s term is again assumed, not reduced. In the funds12 B6 path this field is replaced by `NullifierCR meter`, which is fine.
* `submittedOfSpend` and `roLogged` do not restate the conclusion but carry the real-to-model link for every settled spend; they are the open links the theorems are conditional on.

### 3.2 Satisfiability

* `Satisfier10` (CP10FIX) builds one `Experiment`, `Runtime`, `Reduction`, `RealWalletExecution` and `DurablePublicationContract` for the real withdrawal witness. The instance is **not real-shaped** for the wallet premises: the file states that the client is "a fixed script of `Npriv` payment requests followed by `Qpriv` oracle asks of one fixed string"; its output does not depend on the prover, so `Client.drive` is a point mass trivially. The pool history is empty, so `Runtime.replay` and `Reduction.reads` hold vacuously. Therefore `observe_eq_drive` is not shown satisfiable for a client that uses the real prover result, which is the case the wallet theorem is meant to cover.
* `SatisfierSpend10.S1` is the same fixed-script client with `h = m = k = 1`, `Q = Qpriv`, a constant adversary (`queries := keyAt full`), and `crypto : CryptoAssumptionsD1 256`. The theorem `spend_security` proves `E1.Security 256` for that toy experiment. It shows the Runtime premise can be met with one spend; it does not show the premises jointly hold for an adaptive adversary with campaign parameters (`Npriv = 2^20`, `k = 2^20`).
* `SatisfierSpend10` itself records: "`reads` for the withdrawal fixture states that the witness the extractor returns … opens to the wallet's key and salt. No record in the repository proves that" (`OpensLiteral`). Hence `A : E.Reduction t`, the premise of `v2_composed_security_real_wallet` and `Compose.v2_composed_security_pin5`, is **not** shown satisfiable for the spend instance. The satisfied form is `SerialReduction`/`GamesFor` (`v2_composed_security_real_wallet_serial`).
* `link_record` derives `hist` and `vis` for the pinned withdrawal from `jointWithdrawalClosed` and `invokedOn_unique` (`funds12/CpiContext`), so the previous `TwoSliceAgreement` premise is genuinely discharged for the pinned withdrawal (UNIFY10 section 2). The `∃ cpi` field remains a hypothesis for any other runtime.
* `composed_real_withdrawal_joint`: the premises reduce to the two named allocation hypotheses, `CommonCaller` is constructed (`WalletCaller.commonCaller_pubV`), and `realHonest` discharges `HonestInputPrecondition10`. This is real-shaped for one pinned withdrawal. It is a completeness statement for an honest prover on a freshly sampled oracle table, with no adversary.

### 3.3 Arithmetic

All figures recomputed with exact rationals or binary64 as noted (python run on the committed constants; not committed as a script because it is a ten-line check).

* Privacy: `privacyLimitWithSeed = 620901/10^45 + 2^-211`. `-log2 = 130.2428`. Bounds `620900/10^45 < · < 620902/10^45 < 2^-130` (7.34e-40) hold. The statement is a statistical distance at the fixed campaign `Npriv = 2^20`, `Qpriv = 2^96`; it is a failure probability at that budget, not a work-normalised figure. As stated in `README.md` ("statistical distance bound") it is correctly labelled; it must not be shortened to "130.24-bit security".
* Per-proof soundness: `starkTerm Q k = Q·2^(-668/5) + k·2^(-267/2)` is `Q·2^-133.6 + k·2^-133.5`. `shaTerm Q = (C(Q,2) + Q(Q+1))/2^256`. With `W = Q` (one unit per query) and `k = 2^20`, `log2(Q/(starkTerm+shaTerm))` is 133.60 for `Q ≤ 2^110`, 133.24 at `2^120`, 129.34 at `2^126`, 128.38 at `2^127`. The A5 claim is therefore at least 128 bits only for `Q` up to about `2^127`; the theorem has no range hypothesis (fix 4). Nothing in the theorem restricts `Q`, `k` against `Qpriv`, `Npriv` (fix 6).
* Chronological conservation: `epsP2Coll24Real(external+allowance)` with the 5-game bound `~ 2t²p^14/p^24` (about `2^-117` at `t = 2^96`) and the proved dominance by `min 1 (t/2^128)` for `t ≤ 2^128` (`funds11/OrderedHistory.lean`). Arithmetic consistent; premise form as in 3.1.
* Redirect, B6 (`openingBound`): with `Q = Qpriv = 2^96`, `N = k = h = m = 2^20`, `U = 3840·Q`, work `t = U + 5912(Q + 1124N) + 99014419355k` is `2^109.25`. `ownerBound(t) = 2^-179.16`, `crBound(t) = 2^-91.50`, so `openingBound = 2^-91.50`; the term `1369N(Q+1124N)/2^256` is `2^-129.58`; `overheadPriv` is dominated by the `2^-130.24` privacy term. The B6 redirect conjunct is thus a probability of `2^-91.5`, dominated by `crBound`, a birthday-shaped term `t²p^14/p^24` under the ideal-permutation capacity extrapolation. The docstring of `OwnerNfPre` itself says this extrapolation is "beyond the cited generic definitions" and that the redirect claim is "128-bit class". Under the contract (section 2 of `AGENTS.md`) this is evidence at the adopted assumption, not a 128-bit work-normalised result; it also assumes Poseidon2 width 24 is as strong as an ideal permutation at `2^109` work, which is stronger than its 128-bit design target.
* Redirect, level form (`variable_redirectOn_level_le_executed`, `B6_level`): bound `overheadPriv + 2·level(t)` with `level t = min 1 (t/2^128)`. In terms of the reduction work `t` this is `t/2^127`: **127 bits**. In terms of the adversary's `Q` queries, `t ≥ 5912·Q`, so `Q/ε ≈ 2^128/(2·5912) = 2^114.5`; per submission `t ≥ 99014419355 = 2^36.53`, so `ε ≥ 2^-90.5` per submission under this bound. At the campaign point `2·level(t) = 2^-17.7`. The level-form theorem therefore does not give more than 128 bits for any reading, and in an adversary-work reading it gives about 114.5 bits (queries) and 90.5 bits (submissions).
* `Compose.Experiment.Security.resistance`: `starkTerm + shaTerm + 3·level(t + overhead)`. Asymptotically `t/ε = 2^128/3`, **126.4 bits**, and `t` is the free cost of the premise `A : E.Reduction t`.
* Completeness: `(897443/10^7)^8 = 4.21e-9` (`2^-27.8`), `+ 8/2^70 + (620901/10^45 + 2^-211) + 620901/10^45 + 2^-179`. Arithmetic consistent. It is a failure probability of one honest proof for one payment on a fresh table, not a campaign bound and not a security level.

## 4. Before and after records (item d)

* **UNIFY10, `Runtime.replay`.** The old premise (`∀ c, Invoked q c → c.actual → …`) implies the new one (`Runtime.ofReplayAll`, which I read), so the change is a genuine weakening of the premise (stronger theorem) for `E.Runtime` consumers. The new field contains the explicit existence of an executed call `∃ c, InvokedAt … ∧ c.actual`; this is what `AcceptedW24On` supplies in the Genesis structures, but for plain `E.Runtime` it is a hypothesis. UNIFY10 states this correctly.
* **`jointWithdrawal`, `jointWithdrawalClosed`: iff replaced by implications.** The equivalence `F.Runtime ↔ Agreement` is gone; only `Agreement → F.Runtime` and an existential remain. For non-vacuity this suffices, but the earlier results showing `Runtime` is not stronger than the agreement premise no longer follow. No headline depends on the reverse direction. Not silent: listed in UNIFY10.
* **`Linked.Withdrawal.Visible` replaced by `∃ id accounts, VisibleAt`.** Weaker premise; sound change; affects witness theorems only.
* **B6 privacy constant.** `privacyLimit → privacyLimitWithSeed` (+`2^-211`) is paired with the change of `Coupling.marginal` from an equality of laws to `Close … seedCollisionLoss`. The patch is in `clientproof9/cone_build9.py` (`patch_experiment_lean`); the privacy proof then uses `C.marginal.trans hrun` and `privacyLimit < 620901/10^45`. I checked that step by reading: consistent. It is a constant change in the conclusion plus a weaker coupling premise, not a weaker claim.
* **COUPLE12.** `wireAccounted` now takes `simWorldLaw12` (balanced simulator). COUPLE12 correctly records that `Meter` is abstract, so this is a different premise, not a weaker one. The statement of `Close_interact12_coupled` has the same loss expression as the unbalanced version. I did not re-derive the generator `gen_simoracle12.py` renaming, which COUPLE12 says is regenerated and `cmp`-checked.
* **FIX11, `SeedRejected` and `HonestCollision`.** Both are redefined (`failedSeed` outcome; `PathCollision (finish e0 W L)`), with the old events marked as differently-bounded. I agree with FIX11 that the old all-attempts event was not bounded anywhere. The new `2^-179` collision term uses the seed-transfer term `2^-180` and a birthday term `2^-203`; arithmetic consistent.
* **FIX12.** `CommonCaller` is stated for the verifier-typed copy `pubV`; the relation to the prover's `Builder.pub` is by identical field values and `supplied_slicesV = publicBytes`. The link through `u.pub.encode_public_bytes` in `hpub_ex` ties the two. Acceptable.
* **Silent change found.** The committed files `compose/Experiment.lean`, `compose/Compose.lean`, `compose/Live.lean` and `MerkleTreeRefine.lean` are not the compiled text: `clientproof9/cone_build9.py` and `clientproof10/cone_build10.py` rewrite them (privacy constants, `Coupling.marginal`, `Security.privacy`, balanced `Wire.interact12`, `OraclePair`). The committed `compose/Experiment.lean` still says `Close … privacyLimit` and `marginal` as an equality; the statements that carry the headlines exist only in the generated text. This does not weaken a claim, but a reader of the committed `Security` structure sees a different statement from the one proved (fix 12).

## 5. Pin targeting (item e)

* Verifier, Prover and Pool Lean translations: UNIFY10 and `funds12` name `323ccaad`, `6dd16b61`, `5b6689ea`; `pin_check5.sh` passes (38/38) and records the ELF hashes `72256713`, `48502802`.
* Client `R9` (`pin_check15.sh`, 10/10): the check asserts `xclient/raw.sha256 == pin11/raw.sha256`, i.e. the **Lean `AspisV2Client` emission is the one made from the `V2-PIN-5R5` sources** (`AspisV2Client/Funs.lean` `dd53cea7`). `xclient/candidate.sha256` hashes `v2-browser-wallet/src/local_payment_v2.rs` as `f58c50f5…`, whereas `pin15/folded-client.sha256` has `1c434751…` for the same file; `crates/aspis-r1-cost-probe/src/f5w24_prover.rs` is unchanged (`97a0f763`). `xclient/functions.tsv` lists no function from `local_payment_v2.rs`, so the translated functions appear to come from files that did not change; I did not diff the emission roots against R9 and no check in `pin_check15.sh` asserts it. The wallet theorems (`real_wallet_privacy10` and the rest) therefore model the translated `client_wallet`/`wallet_driver` functions, not the R9 wallet crate (JSON, RPC, encryption, R4 canonicality wrappers) nor the JavaScript/WASM worker code, and they are tied to R9 only by unchanged-source hashes of one file, not by a replay on R9 sources (fix 11).
* The cone build is not a release replay: UNIFY10 states about 25 incremental resumes with previously compiled objects. COUPLE12 states `cone_build10.py` still excludes `funds12.ComposedSoundness` and `funds12.Step3Discharge`, while UNIFY10's table lists the `Funds12.*` headlines with 74 names; those funds12 rows were produced in the separate `couple12` package against partly finished unify10 objects. The completeness package (`fix11`) is a third package and FIX11 records that `AuditFresh10` does not audit it. There is no single build whose closure contains funds12 B6, the real-wallet theorems and the completeness headline (fix 14).

## 6. Numbered fixes

1. Reclassify the funds12 `submittedOfSpend`, `roLogged`, `genesis`, `history` and `postAuthHistory` fields in every headline docstring and in `README.md` as open runtime/model links (not "proved"); state in one table which are discharged only for the pinned fixture.
2. Restate `Poseidon2OptionB3Bound` and `CryptoAssumptionsD1.nullifier` as games over every law and algorithm with a work meter (as `OwnerNfPre`/`NullifierCR` are), or state explicitly that the `epsP2Coll24Real` term of `chronoConservation` and the nullifier term of `resistance` are assumed bounds on the experiment's own law. Add a hypothesis tying `external` and `t` to the experiment's actual work; otherwise the third term is the premise.
3. Add a premise-versus-conclusion statement for `chronoConservation`: which terms are proved (`stark + sha`), which are assumed (Poseidon2).
4. Add the valid range of `Q` and `k` to the A5 statement or its docstring: `starkTerm + shaTerm` gives at least 128 bits (work `Q`) only for `Q ≲ 2^127`; the figure at `Q = 2^126` is 129.3, not 133.6.
5. Do not describe the B6 redirect conjunct as 128-bit. State it as `2^-91.5` at the campaign point under the ideal-permutation capacity extrapolation of `OwnerNfPre`/`NullifierCR`, and name the extrapolation as a retained assumption stronger than the 128-bit design level.
6. State the relation of `Q` to `Qpriv` and of `h, m, k` to `Npriv`: `overheadPriv` is computed at `Qpriv = 2^96`, `Npriv = 2^20`, the satisfiers use `Q = Qpriv` and `h = m = k = 1`, and no theorem carries `Q ≤ Qpriv` or `k ≤ Npriv`.
7. Correct the level-form claims: `B6_level` gives 127 bits in the reduction's work and about 114.5 bits (queries), 90.5 bits (per submission) in the adversary's work, because of the extractor cost `5912(Q+1124N) + 99014419355k`; `Security.resistance` gives 126.4 bits. Either mark these theorems as "128-bit class with the loss factor stated" or find a stronger primitive-level assumption; do not use them for a ">128 bits" claim. Per `AGENTS.md` section 2 this is a correction of reporting, not a change of target.
8. Replace `A : E.Reduction t` in the two composed headlines by `SerialReduction` plus `GamesFor` (the form that is satisfied), or prove `OpensLiteral` for the pinned fixture; as stated the `reads` field is unsatisfied in every spend instance in the repository.
9. Label `spend_security` and `spend_security_linked` as non-vacuity witnesses with `h = m = k = 1`, work `256`, a constant adversary and a fixed-script client; remove "security" from their descriptions in the records.
10. Provide a satisfier of `RealWalletExecution` (and of `WalletOutputDeterministic`) for a client whose output depends on the real prover result; the present satisfier does not exercise the premise it is cited for. If determinism cannot hold for the real scheduler, restate `Experiment.observe` as a kernel (FIX11 obligation 4).
11. Close the R9 gap: add to `pin_check15.sh` a check that every source file listed in `xclient/roots.sh` closure is hash-identical between `xclient/candidate.sha256` and the R9 tree, or re-emit `AspisV2Client` on R9 sources. State in `README.md` that the real-wallet theorems cover the translated `client_wallet`/`wallet_driver` functions only.
12. Commit the generated (patched) text of `compose/Experiment.lean`, `Compose.lean` and `Live.lean` as the audited statements, or add the patches' effective statements to a record; run `audit10` over the complete package. Reconcile `UNIFY10.md` (funds12 headlines in the unified table) with `COUPLE12.md` (cone driver still excludes them).
13. For `link_record`, record that `∃ cpi` remains a hypothesis for any runtime other than the pinned withdrawal, and that the Step 3 rows are witness-only; do not cite the theorem as a security result.
14. Before any release claim, run one coherent replay containing `funds12`, `couple12`, `complete`, `link10` and `clientproof10` on one object directory, then one axioms audit with `audit10` extended to all headlines in this report, per `AGENTS.md` sections 6 and 8.
15. State the scope of the completeness headlines: one payment, honest prover, fresh random-oracle table, no adversary, failure probability `2^-27.8`; remove any implication that it covers an adaptive campaign.
16. `composed_real_withdrawal_joint` covers only the pinned withdrawal witness (`realPay`/`realArgs`); add a transfer and a second withdrawal shape before using it for "wallet completeness".

## 7. What ran and what remains

Ran: `pin_check5.sh` and `pin_check15.sh` (both clean, 38 and 10 checks); source reads of `funds12/{ComposedSoundness,VariableRedirect,CpiContext}.lean`, `funds11/{ComposedSoundness,OrderedHistory}.lean`, `compose/{Experiment,Security,Compose}.lean`, `clientproof10/{RealWalletCoupling10,SatisfierSpend10,Satisfier10}.lean`, `link10/SpendLinked10.lean`, `complete/{ComposedComplete,WalletJoint}.lean`, `redirect2/OwnerGame.lean`, the cone patch scripts, UNIFY10, FIX11, FIX12, COUPLE12; rational arithmetic for section 3.3. Not run: any Lean compile, `#print axioms`, any build-host job. Reused: the committed axiom tables.

Remaining: fixes 1 to 16; the release replay; a statement for the redirect and ledger terms in the work metric.
