# Independent referee report: non-vacuous PIN-3 composed model (`MODEL5`)

Verdict: **ACCEPT-WITH-SCOPE**. All `1,324` modules of [SELECTION-MODEL5.tsv](replay/SELECTION-MODEL5.tsv) compile cleanly from an empty object directory against the head tree (`6a3538520e3`, `AspisV2.Funs fe9969cc`) once scheduled in true source-import order, with `0` Lean proof errors, `0` sorries, `0` swaps, peak RSS `6,550,552 KiB` (`model5.ReplaySemantic`), and `106 / 106` `#print axioms` rows across all `23` `model5.*` modules matching [model5/axioms.tsv](model5/axioms.tsv) identically under standard Lean axioms only (**measured**). Our audit confirms that `withdrawal_accepts_proved` proves `V2.Campaign.Pin3.accepts 1287 Withdrawal.view.1 Withdrawal.offer` genuinely for the frozen `65,372`-byte withdrawal (`5406a314`) without any kernel shortcut, that `HelperRefine.localSteps_proved` discharges `Faerie.LocalSteps` unconditionally against frozen PIN-3 `FGProver.Funs` (`54792cd6`), and that `nonvacuous_secure_running`, `nonvacuous_secure_source`, and `nonvacuous_secure_translated` instantiate all three Model5 composed theorems at `n = 1` with zero free premises and `acceptedSpends Withdrawal.testKeys Withdrawal.view = [0]` (**proved**).

Five scope conditions and minor repairs govern this acceptance:

1. **Manifest topological-order bug in `build_manifest.py` and `SELECTION-MODEL5.tsv`.** In [build_manifest.py](replay/build_manifest.py#L342-L348), `load_observe_specs` attaches `Branches`, `BranchBind`, and `RowCase` to `Observe5`, `Observe11`, and `Observe31` instead of `Observe4`, `Observe10`, and `Observe30` (misreading [histories.py](refine/histories.py#L92-L94) by one). As a result, scheduling from `build_manifest.py` fails immediately at `Observe10` (`unknown module prefix 'BranchBind'`, exit `1`, `0.43 s`, **measured**), and a sequential replay of [SELECTION-MODEL5.tsv](replay/SELECTION-MODEL5.tsv) places `Observe30` at order `880` before its own import `RowCase` at order `882`. Fixing those three indices in `build_manifest.py` and regenerating the manifests is required for unattended sequential replay.
2. **Stale PIN-2-cache receipts and minor prose inaccuracies in `MODEL5.md`.** The receipts in [model5/checks.tsv](model5/checks.tsv) and [MODEL5.md](MODEL5.md) were recorded against the superseded PIN-2 verifier object `AspisV2.Funs d43f8547` (alongside `Model4RefProbe`, which imports `model.Bounds` outside `SELECTION-MODEL5.tsv`) and quote the superseded manifest digest `c2398450...` rather than head `db562e4b...`. In addition, `MODEL5.md` refers to sentinel "lane 0" (`line 19`), "change sentinel or derived-salt sentinel" (`line 9`), returning "`none`" (`line 11`), and "two 211-row groups" (`line 32`), whereas the formalisation checks commitment **lane 9** (input, change, and for transfers recipient commitments), returns `Outcome.sentinelAbort`, and verifies the `139` copy links in `COPY_LINKS_24` across `16` pattern arms.
3. **Mixed prover emissions in the transitive `SELECTION-MODEL5.tsv` closure.** Although `model5.*` uses only the PIN-3 prover emission `FGProver.Funs` (`54792cd6`), the upstream import chain through `priv3.Secure`, `model.Hypotheses`, `Aborts`, and `ProverBase` still pulls the historical PIN-2 prover emission `AspisV2Prover.Funs` (`4dced9af`) onto the same `LEAN_PATH` alongside PIN-3 `AspisV2.Funs` (`fe9969cc`) and `FGProver.Funs`. All three coexist cleanly with zero symbol clashes, yet the full closure is not yet a single-pin PIN-3 closure.
4. **Non-vacuity scope of the `n = 1` instance.** As `MODEL5.md` notes, `inst_workAccounting5` and `inst_cryptoAssumptions5` discharge the work meters for `build5` using the proved `<= 2^-512` view-match probability (`mass_simWorldLaw_seen_view_le`) for the fixed withdrawal observer together with empty `poolDeposits`, empty `priorSpends`, and `dupClaim = none`. In `sourcePremises5`, `actual` is the model execution `executeWith traceOrder` rather than a translated Rust prover, and `sentinelAbortMass_lt_one` proves only `q <= 1 - 1 / p^10 < 1` in Lean (the `~2/p` withdrawal abort mass is estimated).
5. **Meaning of `Live.modelBound = 2^-122.4` at `n = 1` and release target status.** The proved enclosure `1588 / 2^133 < Live.modelBound 1 1287 1 1 1 1 < 1597 / 2^133` (`2^-122.366`) is an unnormalised campaign failure probability over `2,411` total SHA-256 reads (`133.60` bits per total read, `132.70` bits per observer query), which aligns with the per-read STARK/IOP target under the 128-bit class reading while leaving the stricter submission-unit crossing (`2^116.79`), SHA-256 birthday saturation (`Q >= 2^128`), and the unproved sentinel abort mass `q` as recorded limits.

**Target not yet established.** The V2 objective remains more than `128` bits of classical security without grinding within `1,300,000` compute units (CU) for verification and settlement in one Solana transaction after proof staging. Establishing that contract still requires fixing the `build_manifest.py` topological ordering, proving accepted-run verifier refinement against the pinned verifier translation and Pool funds-preservation refinement against the pinned pool translation, replacing the non-vacuity work meters with concrete Poseidon2 hardness and work-accounting bounds for general campaigns, addressing SHA-256 birthday-scale binding and stateful multi-hop schedules, and completing a unified single-pin release manifest replay.

Throughout this report, quantities are labelled as **measured** (observed directly from Lean, Python, or shell executions locally or on `BUILD_HOST`), **calculated** (derived by exact rational or byte arithmetic), **estimated** (derived under heuristic cryptographic assumptions), or **proved** (established by the Lean 4.36.0-rc2 kernel or direct source inspection).

## 1. Pre-audit gate, manifests, and lexical scan

Before running any build, I ran `bash docs/v2-128/pin_check4.sh .` at head commit `6a3538520e3830f534f8149544a24cb9c78653ae` on branch `v2-128-model5ref`. The gate exited `0` with `35 passed, 0 failed` (**measured**), confirming base Rust commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` and all untouched V2-PIN-3 artefact digests in `v2-pin3.sha256` (32 files, with `FAERIE-V2.md` updated for PIN-4). Running `python3 -B docs/v2-128/replay/build_manifest.py --check` exited `0` (`OK: SELECTION-MODEL5.tsv matches the PIN-3 model5 sources`, `SELECTION-MODEL5.tsv` SHA-256 `db562e4b82b74b0a534fdf5a155e26fbbe777d5f8b578a3a0e7bb52db07b87c4`, `1,324` compiled modules and `27` order-0 inputs, **measured**), and `python3 -B docs/v2-128/model/evaluate.py --check` exited `0` (`Verified nine exact V2Model.modelBound rows`, **measured**). Running `python3 -B docs/v2-128/model4/fixture.py` exited `0` (`1024 rows, 113/139 enabled links, 41 frames, 21 openings, 1287 hash inputs`, **measured**), confirming that [model4/withdrawal.bin](model4/withdrawal.bin) has SHA-256 `5406a31451950239062bfde2be949c4356628421c6dbb541b08e20f745a5d628` matching `pin3/pin3-fixtures.tsv`.

A comment-stripped lexical scan across all `23` Lean files in `docs/v2-128/model5/` returned `0` occurrences of `sorry`, `sorryAx`, `admit`, `axiom`, `native_decide`, `ofReduceBool`, `trustCompiler`, `unsafe`, `implemented_by`, `extern`, or `partial` outside `#print axioms` commands (**measured**).

## 2. Clean-cache recompile of the full `SELECTION-MODEL5.tsv` closure against `fe9969cc`

Inspection of the prior build directory on `BUILD_HOST` confirmed the concern raised in commit `6a3538520e3`: the historical `MODEL5` compile receipts in [model5/checks.tsv](model5/checks.tsv) linked `AspisV2/Funs.olean` against the old PIN-2 verifier object (`d43f8547`) while loading `FGProver/Funs.olean` from the PIN-3 build (`54792cd6`).

To recompile the entire `1,324`-module selection cleanly against the head tree (`6a3538520e3`) without reusing any prior project `.olean` file, I staged all `1,324` modules into a fresh sibling directory on `BUILD_HOST` under `BUILD_USER` using pinned Lean `4.36.0-rc2` (`b35cb10cf2ce`), pinned Aeneas (`0d21a9ec7bbb`, `Aeneas.olean` `1847435c5582`), pinned PIN-3 `AspisV2` (`Types` `644ae3cea585`, `FunsExternal` `85c5228cd0f1`, `Funs` `fe9969ccac47`), PIN-3 `FGProver` (`64554ceeec5f` generated via `model4/emission.py` from `54792cd6`), `Observe1..48` generated from `fe9969cc` via `refine/histories.py`, and the PIN-2 `AspisV2Prover` files pinned in `SELECTION-MODEL5.tsv` (`4dced9af8d93`). All `1,324 / 1,324` staged `.lean` files matched their exact SHA-256 digests in [SELECTION-MODEL5.tsv](replay/SELECTION-MODEL5.tsv) before compilation began (**measured**). Every `lean -j1 -M7000 -DElab.async=false` invocation ran from an empty target object directory (`LEAN_PATH` containing only that directory plus pinned Aeneas and Mathlib) inside its own `systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` cgroup (at most `3` concurrent workers, `24 GiB` combined `MemoryMax`).

### 2.1 Pass 1 failure: off-by-one `Observe` dependencies in `build_manifest.py`

In Pass 1, scheduling modules from `build_manifest.py`'s computed dependency map produced exactly one failure across the entire `1,324`-module graph (**measured**):

- **`Observe10` (`generated-refine-emit`, SHA-256 `9957bcba97fd`): exit `1`, `0.43 s`, `1,362,016 KiB` RSS, `0` swaps.** Compiler error: `Observe10.lean:1:0: error: unknown module prefix 'BranchBind'`. This failure blocked `344` downstream modules, while all `979 / 979` remaining unblocked modules compiled with exit `0`, `0` swaps, and peak RSS `5,766,624 KiB` in `1,471.40 s` elapsed (including `AspisV2.Funs fe9969cc`, `AspisV2Prover.Funs`, `FGProver.Funs`, `Base`, `Branches`, `BranchBind`, and `RowCase`).

Root cause (**proved** by direct inspection): in [refine/histories.py](refine/histories.py#L92-L94), line `93` inserts the current group into `groups` before line `94` tests `len(groups) == 4`, `10`, and `30`, so `Observe4.lean` imports `Branches`, `Observe10.lean` imports `BranchBind`, and `Observe30.lean` imports `RowCase`. In [replay/build_manifest.py](replay/build_manifest.py#L342-L348), `load_observe_specs` assumes `len(groups) == k - 1` and attaches those imports to `Observe5`, `Observe11`, and `Observe31` instead. Consequently, [SELECTION-MODEL5.tsv](replay/SELECTION-MODEL5.tsv) places `Observe30` at order `880` before its own import `RowCase` at order `882`, so even a strict sequential replay of the manifest fails at `Observe30`.

### 2.2 Pass 2 completion: `1,324 / 1,324` green in true import order

Re-parsing the actual `import` statements of the `345` remaining modules (`Observe10` plus its `344` blocked dependents) and continuing inside the exact same clean object directory compiled all `345 / 345` remaining modules with **0 failures** and **0 swaps** in `1,224.86 s` elapsed (`Observe10..48`, `ObserveRules`, `ExplicitState eabb27fc`, `ExplicitVerifier`, `MeterTranscript`, `Campaign`, `Priv3.*`, all `model4.*` modules including `WireAudit` and `WorkBounds`, and all `23` `model5.*` modules, **measured**). Across all `1,324 / 1,324` modules compiled from scratch against `AspisV2.Funs fe9969cc`, summed single-file wall time was `6,333.40 s`, peak RSS was `6,550,552 KiB` (`model5.ReplaySemantic`), and swaps were `0`. For the `23` `model5.*` targets alone, summed single-file wall time was `405.47 s` with peak RSS `6,550,552 KiB` and `0` swaps.

Selected clean-cache receipts against head `6a3538520e3` (`AspisV2.Funs fe9969cc`, **measured**):

| Target | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Source SHA-256 (12) | `#print axioms` |
|---|---:|---:|---:|---:|---|---:|
| `AspisV2.Types` | `0` | `5.09` | `1,780,780` | `0` | `644ae3cea585` | `0` |
| `AspisV2.FunsExternal` | `0` | `1.00` | `1,526,568` | `0` | `85c5228cd0f1` | `0` |
| `AspisV2.Funs` | `0` | `82.19` | `4,256,720` | `0` | `fe9969ccac47` | `0` |
| `AspisV2Prover.Funs` | `0` | `66.56` | `3,484,996` | `0` | `4dced9af8d93` | `0` |
| `FGProver.Funs` | `0` | `54.40` | `3,516,460` | `0` | `64554ceeec5f` | `0` |
| `Observe10` (Pass 1 / Pass 2) | `1` / `0` | `0.43` / `1.91` | `4,197,736` | `0` | `9957bcba97fd` | `0` |
| `Observe30` | `0` | `2.25` | `4,082,352` | `0` | `0bf582b6f189` | `0` |
| `Observe33` | `0` | `49.38` | `4,348,376` | `0` | `d3b63cdc66b5` | `0` |
| `ExplicitState` | `0` | `64.29` | `4,299,004` | `0` | `eabb27fcfed3` | `4` |
| `model4.WireAudit` | `0` | `10.40` | `5,024,504` | `0` | `59c7b5b6e49d` | `0` |
| `model4.WorkBounds` | `0` | `3.87` | `4,709,416` | `0` | `69148025499a` | `4` |
| `model5.PublicPin3` | `0` | `3.88` | `4,724,160` | `0` | `9d5ae0f9d30b` | `7` |
| `model5.Guard` | `0` | `5.10` | `4,743,944` | `0` | `f1661cfbe6cf` | `7` |
| `model5.Secure` | `0` | `4.43` | `4,720,704` | `0` | `6b9ddac87a5d` | `3` |
| `model5.QuinticFG` | `0` | `7.59` | `4,745,672` | `0` | `e474d7bc0218` | `9` |
| `model5.PrepDotFG` | `0` | `6.91` | `4,682,904` | `0` | `7120b9dd0470` | `6` |
| `model5.HelperRefine` | `0` | `8.92` | `4,923,892` | `0` | `0f2a289a6d8b` | `3` |
| `model5.Translated` | `0` | `2.91` | `4,709,720` | `0` | `fdab96b7ba4d` | `2` |
| `model5.ParametricWithdrawal` | `0` | `17.78` | `4,966,188` | `0` | `4689f1c306ac` | `4` |
| `model5.ParametricTestKeys` | `0` | `5.20` | `4,806,196` | `0` | `fc3ecfc28212` | `4` |
| `model5.ReplayBase` | `0` | `6.51` | `4,734,376` | `0` | `d1a221b6740b` | `7` |
| `model5.ReplayGeom` | `0` | `5.58` | `4,795,896` | `0` | `c117eb4ea21f` | `0` |
| `model5.ReplayLogData` | `0` | `26.13` | `5,057,220` | `0` | `18a09494b5b8` | `4` |
| `model5.ReplayLog` | `0` | `27.59` | `5,841,728` | `0` | `b1fc5d296b69` | `3` |
| `model5.ReplayParse` | `0` | `7.34` | `5,188,788` | `0` | `cb3cf0218c51` | `4` |
| `model5.ReplayCoins` | `0` | `11.74` | `5,015,740` | `0` | `17938a5c071e` | `4` |
| `model5.ReplayMerkleData` | `0` | `11.37` | `4,960,632` | `0` | `414463039181` | `2` |
| `model5.ReplayNodes` | `0` | `93.14` | `5,329,028` | `0` | `654b67c74055` | `3` |
| `model5.ReplayArith` | `0` | `33.31` | `6,000,832` | `0` | `828b394e1a3e` | `4` |
| `model5.ReplayTables` | `0` | `36.07` | `5,322,504` | `0` | `75ee51f0f582` | `4` |
| `model5.ReplaySemantic` | `0` | `26.40` | `6,550,552` | `0` | `a930f00dfff9` | `1` |
| `model5.ReplayAccept` | `0` | `21.68` | `5,221,984` | `0` | `dfa86629e20f` | `4` |
| `model5.Instance` | `0` | `34.03` | `5,288,016` | `0` | `53b1203e72d9` | `9` |
| `model5.Probe` | `0` | `1.86` | `4,798,236` | `0` | `e699ba8f9e18` | `12` |
| `Model5RefProbe` (referee) | `0` | `1.91` | `4,812,992` | `0` | `4d7863116947` | `6` |

## 3. Check 1: Genuineness of `withdrawal_accepts_proved`

Auditing the full proof chain from [ReplayBase.lean](model5/ReplayBase.lean) through [ReplayAccept.lean](model5/ReplayAccept.lean) against [model4/Offer.lean](model4/Offer.lean#L69-L78) and [refine/fwd8/OrderedScaled.lean](refine/fwd8/OrderedScaled.lean#L873-L886) confirms that `withdrawal_accepts_proved : V2.Campaign.Pin3.accepts 1287 Withdrawal.view.1 Withdrawal.offer` is genuine, uses symbolic lemmas throughout, and introduces no kernel shortcut or assumed verdict (**proved**):

- **Exact predicate verified:** `Withdrawal.acceptance` (`model4/Offer.lean:76-78`) equates `Pin3.accepts 1287 view.1 offer` with `Withdrawal.replay` (the existential over `l`, `Run.Recorded`, `success`, `Leaves`, and `V2.Refine.Fwd8.Pin3.orderedScaledOnlineAccepted`) together with `Withdrawal.structural` (`format`, `claims.length = 80`, `view.1.length = 1287`, `Payment.validate`, and `NonEmptySentinel`). `withdrawal_replay_proved` (`ReplayAccept.lean:695-702`) supplies every conjunct directly on `Withdrawal.view` and `Withdrawal.offer`.
- **Log distinctness and producers (`ReplayBase.lean`, `ReplayLogData.lean`, `ReplayLog.lean`):** `frozenLog_zip` and `frozenLog_sigs` connect `allOuts` and `allSigs` directly to `Withdrawal.frozenLog` by `rfl` and symbolic `sig1_packed_ge37` / `sig1_cat` rewriting without expanding `List.ofFn`. `nodup_of_sorted_sig` establishes O(N) injectivity of all `1,287` query inputs (`frozenLog_keys_nodup`), `route_none_of_not_squeeze` eliminates all `1,183` non-squeeze queries symbolically, and `withdrawalRecorded` and `withdrawalScanTuple` verify all `86` producers, all `104` squeeze outputs, and the exact `21`-query scan order matching `Withdrawal.order`.
- **Sequential transcript parser (`ReplayParse.lean`):** `slice_packChunks_eq` performs symbolic chunk slicing on `proofBytes`, and `foldlM_rows_eq` / `withdrawalParseProof` step through all `41` sequential rows (`0..27`, `30..35`, `49..55`), verifying every record header, canonical `wordsOK` check, and state-advance transition across entries `0..189`.
- **Online coins, Merkle trees, and hints (`ReplayCoins.lean`, `ReplayGeom.lean`, `ReplayMerkleData.lean`, `ReplayNodes.lean`):** `withdrawalSuccess` verifies all `15` `Test` stages and proves the `3` OOD points lie outside `Record.excluded` via non-zero `c1` limbs. `withdrawalNodes` proves all `63` opening leaves, all `3` Merkle `Merge` trees (`merge_reindex`), all `3` roots at offsets `16`, `73`, and `10,120`, all `3` sibling areas (`347`, `347`, `307`), and all `105` circle-domain inverse hints via repeated-squaring `fastPoint_spec`.
- **Claims, residual check, and both sumchecks (`ReplayArith.lean`, `ReplayTables.lean`, `ReplaySemantic.lean`, `ReplayAccept.lean`):** Pure-`Nat` mirrors `F5N` and `G10N` are linked to the exact fields `F` and `G` by proved ring homomorphisms (`F5N.toF`, `G10N.toG`). Precomputed tensor and OOD tables (`selBucketsLit`, `w0..2BktLit`, `ood0..2BktLit`, `eq6Lit`) are checked once by `decide +kernel` (zero `native_decide`) and linked symbolically (`tensorTable_toF`, `w3AtN_toF`, `sparseDotSel_toF`, `listDotSel_toF`), proving `withdrawal_distinct`, `withdrawal_claim0`, `withdrawal_claim1`, `withdrawal_check`, `withdrawal_semantic` (10-round sumcheck over all `33` PIN-3 constraint lanes), and `withdrawal_final` (6-round quadratic sumcheck).

As in `MODEL4`, the random-oracle model `Pin3.accepts` treats `Withdrawal.view.1` as a recorded `Exchange.Trace` rather than evaluating SHA-256 inside Lean; SHA-256 agreement on all `1,287` pairs is checked externally by `model4/fixture.py`.

## 4. Check 2: Composed interface, `Faerie.LocalSteps` discharge, and `n = 1` instance

### 4.1 Guarded `Setting5`, `PublicPin3`, and `Faerie.LocalSteps` discharge

Auditing [PublicPin3.lean](model5/PublicPin3.lean), [Guard.lean](model5/Guard.lean), [Secure.lean](model5/Secure.lean), and [Translated.lean](model5/Translated.lean) confirms that `MODEL5` implements the uniform-key guarded interface proposed in `REFEREE-MODEL4.md` §6 (**proved**):

- `PublicPin3 h m` exposes the published on-chain PIN-3 commitments (`pk`, `serial`, `inCommitment`, `anchor`, `change`, `recipient`, `nextRoot`, `after`) under `OwnerNfPrePin3`, while retaining uniform `keyLaw` averaging (`WalletKeysIndependentUniform keyLaw`).
- `Setting5` guards `honestData`, `honestGeom`, `honestLink`, and `redirectTarget_same_nullifier` by `goodKey : Keys h -> Prop`. On `¬ goodKey x`, `runningCampaign5`, `sourceCampaign5`, and `simCampaign5` emit `Outcome.sentinelAbort`, which contributes `0` to `badSoundEvent5`, `badRedirectEvent5`, and `badDupNoteEvent5`, exact mass `q = sentinelAbortMass keyLaw goodKey` to `isAbort`, `+ q` to the safety-or-abort disjunctions (capped at `1`), `0` to `Close μ_real μ_sim`, and `+ q` to `Close μ_real μ_sim_noAbort`. Because `sentinelGood d x` is defined as `sentinelGoodPublic d (publishPin3 d x)`, `simCampaign5` uses no secret witness (`probe_sentinelGood_public_only`).
- Across [QuinticFG.lean](model5/QuinticFG.lean), [PrepDotFG.lean](model5/PrepDotFG.lean), and [HelperRefine.lean](model5/HelperRefine.lean), `localSteps_proved : Faerie.LocalSteps a` unconditionally discharges the `LocalSteps` scope condition from `MODEL4` against frozen PIN-3 `FGProver.Funs` (`54792cd6`), proving canonical-limb preservation and exact field refinement for `M31`/`Quintic` arithmetic, `Prepared`, `ScalarDot`, `build_copy_helper_f5w24_loop0` (24 powers), `recipient_salt_offsets_24` (links `135` and `136`), `slice_sum`, `link_weight_24`, all `139` entries of `COPY_LINKS_24`, all `16` patterns, and skip-on-zero `try_inv`. Consequently, [V2Model.Model5.secure_translated](model5/Translated.lean#L40-L104) takes none of `Pin2ToPin3RelationBridge`, `ArrayIntoIterSpec`, or `Faerie.LocalSteps`.

### 4.2 Audit of the `n = 1` instance and prose corrections

In [Instance.lean](model5/Instance.lean), `nonvacuous_secure_running`, `nonvacuous_secure_source`, and `nonvacuous_secure_translated` (`L755–836`) are closed theorems with **zero free premises**, confirmed independently by `Model5RefProbe.probe_closed_{running,source,translated}` (`exit 0`, `1.91 s`, `4,812,992 KiB`, `0` swaps, **measured** and **proved**). In [ParametricWithdrawal.lean](model5/ParametricWithdrawal.lean) and [ParametricTestKeys.lean](model5/ParametricTestKeys.lean), `symWitness x` constructs a valid normalised PIN-3 trace and `honestLink` uniformly for every `x : Keys 1` satisfying `sentinelGood withdrawalSchedule x` and matches `Withdrawal.pay` and `Withdrawal.family` at `Withdrawal.testKeys`. At `(Withdrawal.testKeys, Withdrawal.view)`, `setting5.acceptedSpends` equals `[0]` (`probe_instance_shape`, **proved**).

Four scope limitations and prose discrepancies should be kept explicit:

1. **Non-vacuity work meters:** `instOwnerMeter` and `instNfMeter` restrict to algorithms that emit non-`none` only on `Live.seen = Withdrawal.view`, discharged by `mass_simWorldLaw_seen_view_le` (`<= 2^-512 <= ownerBound, crBound`), and `instSaltMeter` restricts to algorithms emitting no valid `SaltCollisionPair`, satisfied because `setting5.dupClaim _ := none` (with `poolDeposits _ _ := []` and `priorSpends _ _ := []`, confirmed by `probe_instance_shape`). These meters prove logical inhabitation of `WorkAccounting5` and `CryptoAssumptions5`, leaving concrete Poseidon2 hardness for general adversaries open.
2. **Model-level `actual` and weak `q` bound:** `sourcePremises5.actual` is the model's `executeWith traceOrder` (not a full translated Rust prover), and `sentinelAbortMass_lt_one` proves only `0 <= q <= 1 - 1 / p^10 < 1` in Lean.
3. **Minor prose errors in `MODEL5.md`:** `sentinelGoodPublic` (`PublicPin3.lean:174-178`) checks commitment **lane 9** (0-indexed, copied into trace row `1,019` columns `0` and `2`), confirmed by `Model5RefProbe.probe_sentinel_is_lane9`, rather than "lane 0" (`MODEL5.md:19`) or "change sentinel or derived-salt sentinel" (`MODEL5.md:9`); the guarded outcome constructor is `Outcome.sentinelAbort` rather than `Option.none` (`MODEL5.md:11`); and `HelperRefine.lean` verifies the `139` copy links in `COPY_LINKS_24` rather than "two 211-row groups" (`MODEL5.md:32`).
4. **Standalone `Model4RefProbe` dependency:** Compiling the historical `Model4RefProbe.lean` (`fc72483f22d4`) against the pure `SELECTION-MODEL5.tsv` object directory fails immediately (`exit 1`, `0.47 s`, `object file model/Bounds.olean does not exist`, **measured**) because `model.Bounds` is in `SELECTION-V2.tsv` rather than `SELECTION-MODEL5.tsv`.

## 5. Check 3: Meaning of `Live.modelBound = 2^-122.4` at `n = 1` and relation to the 128-bit target

For the `n = 1, Q = 1,287, k = h = m = U = 1` withdrawal instance (`S = Q + 1,124 * n = 2,411` total SHA-256 reads, `work = 99,028,673,188`), exact rational evaluation matching `Live.modelBound` gives the following breakdown (**calculated**; enclosure and normalisations **proved** in `withdrawal_instance_bounds` and `Model5RefProbe.probe_bounds_and_normalisation`):

| Component | Exact value | `-log2` (bits) | Units of `2^-133` | Status |
|---|---:|---:|---:|---|
| Per-read STARK rate `factor * readLimit` | `6.051959e-41` | `133.601650` | `0.659000` | Calculated (proved in `[0.659, 0.6590001]`) |
| STARK union `(Q + 1,124 n) * factor * readLimit` | `1.459127e-37` | `122.366234` | `1,588.849000` | Calculated (`2,411` total reads) |
| `pin3PrivacyBound 1 1287 0 0` | `3.965444e-61` | `200.650131` | `< 10^-20` | Calculated (proved `< 2^-130`) |
| SHA-256 birthday/target `J(2,411)` | `7.531246e-71` | `232.944006` | `< 10^-30` | Calculated (proved `< 2^-200`) |
| Coupling `1,369 * 1 * 2,411 / 2^256` | `2.850505e-71` | `234.345677` | `< 10^-30` | Calculated (proved `< 2^-200`) |
| `ownerBound`, `crBound`, `saltCRBound` (sum) | `2.585747e-71` | `234.486407` | `< 10^-30` | Calculated (each proved `< 2^-200`) |
| **`Live.modelBound 1 1287 1 1 1 1`** | **`1.459127e-37`** | **`122.366234`** | **`1,588.849000`** | **Proved in `(1588, 1597) / 2^133`** |

This clarifies three points directly:

1. **What `2^-122.366` means:** `Live.modelBound` is an **unnormalised campaign failure-probability upper bound** rather than a work-normalised security figure or the single-submission STARK/IOP error (`2^-133.546` at `Q = A = 0` in [PROOF128.md](PROOF128.md)). Practically the entire value comes from multiplying the single-read STARK bound (`2^-133.602`) by the `S = 1,287 + 1,124 = 2,411` total SHA-256 reads in the campaign (`log2 2,411 = 11.235` bits; `133.602 - 11.235 = 122.366`).
2. **Work-normalised rates:** Dividing `Live.modelBound` by total oracle reads (`S = 2,411`) gives `2^-133.602` (`133.60` bits per SHA-256 read, **proved** `< 2^-133` in `Model5RefProbe`). Dividing by observer queries (`Q = 1,287`) gives `2^-132.696` (`132.70` bits per query, **proved** `< 2^-132`). Dividing by submissions (`k = 1`) leaves `2^-122.366` because the adaptive union charges all `2,411` campaign reads rather than charging once per submission.
3. **Whether it conflicts with the 128-bit target:** Under the per-read work-normalised metric (`133.60` bits/read) and the owner's 128-bit class reading (every STARK/IOP term above `128` bits, SHA-256 binding at the generic birthday scale), `2^-122.366` at `n = 1, Q = 1,287` does **not** conflict with the STARK/IOP target. It reflects the union over `2,411` reads in the same way that `2^-37.602` at `Q = 2^96` reflects the union over `2^96` reads (`133.60` bits/hash). Three underlying limits remain unchanged from [PROOF128.md](PROOF128.md) and [model4/WorkBounds.lean](model4/WorkBounds.lean): counting one submission as one unit of work crosses `1/2` near `2^116.79` (and `2^127.19` counting all SHA-256 reads, saturating at `1` for `Q >= 2^128` from `J`); adding the sentinel abort mass `q` drops the safety-or-abort and non-aborting privacy bounds to an estimated `~30` bits (`< 1` proved in Lean, affecting availability rather than fail-closed safety or abort-matched privacy); and overall `> 128`-bit classical security for the compiled V2 system remains open.

## 6. Check 4: `#print axioms` audit across all `1,324` modules

Parsing all `#print axioms` output (including multi-line wrapped lists) across all `1,324` clean-build logs yielded `4,070` axiom reports (**measured**):

- **Zero banned axioms globally:** `0` of `1,324` logs contain `sorryAx`, `uses 'sorry'`, `Lean.ofReduceBool`, or `Lean.trustCompiler`.
- **Exact `model5.*` parity (`106 / 106`):** All `106` `#print axioms` reports across the `23` `model5.*` modules match [model5/axioms.tsv](model5/axioms.tsv) identically, depending solely on `propext`, `Classical.choice`, and `Quot.sound` (zero Aeneas host axioms, zero `IntoIter` axioms).
- **Referee probe parity (`6 / 6`):** All `6` theorems in `Model5RefProbe` (`probe_closed_running`, `probe_closed_source`, `probe_closed_translated`, `probe_instance_shape`, `probe_bounds_and_normalisation`, `probe_sentinel_is_lane9`) depend strictly on `propext`, `Classical.choice`, and `Quot.sound`.
- **Upstream non-standard axioms (`296` reports):** All `296` non-standard reports reside inside upstream Aeneas verifier-refinement modules (`solana_sha256_hasher.hashv`, `solana_hash.Hash`, `try_reserve_exact`) and historical PIN-2 prover-refinement modules (`ProverBase`, `MaskSampler`, `ProverMerkle`, `RetrySchedule`, `LazyCoinsAndSetup`); none enter any `model5.*` theorem.

## 7. Provenance

This audit was performed on branch `v2-128-model5ref` at head commit `6a3538520e3830f534f8149544a24cb9c78653ae` (`bash docs/v2-128/pin_check4.sh .`: `35 passed, 0 failed`). All `1,324` clean-cache Lean compilations and `Model5RefProbe` (`4d7863116947`) ran on `BUILD_HOST` under `BUILD_USER` inside isolated `6G/8G` zero-swap user scopes using Lean `4.36.0-rc2` (`b35cb10cf2ce`) and Aeneas (`0d21a9ec7bbb`), without modifying any Rust source, overlay, pin, or file outside `docs/v2-128`.
