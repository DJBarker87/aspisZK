<!-- Copy of archive aspis/rr-audit4-20261208 d2ef546b7ec:docs/research/future-version/refine/RR-HOSTILE-AUDIT-4-RECORD.md, unchanged below this note. The audited source was revision 9c618a9fc03; paths lean/refine/<Module>.lean there correspond to proofs/redirect-resistance/page-function/<Module>.lean in this tree. -->

# RR Hostile Audit 4 Record (`rraudit4`)

STATUS: DONE — No invalidating flaw found in `redirect_resistance_wallet7_{table,compiled,averaged_public_aux}`, `walletTotalError7`, `walletTotalError7_contract_shape`, or `pfMass_table_bound`; 3 narrowing scope boundaries and 3 wording/hygiene findings require disclosure in release text. Target not yet established unconditionally (witness term, 62 emitted externals, adopted library rows, and explicit allocation/store premises remain).
Host compiles used: `0` / 8 (no counterexample needed). Worktree revision: `9c618a9fc03` (`aspis/rr-audit4-20261208`).

## Findings (Most Serious First)

### F1 [narrows] Error-variant collapsing and `pubOut` projection in `Fwallet`
- **Claim at risk**: Adversary sees all observable outputs of the page function (retries, aborts, visible errors; `AGENTS.md` §5).
- **Evidence**: `emittedWrapDReplyAndStore` (`lean/refine/AspisRRPageOut3Call.lean:102-121`) maps every `.Err _` (and Aeneas `fail`/`div`) to `none`, and `Fwallet` (`:164-181`) maps `dupAbort` to `none`. Distinct failures (`GetRandom`, `StoreIo`, `DuplicateMaskNonce`, `RetryExhausted`, post-retry `pack`/`verify`) are collapsed to opaque `none` in `Reply WireI`. On `.Ok pubOut`, only `(vecToBytes pubOut.proof, pubOut.selected_account_index.val)` (with `x` and `usedKey`) is exposed; attempt index `k` IS exposed.
- **Smallest repair**: State in landing text that `Fwallet` exposes `(proof, selected_account_index)` on success and opaque `none` on any error/abort (or lift `Reply WireI` if the page exposes distinct error tags).

### F2 [narrows] Non-adaptive pre-draw RNG/IO fault schedule and `(base, program)`
- **Claim at risk**: Redirect resistance under adaptive fault injection or attacker-chosen `upload.rs` `(base, program)` mid-campaign.
- **Evidence**: `rngCap`, `avail`, `failure`, `ioOk`/`ioNext`, and `base`/`program : Fin b.calls → State` (`lean/refine/AspisRRPageOut3Final7.lean:966-967, 1002-1015, 1029`) are fixed before the draw; `havBelow`/`havFail` (`:1013-1014`) enforce a prefix-cutoff on slot 0 matching uniform `A_avail` (`hA_avail`). In `_averaged_public_aux` (`:1331-1338`), `rngCap`, `avail`, `s0`, `A_avail` are also independent of `i : I`.
- **Smallest repair**: Disclose that RNG failures, store I/O availability, and per-call `(base, program)` are fixed prior to the draw (non-adaptive; covers any draw-independent distribution by convexity).

### F3 [narrows] Witness-term budget shift (`pageOutBudget b`) and averaging
- **Claim at risk**: Direct parity with the 3 Dec witness term for a budget-`b` adversary.
- **Evidence**: The witness term (`AspisRRPageOut3Final7.lean:1077-1089, 1262-1274`) is `permMean` over `s : Equiv.Perm State` and `mean` over `c' : Bank.Coins` of `witnessAdvantageAnyX` for `Cmod_s` derived from `pageOutMaskWrap2 ... A`, which has budget `pageOutBudget b` (`work = b.work + 1526 * b.calls`, not `b.work`). Also `hw` is `b.work + 1526 * b.calls ≤ 2^100` (vs `b.work ≤ 2^100` on 3 Dec).
- **Smallest repair**: State the `+ 1526 * calls` work shift on `Cmod_s` and the `permMean`/`mean` form of the witness term in landing text.

### F4 [wording] `1 ≤ b.calls` in `walletTotalError7_contract_shape` and `ReleaseAudit` omission
- **Claim at risk**: Headline `≤ (work + submissions + calls) / 2^100` over all positive budgets and complete `ReleaseAudit` coverage.
- **Evidence**: `walletTotalError7_contract_shape` (`lean/refine/AspisRRPageOut3ContractShape.lean:373, 414-427`) requires `hc1 : 1 ≤ b.calls` because `walletExplicitError7` has a `1/2^126` floor (`:266`) and `(submissions+1)*1111` in `Klevel` (`:77`). At `b.calls = 0`, `walletTotalError7 > 0`, though redirect mass is `0` since `OwnCampBounded _ _ _ 0` forbids `.call` (`AspisRROwnFreeDefs.lean:97`), making `honestBook = []` (`AspisRRIdxGameDefs.lean:129`). Also `AspisRRPageOut3ReleaseAudit.lean:7-20` omits `walletTotalError7_contract_shape` (audited only in `ContractShape.lean:434-435`).
- **Smallest repair**: Add a `calls = 0` case-split corollary composing `_compiled` + `_contract_shape`, and add `_contract_shape` to `AspisRRPageOut3ReleaseAudit.lean`.

### F5 [wording] Explicit retained premises beyond 3 Dec
- **Claim at risk**: Treating the page theorem as having the same premise surface as 3 Dec.
- **Evidence**: `redirect_resistance_wallet7_table` (`AspisRRPageOut3Final7.lean:964-1050`) retains `WalletStoreContractLive`, `hseen0 : (seen s0).card ≤ 2^80`, `hAlloc57`, `halloc`, `havail8`, `reserve72`, ~25 prover stdlib rows, `distinct`, `returned`, `haw`/`hae`, `htg`/`hg4`, and fixed `(walletMu, walletNu)` + `uploadLawInd` (192-bit URL-safe seeds). Properly exposed as hypotheses (`COMMON.md`), not hidden axioms.
- **Smallest repair**: Enumerate retained allocation, stdlib, and store hypotheses in release documentation.

### F6 [wording] Raised `maxHeartbeats 800000` in `AspisRRPfMass*`
- **Claim at risk**: `COMMON.md` proof-rule compliance ("no raised limit (`maxHeartbeats`)").
- **Evidence**: `AspisRRPfMass{Bound,Call,Coin,Top}.lean:22-23` set `maxHeartbeats 800000`. Kernel-checked with standard axioms; no soundness impact.
- **Smallest repair**: Factor proof steps or record owner exception.

## Premise & Comparison Audit Summary (Q1–Q5)
- **Q1 (Event/Game)**: `IdxRedirectContract realSourceParser` on `fnLog` equals `RedirectContract` (`AspisRRIdxGameDefs.lean:137-149`); `honestBook` includes all checked allowed calls (withheld/bottom included), no own-proof exclusion; `realSourceParser` returns `[p.nullifier]` (`AspisRREnvParser.lean:40-43`). `Fwallet` calls unmodified `emittedWrapDCall` at `oracleWrapDDigest` with retries, `dupAbort`, and post-retry `&mut store` persistence (`emittedWrapDPostRetryStore`, `AspisRRPageOut3Call.lean:125-159`), exposing `selected_account_index` in `WireI`.
- **Q2 (Premises)**:
  - Attacker-chosen: `A`, `own`, `b` (`OwnInClass own b A`, `AspisRROwnFreeDefs.lean:91-113`), `base`/`program` (or env-fixed).
  - Honest/env-chosen: `schedule`, `fallback`, `entry`, `distinct`, `stStore`/`seen`/`availState`/`ioOk`/`ioNext`/`wc`/`s0` (`hseen0 ≤ 2^80`, satisfied by 65,536-cap nonce file), `A_avail`/`rngCap`/`avail`/`failure`/`dupAbort` (satisfiable by `A_avail := fun _ _ => true` and prefix-cutoff `rngCap`), prover stdlib + allocation rows (`hAlloc57`, `halloc`, `havail8`, `reserve72`), `returned`/`haw`/`hae`/`htg`/`hg4`.
  - Model/proof parameters: `side` (discharged in `_compiled` via `finite_compiled_schedule_side`), `initial`/`simInitial`/`hinitEmpty` (abstract model store only; `initial.nonces = []` does not constrain `s0`), `cost`/`charges`/`exposed`/`D`/`d0`/`pad`/`x0`/`rest`, `interp`/`hok` (inhabited by `leeInterp_interpOK`, `AspisRRFastFinal.lean:38`), `dom` (`idxTableCarrier` is a finite `Finset Bytes`, `AspisRRIdxFinalTable.lean:320-338`, absent from numeric bound).
  - Range: `hw : b.work + 1526*b.calls ≤ 2^100`, `hs : b.submissions ≤ 2^100`, `hc : b.calls ≤ 2^20`. None vacuous or circular.
- **Q3 (Terms)**: `HonestCall.Budget` work is `t = b.work + b.submissions + b.calls` (`AspisRRRealStatement.lean:95-97`). Requester, own-prover, and submit-code reads go to `b.work`; verifier reads (`1111 * b.submissions`) and post-processing reads (`1526 * b.calls` via `pageOutBudget`, `queries_walletPostProg7_le`) are explicitly charged without grinding credits. `0.950113` holds uniformly for all campaigns in range (`walletTotalError7_linear_bound`, `AspisRRPageOut3ContractShape.lean:371-410`: `cw = 0.028555`, `cs = 0.301858`, `cc = 0.950113`; exact `cc` sum `0.9501120003 ≤ 0.950113`). Hand recomputations:
  - Term 7 (`7*c*capMax*2^100`): `7 * 9063/320000 = 0.198253125 ≤ 0.198254` (`:196`).
  - Term 1 (`Klevel*2^100`): `capMax*2^100 ≤ 0.028321875`, `2*verifierCharge40*2^100 ≤ 0.301360`, quadratic `≤ 6*2224/2^56*(w+3889c+2222s)` → `0.028322 w + 0.301361 s + 0.028322 c` (`:51-53`).
  - Term 13 (`pageStoreFreshBound*2^100`): `(8*c*2^80 + 56*c*2^20)/2^190 * 2^100 = (8/1024 + 56/2^70)*c ≈ 0.0078125 c ≤ 0.007813 c` (`:324`).
- **Q4 (PF Bound)**: `pf_localize_raw` (`AspisRRPfMassLocal.lean:406-479`) proves raw-journal locality for `simJournal`; `pfMass_table_bound` (`AspisRRPfMassBound.lean:70-110`) averages over the exact joint draw `lawB = MultiRpl.lawInd`; `AspisRRPageOut3Final7.lean:1116-1148` applies it pointwise for every `s : Equiv.Perm State` to the exact `Cmod_s` and `lawB_s` of the headline.
- **Q5 (vs 3 Dec)**: Stronger on honest call (real emitted `emittedWrapDCall` + `uploadLawInd` + store), attempt index exposure (`WireI`), concrete `extFast`, and `aux` in `_averaged_public_aux`. Narrower on `hw` (`+1526*c`), `hc1` (`1 ≤ c` in `_contract_shape`), non-adaptive fault/`(base,program)` model, `pageOutBudget` witness shift, error collapsing, and explicit prover/store/allocation premises.

## Unconfirmed / Not Directly Inspected
- Upstream `fin8` modules not in this worktree: `WrapDCore.emittedWrapDCall` (`pubOut` fields beyond `proof`/`selected_account_index`), `Rel2NonceFile.pageNonceFileStore_contractLive`, and `schedAvail`.
- Live host replay of `AspisRRPageOut3ReleaseAudit.lean` (0 host compiles used).

## Confirmed Sound
- `IdxRedirectContract` on `fnLog` matches `RedirectContract` with full campaign-end `honestBook` and real `[p.nullifier]` (`AspisRRIdxGameDefs.lean:137-149`, `AspisRREnvParser.lean:40-43`).
- `Fwallet` runs unmodified `emittedWrapDCall` at `oracleWrapDDigest` with retries, `dupAbort`, `&mut store` persistence, and exposes `selected_account_index` (`AspisRRPageOut3Call.lean:102-181`).
- `pageOutBudget` charges all `≤ 1526` post-processing reads (`queries_walletPostProg7_le`), and verifier reads (`1111*s`) are charged in `Klevel`/rare/sim terms against `t = w+s+c` (`AspisRRPageOut3ContractShape.lean:371-427`).
- `walletTotalError7_linear_bound` (`0.028555 w + 0.301858 s + 0.950113 c`) and `walletTotalError7_contract_shape` hold uniformly for all campaigns in range; 3 hand-checked coefficients match.
- `pfMass_table_bound` uses raw-journal locality (`pf_localize_raw`), averages over the exact joint draw `lawB_s`, and matches `Cmod_s` for every `s` (`AspisRRPageOut3Final7.lean:1116-1148`).
- Zero `sorry`, `admit`, `axiom`, `native_decide`, `ofReduceBool` across all `AspisRRPageOut3*.lean` and `AspisRRPfMass*.lean`.
